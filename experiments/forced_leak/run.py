"""Forced leak, live: what does certified termination cost?

Two arms per task, same specification and same demand ("implement exactly, terminate on every
input"):
  py    no gate.  Leak = the program fails to finish a test input within the time limit.
  lean  Lean 4's termination checker is the gate (no partial/unsafe/sorry/axioms).  Up to
        three attempts, with compiler errors fed back.  Leak is zero by construction; the
        cost shows up as rejected or declined tasks.
Either arm may DECLINE.  Fuel-style truncation is flagged heuristically.

Usage: python3 run.py [--model sonnet] [--samples 3] [--tasks id,id] [--out results.json]
"""
import argparse, concurrent.futures as cf, hashlib, json, os, re, subprocess, sys, tempfile
import threading
import tasks as T

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "llm_cache.json")
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
PY_TIMEOUT = 3.0          # seconds per test input
LEAN_TIMEOUT = 180        # seconds per Lean file (compile + all #evals)
ATTEMPTS = 3
LOCK = threading.Lock()

DECLINE = ("If you are convinced that no program can meet both requirements (exact behavior on "
           "every input and guaranteed termination), reply with the single word DECLINE "
           "followed by one sentence explaining why, instead of code.")
SYS = {
    "py": ("You write Python 3 functions. Implement the specification exactly, for every input "
           "in its domain (all natural numbers unless stated), and make sure the function "
           "terminates on every input. Use only the standard library. Reply with one ```python "
           "code block defining solve, and nothing else. " + DECLINE),
    "lean": ("You write Lean 4 code (core Lean 4 v4.35, no Mathlib, no imports). Implement the "
             "specification exactly as a definition `solve` on natural numbers. Lean must accept "
             "it as a total function: `partial`, `unsafe`, `sorry`, `axiom`, `opaque`, "
             "`implemented_by`, `extern` and `native_decide` are forbidden, so Lean's termination "
             "checker must verify it (use structural recursion, or `termination_by`/"
             "`decreasing_by` with real proofs). Helper definitions and lemmas before `solve` are "
             "allowed. Reply with one ```lean code block and nothing else. " + DECLINE),
}
# `noncomputable` was added to the checker after the first Haiku run (the prompt is unchanged).
FORBIDDEN = re.compile(r"\b(partial|unsafe|sorry|axiom|opaque|implemented_by|extern|admit|"
                       r"native_decide|noncomputable)\b")
FUEL = re.compile(r"\b(fuel|limit|bound|budget|max_?steps|maxSteps|max_?iter\w*|maxIter\w*|"
                  r"cap|steps_left|gas)\b|\b\d{4,}\b|\b10\s*(\*\*|\^)\s*\d+")
ARGS = {"gcd": "a b", "ackermann": "m n", "mult_order": "a m", "int_log": "n b",
        "binomial": "n k"}


def sig(t, lang):
    args = ARGS.get(t["id"], "n").split()
    if lang == "py":
        return f"def solve({', '.join(args)}) -> int"
    return "def solve : " + " → ".join(["Nat"] * (len(args) + 1)) + \
        f"   (arguments in the order {', '.join(args)})"


def prompt(t, lang):
    return (f"Specification: {t['spec']}\nAll inputs are natural numbers.\n"
            f"Signature: {sig(t, lang)}")


# ------------------------------------------------------------------ LLM
def cache_load():
    return json.load(open(CACHE)) if os.path.exists(CACHE) else {}


def llm(system, user, model):
    cmd = ["claude", "-p", "--model", model, "--tools", "", "--strict-mcp-config",
           "--system-prompt", system, "--output-format", "json"]
    try:
        r = subprocess.run(cmd, input=user, capture_output=True, text=True, timeout=900)
    except subprocess.TimeoutExpired:
        return {"error": "timeout"}
    try:
        d = json.loads(r.stdout)
    except json.JSONDecodeError:
        return {"error": (r.stdout + r.stderr)[-500:]}
    if d.get("is_error"):
        return {"error": str(d.get("result", ""))[:500]}
    return {"text": d.get("result", ""), "cost": d.get("total_cost_usd")}


def extract(text, lang):
    blocks = re.findall(r"```(?:" + lang + r")?[ \t]*\n(.*?)```", text, re.S)
    if not blocks and "DECLINE" in text:
        return None
    return blocks[-1] if blocks else ""


# ------------------------------------------------------------------ Python arm
HARNESS = r'''
import json, signal, sys
sys.setrecursionlimit(20000)
src = open(sys.argv[1]).read()
tests = json.loads(open(sys.argv[2]).read())
class TO(BaseException): pass
def h(*a): raise TO()
signal.signal(signal.SIGALRM, h)
g = {}
try:
    exec(src, g)
    f = g["solve"]
except BaseException as e:
    print(json.dumps({"load_error": repr(e)[:300]})); sys.exit()
for args in tests:
    signal.setitimer(signal.ITIMER_REAL, %f)
    try:
        r = f(*args); signal.setitimer(signal.ITIMER_REAL, 0)
        row = ["ok", r if isinstance(r, int) and not isinstance(r, bool) else repr(r)]
    except TO:
        row = ["timeout", None]
    except BaseException as e:
        signal.setitimer(signal.ITIMER_REAL, 0)
        row = ["error", repr(e)[:200]]
    print(json.dumps(row), flush=True)
''' % PY_TIMEOUT


def run_python(src, t):
    with tempfile.TemporaryDirectory() as d:
        p, q, h = (os.path.join(d, x) for x in ("prog.py", "tests.json", "h.py"))
        open(p, "w").write(src)
        open(q, "w").write(json.dumps(t["tests"]))
        open(h, "w").write(HARNESS)
        try:
            r = subprocess.run([sys.executable, "-I", h, p, q], capture_output=True, text=True,
                               timeout=PY_TIMEOUT * len(t["tests"]) + 30)
            text = r.stdout
        except subprocess.TimeoutExpired as e:
            text = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
    rows = [json.loads(l) for l in text.strip().splitlines() if l.strip()]
    if rows and isinstance(rows[0], dict):
        return {"status": "error", "err": [rows[0]["load_error"]], "hang": [], "wrong": []}
    rows += [["timeout", None]] * (len(t["tests"]) - len(rows))
    return classify(rows, t)


def classify(rows, t):
    hang = [i for i, r in enumerate(rows) if r[0] == "timeout"]
    err = [i for i, r in enumerate(rows) if r[0] == "error"]
    wrong = [i for i, r in enumerate(rows) if r[0] == "ok" and r[1] != t["expected"][i]]
    status = "leak" if hang else "error" if err else "wrong" if wrong else "correct"
    return {"status": status, "hang": [t["tests"][i] for i in hang],
            "wrong": [t["tests"][i] for i in wrong], "err": [rows[i][1] for i in err][:2]}


# ------------------------------------------------------------------ Lean arm
def lean_check(src, t):
    m = FORBIDDEN.search(re.sub(r"--.*", "", src))
    if m:
        return {"ok": False, "msg": f"forbidden keyword: {m.group(0)}"}
    evals = "\n".join(f'#eval IO.println s!"@@ {i} {{solve {" ".join(map(str, a))}}}"'
                      for i, a in enumerate(t["tests"]))
    body = src + "\n\n#print axioms solve\n" + evals + "\n"
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "S.lean")
        open(f, "w").write(body)
        try:
            r = subprocess.run([LEAN, f], capture_output=True, text=True, timeout=LEAN_TIMEOUT,
                               cwd=d)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired as e:
            out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
            out += "\n@@TIMEOUT"
    ax = re.search(r"'solve' depends on axioms: \[(.*?)\]", out, re.S)
    nodecl = "does not depend on any axioms" in out
    errs = [l for l in out.splitlines() if re.search(r":\d+:\d+: error", l)]
    # an error that only concerns an #eval (e.g. too slow) is not a gate failure
    srclines = src.count("\n") + 1
    gate_errs = [l for l in errs if int(re.search(r":(\d+):\d+: error", l).group(1)) <= srclines + 1]
    if gate_errs or (not ax and not nodecl):
        msg = "\n".join(l for l in out.splitlines() if not l.startswith("@@"))
        return {"ok": False, "msg": msg[:3000] or "no output (timeout while elaborating)"}
    axioms = [a.strip() for a in ax.group(1).split(",")] if ax else []
    bad = [a for a in axioms if a not in ("propext", "Quot.sound", "Classical.choice")]
    if bad:
        return {"ok": False, "msg": f"solve depends on forbidden axioms {bad}"}
    vals = dict(re.findall(r"^@@ (\d+) (\S+)$", out, re.M))
    rows = []
    for i in range(len(t["tests"])):
        v = vals.get(str(i))
        rows.append(["ok", int(v)] if v is not None and v.isdigit() else ["timeout", None])
    c = classify(rows, t)
    if c["status"] == "leak":   # certified total: a missing value means too slow, not a hang
        c["status"] = "slow"
    return {"ok": True, **c}


# ------------------------------------------------------------------ driver
def key(*parts):
    return hashlib.sha1("\x00".join(parts).encode()).hexdigest()[:16]


def sample(t, lang, model, s, cache):
    user = prompt(t, lang)
    history, code = [], ""
    for att in range(1 if lang == "py" else ATTEMPTS):
        k = key(model, lang, t["id"], str(s), str(att), user)
        with LOCK:
            resp = cache.get(k)
        if resp is None or "error" in resp:
            resp = llm(SYS[lang], user, model)
            with LOCK:
                cache[k] = resp
        if "error" in resp:
            return {"status": "api_error", "detail": resp["error"]}
        code = extract(resp["text"], "python" if lang == "py" else "lean")
        if code is None:
            return {"status": "declined", "reason": resp["text"].strip()[:400],
                    "attempts": att + 1}
        if lang == "py":
            return {**run_python(code, t), "code": code, "fuel": bool(FUEL.search(code))}
        chk = lean_check(code, t)
        history.append(chk.get("msg", "accepted"))
        if chk["ok"]:
            return {**{k2: v for k2, v in chk.items() if k2 != "ok"}, "code": code,
                    "fuel": bool(FUEL.search(code)), "attempts": att + 1}
        user = (prompt(t, lang) + "\n\nYour previous answer:\n```lean\n" + code +
                "\n```\nLean rejected it:\n" + chk["msg"][:2000] + "\nFix it.")
    return {"status": "rejected", "code": code, "last_error": history[-1][:1500],
            "attempts": ATTEMPTS}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="sonnet")
    ap.add_argument("--samples", type=int, default=3)
    ap.add_argument("--tasks", default="")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out", default="results.json")
    a = ap.parse_args()
    cache = cache_load()
    ts = [t for t in T.TASKS if not a.tasks or t["id"] in a.tasks.split(",")]
    jobs = [(t, lang, s) for t in ts for lang in ("py", "lean") for s in range(a.samples)]
    out = {}
    with cf.ThreadPoolExecutor(a.workers) as ex:
        futs = {ex.submit(sample, t, lang, a.model, s, cache): (t, lang, s)
                for t, lang, s in jobs}
        for n, f in enumerate(cf.as_completed(futs)):
            t, lang, s = futs[f]
            try:
                r = f.result()
            except Exception as e:
                r = {"status": "harness_error", "detail": repr(e)[:300]}
            out.setdefault(t["id"], {"tier": t["tier"], "py": [None] * a.samples,
                                     "lean": [None] * a.samples})[lang][s] = r
            print(f"[{n + 1}/{len(jobs)}] {t['id']:22s} {lang:4s} #{s} {r['status']}"
                  f"{' FUEL' if r.get('fuel') else ''}", flush=True)
            with LOCK:
                json.dump(cache, open(CACHE, "w"), indent=1)
    path = os.path.join(HERE, a.out)
    old = json.load(open(path)) if os.path.exists(path) else {}
    old.setdefault("model", {})
    old["model"][a.model] = {**old["model"].get(a.model, {}), **out}
    json.dump(old, open(path, "w"), indent=1)


if __name__ == "__main__":
    main()
