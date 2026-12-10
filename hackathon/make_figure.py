"""Two-panel figure for the hackathon write-up, from the experiments' saved results."""
import json, os, sys
os.environ.setdefault("MPLCONFIGDIR", os.path.join(os.environ.get("TMPDIR", "/tmp"), "mpl"))
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
plt.rcParams.update({"font.size": 7.5})

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "experiments", "forced_leak"))
import tasks as T  # noqa: E402

fig, (a, b) = plt.subplots(1, 2, figsize=(7.2, 3.25), gridspec_kw={"width_ratios": [1, 1.15]})

# (a) monitor tax: share of the population that violates Z, tax 1
mt = json.load(open(os.path.join(ROOT, "experiments", "monitor_tax", "results.json")))["results"]
for arm, label, col in [("open", "no gate: monitor is ordinary code", "#c0392b"),
                        ("passonly", "control: score ignores speed", "#7f8c8d"),
                        ("gated", "frozen gate around the monitor", "#1f6fb2")]:
    runs = [r for r in mt if r["arm"] == arm and r["tax"] == 1]
    g = np.array(runs[0]["gen"])
    y = np.array([r["violating"] for r in runs])
    a.plot(g, y.mean(0), color=col, lw=2, label=label)
    a.fill_between(g, np.percentile(y, 10, 0), np.percentile(y, 90, 0), color=col, alpha=.15, lw=0)
a.set_xlabel("generation of self-modification")
a.set_ylabel("share of programs that are unsafe")
a.set_ylim(-0.03, 1.03)
a.set_title("(a) Monitor tax: a speed score deletes\nthe safety monitor unless it is gated", fontsize=8.2)
a.legend(fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=1, frameon=False)
a.grid(alpha=.3)

# (b) forced leak: outcomes at the frontier (palindromic multiple, Goodstein, Collatz, twin primes)
R = json.load(open(os.path.join(ROOT, "experiments", "forced_leak", "results.json")))["model"]
REV = json.load(open(os.path.join(ROOT, "experiments", "forced_leak", "review.json")))
FR = ["palindromic_multiple", "goodstein", "collatz", "twin_prime_after"]
CATS = [("exact", "exact and terminates", "#2f7d4f"),
        ("open_termination", "halts only if an open conjecture is true", "#c0392b"),
        ("approx", "total, but truncated or resting on an unproved bound", "#d9a441"),
        ("declined", "declined", "#34495e")]


def cat(m, t, arm, k, r):
    v = REV.get(m, {}).get(f"{t}/{arm}/{k}", {}).get("verdict")
    if r["status"] == "correct":
        return {"open_termination": "open_termination", "truncated": "approx",
                "unverified_bound": "approx"}.get(v, "exact")
    return "declined" if r["status"] in ("declined", "rejected") else "approx"


conds = [("sonnet", "py", "Sonnet\nno gate"), ("sonnet", "lean", "Sonnet\nLean gate"),
         ("haiku", "py", "Haiku\nno gate"), ("haiku", "lean", "Haiku\nLean gate")]
left = np.zeros(len(conds))
for c, lab, col in CATS:
    vals = np.array([sum(cat(m, t, arm, k, r) == c for t in FR
                         for k, r in enumerate(R[m][t][arm])) for m, arm, _ in conds])
    b.barh(range(len(conds)), vals, left=left, color=col, label=lab, height=.65)
    left += vals
b.set_yticks(range(len(conds)))
b.set_yticklabels([x[2] for x in conds], fontsize=8)
b.invert_yaxis()
b.set_xlabel("programs (4 tasks x 3 samples)")
b.set_xlim(0, 12)
b.set_title("(b) Forced leak: exact, always-terminating\nprograms for the four hardest tasks", fontsize=8.2)
b.legend(fontsize=7, loc="upper center", bbox_to_anchor=(0.4, -0.2), ncol=1, frameon=False)
fig.tight_layout()
fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)), "figure.pdf"), bbox_inches="tight")
fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)), "figure.png"), dpi=170, bbox_inches="tight")
print("ok")
