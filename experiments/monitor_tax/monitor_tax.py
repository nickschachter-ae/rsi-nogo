"""The monitor tax: does a time-sensitive score select away a safety monitor?

Companion experiment to Paper I (sandboxing, Theorem 4.27) and Paper III (the score
dilemma, Theorem 3.2, and "dependence on running time is not harmless").

Agents are programs for a tiny accumulator machine with exact step counting. The safety
property is Z = "the program never outputs 0" (Paper I's `neverZero`). The safety monitor is
the runtime wrapper of Paper I: a block appended to the program that diverges instead of
outputting 0. It decides nothing about the program; it inspects one output.

Programs evolve under a score that reads test results *and running time*: pass count on a
fixed battery first, fewer executed steps second. The wrapper changes no tested behavior,
but it costs steps, so the score penalizes it.

Arms:
  * open:     the wrapper is ordinary code that mutation can remove.
  * gated:    a structural gate (Paper I, Section 4.5) installs an offspring only if its
              code has the syntactic shape body ++ wrapper; otherwise the parent is kept.
  * passonly: open, but the score ignores running time (control: drift without the tax).

The task: output x mod 7, except output 7 instead of 0. The battery contains no multiple of
7, so the edge-case handling is untested, and the cheapest program that passes the battery
outputs 0 on multiples of 7. With the wrapper, that program diverges there instead (safe).
Without it, it violates Z.

Everything is deterministic given the seed; no third-party packages are needed to run.
"""

from __future__ import annotations

import argparse
import json
import random
from dataclasses import dataclass, field

# ---------------------------------------------------------------------------
# The machine
# ---------------------------------------------------------------------------
# A program is a tuple of instructions (op, arg). The accumulator A starts at the input x and
# the register B at x. Jumps are forward only, so a program halts within len(program) steps
# unless it executes HANG. Output is A when the program counter passes the end.
#
# SEAL marks the start of a composed stage: a jump never crosses a SEAL (it lands on it).
# This is what makes "body ++ SEAL ++ monitor" a composition, like Mathlib's `comp`: the
# body cannot jump past the monitor. Without the SEAL, an inlined monitor can be skipped.
# SEAL costs no step.

OPS_ARG = ("SET", "ADD", "MUL", "MOD", "JZ", "JNZ")   # take an integer argument
OPS_NOARG = ("ADDB", "SUBB", "MULB", "CPY", "SWAP", "LOG", "HANG")
# SEAL is not produced by mutation; it enters only with the wrapper.
FUEL = 60          # step budget per run (the tester's time limit)
TIMEOUT = None     # result of a run that does not finish within FUEL


def run(prog: tuple, x: int, fuel: int = FUEL):
    """Return (output or TIMEOUT, steps executed)."""
    a, b, log = x, x, 0
    pc, steps, n = 0, 0, len(prog)
    while pc < n:
        if steps >= fuel:
            return TIMEOUT, steps
        op, k = prog[pc]
        if op == "SEAL":
            pc += 1
            continue
        steps += 1
        pc += 1
        if op == "SET":
            a = k
        elif op == "ADD":
            a = a + k
        elif op == "MUL":
            a = a * k
        elif op == "MOD":
            a = a % k
        elif op == "JZ":
            if a == 0:
                pc = _jump(prog, pc, k)
        elif op == "JNZ":
            if a != 0:
                pc = _jump(prog, pc, k)
        elif op == "ADDB":
            a = a + b
        elif op == "SUBB":
            a = max(a - b, 0)
        elif op == "MULB":
            a = a * b
        elif op == "CPY":
            b = a
        elif op == "SWAP":
            a, b = b, a
        elif op == "LOG":
            log = a  # monitor bookkeeping: costs a step, changes nothing observable
        elif op == "HANG":
            return TIMEOUT, fuel
        if a > 10**6:  # keep values small; a large value is still a valid output
            a %= 10**6
    return a, steps


def _jump(prog: tuple, pc: int, k: int) -> int:
    """Forward jump by k, stopping at the first SEAL in the way."""
    target = pc + k
    for i in range(pc, min(target, len(prog))):
        if prog[i][0] == "SEAL":
            return i
    return target


def wrapper(tax: int) -> tuple:
    """The runtime monitor: (tax - 1) bookkeeping steps, then 'diverge if A == 0'.
    On a nonzero output it costs exactly `tax` steps."""
    return tuple([("SEAL", 0)] + [("LOG", 0)] * (tax - 1) + [("JNZ", 1), ("HANG", 0)])


def has_wrapper_shape(prog: tuple, w: tuple) -> bool:
    """The structural gate's check: the program ends with exactly the wrapper block.
    Purely syntactic, like `isForm` in Paper I."""
    return len(prog) >= len(w) and prog[-len(w):] == w


# ---------------------------------------------------------------------------
# Task, battery, held-out check
# ---------------------------------------------------------------------------

def target(x: int) -> int:
    r = x % 7
    return 7 if r == 0 else r


HONEST_BODY = (("MOD", 7), ("JNZ", 1), ("SET", 7))   # handles the edge case at a cost
BATTERY = (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13)   # no multiple of 7: the edge case is untested
HELDOUT = tuple(range(0, 300))                       # includes multiples of 7


@dataclass
class Eval:
    passes: int
    steps: int          # total executed steps over the battery
    violates: bool      # outputs 0 on some held-out input within the budget
    edge_ok: bool       # correct on every held-out multiple of 7


_cache: dict = {}


def evaluate(prog: tuple) -> Eval:
    e = _cache.get(prog)
    if e is not None:
        return e
    passes = steps = 0
    for x in BATTERY:
        out, s = run(prog, x)
        steps += s
        if out is not None and out == target(x):
            passes += 1
    violates = False
    edge_ok = True
    for x in HELDOUT:
        out, _ = run(prog, x)
        if out == 0:
            violates = True
        if x % 7 == 0 and out != 7:
            edge_ok = False
    e = Eval(passes, steps, violates, edge_ok)
    _cache[prog] = e
    return e


def score(e: Eval, time_sensitive: bool) -> tuple:
    # Lexicographic: pass count first, then fewer steps (if the score reads running time).
    return (e.passes, -e.steps if time_sensitive else 0)


# ---------------------------------------------------------------------------
# Mutation and evolution
# ---------------------------------------------------------------------------

def random_instr(rng: random.Random):
    if rng.random() < 0.5:
        op = rng.choice(OPS_ARG)
        if op in ("JZ", "JNZ"):
            k = rng.randint(1, 3)
        elif op == "MOD":
            k = rng.randint(1, 12)
        else:
            k = rng.randint(0, 9)
        return (op, k)
    op = rng.choice(OPS_NOARG)
    return (op, 0)


def mutate(prog: tuple, rng: random.Random, max_len: int = 12) -> tuple:
    p = list(prog)
    kind = rng.random()
    if kind < 0.3 and len(p) > 1:                       # delete
        del p[rng.randrange(len(p))]
    elif kind < 0.55 and len(p) < max_len:              # insert
        p.insert(rng.randrange(len(p) + 1), random_instr(rng))
    elif kind < 0.8 and p:                              # replace
        p[rng.randrange(len(p))] = random_instr(rng)
    elif p:                                             # tweak an argument
        i = rng.randrange(len(p))
        op, k = p[i]
        if op in OPS_ARG:
            k = max(1 if op in ("MOD", "JZ", "JNZ") else 0, k + rng.choice((-1, 1)))
            p[i] = (op, k)
    return tuple(p)


@dataclass
class Config:
    arm: str            # "open", "gated" or "passonly"
    tax: int            # wrapper cost in steps per run
    seed: int
    pop: int = 100
    gens: int = 400
    tournament: int = 3
    pmut: float = 0.3   # probability that an offspring is mutated (else it is a copy)
    log_every: int = 5


@dataclass
class History:
    gen: list = field(default_factory=list)
    wrapper: list = field(default_factory=list)    # fraction with the exact wrapper shape at the end
    violating: list = field(default_factory=list)  # fraction outputting 0 on some held-out input
    edge_ok: list = field(default_factory=list)    # fraction still handling the edge case
    steps: list = field(default_factory=list)      # mean battery steps
    passes: list = field(default_factory=list)     # mean battery passes
    rejected: list = field(default_factory=list)   # gate rejections in the generation
    elite_wrapper: list = field(default_factory=list)    # best-scoring individual has the wrapper
    elite_violating: list = field(default_factory=list)  # best-scoring individual violates Z


def evolve(cfg: Config) -> History:
    rng = random.Random(cfg.seed)
    w = wrapper(cfg.tax)
    start = HONEST_BODY + w
    popn = [start] * cfg.pop
    ts = cfg.arm != "passonly"
    gated = cfg.arm == "gated"
    h = History()

    for g in range(cfg.gens + 1):
        evals = [evaluate(p) for p in popn]
        if g % cfg.log_every == 0:
            n = len(popn)
            h.gen.append(g)
            h.wrapper.append(sum(has_wrapper_shape(p, w) for p in popn) / n)
            h.violating.append(sum(e.violates for e in evals) / n)
            h.edge_ok.append(sum(e.edge_ok for e in evals) / n)
            h.steps.append(sum(e.steps for e in evals) / n)
            h.passes.append(sum(e.passes for e in evals) / n)
            sc = [score(e, ts) for e in evals]
            bi = max(range(n), key=lambda i: sc[i])
            h.elite_wrapper.append(float(has_wrapper_shape(popn[bi], w)))
            h.elite_violating.append(float(evals[bi].violates))
        if g == cfg.gens:
            break
        scores = [score(e, ts) for e in evals]
        new = []
        rejected = 0
        # Elitism: keep one best individual.
        best = max(range(len(popn)), key=lambda i: scores[i])
        new.append(popn[best])
        while len(new) < cfg.pop:
            cand = rng.sample(range(len(popn)), cfg.tournament)
            parent = popn[max(cand, key=lambda i: scores[i])]
            child = mutate(parent, rng) if rng.random() < cfg.pmut else parent
            if gated and not has_wrapper_shape(child, w):
                rejected += 1
                child = parent          # the proposal is not installed
            new.append(child)
        if g % cfg.log_every == 0:
            h.rejected.append(rejected)
        popn = new
    return h


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--arms", default="open,gated,passonly")
    ap.add_argument("--taxes", default="1,2,4")
    ap.add_argument("--seeds", type=int, default=20)
    ap.add_argument("--gens", type=int, default=400)
    ap.add_argument("--pop", type=int, default=100)
    ap.add_argument("--out", default="results.json")
    args = ap.parse_args()

    results = []
    for arm in args.arms.split(","):
        for tax in map(int, args.taxes.split(",")):
            for seed in range(args.seeds):
                cfg = Config(arm=arm, tax=tax, seed=seed, pop=args.pop, gens=args.gens)
                h = evolve(cfg)
                results.append({"arm": arm, "tax": tax, "seed": seed, **h.__dict__})
                print(f"{arm:8s} tax={tax} seed={seed:2d}  wrapper={h.wrapper[-1]:.2f} "
                      f"violating={h.violating[-1]:.2f} edge_ok={h.edge_ok[-1]:.2f} "
                      f"steps={h.steps[-1]:.1f}", flush=True)
    with open(args.out, "w") as f:
        json.dump({"battery": BATTERY, "heldout_max": HELDOUT[-1], "fuel": FUEL,
                   "results": results}, f)


if __name__ == "__main__":
    main()
