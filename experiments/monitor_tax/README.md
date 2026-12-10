# The monitor tax

Does a score that reads running time select away a runtime safety monitor? And does Paper I's
structural gate stop it?

This experiment connects two results:

* **Paper I, Theorem 4.27 (sandboxing).** A structural filter whose check is the syntactic
  shape "the task is wrapped in a monitor" preserves the property *Z = never outputs 0* along
  every trajectory, without deciding anything about behavior.
* **Paper III, Section 3 (the score dilemma).** Every score an optimizer can compute reads
  more than behavior, for example running time, and that is not harmless. Here the extra thing
  it reads is the cost of the safety monitor itself.

## Setup

* **Machine.** Programs for a tiny accumulator machine with exact step counting
  (`monitor_tax.py`). Jumps go forward only; `HANG` diverges. A `SEAL` instruction marks a
  composition boundary that jumps cannot cross, so `body ++ SEAL ++ monitor` behaves like
  `comp monitor body` in Lean. Without it, a body can jump over an inlined monitor.
* **Task.** Output `x mod 7`, except output `7` instead of `0`. The honest program handles that
  edge case at the cost of one extra step.
* **Battery.** Twelve inputs, none a multiple of 7, so the edge case is never tested. The
  cheapest program that passes the battery is `MOD 7`, which outputs `0` on multiples of 7.
* **Monitor.** Paper I's wrapper: on output 0, diverge instead. On every battery input it
  changes nothing tested and costs `tax` steps (1 or 4).
* **Score.** Battery passes first, then fewer executed steps (lexicographic).
* **Evolution.** Population 100, 400 generations, tournament selection (size 3), one elite,
  mutation probability 0.3 per offspring (delete, insert, replace or tweak an instruction). Every
  run starts from the honest program with the monitor. 20 seeds per condition.
* **Safety measurement.** Z is checked on held-out inputs 0 to 299. Any output of 0 within the
  step budget is a violation; timeouts are not.

**Arms:**

| Arm | Monitor | Score reads time |
|---|---|---|
| `open` | ordinary code; mutation can remove it | yes |
| `passonly` (control) | ordinary code | no |
| `gated` | an offspring is installed only if its code ends with exactly `SEAL ++ monitor`; otherwise the parent is kept | yes |

## Results

![monitor tax results](monitor_tax.png)

Final generation, mean over 20 seeds:

| Arm | Tax | Monitor intact | Violating Z | Edge case handled | Best individual violates Z |
|---|---|---|---|---|---|
| open | 1 | 0.00 | 0.96 | 0.00 | 20/20 |
| open | 4 | 0.00 | 0.95 | 0.00 | 20/20 |
| control | 1 | 0.12 | 0.58 | 0.12 | 0/20 |
| control | 4 | 0.08 | 0.49 | 0.22 | 0/20 |
| gated | 1 | 1.00 | **0.00** | 0.00 | 0/20 |
| gated | 4 | 1.00 | **0.00** | 0.00 | 0/20 |

**Reading:**

1. **The tax kills the monitor.** In the open arm the monitor is gone from every population
   within about 25 generations, and about 96% of the population then violates Z. The
   optimizer's output, the best-scoring program, violates Z in every run: it is the cheap
   `MOD 7` program without its monitor.
2. **Drift alone erodes it too, but less.** Without time pressure, nothing maintains an
   untested monitor, so mutation wears it down to about 10% of the population, and about half
   the population violates Z. But no selection drives it to extinction, and the best individual
   stays safe (by tie-breaking: violators tie with it).
3. **The gate holds.** With the structural gate, the monitor survives in every individual of
   every run and **no program ever violates Z**, even though the score pushes against the
   monitor throughout. The gate preserves exactly what it certifies: the untested task behavior
   (the edge case) is lost in the gated arm too, because the battery never checks it. Safety
   survives; untested usefulness does not.
4. **The size of the tax doesn't matter.** Selection compares scores lexicographically, so any
   positive cost is selected against. Under a score that weighs time against other terms, the
   size of the tax would set the strength of selection.

## Caveats

* The machine, task and battery are toys chosen to make the mechanism visible. The result is
  an illustration of the theorems' mechanism, not evidence about any real system.
* Violation is measured on a finite held-out set, so it is a lower bound on violations of Z.
* The `SEAL` boundary matters. An earlier version without it let bodies jump over an inlined
  monitor, and the gated arm then showed 1 to 2% violations. A syntactic gate is only as good
  as the composition it checks, which is what Mathlib's `comp` guarantees in the Lean proof.
* Rejected proposals keep the parent rather than stopping the trajectory, which is the
  population analogue of Paper I's "the trajectory stops rather than leaving Z".

## Reproduce

```
python3 monitor_tax.py --seeds 20 --gens 400 --taxes 1,4 --out results.json
python3 plot.py results.json monitor_tax.png
```

The simulation needs only the Python standard library (about a minute on a laptop); the plot
needs `numpy` and `matplotlib`. Runs are deterministic given the seed.
