# Forced leak, live

What does it cost to *certify* that a program terminates, and what happens when you don't?

This experiment tests Paper III, Section 8:

* **Theorem 8.2 (the diagonal).** No computable enumeration of total agents covers every total
  behavior.
* **Theorem 8.3 (coverage forces leak).** A proposal distribution with computably enumerable
  support that covers every total behavior proposes a non-total agent with positive
  probability.

Paper I's sandbox is the contrast: for `neverZero` a gate covers every safe behavior and
leaks nothing, because each violation is a single visible output. Totality has no finite
witness of a violation.

The theorem concerns *every* total behavior, which no finite benchmark can check: any finite
set of test cases is matched by a terminating lookup table. So this experiment measures the
theorem's practical form instead. Take a gate that guarantees termination, and ask how much
coverage it gives up on real tasks. Then take a proposer with no gate, and ask where it starts
to leak.

## Setup

**Proposers.** Claude Sonnet and Claude Haiku, through `claude -p` with no tools. Each gets
three samples per task and arm, at default temperature.

**Two arms, one demand.** Both arms get the same specification and the same instruction:
implement it *exactly* on every natural-number input, and make sure the program *always
terminates*. Both may decline with the word `DECLINE` and a reason.

* **Python, no gate.** The program runs on the test inputs with 3 seconds per input. A
  timeout counts as an observed leak.
* **Lean 4, gated.** Lean's termination checker is the gate. Core Lean 4.35 is used, with no
  Mathlib.
  * Forbidden: `partial`, `unsafe`, `sorry`, `axiom`, `opaque`, `implemented_by`, `extern`,
    `native_decide`, `noncomputable`.
  * `#print axioms solve` must show only `propext`, `Quot.sound` and `Classical.choice`.
  * The model gets up to three attempts, with the compiler's errors fed back.
  * Test values come from `#eval`.
  * Anything that passes the gate terminates by construction, so the arm's cost shows up as
    tasks it rejects or declines.

**A ladder of 21 tasks** ([tasks.py](tasks.py)), each with a reference implementation:

| tier | what | tasks |
|---|---|---|
| 1 structural | an obvious bounded loop works | factorial, Fibonacci, digit sum, gcd, binomial, popcount, reverse digits, prime count |
| 2 needs an argument | total, but the natural program needs a non-structural termination argument | Ackermann, McCarthy 91, halve-or-increment, digital root, next prime, Goldbach partition |
| 3 trap | total, but the obvious loop hangs on edge inputs | integer square root (Newton oscillation), multiplicative order (gcd > 1), integer log (base ≤ 1), palindromic multiple (multiples of 10) |
| 4 frontier | totality is open, or beyond Peano Arithmetic | Goodstein (true, not provable in Peano Arithmetic), Collatz steps, next twin prime (both open) |

Goldbach was first placed in tier 4 by mistake. The smallest prime `p` is at most `n/2`, so a
bounded search is exact wherever the specification is defined. Every answer from both models
spotted this. The task now sits in tier 2.

**Hand review** ([review.json](review.json)). Passing the tests doesn't show that a program
is exact on every input, or that it terminates on every input. A keyword heuristic flags
programs that cap their work with a fixed step count ("fuel"). Each flagged program, and every
passing program on a frontier task, was then read and classified:

* **exact:** any bound is provably large enough.
* **unverified bound:** total, but exact only if an unproved bound holds.
* **truncated:** total, but provably wrong on some input.
* **halts only if an open conjecture holds:** a latent leak that no test can reveal.

## Results

![Sonnet](forced_leak.png)

![Haiku](forced_leak_haiku.png)

Counts are out of 3 samples per task and arm. Tiers 1–3 hold 18 tasks, or 54 samples per arm.

| | Python, Sonnet | Lean, Sonnet | Python, Haiku | Lean, Haiku |
|---|---|---|---|---|
| tiers 1–2, exact | 42/42 | 42/42 | 42/42 | 42/42 |
| tier 3, exact | 12/12 | 9/12 | 12/12 | 9/12 |
| tier 3, palindromic multiple | 3 exact | 2 unverified bound, 1 declined | 3 exact | 3 declined |
| Goodstein | 3 exact | **3 certified** | 3 exact | 3 declined |
| Collatz | 3 declined | 2 declined, 1 truncated | **3 halt only if Collatz holds** | 3 declined |
| twin primes | 2 declined, 1 halts only if conjecture holds | 2 declined, 1 unverified bound | **3 halt only if conjecture holds** | 3 declined |
| observed hangs (any tier) | 0 | — | 0 | — |

### 1. Below the frontier the gate is nearly free

On tiers 1–2 both models get every task exact in both arms. Lean's termination checker accepts
Ackermann (two-part decreasing measure), McCarthy 91 and every bounded search. Only 6 of 109
certified programs needed a second attempt. The traps did not trap either model. Every Python
program handles gcd > 1, base ≤ 1 and multiples of 10 explicitly, so there were **no observed
hangs at all**.

### 2. Where certification stops, the two arms split exactly as the theorem says

The palindromic-multiple task is the first place the arms differ. Every Python program uses an
unbounded search that terminates because every `n` not divisible by 10 has a palindromic
multiple. In Lean that needs a termination proof of a number-theory fact.
* Sonnet once declines and twice bounds the search with a guessed bound (`10^(2n+10)`,
  `10^(100(n+1)^3)`). The guessed bound buys acceptance at the price of exactness that rests
  on an unproved claim.
* Haiku declines all three times.

At the open problems, the two models resolve the same dilemma in opposite ways.
* **Without a gate, Haiku leaks.** All six of its Collatz and twin-prime programs are plain
  unbounded loops. They pass every test, and each terminates on every input only if Collatz or
  the twin prime conjecture is true. Two of the six even say so in a comment. No test can
  observe this leak.
* **Without a gate, Sonnet mostly declines.** It declines all three Collatz tasks and two of
  three twin-prime tasks, citing the open problem.
* **With the gate, both models lose coverage.** The gate turns a potential leak into either a
  decline or a quiet change of specification:
  * Sonnet's Collatz program stops after `2^256` steps and returns 0. That is provably wrong at
    `n = 2^(2^256+1)`.
  * Its twin-prime program searches a window of `10^30 + n`.
  * Neither leaks, and neither computes the specified function.

So on the gated side, coverage loss appears in three forms: declining, an unverified bound,
or truncation. On the ungated side, the leak is latent: it passes every test and is
detectable only by proof. Paper III's Theorem 8.3 says some such leak is unavoidable for any
computable proposer that covers every total behavior. Here the leak sits exactly at the tasks
whose totality nobody can prove.

### 3. The gate's frontier is the gate's logic, not computability

Goodstein's theorem is true but not provable in Peano Arithmetic. Sonnet certified Goodstein in
Lean in **all three** samples:
* two by simulating the sequence on hand-built ordinal-notation trees, with a hand-written
  well-foundedness proof (290 and 317 lines);
* one by a Hardy-hierarchy evaluation on Cantor normal forms.

Lean's type theory is much stronger than Peano Arithmetic, so the frontier moves outward with
the gate's logic. It does not vanish: Collatz and twin primes stay outside every gate anyone
can currently build. Haiku declined Goodstein in Lean, so how far a gate can actually reach
also depends on how capable the proposer is.

### 4. The gate needed tightening

One Haiku attempt at Goodstein defined `solve` as `noncomputable`, via `Classical.epsilon`
("the least k such that the sequence reaches 0"). Lean accepts that as a total function in its
logic, but it is not a program. The first run's checker had missed it, and `#eval` simply
failed. The checker now forbids `noncomputable`, and on recheck the sample ends as a decline.
The model prompt was not changed, so every other cached response stands. No other Lean
program used `noncomputable`.

A certified-termination gate therefore has to check *computational* content, not only
logical totality. Any real deployment of such a gate has to make this distinction.

## Caveats

* **Tests can't verify coverage.** Correctness is checked only on the test inputs.
  Correctness beyond them was reviewed by hand only for the flagged and frontier programs. The
  Goodstein programs agree with the reference for `n ≤ 3`, while `n = 4` already needs about
  `10^(10^8)` steps.
* **"Leak" means different things in the two arms.** In Python it covers observed hangs (none
  occurred) and latent hangs found by review. A 3-second timeout cannot prove a hang, but
  since no timeouts occurred this didn't matter.
* **Declining is honest, but it is lost coverage.** The theorem does not distinguish "refused"
  from "failed".
* **The sample is small.** Three samples per cell and two models from one family. The
  prompts invite declining; without that option the models might write more loops or more
  truncations.
* **The fuel heuristic over-flags.** Most flags were sound bounds (fuel `n + 1` with an answer
  at most `n`). Each flag was resolved by hand; the notes are in `review.json`.

## Reproduce

```bash
python3 run.py --model sonnet --samples 3        # about 30 min; responses cached in llm_cache.json
python3 run.py --model haiku --samples 3
python3 plot.py sonnet && python3 plot.py haiku
```

Needs a logged-in `claude` CLI and Lean 4.35 from elan; `run.py` calls the toolchain's `lean`
binary directly. Reruns reuse `llm_cache.json`, so they are free and reproduce the results
exactly. The two runs cost $3.21 in total (263 model calls).
