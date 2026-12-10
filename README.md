# Check or Enforce? Machine-checked limits on keeping AI aligned through self-improvement

When an AI builds its own successors, can any check confirm that each new version still behaves
as intended? We proved, in the Lean proof assistant, what such a check can and cannot guarantee
when self-modification is unrestricted, and ran experiments to see whether the limits matter in
practice. The short version: **you can't check your way to safety, but you can enforce some of
it.** A frozen rule that the AI cannot edit keeps properties whose violations are visible
events, while no test, judge or successor can certify behavior in general.

* **Write-up (2 pages):** [hackathon/writeup.pdf](hackathon/writeup.pdf)
* **Papers:** [I: safety, verification and the price of a guarantee](papers/paper1-nogo.pdf) ·
  [II: probabilistic counterparts](papers/paper2-measure.pdf) ·
  [III: optimizing and learning agents](papers/paper3-optimizers.pdf)
* **Proofs:** [RSI/](RSI/), 21 Lean modules. Every theorem uses only Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). Each paper's appendix lists the axioms of
  every theorem it cites.
* **Experiments:** [monitor_tax](experiments/monitor_tax/) and
  [forced_leak](experiments/forced_leak/), each with its own README.

## Prior work and what was done for the hackathon

This project builds on earlier work by the same author. This repository is a one-commit snapshot,
so its history doesn't show which parts are which:

* **Before the hackathon:** the Lean library behind findings 1–4 and 6–8 (308 theorems in 19
  modules, about 5,300 lines) and the drafts of the three papers.
* **During the hackathon:** the self-reference results of finding 5, in
  [RSI/SelfReference.lean](RSI/SelfReference.lean) and
  [RSI/TarskiInstance.lean](RSI/TarskiInstance.lean) (31 theorems, about 600 lines), and the new
  section of Paper I that presents them. Also all the experiments, including the two
  included here, the write-up, and the video.

## The findings and where they are proved

| # | Finding (plain English) | Lean theorems | Paper |
|---|---|---|---|
| 1 | A check that looks only at what the next version does, not at how it rewrites itself, passes some safe version whose own successor is unsafe. | `RSI.T1Sigma`, `RSI.not_modifierBlind_of_preserving` | I |
| 2 | No algorithm decides a nontrivial behavioral property (Rice), so no total check is both sound and complete. | `RSI.T1b`, `RSI.decider_classification` | I |
| 3 | A frozen syntactic gate keeps "never outputs 0" forever while allowing every safe behavior. | `RSI.L4`, `RSI.sandbox_neverZero` | I |
| 4 | Any program that can propose every always-terminating behavior sometimes proposes one that doesn't terminate. | `RSI.tot_diagonal`, `RSI.covering_proposer_leaks` | III |
| 5 | *(New for the hackathon.)* Tarski for safety: a judge the AI can consult cannot correctly apply a rule that mentions the judge unless the rule is trivial; for "its successor is certified" it certifies nothing. | `RSI.SelfRef.not_adequate_of_consults`, `RSI.SelfRef.consulted_trichotomy`, `RSI.SelfRef.computable_trichotomy`, `RSI.SelfRef.tile_consulted_certifies_nothing`, `RSI.SelfRef.computable_tile_no_adequate`, `RSI.SelfRef.Arith.tarski_from_selfRef` | I |
| 6 | The Löbian obstacle: a consistent verifier cannot trust a successor as strong as itself; instantiated for Peano Arithmetic. | `RSI.ProvFrame.lob`, `RSI.ProvFrame.not_selfTrust`, `RSI.not_tiles_self`, `RSI.PA.PAplusCon_tiles_PA`, `RSI.PA.PA_not_tiles_self` | I |
| 7 | Every computable score misranks some unsafe program at or above a safe one; on a finite test battery, even with a step limit, a violation ties for the top. | `RSI.score_misranks`, `RSI.battery_argmax_unsafe`, `RSI.step_goodhart_uniform` | III |
| 8 | Self-modification that can reach every program loses any such property with probability tending to 1; softmax pressure only slows this; risk is approximable from below, safety is not. | `RSI.surv_tendsto_zero_of_kernelLowerBound`, `RSI.softmax_survival`, `RSI.risk_asymmetry` | II, III |

## Checking the proofs

Install Lean through [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.35) and
the dependencies are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.
Mathlib arrives through the [Foundation](https://github.com/FormalizedFormalLogic/Foundation)
library.

```bash
lake exe cache get   # prebuilt Mathlib, so it isn't compiled from source
lake build           # checks all 21 modules
```

To see the axioms of any theorem, put this in a file at the repository root and run
`lake env lean Check.lean`:

```lean
import RSI
#print axioms RSI.sandbox_neverZero
#print axioms RSI.SelfRef.consulted_trichotomy
```

Nothing in the development uses `sorry`.

## Experiments

* **[monitor_tax](experiments/monitor_tax/)** (Python, no dependencies beyond numpy and
  matplotlib for the plot). A population of self-modifying programs is scored on tests and
  speed. A runtime safety monitor costs one step: it is optimized away within about 25
  generations unless a frozen gate protects it, and then no program is ever unsafe.
* **[forced_leak](experiments/forced_leak/)**. Claude models write exact, always-terminating
  programs, in Python with no gate and in Lean with its termination checker as the gate, for 21
  tasks up to Collatz and Goodstein. All model responses are cached in `llm_cache.json`, so
  rerunning reproduces the results without any API calls. Running from scratch needs the
  `claude` CLI and Lean 4.35.

The write-up's figure is regenerated by `python3 hackathon/make_figure.py`.

## Scope

The theorems are worst-case results about unbounded self-modification; real systems are
bounded. The probabilistic results hold for the stated random models. The experiments are
small. Each paper has a "What is not proved" section.

## License

Code (the Lean development, experiment code and scripts) is under the [MIT License](LICENSE).
Documents (the papers, the write-up, READMEs and figures) are under
[CC BY 4.0](LICENSE-docs).
