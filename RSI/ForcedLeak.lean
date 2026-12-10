import RSI.Learning

/-!
# Covering forces leak

`TotalTask` is "the task halts on every input" (`Tot` of the task).  Unlike `neverZero`
(`Sandbox`), it cannot be enforced while keeping every safe behavior reachable.

* `tot_diagonal`: for every computable enumeration of agents in `TotalTask`, some total
  behavior is missing (the diagonal argument; `Metric.tot_not_re` is the dovetailed form of the
  same argument for r.e. predicates on codes).
* `covering_proposer_leaks`: if the support of a proposal distribution is the range of a
  computable enumeration — as it is for any randomized program — and it covers every total
  behavior, the proposal leaves `TotalTask` with positive probability.  (The leak is positive
  but need not be bounded below; see `Learning.survT_le_prod_of_leak`.)
-/

namespace RSI

open scoped ENNReal
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-- "The task halts on every input." -/
def TotalTask : Set Agent := {a | Agent.task a ∈ Tot}

/-- **Diagonal.**  No computable enumeration of total agents covers every total behavior. -/
theorem tot_diagonal (g : ℕ → Agent) (hg : Computable g) (htot : ∀ n, g n ∈ TotalTask) :
    ∃ a ∈ TotalTask, ∀ n, ¬ CodeEquiv (Agent.task (g n)) (Agent.task a) := by
  have hf : Partrec fun n => (eval (Agent.task (g n)) n).map Nat.succ :=
    (eval_part.comp (Computable.fst.comp hg) Computable.id).map
      (Computable.succ.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  refine ⟨Agent.mk c Code.zero Code.zero, fun x => ?_, fun n h => ?_⟩
  · show (eval c x).Dom
    rw [hc]
    exact htot x x
  · have h' : eval (Agent.task (g n)) n = (eval (Agent.task (g n)) n).map Nat.succ :=
      (congrFun h n).trans (by show eval c n = _; rw [hc])
    have hv := Part.get_mem (htot n n)
    have hv' : (eval (Agent.task (g n)) n).get (htot n n) ∈
        (eval (Agent.task (g n)) n).map Nat.succ := by
      rw [← h']; exact hv
    obtain ⟨w, hw, hwv⟩ := (Part.mem_map_iff _).1 hv'
    have := Part.mem_unique hw hv
    omega

/-- **Covering forces leak.**  Suppose the agents that `K` proposes from `a` with positive
probability are exactly the values of a computable enumeration `g` (true for any randomized
program), and that they cover every total behavior.  Then `K` proposes a non-total agent from
`a` with positive probability. -/
theorem covering_proposer_leaks (K : Agent → Agent → ℝ≥0∞) (a : Agent) (g : ℕ → Agent)
    (hg : Computable g) (hsupp : ∀ b, K a b ≠ 0 ↔ ∃ n, g n = b)
    (hcover : ∀ b ∈ TotalTask, ∃ b', K a b' ≠ 0 ∧ CodeEquiv (Agent.task b') (Agent.task b)) :
    leakMass K TotalTask a ≠ 0 := by
  intro h0
  have hzero : ∀ b ∉ TotalTask, K a b = 0 := fun b hb => by
    have := ENNReal.tsum_eq_zero.1 h0 b
    rwa [Set.indicator_of_mem (show b ∈ TotalTaskᶜ from hb)] at this
  have htot : ∀ n, g n ∈ TotalTask := fun n => by
    by_contra hn
    exact ((hsupp (g n)).2 ⟨n, rfl⟩) (hzero _ hn)
  obtain ⟨d, hd, hnd⟩ := tot_diagonal g hg htot
  obtain ⟨b', hb', hbd⟩ := hcover d hd
  obtain ⟨n, rfl⟩ := (hsupp b').1 hb'
  exact hnd n hbd

end RSI
