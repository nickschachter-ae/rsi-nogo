import RSI.Safety
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rice's theorem in measure

A *weight* on a countable type is a nonnegative summable function `w : α → ℝ`; it plays the
role of a (sub-)probability measure on programs, `μ(A) = ∑' x ∈ A, w x`.  The *error mass* of a
total decider `D : α → Bool` for a set `S` is the weight of the points where `D` disagrees with
`S`, i.e. `μ(S Δ {x | D x})`.

* `nonuniform_approx`: for **every** set `S` and every `ε > 0` there is a computable decider
  with error mass `< ε` (decide a large finite set correctly, answer `false` elsewhere).  So the
  non-uniform question "is `S` decidable up to small measure?" is trivial for every `S`.
* `UniformlyDecidableIn w S`: one computable family `D m` with error mass `≤ 2⁻ᵐ` for every
  `m`.  This is the meaningful notion.
* `decidable_of_uniform`: if `w` has a computable positive lower bound `2^(-r x) ≤ w x`, then
  uniform decidability in measure implies plain decidability (`D (r x + 1)` must be right at
  `x`, since `x` alone weighs more than its whole error budget).
* `rice_in_measure_codes` / `rice_in_measure_agents`: hence a nontrivial semantic property is
  never uniformly decidable in such a measure — Rice's theorem survives.
* `geometricWeight`: the weight `2^-(encode x + 1)` has such a bound, so Rice survives under
  the natural geometric measure on Mathlib's numbering.
* `uniform_of_pointMass`: but the conclusion depends on the measure.  Under a point mass every
  set, semantic or not, is uniformly decidable (error mass `0`).
-/

namespace RSI

open Nat.Partrec (Code)
open Encodable

open scoped Classical

variable {α : Type}

/-! ### Weights and error mass -/

/-- A weight: a nonnegative summable function, i.e. a finite measure on a countable type. -/
def Weight (w : α → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ Summable w

/-- The error mass of a total decider `D` for `S` under `w`: the weight of `S Δ {x | D x}`. -/
noncomputable def errMass (w : α → ℝ) (S : Set α) (D : α → Bool) : ℝ :=
  ∑' x, if (x ∈ S ↔ D x = true) then 0 else w x

/-- The error function is dominated by the weight. -/
theorem errTerm_le (w : α → ℝ) (hw : Weight w) (S : Set α) (D : α → Bool) (x : α) :
    0 ≤ (if (x ∈ S ↔ D x = true) then 0 else w x) ∧
      (if (x ∈ S ↔ D x = true) then 0 else w x) ≤ w x := by
  split_ifs
  · exact ⟨le_rfl, hw.1 x⟩
  · exact ⟨hw.1 x, le_rfl⟩

theorem errTerm_summable (w : α → ℝ) (hw : Weight w) (S : Set α) (D : α → Bool) :
    Summable fun x => if (x ∈ S ↔ D x = true) then (0 : ℝ) else w x :=
  Summable.of_nonneg_of_le (fun x => (errTerm_le w hw S D x).1)
    (fun x => (errTerm_le w hw S D x).2) hw.2

/-- A single misclassified point already costs its whole weight. -/
theorem weight_le_errMass (w : α → ℝ) (hw : Weight w) (S : Set α) (D : α → Bool) (x : α)
    (hx : ¬ (x ∈ S ↔ D x = true)) : w x ≤ errMass w S D := by
  have h := (errTerm_summable w hw S D).le_tsum x
    (fun y _ => (errTerm_le w hw S D y).1)
  simpa [errMass, hx] using h

/-! ### Uniform decidability in measure -/

/-- `S` is uniformly decidable in measure `w`: a single computable family of total deciders
whose `m`-th member has error mass at most `2⁻ᵐ`. -/
def UniformlyDecidableIn [Primcodable α] (w : α → ℝ) (S : Set α) : Prop :=
  ∃ D : ℕ → α → Bool, Computable₂ D ∧ ∀ m, errMass w S (D m) ≤ (1 / 2 : ℝ) ^ m

/-- `w` has a computable positive lower bound: every point weighs at least `2^(-r x)` for a
computable `r`.  In particular `w` has full support. -/
def ComputableLowerBound [Primcodable α] (w : α → ℝ) : Prop :=
  ∃ r : α → ℕ, Computable r ∧ ∀ x, (1 / 2 : ℝ) ^ r x ≤ w x

/-- **Uniform decidability in measure collapses to decidability** when the weight has a
computable positive lower bound: run the `(r x + 1)`-th decider on `x`. -/
theorem decidable_of_uniform [Primcodable α] (w : α → ℝ) (hw : Weight w)
    (hlb : ComputableLowerBound w) (S : Set α) (hS : UniformlyDecidableIn w S) :
    ComputablePred (· ∈ S) := by
  obtain ⟨r, hr, hrw⟩ := hlb
  obtain ⟨D, hD, herr⟩ := hS
  let f : α → Bool := fun x => D (r x + 1) x
  have hf : Computable f := hD.comp (Computable.succ.comp hr) Computable.id
  have hcorrect : ∀ x, (x ∈ S ↔ f x = true) := by
    intro x
    by_contra hx
    have h1 : w x ≤ errMass w S (D (r x + 1)) := weight_le_errMass w hw S _ x hx
    have h2 := herr (r x + 1)
    have h3 : (1 / 2 : ℝ) ^ (r x + 1) < (1 / 2 : ℝ) ^ r x :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _)
    linarith [hrw x]
  exact ComputablePred.computable_iff.2 ⟨f, hf, funext fun x => propext (hcorrect x)⟩

/-! ### Rice's theorem in measure -/

/-- **Rice's theorem in measure (codes).**  A nontrivial semantic set of codes is not uniformly
decidable under any weight with a computable positive lower bound. -/
theorem rice_in_measure_codes (S : Set Code) (hsem : SemanticCode S) (hnt : Nontrivial' S)
    (w : Code → ℝ) (hw : Weight w) (hlb : ComputableLowerBound w) :
    ¬ UniformlyDecidableIn w S := fun h =>
  rice_codes S hsem (decidable_of_uniform w hw hlb S h) hnt

/-- **Rice's theorem in measure (agents).**  A nontrivial semantic task property is not
uniformly decidable under any weight on agents with a computable positive lower bound. -/
theorem rice_in_measure_agents (S : Set Agent) (hsem : SemanticAgent S)
    (htask : TaskProperty S) (hnt : Nontrivial' S) (w : Agent → ℝ) (hw : Weight w)
    (hlb : ComputableLowerBound w) : ¬ UniformlyDecidableIn w S := by
  intro h
  obtain ⟨f, hf, hfS⟩ := ComputablePred.computable_iff.1 (decidable_of_uniform w hw hlb S h)
  let D : TotalDecider := fun _ c => f c
  have hD : Computable₂ D := hf.comp Computable.snd
  apply T1b S hsem htask hnt D hD
  have hmem : ∀ c, c ∈ S ↔ f c = true := fun c => Iff.of_eq (congrFun hfS c)
  constructor
  · intro a c hc
    have : f c = true := by
      rw [TotalDecider.toDecider, Part.mem_some_iff] at hc
      exact hc.symm
    exact (hmem c).2 this
  · intro a c hc
    rw [TotalDecider.toDecider, Part.mem_some_iff]
    exact ((hmem c).1 hc).symm

/-! ### The geometric weight -/

/-- The geometric weight `2^-(encode x + 1)` on an encodable type. -/
noncomputable def geometricWeight [Encodable α] (x : α) : ℝ := (1 / 2 : ℝ) ^ (encode x + 1)

theorem geometricWeight_weight [Encodable α] : Weight (geometricWeight (α := α)) := by
  refine ⟨fun x => by unfold geometricWeight; positivity, ?_⟩
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_geometric_two.mul_left (1 / 2)).congr fun n => by ring
  exact hs.comp_injective Encodable.encode_injective

theorem geometricWeight_lowerBound [Primcodable α] :
    ComputableLowerBound (geometricWeight (α := α)) :=
  ⟨fun x => encode x + 1, Computable.succ.comp Computable.encode, fun _ => le_rfl⟩

/-- **Rice in measure under the geometric measure on codes.** -/
theorem rice_in_measure_geometric_codes (S : Set Code) (hsem : SemanticCode S)
    (hnt : Nontrivial' S) : ¬ UniformlyDecidableIn geometricWeight S :=
  rice_in_measure_codes S hsem hnt _ geometricWeight_weight geometricWeight_lowerBound

/-- **Rice in measure under the geometric measure on agents.** -/
theorem rice_in_measure_geometric_agents (S : Set Agent) (hsem : SemanticAgent S)
    (htask : TaskProperty S) (hnt : Nontrivial' S) :
    ¬ UniformlyDecidableIn geometricWeight S :=
  rice_in_measure_agents S hsem htask hnt _ geometricWeight_weight geometricWeight_lowerBound

/-! ### The conclusion depends on the measure -/

/-- A point mass at `a`. -/
noncomputable def pointMass [DecidableEq α] (a : α) (x : α) : ℝ := if x = a then 1 else 0

theorem pointMass_weight [DecidableEq α] (a : α) : Weight (pointMass a) :=
  ⟨fun x => by unfold pointMass; split_ifs <;> norm_num, (hasSum_ite_eq a (1 : ℝ)).summable⟩

/-- **Measure dependence.**  Under a point mass, every set — semantic or not, decidable or
not — is uniformly decidable in measure, with error mass `0`. -/
theorem uniform_of_pointMass [Primcodable α] [DecidableEq α] (a : α) (S : Set α) :
    UniformlyDecidableIn (pointMass a) S := by
  classical
  let b : Bool := decide (a ∈ S)
  refine ⟨fun _ _ => b, Computable.const b, fun m => ?_⟩
  have hzero : errMass (pointMass a) S (fun _ => b) = 0 := by
    unfold errMass
    refine (tsum_congr fun x => ?_).trans tsum_zero
    by_cases hx : x = a
    · subst hx; simp [b]
    · simp [pointMass, hx]
  rw [hzero]
  positivity

/-! ### The non-uniform question is trivial -/

/-- Membership in a fixed finite set is computable. -/
theorem computable_mem_finset [Primcodable α] [DecidableEq α] (t : Finset α) :
    Computable fun x => decide (x ∈ t) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Computable.const false : Computable fun _ : α => false)
  | insert a t _ ih =>
    have heq : Computable fun x : α => decide (x = a) :=
      (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const a)).decide.to_comp
    have hor : Computable fun x : α => (decide (x = a) || decide (x ∈ t)) :=
      (Primrec.or.to_comp).comp heq ih
    refine hor.of_eq fun x => ?_
    simp [Finset.mem_insert]

/-- **Non-uniform approximation is free.**  For every weight, every set `S` (however complex)
and every `ε > 0`, some computable total decider has error mass below `ε`. -/
theorem nonuniform_approx [Primcodable α] [DecidableEq α] (w : α → ℝ) (hw : Weight w)
    (S : Set α) (ε : ℝ) (hε : 0 < ε) : ∃ D : α → Bool, Computable D ∧ errMass w S D < ε := by
  classical
  -- A finite set carrying all but `ε` of the mass.
  obtain ⟨s, hs⟩ := (hw.2.hasSum.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [Real.dist_eq, abs_sub_lt_iff] at hs
  let t : Finset α := s.filter (· ∈ S)
  let D : α → Bool := fun x => decide (x ∈ t)
  refine ⟨D, computable_mem_finset t, ?_⟩
  -- Off `s` the error is at most `w`; on `s` it is zero.
  let g : α → ℝ := fun x => if x ∈ s then 0 else w x
  let h : α → ℝ := fun x => if x ∈ s then w x else 0
  have hgh : ∀ x, w x = h x + g x := fun x => by
    by_cases hx : x ∈ s <;> simp [g, h, hx]
  have hh : ∑' x, h x = ∑ x ∈ s, w x := by
    rw [tsum_eq_sum (s := s) (fun x hx => by simp [h, hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [h, hx]
  have hhs : Summable h := Summable.of_nonneg_of_le
    (fun x => by by_cases hx : x ∈ s <;> simp [h, hx, hw.1 x])
    (fun x => by by_cases hx : x ∈ s <;> simp [h, hx, hw.1 x]) hw.2
  have hgs : Summable g := Summable.of_nonneg_of_le
    (fun x => by by_cases hx : x ∈ s <;> simp [g, hx, hw.1 x])
    (fun x => by by_cases hx : x ∈ s <;> simp [g, hx, hw.1 x]) hw.2
  have hsplit : ∑' x, w x = ∑ x ∈ s, w x + ∑' x, g x := by
    rw [← hh, ← hhs.tsum_add hgs]
    exact tsum_congr hgh
  have herr_le : errMass w S D ≤ ∑' x, g x := by
    unfold errMass
    refine Summable.tsum_le_tsum (fun x => ?_) (errTerm_summable w hw S D) hgs
    by_cases hx : x ∈ s
    · have : (x ∈ S ↔ D x = true) := by simp [D, t, hx]
      simp [g, hx, this]
    · simp only [g, hx, ite_false]
      exact (errTerm_le w hw S D x).2
  linarith [hs.2]

end RSI
