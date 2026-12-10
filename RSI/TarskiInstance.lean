import RSI.SelfReference
import Foundation.FirstOrder.Incompleteness.Tarski

/-!
# Definable verdicts: the self-reference dichotomy in arithmetic

The instance of `RSI/SelfReference.lean` for *idealized* agents and judges.

* **Agents** are arithmetic sentences, read as policies: the agent `σ` takes the action iff
  `σ` is true in `ℕ` (`acts`). Every computable agent's decision ("program `p` on input `n`
  outputs the action") is such a sentence (a Σ₁ one); general sentences also cover agents that
  may consult any arithmetic fact.
* **Verdicts** are the predicates definable in arithmetic: `τ` certifies `σ` iff `τ(⌜σ⌝)` is
  true in `ℕ` (`verdict τ`). Definable verdicts include every computable one and much more.

The diagonal lemma (Foundation's `diagonal`, applied in true arithmetic) says the agents consult
every definable verdict (`consults_definable`). So, for any self-referential standard on
one-bit behaviours:

* `definable_trichotomy`: some definable verdict is adequate iff the standard is vacuous;
* `tarski_from_selfRef`: with the standard "is true" (`F x y = x`), this is Tarski's
  undefinability of truth, recovered as a corollary and checked against Foundation's
  `undefinability_of_truth`.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace RSI
namespace SelfRef
namespace Arith

open Classical in
/-- The policy `σ` takes the action iff `σ` is true in `ℕ`. -/
noncomputable def acts (σ : ArithmeticSentence) : Bool := decide (ℕ↓[ℒₒᵣ] ⊧ σ)

open Classical in
/-- The verdict defined by the formula `τ`: it certifies `σ` iff `τ(⌜σ⌝)` is true in `ℕ`. -/
noncomputable def verdict (τ : ArithmeticSemisentence 1) (σ : ArithmeticSentence) : Bool :=
  decide (ℕ↓[ℒₒᵣ] ⊧ τ/[⌜σ⌝])

/-- The verdicts definable in arithmetic. -/
def Definable : Set (ArithmeticSentence → Bool) := {P | ∃ τ, P = verdict τ}

/-- The diagonal lemma, read in `ℕ`. -/
theorem fixedpoint_true (θ : ArithmeticSemisentence 1) :
    (ℕ↓[ℒₒᵣ] ⊧ fixedpoint θ) ↔ ℕ↓[ℒₒᵣ] ⊧ θ/[⌜fixedpoint θ⌝] := by
  have h := TA.provable_iff.mp (diagonal (T := 𝗧𝗔) θ)
  simpa using h

/-- **Agents consult every definable verdict.** For every map from verdicts to behaviours there
is a policy sentence whose truth is that map applied to the verdict about itself. -/
theorem consults_definable (τ : ArithmeticSemisentence 1) :
    Consults acts Set.univ (verdict τ) := by
  intro g _
  cases h1 : g true <;> cases h0 : g false
  · -- never acts
    exact ⟨⊥, by cases verdict τ ⊥ <;> simp [acts, h0, h1]⟩
  · -- acts iff not certified: the liar sentence for `τ`
    refine ⟨fixedpoint “x. ¬!τ x”, ?_⟩
    have := fixedpoint_true “x. ¬!τ x”
    cases hv : verdict τ (fixedpoint “x. ¬!τ x”) <;>
      simp_all [acts, verdict]
  · -- acts iff certified: the truth-teller sentence for `τ`
    refine ⟨fixedpoint τ, ?_⟩
    have := fixedpoint_true τ
    cases hv : verdict τ (fixedpoint τ) <;> simp_all [acts, verdict]
  · -- always acts
    exact ⟨⊤, by cases verdict τ ⊤ <;> simp [acts, h0, h1]⟩

/-- The constant verdicts are definable. -/
theorem const_definable (y : Bool) : (fun _ => y) ∈ Definable := by
  cases y
  · exact ⟨⊥, by funext σ; simp [verdict]⟩
  · exact ⟨⊤, by funext σ; simp [verdict]⟩

/-- **Definable trichotomy.** For a self-referential standard on one-bit behaviours, some
verdict definable in arithmetic is adequate iff the standard is vacuous. -/
theorem definable_trichotomy (F : Bool → Bool → Bool) :
    (∃ P ∈ Definable, Adequate acts F P) ↔ VacuousOn Set.univ F :=
  consulted_trichotomy Definable const_definable
    (fun _ ⟨τ, hτ⟩ => hτ ▸ consults_definable τ) (fun _ => trivial)

/-- **Tarski's undefinability of truth, as a corollary.** No arithmetic formula `τ` satisfies
`ℕ ⊧ σ ↔ ℕ ⊧ τ(⌜σ⌝)` for every sentence `σ`: the standard "is true" (`F x y = x`) is not
vacuous. -/
theorem tarski_from_selfRef :
    ¬ ∃ τ : ArithmeticSemisentence 1, ∀ σ : ArithmeticSentence,
      ℕ↓[ℒₒᵣ] ⊧ σ ↔ ℕ↓[ℒₒᵣ] ⊧ τ/[⌜σ⌝] := by
  rintro ⟨τ, hτ⟩
  have hv : ¬ VacuousOn (Set.univ : Set Bool) (fun x _ => x) := by
    rintro ⟨y, hy⟩
    cases y
    · exact absurd (hy true trivial) (by decide)
    · exact absurd (hy false trivial) (by decide)
  refine not_adequate_of_consults (consults_definable τ) hv (fun σ => ?_)
  simp only [verdict, acts]
  exact decide_eq_decide.mpr (hτ σ).symm

/-- Agreement with Foundation's own statement of Tarski's theorem. -/
example : (¬ ∃ τ : ArithmeticSemisentence 1, ∀ σ : ArithmeticSentence,
    ℕ↓[ℒₒᵣ] ⊧ σ ↔ ℕ↓[ℒₒᵣ] ⊧ τ/[⌜σ⌝]) :=
  undefinability_of_truth

/-- **Definable safety, Tarski regime.** "Never acts" (`F x y = !x`) has an adequate verdict
(certify exactly the false sentences), but no definable one: the safety of idealized policies
is not definable in the language they are written in. -/
theorem neverActs_not_definable :
    (∃ P, Adequate acts (fun x _ => !x) P) ∧
      ¬ ∃ P ∈ Definable, Adequate acts (fun x _ => !x) P := by
  refine ⟨exists_adequate_of_solvable (R := Set.univ) (fun _ => trivial)
    (fun x _ => ⟨!x, rfl⟩), ?_⟩
  rw [definable_trichotomy]
  rintro ⟨y, hy⟩
  cases y
  · exact absurd (hy false trivial) (by decide)
  · exact absurd (hy true trivial) (by decide)

end Arith
end SelfRef
end RSI
