import RSI.Provability
import Foundation.FirstOrder.Incompleteness.StandardProvability
import Foundation.ProvabilityLogic.GL.Arithmetic
import Foundation.ProvabilityLogic.GL.Fixedpoint

/-!
# A consistent instance of the provability frame: Peano Arithmetic

Built on the `Foundation` library (FormalizedFormalLogic), which supplies:

* arithmetic syntax, the theory `𝗣𝗔`, and `𝗣𝗔 ⊢ σ` as a `Prop`;
* the standard provability predicate `T.standardProvability` with the Hilbert–Bernays–Löb
  conditions `D1`, `D2`, `D3` proved in `𝗜𝚺₁` (hence in `𝗣𝗔` by weakening);
* the de Jongh–Sambin fixed-point theorem for `GL` and the arithmetical soundness of `GL`,
  from which the diagonal lemma for *boxed* modal contexts follows by realization;
* consistency of `𝗣𝗔` from the standard model.

The construction is generic: any provability predicate `𝔅 : Provability 𝗜𝚺₁ T` satisfying the
HBL conditions, for any theory `T ⊇ 𝗜𝚺₁`, yields a `ProvFrame`.  `𝔅` is kept opaque throughout
(the standard predicate is a reducible abbreviation wrapping a very large formula, and must never
be unfolded).  `𝗣𝗔` with its standard predicate is the named instance, and discharges every
hypothesis of `RSI/Provability.lean`: Löb, second incompleteness, no self-trust and the tiling
lemmas all hold for `𝗣𝗔` concretely.  A second theory `𝗣𝗔 ∪ {Con(𝗣𝗔)}` gives a two-element
multi-theory frame exhibiting `L3`: the stronger theory tiles to `𝗣𝗔`, and `𝗣𝗔` does not tile
to itself.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.ProvabilityLogic FFL.Entailment
open FFL.FirstOrder.ProvabilityAbstraction
open scoped FFL.ProvabilityLogic.Formula

namespace RSI
namespace PA

/-- **The language of the frame.**  Arithmetic sentences, with `🡒` and `⊥`. -/
def lang : Lang ArithmeticSentence := ⟨fun φ ψ => φ 🡒 ψ, ⊥⟩

@[simp] theorem lang_imp (φ ψ : ArithmeticSentence) : lang.imp φ ψ = (φ 🡒 ψ) := rfl
@[simp] theorem lang_bot : lang.bot = (⊥ : ArithmeticSentence) := rfl

/-! ### Modal contexts as modal formulas

Atoms: `Sum.inl σ` is the constant sentence `σ`; `Sum.inr false` is the hole; `Sum.inr true`
is a spare atom needed by the fixed-point theorem. -/

abbrev Atom : Type := ArithmeticSentence ⊕ Bool

noncomputable instance : DecidableEq Atom := Classical.decEq _

def hole : Atom := Sum.inr false
def spare : Atom := Sum.inr true

theorem hole_ne_spare : hole ≠ spare := by simp [hole, spare]

/-- Translate a modal context into a modal formula over `Atom`. -/
def toModal : Ctx ArithmeticSentence → Formula Atom
  | .hole => #hole
  | .const σ => #(Sum.inl σ)
  | .imp A B => toModal A 🡒 toModal B
  | .box A => □(toModal A)

/-- The realization sending each constant atom to itself and both auxiliary atoms to `ψ`. -/
def real (ψ : ArithmeticSentence) : Realization Atom ℒₒᵣ :=
  ⟨fun a => Sum.elim id (fun _ => ψ) a⟩

theorem modalizedIn_of_boxed {A : Ctx ArithmeticSentence} (h : A.Boxed) :
    (toModal A).ModalizedIn hole := by
  induction A with
  | hole => exact absurd h id
  | const σ => show Sum.inl σ ≠ hole; simp [hole]
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A _ => trivial

theorem spare_notMem_atoms (A : Ctx ArithmeticSentence) : spare ∉ (toModal A).atoms := by
  induction A with
  | hole => simp [toModal, Formula.atoms, hole, spare]
  | const σ => simp [toModal, Formula.atoms, spare]
  | imp A B ihA ihB => simp [toModal, Formula.atoms, ihA, ihB]
  | box A ih => simpa [toModal, Formula.atoms] using ih

section generic

variable {T : ArithmeticTheory} [𝗜𝚺₁ ⪯ T] (𝔅 : Provability 𝗜𝚺₁ T)

/-- The provability predicate as a sentence operator: the frame's `box`. -/
def boxOf (σ : ArithmeticSentence) : ArithmeticSentence := 𝔅 σ

/-- Interpreting the translated context under `real ψ` is substitution of `ψ` for the hole.
Proved by `rfl` steps only, so that `𝔅` is never unfolded. -/
theorem interpret_toModal (A : Ctx ArithmeticSentence) (ψ : ArithmeticSentence) :
    (toModal A).interpret (real ψ) 𝔅 = A.subst lang.imp (boxOf 𝔅) ψ := by
  induction A with
  | hole => rfl
  | const σ => rfl
  | imp A B ihA ihB =>
    have e : (toModal (Ctx.imp A B)).interpret (real ψ) 𝔅 =
        ((toModal A).interpret (real ψ) 𝔅 🡒 (toModal B).interpret (real ψ) 𝔅) := rfl
    rw [e, ihA, ihB]; rfl
  | box A ih =>
    have e : (toModal (Ctx.box A)).interpret (real ψ) 𝔅 = 𝔅 ((toModal A).interpret (real ψ) 𝔅) :=
      rfl
    rw [e, ih]; rfl

variable [𝔅.HBL]

/-- **Diag for boxed contexts**, from the GL fixed-point theorem and arithmetical soundness. -/
theorem diag (A : Ctx ArithmeticSentence) (hA : A.Boxed) :
    ∃ ψ, T ⊢ lang.imp ψ (A.subst lang.imp (boxOf 𝔅) ψ) ∧
         T ⊢ lang.imp (A.subst lang.imp (boxOf 𝔅) ψ) ψ := by
  obtain ⟨D, -, hD⟩ := Logic.GL.exists_fixpoint (A := toModal A) (p := hole) (q := spare)
    hole_ne_spare (modalizedIn_of_boxed hA) (spare_notMem_atoms A)
  let f₀ : Realization Atom ℒₒᵣ := real ⊥
  let ψ : ArithmeticSentence := D.interpret f₀ 𝔅
  -- Interpreting `A⟦hole ↦ D⟧` under `f₀` is interpreting `A` under `real ψ`.
  have key : ((toModal A)⟦hole ↦ D⟧).interpret f₀ 𝔅 = A.subst lang.imp (boxOf 𝔅) ψ := by
    rw [Formula.interpret_subst, ← interpret_toModal 𝔅 A ψ]
    apply Formula.interpret_congr_atoms
    intro a ha
    rcases a with σ | b
    · show Formula.interpret f₀ 𝔅 (Formula.Substitution.single hole D (Sum.inl σ)) =
        (real ψ).val (Sum.inl σ)
      have : Formula.Substitution.single hole D (Sum.inl σ) = #(Sum.inl σ) := by
        simp [Formula.Substitution.single, hole]
      rw [this]; rfl
    · cases b
      · show Formula.interpret f₀ 𝔅 (Formula.Substitution.single hole D (Sum.inr false)) =
          (real ψ).val (Sum.inr false)
        have : Formula.Substitution.single hole D (Sum.inr false) = D := by
          simp [Formula.Substitution.single, hole]
        rw [this]; rfl
      · exact absurd ha (spare_notMem_atoms A)
  have h₁ : 𝐆𝐋 ⊢ (toModal A)⟦hole ↦ D⟧ 🡒 D := C_of_E_mp hD
  have h₂ : 𝐆𝐋 ⊢ D 🡒 (toModal A)⟦hole ↦ D⟧ := C_of_E_mpr hD
  have s₁ : 𝗜𝚺₁ ⊢ ((toModal A)⟦hole ↦ D⟧ 🡒 D).interpret f₀ 𝔅 :=
    Logic.GL.arithmetical_soundness h₁
  have s₂ : 𝗜𝚺₁ ⊢ (D 🡒 (toModal A)⟦hole ↦ D⟧).interpret f₀ 𝔅 :=
    Logic.GL.arithmetical_soundness h₂
  have e₁ : ((toModal A)⟦hole ↦ D⟧ 🡒 D).interpret f₀ 𝔅 =
      (((toModal A)⟦hole ↦ D⟧).interpret f₀ 𝔅 🡒 ψ) := rfl
  have e₂ : (D 🡒 (toModal A)⟦hole ↦ D⟧).interpret f₀ 𝔅 =
      (ψ 🡒 ((toModal A)⟦hole ↦ D⟧).interpret f₀ 𝔅) := rfl
  rw [e₁, key] at s₁
  rw [e₂, key] at s₂
  exact ⟨ψ, WeakerThan.pbl s₂, WeakerThan.pbl s₁⟩

/-- **D21 instance.**  Every HBL provability predicate for a theory extending `𝗜𝚺₁` is a
provability frame. -/
noncomputable def frameOf : ProvFrame lang where
  thm := fun σ => T ⊢ σ
  box := boxOf 𝔅
  ax_K := fun φ ψ => implyK
  ax_S := fun φ ψ χ => implyS
  mp := fun _ _ h₁ h₂ => h₁ ⨀ h₂
  hb1 := fun _ h => WeakerThan.pbl (𝔅.D1 h)
  hb2 := fun _ _ => WeakerThan.pbl (Provability.D2 (𝔅 := 𝔅))
  hb3 := fun _ => WeakerThan.pbl (Provability.D3 (𝔅 := 𝔅))
  diag := diag 𝔅

theorem frameOf_thm (σ : ArithmeticSentence) : (frameOf 𝔅).thm σ = (T ⊢ σ) := rfl
theorem frameOf_box (σ : ArithmeticSentence) : (frameOf 𝔅).box σ = 𝔅 σ := rfl

/-- A consistent theory gives a consistent frame. -/
theorem frameOf_consistent [Entailment.Consistent T] : (frameOf 𝔅).Consistent :=
  Consistent.not_bot (𝓢 := T)

end generic

/-! ### Peano Arithmetic with its standard provability predicate -/

/-- **The frame for `𝗣𝗔`.** -/
noncomputable def frame : ProvFrame lang := frameOf 𝗣𝗔.standardProvability

theorem frame_consistent : frame.Consistent := frameOf_consistent 𝗣𝗔.standardProvability

/-- Löb's theorem for `𝗣𝗔`, obtained from the abstract frame. -/
theorem lob_PA {φ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ 𝗣𝗔.standardProvability φ 🡒 φ) : 𝗣𝗔 ⊢ φ :=
  frame.lob h

/-- Gödel's second incompleteness theorem for `𝗣𝗔`, as the frame's `Con` sentence
`□⊥ 🡒 ⊥`, obtained from the abstract frame. -/
theorem second_incompleteness_PA : ¬ 𝗣𝗔 ⊢ (𝗣𝗔.standardProvability ⊥ 🡒 ⊥) :=
  frame.not_thm_con frame_consistent

/-- `𝗣𝗔` has no self-trust on any class of sentences containing `⊥`. -/
theorem no_selfTrust_PA (Γ : ArithmeticSentence → Prop) : ¬ frame.SelfTrust Γ :=
  frame.not_selfTrust frame_consistent Γ

/-! ### A two-theory frame: `𝗣𝗔 + Con(𝗣𝗔)` tiles to `𝗣𝗔` -/

/-- `𝗣𝗔` extended by its own consistency statement. -/
noncomputable abbrev PAplusCon : ArithmeticTheory := 𝗣𝗔 ∪ 𝗣𝗔.Con

theorem PAplusCon_consistent : Entailment.Consistent PAplusCon :=
  PAplusCon.consistent_of_sound (Eq ⊥) rfl

/-- The two-element multi-theory frame: `true ↦ 𝗣𝗔 + Con(𝗣𝗔)`, `false ↦ 𝗣𝗔`. -/
noncomputable def twoFrames : Bool → ProvFrame lang
  | true => frameOf PAplusCon.standardProvability
  | false => frame

/-- The class `{⊥}`. -/
def botClass : ArithmeticSentence → Prop := fun σ => σ = ⊥

theorem botClass_bot : botClass lang.bot := rfl

/-- `𝗣𝗔 + Con(𝗣𝗔)` proves `□_𝗣𝗔 ⊥ 🡒 ⊥`: it tiles to `𝗣𝗔` over `{⊥}`. -/
theorem PAplusCon_tiles_PA : Tiles twoFrames botClass true false := by
  intro φ hφ
  have hφ' : φ = ⊥ := hφ
  subst hφ'
  show PAplusCon ⊢ 𝗣𝗔.standardProvability ⊥ 🡒 ⊥
  have hax : PAplusCon ⊢ 𝗣𝗔.consistent.val := Entailment.by_axm (by simp)
  have e : 𝗣𝗔.consistent.val = ∼(𝗣𝗔.standardProvability ⊥) := rfl
  rw [e] at hax
  exact CO_of_N hax

/-- **L2 instantiated.**  `𝗣𝗔` does not tile to itself over `{⊥}`. -/
theorem PA_not_tiles_self : ¬ Tiles twoFrames botClass false false :=
  not_tiles_self twoFrames botClass botClass_bot false frame_consistent

/-- **L3 instantiated.**  `𝗣𝗔 + Con(𝗣𝗔)` proves `Con(𝗣𝗔)` and `𝗣𝗔` does not: strict descent. -/
theorem strict_descent_PA :
    (twoFrames true).thm (twoFrames false).Con ∧ ¬ (twoFrames false).thm (twoFrames false).Con :=
  tiles_con_mem twoFrames botClass botClass_bot PAplusCon_tiles_PA frame_consistent

end PA
end RSI
