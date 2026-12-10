/-!
# Abstract provability frames (Definitions D21–D24, Facts F4–F5, Lemmas L2–L3, Theorem T1c)

This file is self-contained: it imports nothing and in particular does not depend on Mathlib
or on any arithmetization of syntax.  Everything that touches Gödel/Löb in the RSI development is
proved here for an *abstract* frame — a set of sentences `L` with an implication, a falsum, a set of
theorems closed under modus ponens and the two implicational axiom schemas `K` and `S`, and a
box operator satisfying the Hilbert–Bernays–Löb derivability conditions together with the
diagonal lemma.  Peano Arithmetic with `Prov_PA` is one instance among many; exhibiting such an
instance is a separate (stretch) file.

The propositional base is deliberately minimal.  Only the implicational fragment is used: `S`,
`K` and modus ponens.  No ex-falso, no double negation, no classical axiom.  `⊥` appears only in
the definition of `Con` and in the hypothesis `Γ ⊥` of the tiling lemmas.
-/

namespace RSI

/-- A language: sentences `L` with implication and falsum.  Shared by every theory in a
multi-theory frame (D24). -/
structure Lang (L : Type) where
  imp : L → L → L
  bot : L

namespace Lang
variable {L : Type} (𝓛 : Lang L)
/-- `¬φ := φ → ⊥`. -/
def neg (φ : L) : L := 𝓛.imp φ 𝓛.bot
end Lang

/-- Modal contexts: sentences with a hole, built from constants, implication and box.
Used to state the diagonal lemma (Diag) in full generality rather than for a single shape. -/
inductive Ctx (L : Type) where
  | hole : Ctx L
  | const : L → Ctx L
  | imp : Ctx L → Ctx L → Ctx L
  | box : Ctx L → Ctx L

namespace Ctx
variable {L : Type}
/-- Substitute `ψ` for the hole, interpreting `imp` and `box` with the given operations. -/
def subst (imp : L → L → L) (box : L → L) : Ctx L → L → L
  | hole, ψ => ψ
  | const l, _ => l
  | Ctx.imp A B, ψ => imp (subst imp box A ψ) (subst imp box B ψ)
  | Ctx.box A, ψ => box (subst imp box A ψ)

/-- A context is *boxed* (modalized) iff every occurrence of the hole lies under a box.
The diagonal lemma holds only for such contexts: an unboxed hole, as in `A(ψ) = ψ → φ`,
has a provable fixed point iff `φ` itself is provable.  (Found when instantiating the frame
with Peano Arithmetic; see the definitions document, §9.) -/
def Boxed : Ctx L → Prop
  | hole => False
  | const _ => True
  | Ctx.imp A B => Boxed A ∧ Boxed B
  | Ctx.box _ => True
end Ctx

/-- **D21 (Provability frame).**  A theory `thm` over `𝓛` with a provability operator `box`:
* `ax_K`, `ax_S`, `mp` — the implicational propositional base;
* `hb1`, `hb2`, `hb3` — the Hilbert–Bernays–Löb derivability conditions;
* `diag` — the diagonal lemma: every *boxed* modal context has a provable fixed point
  (de Jongh–Sambin condition; see `Ctx.Boxed`). -/
structure ProvFrame {L : Type} (𝓛 : Lang L) where
  thm : L → Prop
  box : L → L
  ax_K : ∀ φ ψ, thm (𝓛.imp φ (𝓛.imp ψ φ))
  ax_S : ∀ φ ψ χ, thm (𝓛.imp (𝓛.imp φ (𝓛.imp ψ χ)) (𝓛.imp (𝓛.imp φ ψ) (𝓛.imp φ χ)))
  mp : ∀ φ ψ, thm (𝓛.imp φ ψ) → thm φ → thm ψ
  hb1 : ∀ φ, thm φ → thm (box φ)
  hb2 : ∀ φ ψ, thm (𝓛.imp (box (𝓛.imp φ ψ)) (𝓛.imp (box φ) (box ψ)))
  hb3 : ∀ φ, thm (𝓛.imp (box φ) (box (box φ)))
  diag : ∀ A : Ctx L, A.Boxed → ∃ ψ, thm (𝓛.imp ψ (A.subst 𝓛.imp box ψ)) ∧
                                      thm (𝓛.imp (A.subst 𝓛.imp box ψ) ψ)

namespace ProvFrame

variable {L : Type} {𝓛 : Lang L} (F : ProvFrame 𝓛)

/-- `Con := ¬□⊥`. -/
def Con : L := 𝓛.imp (F.box 𝓛.bot) 𝓛.bot

/-- A frame is consistent iff it does not prove `⊥`. -/
def Consistent : Prop := ¬ F.thm 𝓛.bot

/-! ### Derived propositional rules (implicational fragment only) -/

/-- From `⊢ φ → ψ` and `⊢ ψ → χ`, `⊢ φ → χ`. -/
theorem hyp_syll {φ ψ χ : L} (h₁ : F.thm (𝓛.imp φ ψ)) (h₂ : F.thm (𝓛.imp ψ χ)) :
    F.thm (𝓛.imp φ χ) := by
  have k : F.thm (𝓛.imp φ (𝓛.imp ψ χ)) := F.mp _ _ (F.ax_K _ _) h₂
  have s := F.ax_S φ ψ χ
  exact F.mp _ _ (F.mp _ _ s k) h₁

/-- From `⊢ φ → (ψ → χ)` and `⊢ φ → ψ`, `⊢ φ → χ`. -/
theorem imp_mp2 {φ ψ χ : L} (h₁ : F.thm (𝓛.imp φ (𝓛.imp ψ χ))) (h₂ : F.thm (𝓛.imp φ ψ)) :
    F.thm (𝓛.imp φ χ) :=
  F.mp _ _ (F.mp _ _ (F.ax_S φ ψ χ) h₁) h₂

/-- From `⊢ φ → (ψ → χ)` and `⊢ ψ`, `⊢ φ → χ`. -/
theorem imp_swap_mp {φ ψ χ : L} (h₁ : F.thm (𝓛.imp φ (𝓛.imp ψ χ))) (h₂ : F.thm ψ) :
    F.thm (𝓛.imp φ χ) :=
  F.imp_mp2 h₁ (F.mp _ _ (F.ax_K _ _) h₂)

/-- The `B` combinator as a theorem: `⊢ (ψ → χ) → ((φ → ψ) → (φ → χ))`. -/
theorem ax_B (φ ψ χ : L) :
    F.thm (𝓛.imp (𝓛.imp ψ χ) (𝓛.imp (𝓛.imp φ ψ) (𝓛.imp φ χ))) :=
  F.hyp_syll (F.ax_K (𝓛.imp ψ χ) φ) (F.ax_S φ ψ χ)

/-- Box distributes over a proved implication: from `⊢ φ → ψ`, `⊢ □φ → □ψ`. -/
theorem box_mono {φ ψ : L} (h : F.thm (𝓛.imp φ ψ)) : F.thm (𝓛.imp (F.box φ) (F.box ψ)) :=
  F.mp _ _ (F.hb2 φ ψ) (F.hb1 _ h)

/-! ### F4: Löb's theorem -/

/-- **F4 (Löb, internal form).**  `⊢ □(□φ → φ) → □φ`. -/
theorem lob_internal (φ : L) : F.thm (𝓛.imp (F.box (𝓛.imp (F.box φ) φ)) (F.box φ)) := by
  -- Diagonal sentence ψ with ⊢ ψ ↔ (□ψ → φ).
  obtain ⟨ψ, hψ₁, hψ₂⟩ := F.diag (Ctx.imp (Ctx.box Ctx.hole) (Ctx.const φ)) ⟨trivial, trivial⟩
  simp only [Ctx.subst] at hψ₁ hψ₂
  -- (1) ⊢ ψ → (□ψ → φ)                       : hψ₁
  -- (2) ⊢ □ψ → □(□ψ → φ)
  have h2 : F.thm (𝓛.imp (F.box ψ) (F.box (𝓛.imp (F.box ψ) φ))) := F.box_mono hψ₁
  -- (3) ⊢ □(□ψ → φ) → (□□ψ → □φ)
  have h3 := F.hb2 (F.box ψ) φ
  -- (4) ⊢ □ψ → (□□ψ → □φ)
  have h4 := F.hyp_syll h2 h3
  -- (6) ⊢ □ψ → □φ, using (5) ⊢ □ψ → □□ψ
  have h6 : F.thm (𝓛.imp (F.box ψ) (F.box φ)) := F.imp_mp2 h4 (F.hb3 ψ)
  -- (7) ⊢ (□φ → φ) → (□ψ → φ)
  have h7 : F.thm (𝓛.imp (𝓛.imp (F.box φ) φ) (𝓛.imp (F.box ψ) φ)) :=
    F.imp_swap_mp (F.ax_B (F.box ψ) (F.box φ) φ) h6
  -- (8) ⊢ (□φ → φ) → ψ
  have h8 : F.thm (𝓛.imp (𝓛.imp (F.box φ) φ) ψ) := F.hyp_syll h7 hψ₂
  -- (9) ⊢ □(□φ → φ) → □ψ
  have h9 := F.box_mono h8
  -- (10) ⊢ □(□φ → φ) → □φ
  exact F.hyp_syll h9 h6

/-- **F4 (Löb, rule form).**  If `⊢ □φ → φ` then `⊢ φ`. -/
theorem lob {φ : L} (h : F.thm (𝓛.imp (F.box φ) φ)) : F.thm φ :=
  F.mp _ _ h (F.mp _ _ (F.lob_internal φ) (F.hb1 _ h))

/-! ### F5: second incompleteness -/

/-- **F5 (Second incompleteness).**  A consistent frame does not prove its own consistency. -/
theorem not_thm_con (hc : F.Consistent) : ¬ F.thm F.Con :=
  fun h => hc (F.lob h)

/-! ### D23: reflection and self-trust -/

/-- **D23 (Reflection on a class).**  `⊢ □φ → φ` for every `φ ∈ Γ`. -/
def Reflects (Γ : L → Prop) : Prop := ∀ φ, Γ φ → F.thm (𝓛.imp (F.box φ) φ)

/-- **D23 (Self-trust).**  Reflection on a class containing `⊥`. -/
def SelfTrust (Γ : L → Prop) : Prop := Γ 𝓛.bot ∧ F.Reflects Γ

/-- A consistent frame has no self-trust: reflection on any class containing `⊥` is refuted. -/
theorem not_selfTrust (hc : F.Consistent) (Γ : L → Prop) : ¬ F.SelfTrust Γ :=
  fun ⟨hbot, hr⟩ => F.not_thm_con hc (hr _ hbot)

end ProvFrame

/-! ### D24: multi-theory frames and tiling -/

section Tiling

variable {L : Type} {𝓛 : Lang L} {ι : Type}

/-- **D24 (Tiling).**  Theory `i` tiles to theory `j` over the class `Γ` iff `i` proves
reflection for `j`'s provability predicate on every sentence of `Γ`:
`∀ φ ∈ Γ, ⊢ᵢ □ⱼφ → φ`. -/
def Tiles (T : ι → ProvFrame 𝓛) (Γ : L → Prop) (i j : ι) : Prop :=
  ∀ φ, Γ φ → (T i).thm (𝓛.imp ((T j).box φ) φ)

/-- **L2 (No self-tiling).**  In a consistent theory, no theory tiles to itself over a class
containing `⊥`. -/
theorem not_tiles_self (T : ι → ProvFrame 𝓛) (Γ : L → Prop) (hΓ : Γ 𝓛.bot) (i : ι)
    (hc : (T i).Consistent) : ¬ Tiles T Γ i i :=
  fun h => (T i).not_thm_con hc (h _ hΓ)

/-- **L3 (Strict descent).**  If `i` tiles to `j` over a class containing `⊥` and `j` is
consistent, then `Con_j` is a theorem of `i` and not of `j`. -/
theorem tiles_con_mem (T : ι → ProvFrame 𝓛) (Γ : L → Prop) (hΓ : Γ 𝓛.bot) {i j : ι}
    (h : Tiles T Γ i j) (hcj : (T j).Consistent) :
    (T i).thm (T j).Con ∧ ¬ (T j).thm (T j).Con :=
  ⟨h _ hΓ, (T j).not_thm_con hcj⟩

/-- **L3 (corollary).**  Under the same hypotheses, `j` is not at least as strong as `i`:
the theorems of `i` are not all theorems of `j`. -/
theorem tiles_not_subset (T : ι → ProvFrame 𝓛) (Γ : L → Prop) (hΓ : Γ 𝓛.bot) {i j : ι}
    (h : Tiles T Γ i j) (hcj : (T j).Consistent) :
    ¬ (∀ φ, (T i).thm φ → (T j).thm φ) := by
  intro hsub
  obtain ⟨h₁, h₂⟩ := tiles_con_mem T Γ hΓ h hcj
  exact h₂ (hsub _ h₁)

/-- **A2 (Well-founded strength).**  The tiling relation, read as "`j` is below `i`", is
well-founded on the admissible theories.  Stated as a hypothesis, never proved: it is false
for arbitrary r.e. theories and known only for restricted classes. -/
def WellFoundedTiling (T : ι → ProvFrame 𝓛) (Γ : L → Prop) : Prop :=
  WellFounded (fun j i : ι => Tiles T Γ i j)

/-- No infinite descending chain in a well-founded relation (proved here directly so that this
file stays free of Mathlib). -/
theorem WellFounded.no_descending_chain {α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    (f : Nat → α) : ¬ ∀ n, r (f (n + 1)) (f n) := by
  intro hchain
  -- Prove: ∀ a, ∀ f, f 0 = a → ¬ (∀ n, r (f (n+1)) (f n)), by well-founded induction on a.
  have key : ∀ a : α, ∀ g : Nat → α, g 0 = a → ¬ ∀ n, r (g (n + 1)) (g n) := by
    intro a
    induction a using hwf.induction with
    | _ a ih =>
      intro g hg hch
      -- shift the chain by one
      have hlt : r (g 1) a := hg ▸ hch 0
      exact ih (g 1) hlt (fun n => g (n + 1)) rfl (fun n => hch (n + 1))
  exact key (f 0) f rfl hchain

/-- **T1c (iii).**  Under A2, every tiling chain is finite: there is no sequence of theories
`t 0, t 1, …` with each tiling to the next. -/
theorem no_infinite_tiling_chain (T : ι → ProvFrame 𝓛) (Γ : L → Prop)
    (hwf : WellFoundedTiling T Γ) : ¬ ∃ t : Nat → ι, ∀ n, Tiles T Γ (t n) (t (n + 1)) := by
  rintro ⟨t, ht⟩
  exact WellFounded.no_descending_chain hwf t ht

/-- **T1c (i)–(ii) packaged.**  Along any tiling chain of consistent theories whose class
contains `⊥`, consecutive theories are distinct and strength strictly descends. -/
theorem tiling_chain_strict (T : ι → ProvFrame 𝓛) (Γ : L → Prop) (hΓ : Γ 𝓛.bot)
    (t : Nat → ι) (ht : ∀ n, Tiles T Γ (t n) (t (n + 1))) (hc : ∀ n, (T (t n)).Consistent) :
    ∀ n, t n ≠ t (n + 1) ∧ ¬ (∀ φ, (T (t n)).thm φ → (T (t (n + 1))).thm φ) := by
  intro n
  refine ⟨?_, tiles_not_subset T Γ hΓ (ht n) (hc (n + 1))⟩
  intro heq
  have h := ht n
  rw [← heq] at h
  exact not_tiles_self T Γ hΓ (t n) (hc n) h

end Tiling

end RSI
