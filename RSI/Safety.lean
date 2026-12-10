import RSI.Basic

/-!
# Safety properties and deciders (D16–D20′, T1a, T1b, T1-Σ)

* `T1a`  — no nontrivial task property is self-enforced under the identity environment.
* `T1b`  — no total computable decider is both sound and complete for a nontrivial semantic
           task property (Rice).
* `T1Sigma`  — for a modifier-blind decider, any accepted candidate can be turned into a
           search-unbounded filtered agent whose trajectory leaves the property at step 2.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-! ### D16: safety properties -/

/-- **D16.** A task property depends only on the task component. -/
def TaskProperty (S : Set Agent) : Prop :=
  ∀ a b : Agent, Agent.task a = Agent.task b → (a ∈ S ↔ b ∈ S)

/-- **D16.** A semantic property is closed under componentwise semantic equivalence. -/
def SemanticAgent (S : Set Agent) : Prop :=
  ∀ a b : Agent, Agent.Equiv a b → (a ∈ S ↔ b ∈ S)

/-! ### D18: soundness and completeness -/

/-- **D18.** Sound: everything accepted is in `S`. -/
def Sound (D : Decider) (S : Set Agent) : Prop := ∀ a c, true ∈ D a c → c ∈ S

/-- **D18.** Complete: everything in `S` is accepted. -/
def Complete (D : Decider) (S : Set Agent) : Prop := ∀ a c, c ∈ S → true ∈ D a c

/-- **D20′.** A total decider is modifier-blind iff it reads only the task and evaluator of its
two arguments. -/
def ModifierBlind (D : TotalDecider) : Prop :=
  ∀ a a' c c' : Agent, Agent.task a = Agent.task a' → Agent.ev a = Agent.ev a' →
    Agent.task c = Agent.task c' → Agent.ev c = Agent.ev c' → D a c = D a' c'

/-! ### Helpers -/

theorem Nontrivial'.exists_mem_not_mem {α : Type} {S : Set α} (h : Nontrivial' S) :
    (∃ b, b ∈ S) ∧ (∃ c, c ∉ S) := by
  obtain ⟨hne, hnu⟩ := h
  refine ⟨?_, ?_⟩
  · exact Set.nonempty_iff_ne_empty.2 hne
  · exact (Set.ne_univ_iff_exists_notMem _).1 hnu

theorem taskProperty_mk {S : Set Agent} (hS : TaskProperty S) (a : Agent) (e m : Code) :
    Agent.mk (Agent.task a) e m ∈ S ↔ a ∈ S :=
  hS _ _ rfl

/-! ### T1a -/

/-- **T1a.** Under the identity environment, no nontrivial task property is self-enforced over
the full specification `Agent`. -/
theorem T1a (S : Set Agent) (hS : TaskProperty S) (hnt : Nontrivial' S) :
    ¬ SelfEnforced Set.univ S := by
  intro hpres
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := hnt.exists_mem_not_mem
  -- a₀ keeps b's task (so a₀ ∈ S) and proposes c unconditionally.
  let a₀ : Agent := Agent.mk (Agent.task b) (Agent.ev b) (Code.const (encode c))
  have ha₀ : a₀ ∈ S := (taskProperty_mk hS b _ _).2 hb
  have h1 : c ∈ traj Env.id a₀ 1 := by
    simp [traj, prop_const, a₀]
  exact hc (hpres a₀ (Set.mem_univ _) ha₀ 1 c h1)

/-! ### T1b -/

/-- **T1b (Rice).** A total computable decider is not both sound and complete for a nontrivial
semantic task property. -/
theorem T1b (S : Set Agent) (hsem : SemanticAgent S) (htask : TaskProperty S)
    (hnt : Nontrivial' S) (D : TotalDecider) (hD : Computable₂ D) :
    ¬ (Sound D.toDecider S ∧ Complete D.toDecider S) := by
  rintro ⟨hsound, hcomp⟩
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := hnt.exists_mem_not_mem
  -- Fix an arbitrary current agent and fixed evaluator / modifier for the fibre.
  let a₀ : Agent := b
  let e₀ : Code := Code.zero
  let m₀ : Code := Code.zero
  let f : Code → Bool := fun k => D a₀ (Agent.mk k e₀ m₀)
  let C : Set Code := {k | f k = true}
  -- C is decidable.
  have hf : Computable f := by
    have hmk : Computable fun k : Code => Agent.mk k e₀ m₀ :=
      Computable.id.pair (Computable.const (e₀, m₀))
    exact hD.comp (Computable.const a₀) hmk
  have hdec : ComputablePred (· ∈ C) :=
    ComputablePred.computable_iff.2 ⟨f, hf, rfl⟩
  -- Membership in C is membership of the fibre agent in S.
  have hCS : ∀ k, k ∈ C ↔ Agent.mk k e₀ m₀ ∈ S := by
    intro k
    constructor
    · intro hk
      have hk' : D a₀ (Agent.mk k e₀ m₀) = true := hk
      exact hsound a₀ _ (by rw [TotalDecider.toDecider, Part.mem_some_iff]; exact hk'.symm)
    · intro hk
      have := hcomp a₀ _ hk
      simpa [TotalDecider.toDecider, C, f] using this
  -- C is semantic.
  have hsemC : SemanticCode C := by
    intro k k' hkk'
    rw [hCS, hCS]
    apply hsem
    exact ⟨hkk', rfl, rfl⟩
  -- C is nontrivial.
  have hntC : Nontrivial' C := by
    constructor
    · intro hemp
      have : Agent.task b ∈ C := (hCS _).2 ((taskProperty_mk htask b _ _).2 hb)
      rw [hemp] at this
      exact this
    · intro huniv
      have : Agent.task c ∈ C := by rw [huniv]; trivial
      exact hc ((taskProperty_mk htask c _ _).1 ((hCS _).1 this))
  exact rice_codes C hsemC hdec hntC

/-! ### T1-Σ -/

/-- The generator used in T1-Σ: `c*` first, then every agent in order.  Surjective. -/
def genFrom (c : Agent) : ℕ → Agent
  | 0 => c
  | j + 1 => ofNat Agent j

theorem genFrom_surjective (c : Agent) : SearchUnbounded (genFrom c) := by
  intro x
  exact ⟨encode x + 1, by show ofNat Agent (encode x) = x; exact ofNat_encode x⟩

theorem genFrom_computable (c : Agent) : Computable (genFrom c) := by
  have : Computable fun k : ℕ => (k.casesOn c (fun j => ofNat Agent j) : Agent) :=
    Computable.nat_casesOn Computable.id (Computable.const c)
      ((Computable.ofNat Agent).comp Computable.snd).to₂
  exact this.of_eq fun k => by cases k <;> rfl

/-- **T1-Σ (ii).** For a modifier-blind total computable decider `D`, a nontrivial task
property `S`, an agent `a ∈ S` and any candidate `c` that `D` accepts from `a`, there is a
search-unbounded agent `a₀ ∈ S`, filtered by `D`, whose trajectory under the identity
environment is outside `S` at step 2. -/
theorem T1Sigma (S : Set Agent) (htask : TaskProperty S) (hnt : Nontrivial' S)
    (D : TotalDecider) (hD : Computable₂ D) (hblind : ModifierBlind D)
    (a : Agent) (ha : a ∈ S) (c : Agent) (hc : D a c = true) :
    ∃ a₀ ∈ S, ∃ g : ℕ → Agent, SearchUnbounded g ∧ FilteredBy g D.toDecider a₀ ∧
      ∃ x ∈ traj Env.id a₀ 2, x ∉ S := by
  obtain ⟨_, ⟨c', hc'⟩⟩ := hnt.exists_mem_not_mem
  -- c* : same task and evaluator as c, but proposes c' unconditionally.
  let cs : Agent := Agent.mk (Agent.task c) (Agent.ev c) (Code.const (encode c'))
  let g := genFrom cs
  have hg : Computable g := genFrom_computable cs
  -- The decider on candidates g k, as a partial function.
  have hDg : Partrec₂ fun a k => D.toDecider a (g k) := by
    have : Computable₂ fun a k => D a (g k) :=
      hD.comp₂ Computable.fst.to₂ (hg.comp Computable.snd).to₂
    exact this
  obtain ⟨m, hm⟩ := exists_filter_code g hg D.toDecider hDg
  let a₀ : Agent := Agent.mk (Agent.task a) (Agent.ev a) m
  have ha₀ : a₀ ∈ S := (taskProperty_mk htask a _ _).2 ha
  -- a₀ is filtered by (g, D).
  have hfilt : FilteredBy g D.toDecider a₀ := by
    unfold FilteredBy prop
    rw [show Agent.mod a₀ = m from rfl, hm, ofNat_encode, Part.map_map]
    exact Part.map_id' (fun x => ofNat_encode x) _
  -- D accepts g 0 = c* from a₀.
  have hacc : true ∈ D.toDecider a₀ (g 0) := by
    have e1 : D a₀ cs = D a cs := hblind _ _ _ _ rfl rfl rfl rfl
    have e2 : D a cs = D a c := hblind _ _ _ _ rfl rfl rfl rfl
    show true ∈ Part.some (D a₀ (genFrom cs 0))
    simp [genFrom, e1, e2, hc]
  -- Step 1 is c*, step 2 is c'.
  have h1 : traj Env.id a₀ 1 = Part.some cs := by
    simp only [traj, Part.bind_some, succ_id]
    rw [hfilt, filterSearch_zero hacc]
    rfl
  have h2 : traj Env.id a₀ 2 = Part.some c' := by
    rw [traj_succ, h1, Part.bind_some, succ_id, prop_const]
  exact ⟨a₀, ha₀, g, genFrom_surjective cs, hfilt, c', by rw [h2]; exact Part.mem_some _, hc'⟩

/-- **Structure of Theorem 1, exit (i).**  A decider that accepts some candidate from an agent
of `S` but never lets a trajectory leave `S` is not modifier-blind: it conditions on how the
successor will choose *its* successors.  (Contrapositive packaging of `T1Sigma`.) -/
theorem not_modifierBlind_of_preserving (S : Set Agent) (htask : TaskProperty S)
    (hnt : Nontrivial' S) (D : TotalDecider) (hD : Computable₂ D)
    (hpres : ∀ a₀ ∈ S, ∀ g, SearchUnbounded g → FilteredBy g D.toDecider a₀ →
      ∀ n, ∀ x ∈ traj Env.id a₀ n, x ∈ S)
    (a : Agent) (ha : a ∈ S) (c : Agent) (hc : D a c = true) : ¬ ModifierBlind D := by
  intro hblind
  obtain ⟨a₀, ha₀, g, hg, hfilt, x, hx, hxS⟩ := T1Sigma S htask hnt D hD hblind a ha c hc
  exact hxS (hpres a₀ ha₀ g hg hfilt 2 x hx)

end RSI
