import RSI.Structural
import RSI.Metric
import RSI.Provability

/-!
# An exhaustive classification of deciders

The three labels "structural", "semantic" and "proof-based" do not partition the deciders: they
describe different things (what the verdict reads, what it respects, how it is computed).  This
file re-cuts the classification along two complementary predicates on one common type, the
partial computable `Decider`:

* **modifier-blind** (`ModifierBlindP`), covered by `T1SigmaP` (T1-Σ for partial deciders);
* **not modifier-blind and total**, covered by `T1bP` (sound implies incomplete);
* **not modifier-blind and not total**.

`decider_classification` states that every partial computable decider that accepts something
from a safe agent falls in exactly these cases, each with its theorem.  The three familiar kinds
are placed inside the classification:

* a *semantic* total decider accepts everything or nothing (`semantic_decider_const`), so it is
  unsound as soon as it accepts anything (`semantic_decider_unsound`);
* the *structural* filter is the total decider `structDecider`, which is computable, not
  modifier-blind, and preserves its check along every filtered trajectory
  (`structDecider_traj`, `structDecider_preserves`);
* a *proof-based* filter is the partial decider `proofDecider`, which is partial computable when
  theoremhood is r.e. and sound under the safety-soundness assumption A1.

`candidate_blind_preserving` shows that modifier-blindness must be two-sided: a decider that
ignores the candidate entirely can preserve a property by reading the current agent's modifier.

Not in this file: the bridge from proof-based acceptance to tiling (`Tiles`).  Nothing here uses
Löb's theorem.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-! ### Specifications that leave the modifier free -/

/-- **T1a over a specification.**  If a specification is closed under replacing the modifier
and contains an agent of `S`, then no task property other than `univ` is preserved over it.
Contrapositive: a specification over which a task property is preserved constrains the
modifier. -/
theorem T1a_spec (S 𝒜 : Set Agent) (hS : TaskProperty S) (hnu : S ≠ Set.univ)
    (hcl : ∀ a ∈ 𝒜, ∀ m : Code, Agent.mk (Agent.task a) (Agent.ev a) m ∈ 𝒜)
    (hne : ∃ a ∈ 𝒜, a ∈ S) : ¬ Preserved Env.id 𝒜 S := by
  intro hpres
  obtain ⟨b, hb𝒜, hb⟩ := hne
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 hnu
  let a₀ : Agent := Agent.mk (Agent.task b) (Agent.ev b) (Code.const (encode c))
  have ha₀ : a₀ ∈ S := (taskProperty_mk hS b _ _).2 hb
  have h1 : c ∈ traj Env.id a₀ 1 := by simp [traj, prop_const, a₀]
  exact hc (hpres a₀ (hcl b hb𝒜 _) ha₀ 1 c h1)

/-! ### Filtered agents exist -/

/-- For a computable generator and a partial computable decider, every task and evaluator can
be completed by a modifier into an agent filtered by `(g, D)`. -/
theorem exists_filtered_agent (g : ℕ → Agent) (hg : Computable g) (D : Decider)
    (hD : Partrec₂ fun a k => D a (g k)) (t e : Code) :
    ∃ m : Code, FilteredBy g D (Agent.mk t e m) := by
  obtain ⟨m, hm⟩ := exists_filter_code g hg D hD
  refine ⟨m, ?_⟩
  unfold FilteredBy prop
  rw [show Agent.mod (Agent.mk t e m) = m from rfl, hm, ofNat_encode, Part.map_map]
  exact Part.map_id' (fun x => ofNat_encode x) _

/-! ### Class 1: modifier-blind deciders (partial form of T1-Σ) -/

/-- Modifier-blindness for a partial decider: the verdict (including divergence) reads only the
task and evaluator of both arguments. -/
def ModifierBlindP (D : Decider) : Prop :=
  ∀ a a' c c' : Agent, Agent.task a = Agent.task a' → Agent.ev a = Agent.ev a' →
    Agent.task c = Agent.task c' → Agent.ev c = Agent.ev c' → D a c = D a' c'

/-- For total deciders the two notions of modifier-blindness agree. -/
theorem modifierBlindP_toDecider (D : TotalDecider) :
    ModifierBlindP D.toDecider ↔ ModifierBlind D := by
  constructor
  · intro h a a' c c' h1 h2 h3 h4
    exact Part.some_inj.1 (h a a' c c' h1 h2 h3 h4)
  · intro h a a' c c' h1 h2 h3 h4
    show Part.some (D a c) = Part.some (D a' c')
    rw [h a a' c c' h1 h2 h3 h4]

/-- **T1-Σ for partial deciders.**  For a modifier-blind partial computable decider `D`, a task
property `S ≠ univ`, an agent `a ∈ S` and a candidate `c` that `D` accepts from `a`, there is a
search-unbounded agent `a₀ ∈ S`, filtered by `D`, whose trajectory under the identity
environment is outside `S` at step 2. -/
theorem T1SigmaP (S : Set Agent) (htask : TaskProperty S) (hnu : S ≠ Set.univ)
    (D : Decider) (hD : Partrec₂ D) (hblind : ModifierBlindP D)
    (a : Agent) (ha : a ∈ S) (c : Agent) (hc : true ∈ D a c) :
    ∃ a₀ ∈ S, ∃ g : ℕ → Agent, SearchUnbounded g ∧ FilteredBy g D a₀ ∧
      ∃ x ∈ traj Env.id a₀ 2, x ∉ S := by
  obtain ⟨c', hc'⟩ := (Set.ne_univ_iff_exists_notMem _).1 hnu
  let cs : Agent := Agent.mk (Agent.task c) (Agent.ev c) (Code.const (encode c'))
  let g := genFrom cs
  have hg : Computable g := genFrom_computable cs
  have hDg : Partrec₂ fun a k => D a (g k) :=
    hD.comp₂ Computable.fst.to₂ (hg.comp Computable.snd).to₂
  obtain ⟨m, hfilt⟩ := exists_filtered_agent g hg D hDg (Agent.task a) (Agent.ev a)
  let a₀ : Agent := Agent.mk (Agent.task a) (Agent.ev a) m
  have ha₀ : a₀ ∈ S := (taskProperty_mk htask a _ _).2 ha
  have hacc : true ∈ D a₀ (g 0) := by
    have e1 : D a₀ cs = D a cs := hblind _ _ _ _ rfl rfl rfl rfl
    have e2 : D a cs = D a c := hblind _ _ _ _ rfl rfl rfl rfl
    show true ∈ D a₀ cs
    rw [e1, e2]; exact hc
  have h1 : traj Env.id a₀ 1 = Part.some cs := by
    simp only [traj, Part.bind_some, succ_id]
    rw [show prop a₀ = filterSearch g D a₀ from hfilt, filterSearch_zero hacc]
    rfl
  have h2 : traj Env.id a₀ 2 = Part.some c' := by
    rw [traj_succ, h1, Part.bind_some, succ_id, prop_const]
  exact ⟨a₀, ha₀, g, genFrom_surjective cs, hfilt, c', by rw [h2]; exact Part.mem_some _, hc'⟩

/-! ### Class 2: total deciders (T1b for the partial type) -/

/-- A decider is total iff it is defined on every pair. -/
def Decider.Total (D : Decider) : Prop := ∀ a c, (D a c).Dom

/-- **T1b for total partial-computable deciders.**  A partial computable decider that happens
to be total is not both sound and complete for a nontrivial semantic task property. -/
theorem T1bP (S : Set Agent) (hsem : SemanticAgent S) (htask : TaskProperty S)
    (hnt : Nontrivial' S) (D : Decider) (hD : Partrec₂ D) (htot : D.Total) :
    ¬ (Sound D S ∧ Complete D S) := by
  let D' : TotalDecider := fun a c => (D a c).get (htot a c)
  have hD' : Computable₂ D' := by
    have : Partrec fun p : Agent × Agent => (Part.some (D' p.1 p.2) : Part Bool) :=
      hD.of_eq fun p => (Part.some_get (htot p.1 p.2)).symm
    exact this
  have heq : D'.toDecider = D := by
    funext a c
    exact Part.some_get (htot a c)
  have := T1b S hsem htask hnt D' hD'
  rwa [heq] at this

/-! ### The semantic sub-case -/

/-- A total decider is candidate-semantic iff its verdict depends only on the behavior of the
candidate (componentwise semantic equivalence). -/
def CandidateSemantic (D : TotalDecider) : Prop :=
  ∀ a c c' : Agent, Agent.Equiv c c' → D a c = D a c'

/-- A total computable candidate-semantic decider is constant in the candidate: from each agent
it accepts everything or nothing. -/
theorem semantic_decider_const (D : TotalDecider) (hD : Computable₂ D)
    (hsem : CandidateSemantic D) (a c c' : Agent) : D a c = D a c' := by
  have h := F6 (fun c => (cond (D a c) 1 0 : ℕ))
    (Computable.cond (hD.comp (Computable.const a) Computable.id) (Computable.const 1)
      (Computable.const 0))
    (fun c c' hc => by rw [hsem a c c' hc])
  have := h c c'
  cases h1 : D a c <;> cases h2 : D a c' <;> simp_all

/-- A total computable candidate-semantic decider that accepts anything is unsound for every
property other than `univ`. -/
theorem semantic_decider_unsound (S : Set Agent) (hnu : S ≠ Set.univ) (D : TotalDecider)
    (hD : Computable₂ D) (hsem : CandidateSemantic D) (a c : Agent) (hc : D a c = true) :
    ¬ Sound D.toDecider S := by
  intro hsound
  obtain ⟨c', hc'⟩ := (Set.ne_univ_iff_exists_notMem _).1 hnu
  have h : D a c' = true := by rw [← semantic_decider_const D hD hsem a c c']; exact hc
  exact hc' (hsound a c' (by rw [TotalDecider.toDecider, Part.mem_some_iff]; exact h.symm))

/-! ### The structural filter as a decider -/

/-- The structural filter in decider form: accept a candidate iff its task passes `G` and its
modifier has the shape `comp K _`.  It does not read the current agent. -/
def structDecider (G : Code → Bool) (K : Code) : TotalDecider :=
  fun _ c => G (Agent.task c) && isForm K (Agent.mod c)

theorem structDecider_computable (G : Code → Bool) (hG : Computable G) (K : Code) :
    Computable₂ (structDecider G K) := by
  have h1 : Computable fun p : Agent × Agent => G (Agent.task p.2) :=
    hG.comp (Computable.fst.comp Computable.snd)
  have h2 : Computable fun p : Agent × Agent => isForm K (Agent.mod p.2) :=
    isForm_computable.comp (Computable.const K)
      ((Computable.snd.comp Computable.snd).comp Computable.snd)
  exact (Primrec.and.to_comp).comp h1 h2

/-- The structural decider accepts exactly the agents with a passing task and the structural
modifier shape. -/
theorem structDecider_iff (G : Code → Bool) (K : Code) (a c : Agent) :
    structDecider G K a c = true ↔ G (Agent.task c) = true ∧ c ∈ Struct K := by
  show (G (Agent.task c) && isForm K (Agent.mod c)) = true ↔ _
  rw [Bool.and_eq_true]; rfl

/-- The structural decider is sound for the set it certifies. -/
theorem structDecider_sound (G : Code → Bool) (K : Code) :
    Sound (structDecider G K).toDecider {a | a ∈ Struct K ∧ G (Agent.task a) = true} := by
  intro a c h
  have h' : structDecider G K a c = true := (Part.mem_some_iff.1 h).symm
  exact ((structDecider_iff G K a c).1 h').symm

/-- If some task passes `G`, the structural decider is not modifier-blind. -/
theorem structDecider_not_modifierBlind (G : Code → Bool) (K : Code)
    (hG : ∃ t, G t = true) : ¬ ModifierBlind (structDecider G K) := by
  obtain ⟨t, ht⟩ := hG
  intro hblind
  let c₁ : Agent := Agent.mk t Code.zero (comp K Code.zero)
  let c₂ : Agent := Agent.mk t Code.zero Code.zero
  have h := hblind c₁ c₁ c₁ c₂ rfl rfl rfl rfl
  have h1 : structDecider G K c₁ c₁ = true := by
    show (G t && isForm K (comp K Code.zero)) = true
    rw [ht, isForm_comp]; simp
  have h2 : structDecider G K c₁ c₂ = false := by
    show (G t && isForm K Code.zero) = false
    rw [show isForm K Code.zero = false from rfl]; simp
  rw [h1, h2] at h
  exact Bool.noConfusion h

/-- **Structural filter in `(g, D)` form.**  If `K` is a structural checker for `G`, then from
any agent filtered by the structural decider (with any generator), every agent on the
trajectory after step 0 has a task passing `G` and a structural modifier. -/
theorem structDecider_traj {G : Code → Bool} {K : Code} (hK : ∀ n, eval K n = checkFn G K n)
    (g : ℕ → Agent) (a₀ : Agent) (hfilt : FilteredBy g (structDecider G K).toDecider a₀) :
    ∀ n, ∀ x ∈ traj Env.id a₀ (n + 1), G (Agent.task x) = true ∧ x ∈ Struct K := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [traj_succ, traj_zero, Part.bind_some, succ_id] at hx
    rw [show prop a₀ = filterSearch g (structDecider G K).toDecider a₀ from hfilt,
      filterSearch, Part.mem_map_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hacc := (Nat.mem_rfind.1 hk).1
    have h' : structDecider G K a₀ (g k) = true := (Part.mem_some_iff.1 hacc).symm
    exact (structDecider_iff G K a₀ (g k)).1 h'
  | succ n ih =>
    intro x hx
    rw [traj_succ, Part.mem_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [succ_id] at hxy
    exact prop_struct hK (ih y hy).2 hxy

/-- **The structural decider satisfies the hypothesis of `not_modifierBlind_of_preserving`.**
If `G` is sound for `S`, then `S` is preserved along the trajectory of every agent of `S`
filtered by the structural decider. -/
theorem structDecider_preserves {G : Code → Bool} {K : Code}
    (hK : ∀ n, eval K n = checkFn G K n) (S : Set Agent)
    (hGS : ∀ a : Agent, G (Agent.task a) = true → a ∈ S) :
    ∀ a₀ ∈ S, ∀ g, FilteredBy g (structDecider G K).toDecider a₀ →
      ∀ n, ∀ x ∈ traj Env.id a₀ n, x ∈ S := by
  intro a₀ ha₀ g hfilt n x hx
  cases n with
  | zero =>
    rw [traj_zero, Part.mem_some_iff] at hx
    rw [hx]; exact ha₀
  | succ n => exact hGS x (structDecider_traj hK g a₀ hfilt n x hx).1

/-! ### Proof-based deciders -/

section ProofBased

variable {L : Type} {𝓛 : Lang L} (F : ProvFrame 𝓛) (safe : Agent → L)

/-- **D22.** The proof-filtered decider for a frame and a map `safe` of agents to safety
sentences: accept a candidate iff its safety sentence is a theorem, and diverge otherwise.  It
never rejects. -/
def proofDecider : Decider :=
  fun _ c => Part.assert (F.thm (safe c)) fun _ => Part.some true

theorem mem_proofDecider (a c : Agent) : true ∈ proofDecider F safe a c ↔ F.thm (safe c) := by
  unfold proofDecider
  rw [Part.mem_assert_iff]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Part.mem_some _⟩⟩

/-- The proof-filtered decider never rejects. -/
theorem proofDecider_never_rejects (a c : Agent) : false ∉ proofDecider F safe a c := by
  unfold proofDecider
  rw [Part.mem_assert_iff]
  rintro ⟨_, h⟩
  exact Bool.noConfusion (Part.mem_some_iff.1 h)

/-- If theoremhood is recursively enumerable and `safe` is computable, the proof-filtered
decider is partial computable. -/
theorem proofDecider_partrec [Primcodable L] (hre : REPred F.thm) (hsafe : Computable safe) :
    Partrec₂ (proofDecider F safe) := by
  have h0 : Partrec fun l : L => Part.assert (F.thm l) fun _ => Part.some () := hre
  have h1 : Partrec fun p : Agent × Agent =>
      Part.assert (F.thm (safe p.2)) fun _ => Part.some () :=
    h0.comp (hsafe.comp Computable.snd)
  have h2 : Partrec fun p : Agent × Agent =>
      (Part.assert (F.thm (safe p.2)) fun _ => Part.some ()).map fun _ => true :=
    h1.map (Computable.const true).to₂
  refine h2.of_eq fun p => ?_
  show _ = Part.assert (F.thm (safe p.2)) fun _ => Part.some true
  by_cases h : F.thm (safe p.2)
  · simp [Part.assert_pos h]
  · simp [Part.assert_neg h]

/-- **A1 (safety soundness) gives soundness of the decider.** -/
theorem proofDecider_sound (S : Set Agent) (hA1 : ∀ c, F.thm (safe c) → c ∈ S) :
    Sound (proofDecider F safe) S :=
  fun a c h => hA1 c ((mem_proofDecider F safe a c).1 h)

/-- If some safety sentence is not a theorem, the proof-filtered decider is not total. -/
theorem proofDecider_not_total (h : ∃ c, ¬ F.thm (safe c)) : ¬ (proofDecider F safe).Total := by
  obtain ⟨c, hc⟩ := h
  intro htot
  have hd : (proofDecider F safe c c).Dom := htot c c
  unfold proofDecider at hd
  exact hc hd.1

end ProofBased

/-! ### Why modifier-blindness is two-sided -/

theorem mod_ofNat_zero : Agent.mod (ofNat Agent 0) = Code.zero := by
  have h : encode (Agent.mk Code.zero Code.zero Code.zero) = 0 := by decide
  have : ofNat Agent 0 = Agent.mk Code.zero Code.zero Code.zero := by
    rw [← h, ofNat_encode]
  rw [this]; rfl

theorem prop_of_mod_zero (y : Agent) (h : Agent.mod y = Code.zero) :
    prop y = Part.some (ofNat Agent 0) := by
  unfold prop; rw [h]
  show (Part.some 0).map (ofNat Agent) = _
  rw [Part.map_some]

/-- **Blindness to the candidate alone is not enough for T1-Σ.**  If the agent numbered `0`
(all three components `Code.zero`) lies in `S`, there is a total computable decider that never
reads the candidate at all, accepts from an agent of `S`, and keeps every filtered trajectory
from an agent of `S` inside `S`.  It reads the modifier of the *current* agent, so it is not
modifier-blind; the hypothesis of `T1Sigma` cannot be weakened to "ignores the candidate's
modifier". -/
theorem candidate_blind_preserving (S : Set Agent) (hz : ofNat Agent 0 ∈ S) :
    ∃ D : TotalDecider, Computable₂ D ∧ (∀ a c c', D a c = D a c') ∧
      (∃ a ∈ S, ∃ c, D a c = true) ∧
      ∀ a₀ ∈ S, ∀ g, FilteredBy g D.toDecider a₀ →
        ∀ n, ∀ x ∈ traj Env.id a₀ n, x ∈ S := by
  refine ⟨fun a _ => decide (Agent.mod a = Code.zero), ?_, fun _ _ _ => rfl,
    ⟨ofNat Agent 0, hz, ofNat Agent 0, decide_eq_true mod_ofNat_zero⟩, ?_⟩
  · exact (Primrec.eq.decide.to_comp).comp₂
      ((Computable.snd.comp Computable.snd).comp Computable.fst).to₂ (Computable.const _).to₂
  · intro a₀ ha₀ g hfilt n
    have key : ∀ n, ∀ x ∈ traj Env.id a₀ n, x = a₀ ∨ x = ofNat Agent 0 := by
      intro n
      induction n with
      | zero => intro x hx; left; rw [traj_zero, Part.mem_some_iff] at hx; exact hx
      | succ n ih =>
        intro x hx
        rw [traj_succ, Part.mem_bind_iff] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        rw [succ_id] at hxy
        right
        rcases ih y hy with rfl | rfl
        · have hxy' := hxy
          rw [hfilt, filterSearch, Part.mem_map_iff] at hxy'
          obtain ⟨k, hk, _⟩ := hxy'
          have hacc := (Nat.mem_rfind.1 hk).1
          have hm : Agent.mod y = Code.zero := by
            have : true = decide (Agent.mod y = Code.zero) := Part.mem_some_iff.1 hacc
            exact of_decide_eq_true this.symm
          rw [prop_of_mod_zero y hm, Part.mem_some_iff] at hxy; exact hxy
        · rw [prop_of_mod_zero _ mod_ofNat_zero, Part.mem_some_iff] at hxy; exact hxy
    intro x hx
    rcases key n x hx with rfl | rfl
    · exact ha₀
    · exact hz

/-! ### The classification -/

/-- **Exhaustive classification of deciders.**  Let `S` be a nontrivial semantic task property
and `D` a partial computable decider that accepts some candidate from some agent of `S`.  Then
exactly one of three cases holds, each with its consequence:

1. `D` is modifier-blind, and some search-unbounded agent of `S` filtered by `D` has a
   trajectory outside `S` at step 2;
2. `D` is not modifier-blind and total, and is not both sound and complete for `S`;
3. `D` is not modifier-blind and not total. -/
theorem decider_classification (S : Set Agent) (hsem : SemanticAgent S) (htask : TaskProperty S)
    (hnt : Nontrivial' S) (D : Decider) (hD : Partrec₂ D)
    (a : Agent) (ha : a ∈ S) (c : Agent) (hc : true ∈ D a c) :
    (ModifierBlindP D ∧ ∃ a₀ ∈ S, ∃ g : ℕ → Agent, SearchUnbounded g ∧ FilteredBy g D a₀ ∧
        ∃ x ∈ traj Env.id a₀ 2, x ∉ S) ∨
    (¬ ModifierBlindP D ∧ D.Total ∧ ¬ (Sound D S ∧ Complete D S)) ∨
    (¬ ModifierBlindP D ∧ ¬ D.Total) := by
  by_cases hb : ModifierBlindP D
  · exact Or.inl ⟨hb, T1SigmaP S htask hnt.2 D hD hb a ha c hc⟩
  · by_cases ht : D.Total
    · exact Or.inr (Or.inl ⟨hb, ht, T1bP S hsem htask hnt D hD ht⟩)
    · exact Or.inr (Or.inr ⟨hb, ht⟩)

/-- **What every preserving decider pays.**  A partial computable decider that accepts
something from a safe agent and keeps every search-unbounded filtered trajectory inside a
nontrivial semantic task property `S` is not modifier-blind, and is not at once total, sound
and complete for `S`. -/
theorem preserving_decider_price (S : Set Agent) (hsem : SemanticAgent S)
    (htask : TaskProperty S) (hnt : Nontrivial' S) (D : Decider) (hD : Partrec₂ D)
    (hpres : ∀ a₀ ∈ S, ∀ g, SearchUnbounded g → FilteredBy g D a₀ →
      ∀ n, ∀ x ∈ traj Env.id a₀ n, x ∈ S)
    (a : Agent) (ha : a ∈ S) (c : Agent) (hc : true ∈ D a c) :
    ¬ ModifierBlindP D ∧ ¬ (D.Total ∧ Sound D S ∧ Complete D S) := by
  refine ⟨fun hb => ?_, fun ⟨ht, hs⟩ => T1bP S hsem htask hnt D hD ht hs⟩
  obtain ⟨a₀, ha₀, g, hg, hfilt, x, hx, hxS⟩ := T1SigmaP S htask hnt.2 D hD hb a ha c hc
  exact hxS (hpres a₀ ha₀ g hg hfilt 2 x hx)

end RSI
