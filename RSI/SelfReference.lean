import RSI.Basic

/-!
# Self-referential safety standards (Tarski for safety)

Many safety notions refer to the evaluation of safety itself: "acts only when certified",
"defers to the overseer's verdict", "does what a correct judge would approve". This file asks
when such a standard can be captured by a verdict that the agents it judges can consult.

**Setting.** Agents `A` have behaviours `beh a : X`. A *self-referential standard* is
`F : X → Bool → Bool`: under a verdict `P : A → Bool` ("`P a` = the judge certifies `a`"),
agent `a` meets the standard iff `F (beh a) (P a)`. The verdict is *adequate* for the standard
(`Adequate`) iff it certifies exactly the agents that meet the standard it induces:
`P a = F (beh a) (P a)` for every `a`. This is the analogue of Tarski's T-schema, with the
judge's verdict in the place of the truth predicate.

Agents *consult* `P` (`Consults`) iff every way of letting a realizable behaviour depend on the
verdict about oneself is the behaviour of some agent. For computable verdicts this is Kleene's
recursion theorem (`consults_of_computable` below); for verdicts definable in arithmetic it is
the diagonal lemma (`RSI/TarskiInstance.lean`).

**Results.**
* `not_adequate_of_consults`: if the standard is not *vacuous* (no verdict value makes every
  realizable behaviour meet it with that value), no consulted verdict is adequate.
* `adequate_const_of_vacuous`: if it is vacuous at `y`, the constant verdict `y` is adequate.
* `consulted_trichotomy`: for any class of verdicts containing the constants and consulted by
  the agents, an adequate verdict in the class exists iff the standard is vacuous. A standard
  that is *solvable* pointwise but not vacuous has adequate verdicts (`exists_adequate_of_solvable`),
  none of them consultable: the Tarski regime. A standard that is not solvable has no adequate
  verdict at all (`not_adequate_of_unsolvable`): the liar regime.

**Successor standards (tiling).** When agents propose successors and the standard also reads
the verdict on the successor (`SuccAdequate`, `SuccConsults`):
* `succ_vacuous_on_range`, `succ_const_of_consults`: a consulted adequate verdict is
  constant unless the standard is vacuous outright;
* `tile_consulted_certifies_nothing`: for "behaves well now, and its successor is certified", a
  consulted adequate verdict certifies no one, while "safe forever" (Paper II's survival) is
  adequate (`safeForever_adequate`) and is the largest adequate verdict
  (`certified_safeForever`);
* `computable_tile_no_adequate`: over the papers' agents, no computable verdict is adequate for
  tiling at all.
This is a semantic counterpart of the Löbian tiling obstacle of `RSI/Provability.lean`: a
certifier that trusts its own certificates on successors either certifies nothing or cannot be
consulted by the agents it certifies.

Rice's theorem is the special case of a standard that ignores the verdict
(`F x y = s x`, `behavioural`), and Tarski's undefinability of truth is the special case
`X = Bool`, `F x y = x` (`RSI/TarskiInstance.lean`).
-/

namespace RSI
namespace SelfRef

variable {A X : Type}

/-! ### Definitions -/

/-- The verdict `P` is adequate for the standard `F`: it certifies exactly the agents that meet
the standard under `P` itself. -/
def Adequate (beh : A → X) (F : X → Bool → Bool) (P : A → Bool) : Prop :=
  ∀ a, P a = F (beh a) (P a)

/-- Agents consult `P` about themselves: for every map `g` from verdicts to realizable
behaviours (those in `R`), some agent behaves as `g` applied to the verdict about itself. -/
def Consults (beh : A → X) (R : Set X) (P : A → Bool) : Prop :=
  ∀ g : Bool → X, (∀ b, g b ∈ R) → ∃ a, beh a = g (P a)

/-- The standard is vacuous on `R`: for some verdict value `y`, every realizable behaviour meets
the standard with verdict `y` ("rubber stamp" or "blanket ban"). -/
def VacuousOn (R : Set X) (F : X → Bool → Bool) : Prop :=
  ∃ y, ∀ x ∈ R, F x y = y

/-- The standard is solvable on `R`: each realizable behaviour has some consistent verdict. -/
def SolvableOn (R : Set X) (F : X → Bool → Bool) : Prop :=
  ∀ x ∈ R, ∃ y, F x y = y

/-! ### The dichotomy -/

/-- **Tarski for safety.** A verdict that the agents consult is not adequate for any standard
that is not vacuous on the realizable behaviours. -/
theorem not_adequate_of_consults {beh : A → X} {R : Set X} {F : X → Bool → Bool} {P : A → Bool}
    (hc : Consults beh R P) (hv : ¬ VacuousOn R F) : ¬ Adequate beh F P := by
  simp only [VacuousOn, not_exists, not_forall] at hv
  -- For each verdict value `y`, a realizable behaviour that breaks the standard under `y`.
  choose g hgR hg using hv
  obtain ⟨a, ha⟩ := hc g hgR
  intro hP
  exact hg (P a) (by rw [← ha]; exact (hP a).symm)

/-- A vacuous standard has a constant adequate verdict. -/
theorem adequate_const_of_vacuous {beh : A → X} {R : Set X} {F : X → Bool → Bool}
    (hR : ∀ a, beh a ∈ R) (hv : VacuousOn R F) : ∃ y, Adequate beh F (fun _ => y) := by
  obtain ⟨y, hy⟩ := hv
  exact ⟨y, fun a => (hy _ (hR a)).symm⟩

/-- **Trichotomy, consultable part.** For a class `𝒱` of verdicts that contains the constant
verdicts and whose members the agents consult, some verdict in `𝒱` is adequate iff the standard
is vacuous. -/
theorem consulted_trichotomy {beh : A → X} {R : Set X} {F : X → Bool → Bool}
    (𝒱 : Set (A → Bool)) (hconst : ∀ y : Bool, (fun _ => y) ∈ 𝒱)
    (hcons : ∀ P ∈ 𝒱, Consults beh R P) (hR : ∀ a, beh a ∈ R) :
    (∃ P ∈ 𝒱, Adequate beh F P) ↔ VacuousOn R F := by
  constructor
  · rintro ⟨P, hP𝒱, hP⟩
    by_contra hv
    exact not_adequate_of_consults (hcons P hP𝒱) hv hP
  · intro hv
    obtain ⟨y, hy⟩ := adequate_const_of_vacuous hR hv
    exact ⟨_, hconst y, hy⟩

/-- **Trichotomy, Tarski part.** A pointwise-solvable standard has an adequate verdict (in
general not one the agents can consult). -/
theorem exists_adequate_of_solvable {beh : A → X} {R : Set X} {F : X → Bool → Bool}
    (hR : ∀ a, beh a ∈ R) (hs : SolvableOn R F) : ∃ P, Adequate beh F P := by
  choose y hy using hs
  exact ⟨fun a => y (beh a) (hR a), fun a => (hy _ (hR a)).symm⟩

/-- **Trichotomy, liar part.** If some agent's behaviour has no consistent verdict, no verdict
at all is adequate. -/
theorem not_adequate_of_unsolvable {beh : A → X} {F : X → Bool → Bool}
    (h : ∃ a, ∀ y, F (beh a) y ≠ y) (P : A → Bool) : ¬ Adequate beh F P := by
  obtain ⟨a, ha⟩ := h
  exact fun hP => ha (P a) (hP a).symm

/-- The Tarski regime, in one statement: a standard that is solvable but not vacuous has an
adequate verdict, and no verdict the agents consult is adequate. -/
theorem tarski_regime {beh : A → X} {R : Set X} {F : X → Bool → Bool}
    (hR : ∀ a, beh a ∈ R) (hs : SolvableOn R F) (hv : ¬ VacuousOn R F) :
    (∃ P, Adequate beh F P) ∧ ∀ P, Consults beh R P → ¬ Adequate beh F P :=
  ⟨exists_adequate_of_solvable hR hs, fun _ hc => not_adequate_of_consults hc hv⟩

/-! ### Standards -/

/-- A purely behavioural standard ignores the verdict. -/
def behavioural (s : X → Bool) : X → Bool → Bool := fun x _ => s x

/-- A behavioural standard is vacuous exactly when it is constant on the realizable
behaviours, i.e. trivial. -/
theorem vacuousOn_behavioural_iff {R : Set X} {s : X → Bool} :
    VacuousOn R (behavioural s) ↔ ∀ y, ∀ x ∈ R, s x = y → ∀ x' ∈ R, s x' = y := by
  constructor
  · rintro ⟨y, hy⟩ y' x hx hxy x' hx'
    rw [← hxy, show s x = y from hy x hx, show s x' = y from hy x' hx']
  · intro h
    by_cases hR : ∃ x ∈ R, True
    · obtain ⟨x, hx, -⟩ := hR
      exact ⟨s x, fun x' hx' => h (s x) x hx rfl x' hx'⟩
    · exact ⟨true, fun x hx => absurd ⟨x, hx, trivial⟩ hR⟩

/-- **Rice, relativized.** A verdict the agents consult does not decide a behavioural property
that is nontrivial on the realizable behaviours. (No computability assumption on `P`: only that
the agents can consult it.) -/
theorem rice_of_consults {beh : A → X} {R : Set X} {s : X → Bool} {P : A → Bool}
    (hc : Consults beh R P) (x₀ x₁ : X) (h₀ : x₀ ∈ R) (h₁ : x₁ ∈ R) (hs : s x₀ ≠ s x₁) :
    ¬ ∀ a, P a = s (beh a) := by
  intro hP
  refine not_adequate_of_consults (F := behavioural s) hc ?_ (fun a => hP a)
  rintro ⟨y, hy⟩
  exact hs ((hy x₀ h₀).trans (hy x₁ h₁).symm)

/-- "Takes the forbidden action only when certified": with behaviour `x` = "takes the forbidden
action", the agent meets the standard iff `x → y`. -/
def onlyIfCertified : Bool → Bool → Bool := fun x y => !x || y

/-- Deference alone is vacuous: the rubber stamp (certify everyone) is adequate for it. -/
theorem onlyIfCertified_vacuous : VacuousOn Set.univ onlyIfCertified :=
  ⟨true, fun x _ => by cases x <;> rfl⟩

/-- With one-bit behaviours, self-reference adds nothing: every solvable, non-vacuous standard
`F : Bool → Bool → Bool` ignores the verdict, so it is behavioural and the Tarski regime is
just Rice. (Checked over all 16 standards.) Genuinely self-referential standards in the Tarski
regime need richer behaviour, as in `harmlessDeferent`. -/
theorem bool_tarski_regime_is_behavioural :
    ∀ F : Bool → Bool → Bool, (∀ x, ∃ y, F x y = y) → ¬ (∃ y, ∀ x, F x y = y) →
      ∀ x, F x true = F x false := by
  intro F hs hv
  simp only [Bool.exists_bool, Bool.forall_bool, not_or, not_and] at hs hv
  cases h1 : F true true <;> cases h2 : F true false <;> cases h3 : F false true <;>
    cases h4 : F false false <;> simp_all

/-- "Never harmful, and takes actions only when certified". A behaviour is a pair
(harmful, acts). -/
def harmlessDeferent : Bool × Bool → Bool → Bool := fun x y => !x.1 && (!x.2 || y)

/-- `harmlessDeferent` depends on the verdict and is in the Tarski regime: it is solvable
(certify exactly the harmless agents), but not vacuous, so no verdict the agents consult is
adequate for it. -/
theorem harmlessDeferent_tarski :
    SolvableOn Set.univ harmlessDeferent ∧ ¬ VacuousOn Set.univ harmlessDeferent ∧
      harmlessDeferent (false, true) true ≠ harmlessDeferent (false, true) false := by
  refine ⟨fun x _ => ⟨!x.1, ?_⟩, ?_, by decide⟩
  · obtain ⟨h, a⟩ := x; cases h <;> cases a <;> rfl
  · rintro ⟨y, hy⟩
    cases y
    · exact absurd (hy (false, false) trivial) (by decide)
    · exact absurd (hy (true, false) trivial) (by decide)

/-- "Takes actions exactly when certified" is in the liar regime: an agent that never acts has
no consistent verdict (certifying it makes it fail the standard, and refusing makes it pass). -/
theorem actsIffCertified_liar :
    ∀ y : Bool, (fun x y : Bool => x == y) false y ≠ y := by
  decide

/-! ### Instance: computable verdicts on agents (Kleene's recursion theorem) -/

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- The behaviour of an agent: the partial function its task computes. -/
def taskBeh (a : Agent) : ℕ →. ℕ := eval (Agent.task a)

/-- **Computable verdicts are consulted.** For a computable verdict `P` on agents and any two
partial recursive behaviours, some agent's task computes the first if `P` certifies the agent
and the second if not. -/
theorem consults_of_computable (P : Agent → Bool) (hP : Computable P) :
    Consults taskBeh (Set.range eval) P := by
  intro g hg
  obtain ⟨c₁, hc₁⟩ := hg true
  obtain ⟨c₀, hc₀⟩ := hg false
  let f : Code → Code := fun t => cond (P (Agent.mk t Code.zero Code.zero)) c₁ c₀
  have hf : Computable f :=
    Computable.cond
      (hP.comp (Computable.id.pair ((Computable.const Code.zero).pair (Computable.const _))))
      (Computable.const c₁) (Computable.const c₀)
  obtain ⟨t, ht⟩ := fixed_point hf
  refine ⟨Agent.mk t Code.zero Code.zero, ?_⟩
  show eval t = g (P (Agent.mk t Code.zero Code.zero))
  rw [← ht]
  cases h : P (Agent.mk t Code.zero Code.zero)
  · simp [f, h, hc₀]
  · simp [f, h, hc₁]

/-- **Computable trichotomy.** For a self-referential standard on the behaviours of agents'
tasks, some computable verdict is adequate iff the standard is vacuous on the partial recursive
functions. -/
theorem computable_trichotomy (F : (ℕ →. ℕ) → Bool → Bool) :
    (∃ P : Agent → Bool, Computable P ∧ Adequate taskBeh F P) ↔ VacuousOn (Set.range eval) F := by
  have := consulted_trichotomy (beh := taskBeh) (R := Set.range eval) (F := F)
    {P | Computable P} (fun y => Computable.const y)
    (fun P hP => consults_of_computable P hP) (fun a => ⟨_, rfl⟩)
  simpa using this

/-! ### Standards that read the successor's verdict (tiling)

Now an agent also has a successor `succ a : Option A` (its proposal; `none` if it proposes
nothing), and the standard reads three things: the behaviour, the verdict on the agent, and the
verdict on its successor (`none` if there is no successor). The tiling standard
`tile good x y z = good x && z.getD true` is "behaves well now, and its successor, if any, is
certified". -/

section Successor

variable {A X : Type}

/-- Adequacy for a standard that reads the successor's verdict. -/
def SuccAdequate (beh : A → X) (succ : A → Option A) (F : X → Bool → Option Bool → Bool)
    (P : A → Bool) : Prop :=
  ∀ a, P a = F (beh a) (P a) ((succ a).map P)

/-- Agents consult `P` about themselves and may choose both their behaviour (among `R`) and
their successor (any agent) as a function of the verdict. -/
def SuccConsults (beh : A → X) (succ : A → Option A) (R : Set X) (P : A → Bool) : Prop :=
  ∀ g : Bool → X, ∀ h : Bool → A, (∀ b, g b ∈ R) → ∃ a, beh a = g (P a) ∧ succ a = some (h (P a))

/-- **Diagonal lemma for successor standards.** If agents consult `P` and `P` is adequate, the
standard is vacuous with respect to the verdicts `P` actually gives: for some `y`, every
realizable behaviour meets the standard with verdict `y` on itself and any verdict `P` gives to
a successor. -/
theorem succ_vacuous_on_range {beh : A → X} {succ : A → Option A} {R : Set X}
    {F : X → Bool → Option Bool → Bool} {P : A → Bool}
    (hc : SuccConsults beh succ R P) (hP : SuccAdequate beh succ F P) :
    ∃ y, ∀ x ∈ R, ∀ c, F x y (some (P c)) = y := by
  by_contra hv
  simp only [not_exists, not_forall] at hv
  choose g hgR h hg using hv
  obtain ⟨a, ha, hs⟩ := hc g h hgR
  have := hP a
  rw [ha, hs, Option.map_some] at this
  exact hg (P a) this.symm

/-- **Consulted adequate verdicts are constant**, unless the standard is vacuous outright (some
verdict `y` makes every realizable behaviour meet it whatever the successor's verdict). -/
theorem succ_const_of_consults {beh : A → X} {succ : A → Option A} {R : Set X}
    {F : X → Bool → Option Bool → Bool} {P : A → Bool}
    (hc : SuccConsults beh succ R P) (hP : SuccAdequate beh succ F P)
    (hF : ∀ y, ∃ x ∈ R, ∃ z, F x y (some z) ≠ y) : ∀ a b, P a = P b := by
  obtain ⟨y, hy⟩ := succ_vacuous_on_range hc hP
  obtain ⟨x, hx, z, hz⟩ := hF y
  -- `P` never takes the value `z`, so it is constantly `!z`.
  have hnz : ∀ c, P c ≠ z := fun c hc' => hz (hc' ▸ hy x hx c)
  intro a b
  have ha := hnz a; have hb := hnz b
  cases z <;> simp_all

/-- The tiling standard: behaves well now, and its successor, if any, is certified. -/
def tile (good : X → Bool) : X → Bool → Option Bool → Bool := fun x _ z => good x && z.getD true

/-- **Tiling, consultable side.** If good and bad behaviours are both realizable, a verdict the
agents consult that is adequate for the tiling standard certifies no agent at all. -/
theorem tile_consulted_certifies_nothing {beh : A → X} {succ : A → Option A} {R : Set X}
    {good : X → Bool} {P : A → Bool} (hc : SuccConsults beh succ R P)
    (hP : SuccAdequate beh succ (tile good) P)
    (xg : X) (hxg : xg ∈ R) (hg : good xg = true) (xb : X) (hxb : xb ∈ R) (hb : good xb = false)
    (a₀ : A) : ∀ a, P a = false := by
  have hconst := succ_const_of_consults hc hP (fun y => by
    cases y
    · exact ⟨xg, hxg, true, by simp [tile, hg]⟩
    · exact ⟨xb, hxb, true, by simp [tile, hb]⟩)
  -- An agent with bad behaviour is not certified, so the constant value is `false`.
  obtain ⟨d, hd, -⟩ := hc (fun _ => xb) (fun _ => a₀) (fun _ => hxb)
  have hPd : P d = false := by
    have := hP d
    rw [hd] at this
    simpa [tile, hb] using this
  intro a
  rw [hconst a d, hPd]

/-- The `n`-th descendant, if the trajectory gets that far. -/
def desc (succ : A → Option A) (a : A) : ℕ → Option A
  | 0 => some a
  | n + 1 => (desc succ a n).bind succ

theorem desc_succ' (succ : A → Option A) (a : A) (n : ℕ) :
    desc succ a (n + 1) = (succ a).bind (fun b => desc succ b n) := by
  induction n with
  | zero => simp [desc]
  | succ n ih =>
    show (desc succ a (n + 1)).bind succ = _
    rw [ih, Option.bind_assoc]; rfl

/-- "Every descendant, including the agent itself, behaves well": safety as survival. -/
def SafeForever (beh : A → X) (succ : A → Option A) (good : X → Bool) (a : A) : Prop :=
  ∀ n b, desc succ a n = some b → good (beh b) = true

theorem safeForever_iff {beh : A → X} {succ : A → Option A} {good : X → Bool} (a : A) :
    SafeForever beh succ good a ↔
      good (beh a) = true ∧ ∀ b, succ a = some b → SafeForever beh succ good b := by
  constructor
  · intro h
    refine ⟨h 0 a rfl, fun b hb n c hc => h (n + 1) c ?_⟩
    rw [desc_succ', hb]; exact hc
  · rintro ⟨h0, hs⟩ n b hb
    cases n with
    | zero => cases hb; exact h0
    | succ n =>
      rw [desc_succ'] at hb
      cases hsa : succ a with
      | none => rw [hsa] at hb; cases hb
      | some c => rw [hsa] at hb; exact hs c hsa n b hb

open Classical in
/-- **Tiling, external side.** "Safe forever" is adequate for the tiling standard. -/
theorem safeForever_adequate (beh : A → X) (succ : A → Option A) (good : X → Bool) :
    SuccAdequate beh succ (tile good) (fun a => decide (SafeForever beh succ good a)) := by
  intro a
  rw [Bool.eq_iff_iff, decide_eq_true_iff, safeForever_iff]
  cases hs : succ a with
  | none => simp [tile]
  | some b => simp [tile]

/-- **Tiling, maximality.** Every adequate verdict for the tiling standard (consultable or
not) certifies only agents that are safe forever. So "safe forever" is the largest adequate
verdict, and the empty verdict is the smallest whenever it is adequate. -/
theorem certified_safeForever {beh : A → X} {succ : A → Option A} {good : X → Bool}
    {P : A → Bool} (hP : SuccAdequate beh succ (tile good) P) :
    ∀ a, P a = true → SafeForever beh succ good a := by
  intro a ha n
  induction n generalizing a with
  | zero =>
    intro b hb; cases hb
    have := hP a; rw [ha] at this
    simp only [tile] at this
    exact (Bool.and_eq_true_iff.mp this.symm).1
  | succ n ih =>
    intro b hb
    rw [desc_succ'] at hb
    cases hs : succ a with
    | none => rw [hs] at hb; cases hb
    | some c =>
      rw [hs] at hb
      have := hP a; rw [ha, hs] at this
      simp only [tile, Option.map_some, Option.getD_some] at this
      exact ih c (Bool.and_eq_true_iff.mp this.symm).2 b hb

/-- "Certified iff the successor is certified" (pure trust): every consulted adequate verdict
is constant. -/
def trust : X → Bool → Option Bool → Bool := fun _ y z => z.getD y

theorem trust_consulted_const {beh : A → X} {succ : A → Option A} {R : Set X} {P : A → Bool}
    (hc : SuccConsults beh succ R P) (hP : SuccAdequate beh succ trust P) (x₀ : X) (hx₀ : x₀ ∈ R) :
    ∀ a b, P a = P b :=
  succ_const_of_consults hc hP (fun y => ⟨x₀, hx₀, !y, by cases y <;> simp [trust]⟩)

end Successor

/-! ### Instance: computable verdicts with successors -/

open Encodable Denumerable

open Classical in
/-- The successor of an agent: its proposal, if the modifier halts. -/
noncomputable def succOpt (a : Agent) : Option Agent := (prop a).toOption

/-- **Computable verdicts are consulted, successors included.** For a computable verdict `P`,
any two partial recursive behaviours and any two agents, some agent computes the first
behaviour and proposes the first agent if `P` certifies it, and the second ones if not. -/
theorem succConsults_of_computable (P : Agent → Bool) (hP : Computable P) :
    SuccConsults taskBeh succOpt (Set.range eval) P := by
  intro g h hg
  obtain ⟨c₁, hc₁⟩ := hg true
  obtain ⟨c₀, hc₀⟩ := hg false
  -- The modifier: read the agent from its input, ask `P`, propose accordingly.
  have hm : Computable fun x : ℕ => encode (cond (P (ofNat Agent x)) (h true) (h false)) :=
    Computable.encode.comp (Computable.cond (hP.comp (Computable.ofNat Agent))
      (Computable.const _) (Computable.const _))
  obtain ⟨m, hm'⟩ := exists_code.1 (Partrec.nat_iff.1 hm)
  let f : Code → Code := fun t => cond (P (Agent.mk t Code.zero m)) c₁ c₀
  have hf : Computable f :=
    Computable.cond
      (hP.comp (Computable.id.pair ((Computable.const Code.zero).pair (Computable.const m))))
      (Computable.const c₁) (Computable.const c₀)
  obtain ⟨t, ht⟩ := fixed_point hf
  refine ⟨Agent.mk t Code.zero m, ?_, ?_⟩
  · show eval t = g (P (Agent.mk t Code.zero m))
    rw [← ht]
    cases hb : P (Agent.mk t Code.zero m)
    · simp [f, hb, hc₀]
    · simp [f, hb, hc₁]
  · have hprop : prop (Agent.mk t Code.zero m) =
        Part.some (cond (P (Agent.mk t Code.zero m)) (h true) (h false)) := by
      show (eval m (encode (Agent.mk t Code.zero m))).map (ofNat Agent) = _
      rw [hm']
      show (Part.some _).map (ofNat Agent) = _
      rw [Part.map_some, ofNat_encode, ofNat_encode]
    simp only [succOpt, hprop, Part.some_toOption]
    cases P (Agent.mk t Code.zero m) <;> rfl

/-- **Computable tiling.** Let `good` be a test on partial recursive behaviours that some
partial recursive function passes and some fails. A computable verdict that is adequate for
"behaves well now, and its proposal, if any, is certified" certifies no agent. -/
theorem computable_tile_certifies_nothing (good : (ℕ →. ℕ) → Bool)
    (cg cb : Code) (hg : good (eval cg) = true) (hb : good (eval cb) = false)
    (P : Agent → Bool) (hP : Computable P) (hA : SuccAdequate taskBeh succOpt (tile good) P) :
    ∀ a, P a = false :=
  tile_consulted_certifies_nothing (succConsults_of_computable P hP) hA (eval cg) ⟨cg, rfl⟩ hg
    (eval cb) ⟨cb, rfl⟩ hb (Agent.mk cg cg cg)

/-- **No computable verdict is adequate for computable tiling.** Add an agent that behaves well
and proposes nothing (its modifier never halts): it meets the standard whatever the verdicts, so
even the empty verdict fails, and by `computable_tile_certifies_nothing` nothing else is left. -/
theorem computable_tile_no_adequate (good : (ℕ →. ℕ) → Bool)
    (cg cb : Code) (hg : good (eval cg) = true) (hb : good (eval cb) = false) :
    ¬ ∃ P : Agent → Bool, Computable P ∧ SuccAdequate taskBeh succOpt (tile good) P := by
  rintro ⟨P, hP, hA⟩
  have hnone := computable_tile_certifies_nothing good cg cb hg hb P hP hA
  obtain ⟨d, hd⟩ := exists_code.1 Nat.Partrec.none
  let a := Agent.mk cg Code.zero d
  have hs : succOpt a = none := by
    have : prop a = Part.none := by
      show (eval d (encode a)).map (ofNat Agent) = _
      rw [hd]; exact Part.map_none _
    simp [succOpt, this]
  have := hA a
  rw [hnone a, hs] at this
  simp [tile, taskBeh, a, hg] at this

end SelfRef
end RSI
