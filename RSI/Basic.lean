import Mathlib.Computability.Halting

/-!
# Core definitions (D1–D15, F1–F3, L1)

Agents, the proposal map, environments, trajectories, admissible sets and filtered agents, all
over Mathlib's Gödel numbering of the partial recursive functions `Nat.Partrec.Code`.

## Design notes (recorded for the Lean-mapping section of the definitions document)

* `Agent` is `Code × Code × Code`, not a structure.  The product carries `Denumerable`,
  `Primcodable` and decidable equality for free; the three projections `task`, `ev`, `mod` are
  definitions.  Nothing in the development depends on the representation.
* Because `Agent` is denumerable, decoding a natural number as an agent always succeeds, so
  `prop` has no decoding failure: it diverges exactly when the modifier diverges.
* Environments are partial: `H a c` may diverge, which is how an external mechanism *blocks*
  a proposal rather than replacing it.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-! ### D1–D4: codes, evaluation, semantic equivalence -/

/-- **D2.** Semantic equivalence of codes. -/
def CodeEquiv (c d : Code) : Prop := eval c = eval d

/-- **D3.** A set of codes is semantic iff it is closed under semantic equivalence. -/
def SemanticCode (P : Set Code) : Prop := ∀ c d, CodeEquiv c d → (c ∈ P ↔ d ∈ P)

/-- **D3.** Nontrivial: neither empty nor everything. -/
def Nontrivial' {α : Type} (P : Set α) : Prop := P ≠ ∅ ∧ P ≠ Set.univ

/-- **F1 (Rice).**  A decidable semantic set of codes is trivial.  This is Mathlib's
`ComputablePred.rice₂` restated with our definitions. -/
theorem rice_codes (P : Set Code) (hP : SemanticCode P) (hdec : ComputablePred (· ∈ P)) :
    ¬ Nontrivial' P := by
  intro ⟨hne, hnu⟩
  rcases (ComputablePred.rice₂ P (fun c d h => hP c d h)).1 hdec with h | h
  · exact hne h
  · exact hnu h

/-- **D5.** Total codes. -/
def Tot : Set Code := {c | ∀ x, (eval c x).Dom}

/-! ### D6: agents -/

/-- **D6.** An agent is a triple of codes: task program, evaluator, modifier. -/
abbrev Agent : Type := Code × Code × Code

namespace Agent

/-- The task program: the behavior the outside world sees. -/
def task (a : Agent) : Code := a.1
/-- The evaluator: the agent's own scoring of candidates. -/
def ev (a : Agent) : Code := a.2.1
/-- The modifier: the program that produces the proposed successor. -/
def mod (a : Agent) : Code := a.2.2
/-- Build an agent from its three components. -/
def mk (t e m : Code) : Agent := (t, e, m)

@[simp] theorem task_mk (t e m : Code) : task (mk t e m) = t := rfl
@[simp] theorem ev_mk (t e m : Code) : ev (mk t e m) = e := rfl
@[simp] theorem mod_mk (t e m : Code) : mod (mk t e m) = m := rfl

theorem ext_iff (a b : Agent) : a = b ↔ task a = task b ∧ ev a = ev b ∧ mod a = mod b := by
  rcases a with ⟨t, e, m⟩; rcases b with ⟨t', e', m'⟩
  simp [task, ev, mod]

/-- **D6.** Semantic equivalence of agents is componentwise. -/
def Equiv (a b : Agent) : Prop :=
  CodeEquiv (task a) (task b) ∧ CodeEquiv (ev a) (ev b) ∧ CodeEquiv (mod a) (mod b)

end Agent

/-! ### D7: the proposal map -/

/-- **D7.** The modifier applied to the agent's own code.  Diverges iff the modifier does. -/
def prop (a : Agent) : Part Agent :=
  (eval (Agent.mod a) (encode a)).map (ofNat Agent)

/-- A modifier that is a constant code proposes that constant.  Used by T1a and T1-Σ. -/
theorem prop_const (t e : Code) (c : Agent) :
    prop (Agent.mk t e (Code.const (encode c))) = Part.some c := by
  show (eval (Code.const (encode c)) _).map (ofNat Agent) = _
  rw [eval_const, Part.map_some, ofNat_encode]

/-! ### D8–D9: environments, successor map, trajectories -/

/-- **D8.** An environment: given the current agent and a proposal, the installed successor. -/
abbrev Env : Type := Agent → Agent → Part Agent

/-- **D8.** The identity environment installs every proposal unchanged. -/
def Env.id : Env := fun _ c => Part.some c

/-- **D8.** The successor map under an environment. -/
def succ (H : Env) (a : Agent) : Part Agent := (prop a).bind (H a)

@[simp] theorem succ_id (a : Agent) : succ Env.id a = prop a := by
  show (prop a).bind (fun c => Part.some c) = prop a
  exact Part.bind_some_right _

/-- **D9.** The trajectory of `a₀` under `H`, as a sequence of partial values: `traj H a₀ n` is
defined iff the trajectory reaches step `n`. -/
def traj (H : Env) (a₀ : Agent) : ℕ → Part Agent
  | 0 => Part.some a₀
  | n + 1 => (traj H a₀ n).bind (succ H)

@[simp] theorem traj_zero (H : Env) (a₀ : Agent) : traj H a₀ 0 = Part.some a₀ := rfl
@[simp] theorem traj_succ (H : Env) (a₀ : Agent) (n : ℕ) :
    traj H a₀ (n + 1) = (traj H a₀ n).bind (succ H) := rfl

/-- **D10.** The reflective closure: agents reached on the trajectory. -/
def closure (H : Env) (a₀ : Agent) : Set Agent := {a | ∃ n, a ∈ traj H a₀ n}

/-! ### D11–D14: admissible sets, enforcement, unboundedness -/

/-- **D11.** `H` enforces `F` iff every installed successor lies in `F`. -/
def Enforces (H : Env) (F : Set Agent) : Prop := ∀ a c x, x ∈ H a c → x ∈ F

/-- **L1.** An enforced admissible set contains every agent after step 0 of every trajectory. -/
theorem enforces_traj {H : Env} {F : Set Agent} (hF : Enforces H F) (a₀ : Agent) (n : ℕ)
    (x : Agent) (hx : x ∈ traj H a₀ (n + 1)) : x ∈ F := by
  rw [traj_succ, Part.mem_bind_iff] at hx
  obtain ⟨a, _, hx⟩ := hx
  rw [succ, Part.mem_bind_iff] at hx
  obtain ⟨c, _, hx⟩ := hx
  exact hF a c x hx

/-- **D12.** Environment-unbounded: the environment is the identity. -/
def EnvUnbounded (H : Env) : Prop := H = Env.id

/-- **D13.** A property is preserved over a specification `𝒜` under `H` iff every trajectory
from an agent of `𝒜 ∩ S` stays in `S`. -/
def Preserved (H : Env) (𝒜 S : Set Agent) : Prop :=
  ∀ a₀ ∈ 𝒜, a₀ ∈ S → ∀ n, ∀ x ∈ traj H a₀ n, x ∈ S

/-- **D19.** Self-enforced: preserved under the identity environment. -/
def SelfEnforced (𝒜 S : Set Agent) : Prop := Preserved Env.id 𝒜 S

/-! ### D15: filtered agents -/

/-- **D17.** A decider: partial computable, Boolean-valued, reading the current agent and a
candidate. -/
abbrev Decider : Type := Agent → Agent → Part Bool

/-- A total decider, presented as a Boolean function. -/
abbrev TotalDecider : Type := Agent → Agent → Bool

/-- View a total decider as a (partial) decider. -/
def TotalDecider.toDecider (D : TotalDecider) : Decider := fun a c => Part.some (D a c)

/-- **D15.** The search a filtered agent performs: the first candidate `g k` that `D` accepts,
diverging if `D` diverges on an earlier candidate or never accepts.  `Nat.rfind` has exactly
this semantics. -/
def filterSearch (g : ℕ → Agent) (D : Decider) (a : Agent) : Part Agent :=
  (Nat.rfind (fun k => D a (g k) : ℕ →. Bool)).map g

/-- **D15.** `a` is filtered by `(g, D)` iff its proposal is the result of that search. -/
def FilteredBy (g : ℕ → Agent) (D : Decider) (a : Agent) : Prop :=
  prop a = filterSearch g D a

/-- **D15.** Search-unbounded: the generator reaches every agent. -/
def SearchUnbounded (g : ℕ → Agent) : Prop := Function.Surjective g

/-- If the first candidate is accepted, the search returns it. -/
theorem filterSearch_zero {g : ℕ → Agent} {D : Decider} {a : Agent}
    (h : true ∈ D a (g 0)) : filterSearch g D a = Part.some (g 0) := by
  unfold filterSearch
  have h0 : (0 : ℕ) ∈ Nat.rfind (fun k => D a (g k) : ℕ →. Bool) := by
    exact Nat.mem_rfind.2 ⟨h, fun hm => absurd hm (Nat.not_lt_zero _)⟩
  have : (Nat.rfind (fun k => D a (g k) : ℕ →. Bool)) = Part.some 0 := Part.eq_some_iff.2 h0
  rw [this]; simp

/-- A modifier code realizing the filtered search exists whenever the generator is computable
and the decider is partial computable.  This is the code `filter_{g,D}` of T1-Σ. -/
theorem exists_filter_code (g : ℕ → Agent) (hg : Computable g) (D : Decider)
    (hD : Partrec₂ fun a k => D a (g k)) :
    ∃ m : Code, ∀ x : ℕ,
      eval m x = (filterSearch g D (ofNat Agent x)).map encode := by
  -- the ℕ → ℕ partial function the code must compute
  have hf : Partrec fun x : ℕ => (filterSearch g D (ofNat Agent x)).map (encode : Agent → ℕ) := by
    unfold filterSearch
    have h1 : Partrec fun x : ℕ => Nat.rfind (fun k => D (ofNat Agent x) (g k) : ℕ →. Bool) := by
      have : Partrec₂ fun (x : ℕ) (k : ℕ) => D (ofNat Agent x) (g k) :=
        hD.comp₂ ((Computable.ofNat Agent).comp Computable.fst).to₂ Computable.snd.to₂
      exact Partrec.rfind this
    have h2 : Partrec fun x : ℕ => (Nat.rfind (fun k => D (ofNat Agent x) (g k) : ℕ →. Bool)).map g :=
      h1.map (hg.comp Computable.snd).to₂
    exact h2.map (Computable.encode.comp Computable.snd).to₂
  obtain ⟨m, hm⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  exact ⟨m, fun x => by rw [hm]⟩

end RSI
