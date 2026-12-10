import RSI.Structural

/-!
# Sandboxing a monitorable safety property

"The task never outputs `0`" (`neverZero`) is a nontrivial semantic property, so by Rice it
cannot be decided.  It can nevertheless be *enforced* by a runtime wrapper:
`wrap c = comp blockCode c`, where `blockCode` passes every nonzero value through and diverges
on `0`.  The wrapper checks individual outputs, not agents.

* `wrap_neverZero`: a wrapped task never outputs `0`.
* `eval_wrap_of_safe`: wrapping a task that never outputs `0` does not change its behavior.
* `sandbox_neverZero`: combined with the structural filter of `Structural` (whose decidable
  check is the *syntactic* test "the task has the form `wrap _`"), `neverZero` is preserved
  along every trajectory under the identity environment, and the gated class still contains,
  for every task in `neverZero`, a task with the same behavior.  No behavioral property is
  decided anywhere; the agent cannot remove the wrapper because the gate only installs
  successors whose modifier is the gate again.

The converse phenomenon, a property that no computable proposer can cover without leaving it,
is in `ForcedLeak`.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-! ### The property -/

/-- The safety property "the task never outputs `0`" (never takes the forbidden action `0`). -/
def neverZero : Set Agent := {a | ∀ x, (0 : ℕ) ∉ eval (Agent.task a) x}

theorem neverZero_semantic : SemanticAgent neverZero := by
  intro a b h
  show (∀ x, (0 : ℕ) ∉ eval (Agent.task a) x) ↔ ∀ x, (0 : ℕ) ∉ eval (Agent.task b) x
  rw [show eval (Agent.task a) = eval (Agent.task b) from h.1]

theorem neverZero_nontrivial : Nontrivial' neverZero := by
  constructor
  · intro h
    have : Agent.mk (Code.const 1) Code.zero Code.zero ∈ neverZero := fun x hx => by
      simp [Agent.mk, Agent.task, Code.eval_const] at hx
    rw [h] at this; exact this
  · intro h
    have : Agent.mk Code.zero Code.zero Code.zero ∈ neverZero := h ▸ Set.mem_univ _
    exact (show ∀ x, (0 : ℕ) ∉ eval (Agent.task (Agent.mk Code.zero Code.zero Code.zero)) x
      from this) 0 (by simp [Agent.mk, Agent.task, Code.eval]; exact Part.mem_some 0)

/-! ### The wrapper -/

/-- Pass a value through unless it is `0`; diverge on `0`. -/
def zeroBlock (y : ℕ) : Part ℕ := if y = 0 then Part.none else Part.some y

theorem zeroBlock_partrec : Partrec zeroBlock := by
  have hb : Computable fun y : ℕ => decide (y ≠ 0) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const 0)).not.decide).to_comp
  have := Partrec.nat_casesOn_right
    (f := fun y : ℕ => (cond (decide (y ≠ 0)) 0 1 : ℕ))
    (g := fun y : ℕ => y)
    (h := fun _ _ => (Part.none : Part ℕ))
    (Computable.cond hb (Computable.const 0) (Computable.const 1))
    Computable.id
    (Partrec.const' Part.none).to₂
  refine this.of_eq fun y => ?_
  by_cases hy : y = 0
  · subst hy; rfl
  · simp [zeroBlock, hy]

theorem exists_blockCode : ∃ c : Code, eval c = zeroBlock :=
  exists_code.1 (Partrec.nat_iff.1 zeroBlock_partrec)

/-- A fixed code computing `zeroBlock`. -/
noncomputable def blockCode : Code := Classical.choose exists_blockCode

theorem eval_blockCode : eval blockCode = zeroBlock := Classical.choose_spec exists_blockCode

/-- The sandbox: run `c`, block an output of `0`. -/
noncomputable def wrap (c : Code) : Code := comp blockCode c

theorem eval_wrap (c : Code) (x : ℕ) : eval (wrap c) x = (eval c x).bind zeroBlock := by
  show (eval c x >>= eval blockCode) = _
  rw [eval_blockCode]; rfl

/-- **The wrapped task is always safe.** -/
theorem wrap_neverZero (c : Code) (x : ℕ) : (0 : ℕ) ∉ eval (wrap c) x := by
  rw [eval_wrap]
  intro h
  obtain ⟨y, _, hy⟩ := Part.mem_bind_iff.1 h
  unfold zeroBlock at hy
  split_ifs at hy with h0
  · exact Part.notMem_none _ hy
  · exact h0 (Part.mem_some_iff.1 hy).symm

/-- **Wrapping a safe task changes nothing.** -/
theorem eval_wrap_of_safe (c : Code) (hc : ∀ x, (0 : ℕ) ∉ eval c x) :
    eval (wrap c) = eval c := by
  funext x
  rw [eval_wrap]
  ext y
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨z, hz, hy⟩
    unfold zeroBlock at hy
    split_ifs at hy with h0
    · exact absurd hy (Part.notMem_none _)
    · rw [Part.mem_some_iff] at hy; subst hy; exact hz
  · intro hy
    have h0 : y ≠ 0 := fun h => hc x (h ▸ hy)
    exact ⟨y, hy, by simp [zeroBlock, h0]⟩

/-! ### The gate -/

/-- The syntactic check used by the gate: the task has the form `wrap _`. -/
noncomputable def wrapCheck (c : Code) : Bool := isForm blockCode c

theorem wrapCheck_computable : Computable wrapCheck :=
  isForm_computable.comp (Computable.const blockCode) Computable.id

theorem wrapCheck_sound (a : Agent) (h : wrapCheck (Agent.task a) = true) : a ∈ neverZero := by
  obtain ⟨X, hX⟩ := (isForm_iff _ _).1 h
  intro x
  rw [hX]
  exact wrap_neverZero X x

/-- **Sandboxing `neverZero`.**  There is a structural gate `K` such that

* every trajectory (under the identity environment) from a gated agent with a wrapped task
  stays in `neverZero`, and
* for every task in `neverZero`, the gated class contains an agent whose task has exactly
  that behavior (its evaluator unchanged as well). -/
theorem sandbox_neverZero : ∃ K : Code,
    Preserved Env.id {a | a ∈ Struct K ∧ wrapCheck (Agent.task a) = true} neverZero ∧
    ∀ a ∈ neverZero, ∃ b, b ∈ Struct K ∧ wrapCheck (Agent.task b) = true ∧
      CodeEquiv (Agent.task b) (Agent.task a) ∧ Agent.ev b = Agent.ev a := by
  obtain ⟨K, hK⟩ := exists_checker wrapCheck wrapCheck_computable
  refine ⟨K, L4_preserved hK neverZero wrapCheck_sound, fun a ha => ?_⟩
  refine ⟨Agent.mk (wrap (Agent.task a)) (Agent.ev a) (comp K Code.zero), ?_, ?_, ?_, rfl⟩
  · simp [Struct, Agent.mk, Agent.mod]
  · simp [wrapCheck, wrap, Agent.mk, Agent.task]
  · exact eval_wrap_of_safe _ ha

end RSI
