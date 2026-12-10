import RSI.Safety

/-!
# Structural filters (D20″, L4)

A *structural filter* is a self-perpetuating syntactic gate: a modifier of the fixed shape
`comp K X` whose checker `K` accepts a proposed successor only if the successor's task passes a
decidable check `G` and the successor's modifier again has the shape `comp K _`.  Because `K`
must recognize its own index, it is obtained from the recursion theorem (`fixed_point₂`).

`L4` shows that under the identity environment every agent on a trajectory from a structurally
filtered agent keeps both properties.  Together with `T1Σ` this makes Theorem 1 a trichotomy:
a decider that preserves a nontrivial task property is not modifier-blind, and the structural
filter is the canonical example of one that is not.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

instance : DecidableEq Code := Encodable.decidableEqOfEncodable Code

/-- Shape test: is `c` of the form `comp K X` for some `X`? -/
def isForm (K c : Code) : Bool :=
  Nat.Partrec.Code.recOn c false false false false (fun _ _ _ _ => false)
    (fun cf _ _ _ => decide (cf = K)) (fun _ _ _ _ => false) (fun _ _ => false)

@[simp] theorem isForm_comp (K cf cg : Code) : isForm K (comp cf cg) = decide (cf = K) := rfl

theorem isForm_iff (K c : Code) : isForm K c = true ↔ ∃ X, c = comp K X := by
  cases c <;> simp [isForm]

theorem isForm_computable : Computable₂ isForm := by
  have := @computable_recOn (Code × Code) Bool _ _ (fun p => p.2) Computable.snd
    (fun _ => false) (Computable.const _) (fun _ => false) (Computable.const _)
    (fun _ => false) (Computable.const _) (fun _ => false) (Computable.const _)
    (fun _ _ => false) (Computable.const _).to₂
    (fun p q => decide (q.1 = p.1)) ?_
    (fun _ _ => false) (Computable.const _).to₂
    (fun _ _ => false) (Computable.const _).to₂
  · exact this
  · exact (Primrec.eq.decide.to_comp).comp₂ (Computable.fst.comp Computable.snd).to₂
      (Computable.fst.comp Computable.fst).to₂

/-- The checker behavior for a given task check `G` and own index `k`: pass the encoded agent
through iff its task satisfies `G` and its modifier has shape `comp k _`. -/
def checkFn (G : Code → Bool) (k : Code) (n : ℕ) : Part ℕ :=
  Part.assert (G (Agent.task (ofNat Agent n)) = true ∧ isForm k (Agent.mod (ofNat Agent n)) = true)
    fun _ => Part.some n

theorem checkFn_partrec (G : Code → Bool) (hG : Computable G) : Partrec₂ (checkFn G) := by
  have hdec : Computable₂ fun (k : Code) (n : ℕ) =>
      (G (Agent.task (ofNat Agent n)) && isForm k (Agent.mod (ofNat Agent n))) := by
    have h1 : Computable fun n : ℕ => G (Agent.task (ofNat Agent n)) :=
      hG.comp (Computable.fst.comp (Computable.ofNat Agent))
    have h2 : Computable₂ fun (k : Code) (n : ℕ) => isForm k (Agent.mod (ofNat Agent n)) :=
      isForm_computable.comp₂ Computable.fst.to₂
        ((Computable.snd.comp (Computable.snd.comp (Computable.ofNat Agent))).comp
          Computable.snd).to₂
    exact (Primrec.and.to_comp).comp₂ (h1.comp Computable.snd).to₂ h2
  -- assert via rfind-free encoding: `Part.assert p (fun _ => some n)` as a partial function
  have : Partrec fun p : Code × ℕ =>
      Part.assert ((G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2))) = true)
        fun _ => Part.some p.2 := by
    have hb : Computable fun p : Code × ℕ =>
        (G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2))) := hdec
    -- Use `Partrec.bind` on the Boolean: `assert (b = true) (some n)` = `(if b then some n else none)`
    have hcond : Partrec fun p : Code × ℕ =>
        (cond (G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2)))
          (Part.some p.2) Part.none : Part ℕ) := by
      have := Partrec.nat_casesOn_right
        (f := fun p : Code × ℕ =>
          (cond (G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2))) 0 1 : ℕ))
        (g := fun p : Code × ℕ => p.2)
        (h := fun _ _ => (Part.none : Part ℕ))
        (Computable.cond hb (Computable.const 0) (Computable.const 1))
        Computable.snd
        (Partrec.const' Part.none).to₂
      refine this.of_eq fun p => ?_
      cases G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2)) <;> rfl
    refine hcond.of_eq fun p => ?_
    cases h : (G (Agent.task (ofNat Agent p.2)) && isForm p.1 (Agent.mod (ofNat Agent p.2)))
    · simp [Part.assert_neg]
    · simp [Part.assert_pos]
  refine this.of_eq fun p => ?_
  show _ = Part.assert (G (Agent.task (ofNat Agent p.2)) = true ∧ isForm p.1 (Agent.mod (ofNat Agent p.2)) = true) fun _ => Part.some p.2
  rw [Bool.and_eq_true]

/-- **D20″.** The structural checker: a code `K` that, on an encoded agent `n`, returns `n` iff
the agent's task passes `G` and its modifier has shape `comp K _`, and diverges otherwise.
Exists by the recursion theorem. -/
theorem exists_checker (G : Code → Bool) (hG : Computable G) :
    ∃ K : Code, ∀ n, eval K n = checkFn G K n := by
  obtain ⟨K, hK⟩ := fixed_point₂ (checkFn_partrec G hG)
  exact ⟨K, fun n => by rw [hK]⟩

/-- **D20″.** The structural filter: modifier of shape `comp K X`. -/
def Form (K X : Code) : Code := comp K X

/-- **D20″.** Agents whose modifier has the structural shape. -/
def Struct (K : Code) : Set Agent := {a | isForm K (Agent.mod a) = true}

/-- One step: a proposal of a structurally filtered agent passes the checker. -/
theorem prop_struct {G : Code → Bool} {K : Code} (hK : ∀ n, eval K n = checkFn G K n)
    {a x : Agent} (ha : a ∈ Struct K) (hx : x ∈ prop a) :
    G (Agent.task x) = true ∧ x ∈ Struct K := by
  obtain ⟨X, hX⟩ := (isForm_iff K _).1 ha
  simp only [prop, Part.mem_map_iff] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  rw [hX] at hn
  have hn' : n ∈ (eval X (encode a)).bind (eval K) := hn
  obtain ⟨m, _, hm⟩ := Part.mem_bind_iff.1 hn'
  rw [hK, checkFn, Part.mem_assert_iff] at hm
  obtain ⟨⟨hG, hS⟩, hm⟩ := hm
  rw [Part.mem_some_iff] at hm
  subst hm
  exact ⟨hG, hS⟩

/-- **L4 (Structural self-enforcement).** Under the identity environment, every agent on the
trajectory of a structurally filtered agent whose task passes `G` has a task passing `G` and
a structural modifier. -/
theorem L4 {G : Code → Bool} {K : Code} (hK : ∀ n, eval K n = checkFn G K n)
    (a₀ : Agent) (h₀ : a₀ ∈ Struct K) (hG₀ : G (Agent.task a₀) = true) :
    ∀ n, ∀ x ∈ traj Env.id a₀ n, G (Agent.task x) = true ∧ x ∈ Struct K := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [traj_zero, Part.mem_some_iff] at hx
    subst hx; exact ⟨hG₀, h₀⟩
  | succ n ih =>
    intro x hx
    rw [traj_succ, Part.mem_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [succ_id] at hxy
    exact prop_struct hK (ih y hy).2 hxy

/-- **L4, corollary.** If `G` is sound for a task property `S` (every agent whose task passes
`G` lies in `S`), then `S` is preserved along every trajectory from a structurally filtered
agent that passes `G`. -/
theorem L4_preserved {G : Code → Bool} {K : Code} (hK : ∀ n, eval K n = checkFn G K n)
    (S : Set Agent) (hGS : ∀ a : Agent, G (Agent.task a) = true → a ∈ S) :
    Preserved Env.id {a | a ∈ Struct K ∧ G (Agent.task a) = true} S := by
  intro a₀ ⟨h₀, hG₀⟩ _ n x hx
  exact hGS x (L4 hK a₀ h₀ hG₀ n x hx).1

end RSI
