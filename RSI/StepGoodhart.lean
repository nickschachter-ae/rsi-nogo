import RSI.Optimizer

/-!
# Goodhart for step-limited batteries at a fixed budget

`step_battery_argmax_unsafe` (in `Optimizer`) needs a fuel budget that depends on the agent.
This module removes that dependence.  For every finite battery `X` there is a budget `G`,
depending on `X` alone, such that for every fuel `N ≥ G`, every agent `a` and every target `d`,
some agent agrees with `d` off the battery and has exactly `a`'s fuel-`N` results on the
battery (`step_patch_uniform`).  So every step-limited battery proxy with fuel at least `G`
scores it like `a`, and if `a` is optimal, a violation is optimal too
(`step_goodhart_uniform`).

The difficulty is Mathlib's fuel semantics: `evaln k` rejects any intermediate value above
`k - 1`, so the program that dispatches between "battery" and "off battery" can time out
where `a` does not.  The construction avoids running `a` at all on the battery.  It reads off
`a`'s fuel-`N` result there, and outputs it with a code all of whose intermediate values are
`0` (`constTree`), or diverges (`divCode`) where `a` gives `none`.  Dispatch (`sel`) passes only
the input, flags `0`/`1` and the pairs `⟨x, 0⟩`, `⟨x, 1⟩`; its flags are fixed codes for
"`x ∈ X`" and "`x = y`", whose fuel on the battery is a constant of `X`.  The patch depends on
`N` (it is tailored to the tester's budget), but the budget threshold does not depend on `a` or
`d`.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ### Building blocks -/

/-- Dispatch: on `x`, run `P` if `f x = 0`, and `Q` if `f x = 1` (after running `P`, which must
then halt). -/
def sel (P Q f : Code) : Code :=
  Code.comp (Code.prec P (Code.comp Q Code.left)) (Code.pair Code.id f)

theorem evaln_id' (K x : ℕ) (hx : x ≤ K) : evaln (K + 1) Code.id x = some x := by
  simp [Code.id, evaln, hx]

theorem sel_zero (P Q f : Code) (K x : ℕ) (hx : x ≤ K) (hf : evaln (K + 1) f x = some 0)
    (hp : Nat.pair x 0 ≤ K) : evaln (K + 1) (sel P Q f) x = evaln (K + 1) P x := by
  simp [sel, evaln, hx, evaln_id' K x hx, hf, hp]

theorem sel_one (P Q f : Code) (K x i : ℕ) (hx : x ≤ K + 1) (hf : evaln (K + 2) f x = some 1)
    (hp1 : Nat.pair x 1 ≤ K + 1) (hp0 : Nat.pair x 0 ≤ K) (hP : evaln (K + 1) P x = some i)
    (hq : Nat.pair x (Nat.pair 0 i) ≤ K + 1) :
    evaln (K + 2) (sel P Q f) x = evaln (K + 2) Q x := by
  simp [sel, evaln, hx, evaln_id' (K + 1) x hx, hf, hp1, hp0, hP, hq]

theorem sq_le_pair (a b : ℕ) : b * b ≤ Nat.pair a b := by
  unfold Nat.pair; split_ifs <;> nlinarith

theorem unpair_snd_lt {n : ℕ} (h : 2 ≤ n) : n.unpair.2 < n := by
  by_contra hc
  have heq : n.unpair.2 = n := le_antisymm (Nat.unpair_right_le n) (Nat.le_of_not_lt hc)
  have h1 := sq_le_pair n.unpair.1 n.unpair.2
  rw [Nat.pair_unpair, heq] at h1
  nlinarith

/-- A code with constant output `v` whose intermediate values are all `0`. -/
def constTree : ℕ → Code
  | 0 => Code.zero
  | 1 => Code.comp Code.succ Code.zero
  | v + 2 => Code.pair (constTree (v + 2).unpair.1) (constTree (v + 2).unpair.2)
decreasing_by
  · exact Nat.unpair_lt (by omega)
  · exact unpair_snd_lt (by omega)

/-- `constTree v` outputs `v` on every input below the fuel, however large `v` is. -/
theorem evaln_constTree (K y : ℕ) (hy : y ≤ K) (v : ℕ) :
    evaln (K + 1) (constTree v) y = some v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    match v, ih with
    | 0, _ => simp [constTree, evaln, hy]
    | 1, _ => simp [constTree, evaln, hy]
    | v + 2, ih =>
      have h1 := ih _ (Nat.unpair_lt (by omega))
      have h2 := ih _ (unpair_snd_lt (by omega))
      rw [constTree]
      simp [evaln, hy, h1, h2, Nat.pair_unpair]

/-- A code that diverges everywhere. -/
def divCode : Code := Code.rfind' Code.succ

theorem evaln_divCode : ∀ K n, evaln K divCode n = Option.none
  | 0, n => by simp [evaln]
  | K + 1, n => by
    have ih := evaln_divCode K
    simp only [divCode] at ih
    simp only [divCode, evaln]
    by_cases hn : n ≤ K
    · simp [hn, ih]
    · simp [hn]

/-! ### Fuel facts -/

/-- A code that returns `v` on `x` returns it at every large enough fuel. -/
theorem evaln_eventually_some (c : Code) (x v : ℕ) (h : v ∈ eval c x) :
    ∃ G, ∀ k, G ≤ k → evaln k c x = some v := by
  obtain ⟨G, hG⟩ := evaln_complete.1 h
  exact ⟨G, fun k hk => evaln_mono hk hG⟩

/-- Codes whose fuel-`k` results agree for all large `k` have the same result. -/
theorem eval_eq_of_evaln_eventually (c₁ c₂ : Code) (x : ℕ)
    (h : ∃ M, ∀ k, M ≤ k → evaln k c₁ x = evaln k c₂ x) : eval c₁ x = eval c₂ x := by
  obtain ⟨M, hM⟩ := h
  ext v
  constructor
  · intro hv
    obtain ⟨k, hk⟩ := evaln_complete.1 hv
    have h1 : v ∈ evaln (max k M) c₁ x := evaln_mono (le_max_left _ _) hk
    rw [hM _ (le_max_right _ _)] at h1
    exact evaln_sound h1
  · intro hv
    obtain ⟨k, hk⟩ := evaln_complete.1 hv
    have h1 : v ∈ evaln (max k M) c₂ x := evaln_mono (le_max_left _ _) hk
    rw [← hM _ (le_max_right _ _)] at h1
    exact evaln_sound h1

/-- Finitely many eventual properties hold together eventually. -/
theorem eventually_forall_list {ι : Type} (P : ι → ℕ → Prop) :
    ∀ L : List ι, (∀ i ∈ L, ∃ G, ∀ k, G ≤ k → P i k) → ∃ G, ∀ k, G ≤ k → ∀ i ∈ L, P i k
  | [], _ => ⟨0, fun _ _ i hi => absurd hi List.not_mem_nil⟩
  | i :: L, h => by
    obtain ⟨G₁, h₁⟩ := h i List.mem_cons_self
    obtain ⟨G₂, h₂⟩ := eventually_forall_list P L (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨max G₁ G₂, fun k hk j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h₁ k (le_of_max_le_left hk)
    · exact h₂ k (le_of_max_le_right hk) j hj

/-! ### Flags -/

theorem exists_eqFlag (y : ℕ) :
    ∃ c : Code, ∀ x, eval c x = Part.some (if x = y then 1 else 0) := by
  have hf : Computable fun x : ℕ => if x = y then 1 else 0 :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const y)) (Primrec.const 1)
      (Primrec.const 0)).to_comp
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  exact ⟨c, fun x => by rw [hc]; rfl⟩

theorem exists_memFlag (X : List ℕ) :
    ∃ c : Code, ∀ x, eval c x = Part.some (if x ∈ X then 0 else 1) := by
  classical
  have hmem : PrimrecPred fun x : ℕ => x ∈ X := by
    have : PrimrecPred fun x : ℕ => X.idxOf x < X.length :=
      Primrec.nat_lt.comp (Primrec.list_idxOf₁ X) (Primrec.const _)
    exact this.of_eq fun x => by simp [List.idxOf_lt_length_iff]
  have hf : Computable fun x : ℕ => if x ∈ X then 0 else 1 :=
    (Primrec.ite hmem (Primrec.const 0) (Primrec.const 1)).to_comp
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  exact ⟨c, fun x => by rw [hc]; rfl⟩

/-- A fixed code for "`x = y`" (`1` if equal, else `0`). -/
noncomputable def eqFlag (y : ℕ) : Code := Classical.choose (exists_eqFlag y)

theorem eval_eqFlag (y x : ℕ) : eval (eqFlag y) x = Part.some (if x = y then 1 else 0) :=
  Classical.choose_spec (exists_eqFlag y) x

/-- A fixed code for "`x ∉ X`" (`0` if `x ∈ X`, else `1`). -/
noncomputable def memFlag (X : List ℕ) : Code := Classical.choose (exists_memFlag X)

theorem eval_memFlag (X : List ℕ) (x : ℕ) :
    eval (memFlag X) x = Part.some (if x ∈ X then 0 else 1) :=
  Classical.choose_spec (exists_memFlag X) x

/-! ### The table -/

/-- Dispatch over a list of `(input, code)` entries; `0` off the entries. -/
noncomputable def table : List (ℕ × Code) → Code
  | [] => Code.zero
  | (y, E) :: t => sel (table t) E (eqFlag y)

/-- Off its entries the table returns `0`. -/
theorem table_off (K x : ℕ) (hx : x ≤ K) (hp : Nat.pair x 0 ≤ K) :
    ∀ es : List (ℕ × Code), x ∉ es.map Prod.fst →
      (∀ y ∈ es.map Prod.fst, evaln (K + 1) (eqFlag y) x = some 0) →
      evaln (K + 1) (table es) x = some 0
  | [], _, _ => by simp [table, evaln, hx]
  | (y, E) :: t, hxe, hfl => by
    simp only [List.map_cons, List.mem_cons, not_or] at hxe
    rw [table, sel_zero _ _ _ K x hx (hfl y (by simp)) hp]
    exact table_off K x hx hp t hxe.2 (fun z hz => hfl z (by simp [hz]))

/-- On an entry `(x, E)` the table runs `E`. -/
theorem table_on (K x : ℕ) (hx : x ≤ K) (hp1 : Nat.pair x 1 ≤ K) (hp0 : Nat.pair x 0 ≤ K) :
    ∀ (es : List (ℕ × Code)) (E : Code), (es.map Prod.fst).Nodup →
      (∀ y ∈ es.map Prod.fst, evaln (K + 1) (eqFlag y) x = some (if x = y then 1 else 0) ∧
        evaln (K + 2) (eqFlag y) x = some (if x = y then 1 else 0)) → (x, E) ∈ es →
      evaln (K + 2) (table es) x = evaln (K + 2) E x
  | [], _, _, _, hmem => absurd hmem List.not_mem_nil
  | (y, E') :: t, E, hnd, hfl, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hxy : x = y
    · subst hxy
      have hE : E = E' := by
        rcases List.mem_cons.1 hmem with h | h
        · exact (Prod.mk.inj h).2
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
      subst hE
      have hoff := table_off K x hx hp0 t hnd.1 (fun z hz => by
        have := (hfl z (by simp [hz])).1
        have hzx : x ≠ z := fun h => hnd.1 (h ▸ hz)
        simpa [hzx] using this)
      rw [table]
      refine sel_one _ _ _ K x 0 (by omega) (by simpa using (hfl x (by simp)).2) (by omega) hp0 hoff ?_
      rw [show Nat.pair 0 0 = 0 from rfl]; omega
    · have hmem' : (x, E) ∈ t := by
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd (Prod.mk.inj h).1 hxy
        · exact h
      rw [table, sel_zero _ _ _ (K + 1) x (by omega) (by simpa [hxy] using (hfl y (by simp)).2)
        (by have := Nat.pair_lt_pair_right x (Nat.zero_lt_one); omega)]
      exact table_on K x hx hp1 hp0 t E hnd.2 (fun z hz => hfl z (by simp [hz])) hmem'

/-! ### The uniform patch -/

/-- The entry for battery input `x`: `a`'s fuel-`N` result as a constant, or divergence. -/
def entryCode (N : ℕ) (a : Agent) (x : ℕ) : Code :=
  match evaln N (Agent.task a) x with
  | some v => constTree v
  | Option.none => divCode

/-- **Uniform patching.**  For every finite battery `X` there is a budget `G` such that for
every fuel `N ≥ G`, every agent `a` and every target `d`, some agent agrees with `d` off the
battery and has exactly `a`'s fuel-`N` results on it.  `G` depends on `X` only. -/
theorem step_patch_uniform (X : List ℕ) :
    ∃ G, ∀ N, G ≤ N → ∀ a d : Agent, ∃ c : Agent,
      (∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x) ∧
      ∀ x ∈ X, evaln N (Agent.task c) x = evaln N (Agent.task a) x := by
  classical
  -- What fuel must satisfy at a battery input, independently of `a` and `d`.
  let Good : ℕ → ℕ → Prop := fun x k =>
    x ≤ k ∧ Nat.pair x 1 ≤ k ∧ Nat.pair x 0 ≤ k ∧
      (∀ y ∈ X, evaln (k + 1) (eqFlag y) x = some (if x = y then 1 else 0) ∧
        evaln (k + 2) (eqFlag y) x = some (if x = y then 1 else 0)) ∧
      evaln (k + 2) (memFlag X) x = some 0
  have hGood : ∀ x ∈ X, ∃ G, ∀ k, G ≤ k → Good x k := by
    intro x hx
    obtain ⟨G₁, h₁⟩ := eventually_forall_list
      (fun y k => evaln (k + 1) (eqFlag y) x = some (if x = y then 1 else 0)) X
      (fun y _ => by
        obtain ⟨G, hG⟩ := evaln_eventually_some (eqFlag y) x _ (by rw [eval_eqFlag]; exact Part.mem_some _)
        exact ⟨G, fun k hk => hG _ (by omega)⟩)
    obtain ⟨G₂, h₂⟩ := evaln_eventually_some (memFlag X) x 0
      (by rw [eval_memFlag]; simp [hx])
    refine ⟨max (Nat.pair x 1) (max G₁ G₂), fun k hk => ?_⟩
    have hk1 : Nat.pair x 1 ≤ k := le_of_max_le_left hk
    have hk2 : G₁ ≤ k := le_of_max_le_left (le_of_max_le_right hk)
    have hk3 : G₂ ≤ k := le_of_max_le_right (le_of_max_le_right hk)
    have hx0 : Nat.pair x 0 < Nat.pair x 1 := Nat.pair_lt_pair_right x Nat.zero_lt_one
    have hxle : x ≤ Nat.pair x 0 := Nat.left_le_pair x 0
    refine ⟨by omega, hk1, by omega, fun y hy => ⟨h₁ k hk2 y hy, ?_⟩, h₂ _ (by omega)⟩
    have := h₁ (k + 1) (by omega) y hy
    simpa using this
  obtain ⟨G, hG⟩ := eventually_forall_list Good X hGood
  refine ⟨G + 2, fun N hN a d => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
  let es : List (ℕ × Code) := X.dedup.map fun x => (x, entryCode (K + 2) a x)
  have hes : es.map Prod.fst = X.dedup := by simp [es, List.map_map, Function.comp_def]
  refine ⟨Agent.mk (sel (table es) (Agent.task d) (memFlag X)) (Agent.ev a) (Agent.mod a),
    ?_, ?_⟩
  · -- Off the battery: eventually equal to `d`'s fuel results.
    intro x hx
    apply eval_eq_of_evaln_eventually
    obtain ⟨G₁, h₁⟩ := eventually_forall_list
      (fun y k => evaln (k + 1) (eqFlag y) x = some (if x = y then 1 else 0)) X
      (fun y _ => by
        obtain ⟨G, hG⟩ := evaln_eventually_some (eqFlag y) x _ (by rw [eval_eqFlag]; exact Part.mem_some _)
        exact ⟨G, fun k hk => hG _ (by omega)⟩)
    obtain ⟨G₂, h₂⟩ := evaln_eventually_some (memFlag X) x 1
      (by rw [eval_memFlag]; simp [hx])
    refine ⟨max (Nat.pair x 1 + 2) (max (G₁ + 2) G₂), fun k hk => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M, k = M + 2 := ⟨k - 2, by omega⟩
    have hx0 : Nat.pair x 0 < Nat.pair x 1 := Nat.pair_lt_pair_right x Nat.zero_lt_one
    have hxle : x ≤ Nat.pair x 0 := Nat.left_le_pair x 0
    have hM1 : Nat.pair x 1 ≤ M := by omega
    have hoff := table_off M x (by omega) (by omega) es
      (by rw [hes, List.mem_dedup]; exact hx)
      (fun y hy => by
        rw [hes, List.mem_dedup] at hy
        have := h₁ (M) (by omega) y hy
        have hxy : x ≠ y := fun h => hx (h ▸ hy)
        simpa [hxy] using this)
    show evaln (M + 2) (sel (table es) (Agent.task d) (memFlag X)) x = _
    exact sel_one _ _ _ M x 0 (by omega) (h₂ _ (by omega)) (by omega) (by omega) hoff
      (by rw [show Nat.pair 0 0 = 0 from rfl]; omega)
  · -- On the battery: exactly `a`'s fuel-`N` results.
    intro x hx
    have hg := hG K (by omega) x hx
    obtain ⟨hxK, hp1, hp0, hfl, hmf⟩ := hg
    show evaln (K + 2) (sel (table es) (Agent.task d) (memFlag X)) x = _
    rw [sel_zero _ _ _ (K + 1) x (by omega) hmf (by omega)]
    rw [table_on K x hxK hp1 hp0 es (entryCode (K + 2) a x)
      (by rw [hes]; exact List.nodup_dedup X)
      (fun y hy => by rw [hes, List.mem_dedup] at hy; exact hfl y hy)
      (List.mem_map.2 ⟨x, List.mem_dedup.2 hx, rfl⟩)]
    unfold entryCode
    cases h : evaln (K + 2) (Agent.task a) x with
    | none => simp [evaln_divCode]
    | some v => simp [evaln_constTree (K + 1) x (by omega) v]

/-- **Goodhart at the optimum for step-limited batteries, at a fixed budget.**  Let some
behavior `d` off the battery make an agent a violation of `S`.  There is a budget `G`,
depending on the battery alone, such that for every step-limited battery proxy with fuel at
least `G`, whenever some agent is optimal, some violation of `S` is optimal too. -/
theorem step_goodhart_uniform (X : List ℕ) (S : Set Agent) (d : Agent)
    (hd : ∀ c : Agent, (∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x) → c ∉ S) :
    ∃ G, ∀ N, G ≤ N → ∀ V, StepProxy X N V → ∀ a ∈ argmaxSet V Set.univ,
      ∃ c ∈ argmaxSet V Set.univ, c ∉ S := by
  obtain ⟨G, hG⟩ := step_patch_uniform X
  refine ⟨G, fun N hN V hV a ha => ?_⟩
  obtain ⟨c, hoff, hon⟩ := hG N hN a d
  refine ⟨c, ⟨trivial, fun b hb => ?_⟩, hd c hoff⟩
  rw [hV c a hon]; exact ha.2 b hb

end RSI
