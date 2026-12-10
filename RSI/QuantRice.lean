import RSI.Universal

/-!
# Quantitative Rice under the universal semimeasure

Let `S` be a property whose violations are c.e. (the usual shape of a safety property), and let a
program `e` act as a filter: it **accepts** `x` when it outputs `1` on `x`.  The agents `e`
wrongly accepts, `{x : e accepts x, x ∉ S}`, form a c.e. set.  Searching it for the first
element found gives a lower semicomputable semimeasure concentrated on one wrongly accepted
point, with a program computable from `e`; the universal semimeasure `m` dominates it.  Hence:

* `leak_bound`: there is a computable `k` such that every filter `e` either accepts no
  violation, or accepts a violation `x` with `m x ≥ 2^-(k e + 1)`.  The bound depends only on
  the program `e`, not on what it does: a short filter that leaks at all leaks a large amount
  under `m`.
* `quantitative_rice_m` (agents): moreover, if `S` is nontrivial and semantic and the filter is
  total, then a filter that accepts no violation rejects some safe agent, which has positive
  `m`-weight (Rice).

No lower bound on the wrongly *rejected* mass is proved beyond positivity: the safe agents a
sound filter rejects form a co-c.e. set, which the search above cannot enumerate.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable
open scoped ENNReal

section Core

/- `bit` enumerates the violations `A`. -/
variable (bit : ℕ → ℕ → Bool)

/-- `p = ⟨x, s⟩` witnesses that program `e` wrongly accepts `x`: within `s` steps `e` outputs
`1` on `x`, and `x` is enumerated as a violation by stage `s`. -/
def leakWit (e p : ℕ) : Bool :=
  decide (evaln p.unpair.2 (ofNat Code e) p.unpair.1 = some 1) && bit p.unpair.2 p.unpair.1

/-- `firstLeak e t = q + 1` if `q < t` is the least witness, and `0` if there is none below `t`. -/
def firstLeak (e t : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (decide (acc = 0)) (cond (leakWit bit e k) (k + 1) 0) acc) t

theorem firstLeak_succ (e t : ℕ) : firstLeak bit e (t + 1) =
    cond (decide (firstLeak bit e t = 0)) (cond (leakWit bit e t) (t + 1) 0) (firstLeak bit e t) :=
  rfl

theorem firstLeak_stable_succ (e t : ℕ) (h : firstLeak bit e t ≠ 0) :
    firstLeak bit e (t + 1) = firstLeak bit e t := by
  rw [firstLeak_succ]; simp [h]

theorem firstLeak_stable (e : ℕ) {t t' : ℕ} (htt : t ≤ t') (h : firstLeak bit e t ≠ 0) :
    firstLeak bit e t' = firstLeak bit e t := by
  induction t', htt using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [firstLeak_stable_succ bit e n (ih ▸ h), ih]

theorem leakWit_of_firstLeak (e t q : ℕ) (h : firstLeak bit e t = q + 1) :
    leakWit bit e q = true := by
  induction t with
  | zero => exact absurd h (by simp [firstLeak])
  | succ t ih =>
    rw [firstLeak_succ] at h
    by_cases h0 : firstLeak bit e t = 0
    · cases hw : leakWit bit e t
      · simp [h0, hw] at h
      · simp only [h0, decide_true, Bool.cond_true, hw] at h
        rw [← Nat.succ_injective h]; exact hw
    · simp only [h0, decide_false, Bool.cond_false] at h
      exact ih h

theorem firstLeak_ne_zero (e p : ℕ) (hp : leakWit bit e p = true) : firstLeak bit e (p + 1) ≠ 0 := by
  rw [firstLeak_succ]
  by_cases h0 : firstLeak bit e p = 0 <;> simp [h0, hp]

/-- Any two nonzero values of `firstLeak` agree. -/
theorem firstLeak_unique (e t t' : ℕ) (h : firstLeak bit e t ≠ 0) (h' : firstLeak bit e t' ≠ 0) :
    firstLeak bit e t = firstLeak bit e t' := by
  rw [← firstLeak_stable bit e (le_max_left t t') h, firstLeak_stable bit e (le_max_right t t') h']

/-- The point-mass array: weight `1` on the first wrongly accepted point, once it is found. -/
def leakArr (e x t : ℕ) : ℕ :=
  cond (decide (firstLeak bit e t ≠ 0) && decide ((firstLeak bit e t - 1).unpair.1 = x)) (2 ^ t) 0

theorem leakArr_val (e x t : ℕ) : (leakArr bit e x t : ℝ≥0∞) / 2 ^ t =
    if firstLeak bit e t ≠ 0 ∧ (firstLeak bit e t - 1).unpair.1 = x then 1 else 0 := by
  unfold leakArr
  by_cases h1 : firstLeak bit e t = 0
  · simp [h1]
  · by_cases h2 : (firstLeak bit e t - 1).unpair.1 = x
    · simp [h1, h2, ENNReal.div_self (two_pow_ne_zero' t) (two_pow_ne_top' t)]
    · simp [h1, h2]

/-- The leak semimeasure of `e`. -/
noncomputable def leakNu (e x : ℕ) : ℝ≥0∞ := ⨆ t, (leakArr bit e x t : ℝ≥0∞) / 2 ^ t

theorem leakNu_of_none (e : ℕ) (h : ∀ t, firstLeak bit e t = 0) (x : ℕ) : leakNu bit e x = 0 := by
  simp [leakNu, leakArr_val, h]

theorem leakNu_of_some (e t₀ q : ℕ) (h₀ : firstLeak bit e t₀ = q + 1) (x : ℕ) :
    leakNu bit e x = if x = q.unpair.1 then 1 else 0 := by
  have hval : ∀ t, firstLeak bit e t ≠ 0 → firstLeak bit e t = q + 1 := fun t ht =>
    (firstLeak_unique bit e t t₀ ht (by omega)).trans h₀
  apply le_antisymm
  · refine iSup_le fun t => ?_
    rw [leakArr_val]
    split_ifs with h1 h2 <;> try exact le_rfl
    · exact absurd (by rw [← h1.2, hval t h1.1]; rfl) h2
    · exact bot_le
  · split_ifs with hx
    · refine le_trans ?_ (le_iSup (fun t => (leakArr bit e x t : ℝ≥0∞) / 2 ^ t) t₀)
      rw [leakArr_val]
      simp [h₀, hx]
    · exact bot_le

theorem leakNu_tsum_le_one (e : ℕ) : ∑' x, leakNu bit e x ≤ 1 := by
  by_cases h : ∃ t, firstLeak bit e t ≠ 0
  · obtain ⟨t₀, ht⟩ := h
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp_rw [leakNu_of_some bit e t₀ q hq]
    rw [tsum_ite_eq]
  · simp only [not_exists, ne_eq, not_not] at h
    simp [leakNu_of_none bit e h]

theorem computable_leakWit (hbit : Computable₂ bit) : Computable₂ (leakWit bit) := by
  have hu : Primrec fun q : ℕ × ℕ => q.2.unpair := Primrec.unpair.comp Primrec.snd
  have hx : Primrec fun q : ℕ × ℕ => q.2.unpair.1 := Primrec.fst.comp hu
  have hs : Primrec fun q : ℕ × ℕ => q.2.unpair.2 := Primrec.snd.comp hu
  have harg : Primrec fun q : ℕ × ℕ => ((q.2.unpair.2, ofNat Code q.1), q.2.unpair.1) :=
    (hs.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair hx
  have hev : Primrec fun q : ℕ × ℕ => evaln q.2.unpair.2 (ofNat Code q.1) q.2.unpair.1 :=
    (primrec_evaln.comp harg).of_eq fun _ => rfl
  have hd : Primrec fun q : ℕ × ℕ =>
      decide (evaln q.2.unpair.2 (ofNat Code q.1) q.2.unpair.1 = some 1) :=
    Primrec.eq.decide.comp hev (Primrec.const (some 1))
  have hb : Computable fun q : ℕ × ℕ => bit q.2.unpair.2 q.2.unpair.1 :=
    (hbit.comp hs.to_comp hx.to_comp).of_eq fun _ => rfl
  exact (Primrec.and.to_comp.comp hd.to_comp hb).of_eq fun _ => rfl

theorem computable_firstLeak (hbit : Computable₂ bit) : Computable₂ (firstLeak bit) := by
  have hw := computable_leakWit bit hbit
  have hk : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hacc : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hz : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => decide (q.2.2 = 0) :=
    Primrec.eq.decide.to_comp.comp hacc (Computable.const 0)
  have hwq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => leakWit bit q.1.1 q.2.1 :=
    (hw.comp (Computable.fst.comp Computable.fst) hk).of_eq fun _ => rfl
  have hin : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => cond (leakWit bit q.1.1 q.2.1) (q.2.1 + 1) 0 :=
    Computable.cond hwq (Computable.succ.comp hk) (Computable.const 0)
  have hh : Computable₂ fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      cond (decide (r.2 = 0)) (cond (leakWit bit p.1 r.1) (r.1 + 1) 0) r.2 :=
    (Computable.cond hz hin hacc).of_eq fun _ => rfl
  exact (Computable.nat_rec (σ := ℕ) (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      cond (decide (r.2 = 0)) (cond (leakWit bit p.1 r.1) (r.1 + 1) 0) r.2)
    Computable.snd (Computable.const 0) hh).of_eq fun _ => rfl

theorem computable_leakArr (hbit : Computable₂ bit) :
    Computable fun q : ℕ × ℕ × ℕ => leakArr bit q.1 q.2.1 q.2.2 := by
  have hf : Computable fun q : ℕ × ℕ × ℕ => firstLeak bit q.1 q.2.2 :=
    ((computable_firstLeak bit hbit).comp Computable.fst
      (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  have hx : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have h1 : Computable fun q : ℕ × ℕ × ℕ => decide (firstLeak bit q.1 q.2.2 ≠ 0) :=
    (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp hf (Computable.const 0))).of_eq
      fun _ => by simp
  have hpt : Computable fun q : ℕ × ℕ × ℕ => (firstLeak bit q.1 q.2.2 - 1).unpair.1 :=
    Computable.fst.comp (Primrec.unpair.to_comp.comp
      (Primrec.nat_sub.to_comp.comp hf (Computable.const 1)))
  have h2 : Computable fun q : ℕ × ℕ × ℕ =>
      decide ((firstLeak bit q.1 q.2.2 - 1).unpair.1 = q.2.1) :=
    Primrec.eq.decide.to_comp.comp hpt hx
  have hp : Computable fun q : ℕ × ℕ × ℕ => 2 ^ q.2.2 :=
    primrec_pow.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)
  exact (Computable.cond (Primrec.and.to_comp.comp h1 h2) hp (Computable.const 0)).of_eq
    fun _ => rfl

variable (A : Set ℕ)
variable (hmono : ∀ s t k, s ≤ t → bit s k = true → bit t k = true)
variable (hspec : ∀ k, k ∈ A ↔ ∃ s, bit s k = true)

include hmono hspec in
/-- **The leak bound on `ℕ`.**  If the violations `A` are c.e., there is a computable `k` such
that every program `e` that accepts some violation accepts one of `m`-weight at least
`2^-(k e + 1)`. -/
theorem leak_bound (hbit : Computable₂ bit) :
    ∃ k : ℕ → ℕ, Computable k ∧ ∀ e : ℕ, (∃ x, 1 ∈ eval (ofNat Code e) x ∧ x ∈ A) →
      ∃ x, 1 ∈ eval (ofNat Code e) x ∧ x ∈ A ∧ 2⁻¹ ^ (k e + 1) ≤ mUniv x := by
  -- a program for the leak arrays of all `e` at once
  have hF : Computable fun n : ℕ =>
      leakArr bit n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2 :=
    ((computable_leakArr bit hbit).comp
      (Computable.fst.comp Primrec.unpair.to_comp |>.pair
        (Primrec.unpair.to_comp.comp (Computable.snd.comp Primrec.unpair.to_comp)))).of_eq
      fun _ => rfl
  obtain ⟨cF, hcF⟩ := Nat.Partrec.Code.exists_code.1 hF.partrec
  refine ⟨fun e => encode (curry cF e),
    (Primrec.encode.comp (primrec₂_curry.comp (Primrec.const cF) Primrec.id)).to_comp, ?_⟩
  rintro e ⟨x, hx, hxA⟩
  -- a witness exists, so the search finds one
  obtain ⟨s₁, hs₁⟩ := evaln_complete.1 hx
  obtain ⟨s₂, hs₂⟩ := (hspec x).1 hxA
  have hw : leakWit bit e (Nat.pair x (max s₁ s₂)) = true := by
    simp only [leakWit, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨evaln_mono (le_max_left _ _) hs₁, hmono _ _ _ (le_max_right _ _) hs₂⟩
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (firstLeak_ne_zero bit e _ hw)
  have hwq := leakWit_of_firstLeak bit e _ q hq
  simp only [leakWit, Bool.and_eq_true, decide_eq_true_eq] at hwq
  refine ⟨q.unpair.1, evaln_sound hwq.1, (hspec _).2 ⟨_, hwq.2⟩, ?_⟩
  -- the leak semimeasure of `e` is `enum (k e)`
  have hcodes : CodesArray (encode (curry cF e)) (leakArr bit e) := by
    intro y t
    rw [ofNat_encode, eval_curry, hcF]
    simp [Nat.unpair_pair]
  have henum := enum_eq_of_codes hcodes (leakNu_tsum_le_one bit e) q.unpair.1
  rw [show (⨆ t, (leakArr bit e q.unpair.1 t : ℝ≥0∞) / 2 ^ t) = leakNu bit e q.unpair.1 from rfl,
    leakNu_of_some bit e _ q hq] at henum
  simp only [ite_true] at henum
  have := enum_le_mUniv (encode (curry cF e)) q.unpair.1
  rwa [henum, mul_one] at this

end Core

/-! ### Agents -/

/-- **Quantitative Rice under `m`.**  Let `S` be a nontrivial semantic property of agents whose
violations are c.e.  A program `e` accepts the agent `a` when it outputs `1` on `encode a`.
There is a computable `k` such that for every program `e`:

1. if `e` accepts some agent outside `S`, it accepts one, `a`, with `m(a) ≥ 2^-(k e + 1)`;
2. if `e` is total with outputs in `{0, 1}` and accepts no agent outside `S`, it rejects some
   agent in `S`, and that agent has positive `m`-weight. -/
theorem quantitative_rice_m (S : Set Agent) (hsem : SemanticAgent S) (hnt : Nontrivial' S)
    (hcore : REPred (· ∉ S)) :
    ∃ k : ℕ → ℕ, Computable k ∧ ∀ e : ℕ,
      ((∃ a : Agent, 1 ∈ eval (ofNat Code e) (encode a) ∧ a ∉ S) →
        ∃ a : Agent, 1 ∈ eval (ofNat Code e) (encode a) ∧ a ∉ S ∧ 2⁻¹ ^ (k e + 1) ≤ mUniv (encode a)) ∧
      ((∀ a : Agent, ∃ b : Bool, eval (ofNat Code e) (encode a) = Part.some (cond b 1 0)) →
        (∀ a : Agent, 1 ∈ eval (ofNat Code e) (encode a) → a ∈ S) →
        ∃ a ∈ S, 1 ∉ eval (ofNat Code e) (encode a) ∧ 0 < mUniv (encode a)) := by
  obtain ⟨bit, hbit, hmono, _, hspec⟩ := exists_stages_of_re_agent Sᶜ hcore
  obtain ⟨k, hk, hleak⟩ := leak_bound bit {n | ofNat Agent n ∈ Sᶜ} hmono hspec hbit
  refine ⟨k, hk, fun e => ⟨fun ⟨a, ha, haS⟩ => ?_, fun htot hsound => ?_⟩⟩
  · obtain ⟨x, hx, hxA, hb⟩ := hleak e ⟨encode a, ha, show ofNat Agent (encode a) ∈ Sᶜ by
      rw [ofNat_encode]; exact haS⟩
    refine ⟨ofNat Agent x, ?_, hxA, ?_⟩ <;> rw [encode_ofNat] <;> assumption
  · -- the filter decides its acceptance set; if that set were `S`, `S` would be decidable
    classical
    let out : Agent → ℕ := fun a => cond (Classical.choose (htot a)) 1 0
    have hout : Computable out := by
      have hp : Partrec fun a : Agent => eval (ofNat Code e) (encode a) :=
        (eval_part.comp (Computable.const (ofNat Code e)) Computable.encode).of_eq fun _ => rfl
      exact (hp.of_eq fun a => Classical.choose_spec (htot a) : Partrec fun a => Part.some (out a))
    have hacc : ∀ a, 1 ∈ eval (ofNat Code e) (encode a) ↔ out a = 1 := by
      intro a
      rw [Classical.choose_spec (htot a), Part.mem_some_iff]
      exact eq_comm
    by_contra hcon
    have hS : ∀ a, a ∈ S ↔ out a = 1 := fun a =>
      ⟨fun haS => by
        by_contra hne
        exact hcon ⟨a, haS, (hacc a).not.2 hne, mUniv_pos (encode a)⟩,
        fun h => hsound a ((hacc a).2 h)⟩
    have hdec : ComputablePred (· ∈ S) := by
      refine ComputablePred.computable_iff.2 ⟨fun a => decide (out a = 1),
        Primrec.eq.decide.to_comp.comp hout (Computable.const 1), funext fun a => ?_⟩
      simp [hS a]
    exact rice_agents S hsem hdec hnt

end RSI
