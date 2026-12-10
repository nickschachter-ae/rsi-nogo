import RSI.MeasureRice

/-!
# Computable reals and the non-computability of semantic masses

Mathlib has no notion of a computable real number in the sense of computability theory.  We use
the standard one (Turing 1936; Rice 1954; Ko 1991; Weihrauch 2000, *Computable Analysis*): a real
is computable iff a computable function produces dyadic approximations with error `2⁻ⁿ`.
Probabilities are nonnegative, so we state it for nonnegative reals with natural-number
numerators, which avoids integer and rational arithmetic in the computability proofs:

  `IsComputableNonneg x  ↔  0 ≤ x ∧ ∃ f : ℕ → ℕ computable, ∀ n, |x - f n / 2ⁿ| ≤ 2⁻ⁿ`.

For a nonnegative real this is equivalent to the usual definition with integer numerators
(replace a negative numerator by `0`); that equivalence is folklore and not proved here.

**Main results.**  Let `μ` be the geometric measure on codes, `μ{c} = 2^-(encode c + 1)`
(`geometricWeight` in `MeasureRice`).

* `decidable_of_computable_mass`: if `A ⊆ ℕ` is c.e. and its geometric mass is a computable
  real, then `A` is decidable.  (Enumerate `A` until the mass found is within `2^-(k+3)` of the
  total; then `k ∈ A` iff `k` has appeared, because `k` alone weighs `2^-(k+1)`.)
* `mass_not_computable_of_re`: for every nontrivial semantic c.e. set of codes `S`, `μ(S)` is not
  a computable real.
* `mass_not_computable_of_coRe`: the same for co-c.e. `S`, using `μ(Sᶜ) = 1 - μ(S)`.

So the probability that a random program has a nontrivial c.e. or co-c.e. semantic property
is a non-computable real, which generalizes the non-computability of Chaitin's Ω from halting
to all such properties (non-computable, which is weaker than Ω's randomness).
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

/-! ### Computable nonnegative reals -/

/-- A nonnegative real is computable iff some computable `f : ℕ → ℕ` gives dyadic approximations
`f n / 2ⁿ` within `2⁻ⁿ`. -/
def IsComputableNonneg (x : ℝ) : Prop :=
  0 ≤ x ∧ ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, |x - (f n : ℝ) / 2 ^ n| ≤ 1 / 2 ^ n

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Sanity check: every natural number is a computable real. -/
theorem isComputableNonneg_natCast (m : ℕ) : IsComputableNonneg m := by
  refine ⟨Nat.cast_nonneg m, fun n => m * 2 ^ n, ?_, fun n => ?_⟩
  · exact (Primrec.nat_mul.comp (Primrec.const m)
      (primrec_pow.comp (Primrec.const 2) Primrec.id)).to_comp
  · have : ((m * 2 ^ n : ℕ) : ℝ) / 2 ^ n = m := by push_cast; field_simp
    rw [this, sub_self, abs_zero]; positivity

/-! ### The core argument on `ℕ` -/

/-- The geometric weight on `ℕ`. -/
noncomputable def gw (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

theorem gw_pos (k : ℕ) : 0 < gw k := by unfold gw; positivity

theorem summable_gw : Summable gw :=
  (summable_geometric_two.mul_left (1 / 2)).congr fun n => by unfold gw; ring

theorem summable_indicator_gw (A : Set ℕ) : Summable (A.indicator gw) :=
  Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun k _ => (gw_pos k).le) k)
    (fun k => Set.indicator_le_self' (fun k _ => (gw_pos k).le) k) summable_gw

/-- The geometric mass of `A ⊆ ℕ`. -/
noncomputable def muA (A : Set ℕ) : ℝ := ∑' k, A.indicator gw k

section Core

/- Stage `s` of an enumeration: `bit s k` says `k` has been enumerated by stage `s`. -/
variable (bit : ℕ → ℕ → Bool)

/-- The `k`-th summand of the stage-`s` numerator. -/
def stageTerm (s k : ℕ) : ℕ := cond (bit s k) (2 ^ (s - k - 1)) 0

/-- The stage-`s` numerator, accumulated over `k < j`. -/
def stageAcc (s j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + stageTerm bit s k) j

/-- The mass enumerated by stage `s` is `stageSum s / 2 ^ s`. -/
def stageSum (s : ℕ) : ℕ := stageAcc bit s s

theorem stageAcc_eq (s j : ℕ) :
    stageAcc bit s j = ∑ k ∈ Finset.range j, stageTerm bit s k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The mass enumerated by stage `s`, as a real. -/
noncomputable def stageMass (s : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range s).filter (fun k => bit s k = true), gw k

theorem stageMass_eq (s : ℕ) : stageMass bit s = (stageSum bit s : ℝ) / 2 ^ s := by
  rw [stageSum, stageAcc_eq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, stageMass,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hks : k < s := Finset.mem_range.1 hk
  cases hb : bit s k
  · simp [stageTerm, hb]
  · simp only [stageTerm, hb, Bool.cond_true, ite_true, gw]
    have h2 : (2 : ℝ) ^ s = 2 ^ (s - k - 1) * 2 ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h2]; push_cast
    field_simp
    rw [← mul_pow]; norm_num

theorem computable_stageSum (hbit : Computable₂ bit) : Computable (stageSum bit) := by
  have hterm : Computable₂ (stageTerm bit) := by
    have hp : Computable₂ fun s k : ℕ => 2 ^ (s - k - 1) :=
      (primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
          (Primrec.const 1))).to_comp
    exact Computable.cond hbit hp (Computable.const 0)
  have : Computable fun s => Nat.rec (motive := fun _ => ℕ) ((fun _ => 0) s)
      (fun y IH => (fun s (p : ℕ × ℕ) => p.2 + stageTerm bit s p.1) s (y, IH)) ((fun s => s) s) :=
    Computable.nat_rec Computable.id (Computable.const 0)
      ((Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hterm.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)
  exact this

variable (A : Set ℕ)
variable (hmono : ∀ s t k, s ≤ t → bit s k = true → bit t k = true)
variable (hbound : ∀ s k, bit s k = true → k < s)
variable (hspec : ∀ k, k ∈ A ↔ ∃ s, bit s k = true)

include hspec in
/-- A point of `A` not yet enumerated adds its whole weight on top of the stage mass. -/
theorem stageMass_add_le (s k : ℕ) (hk : k ∈ A) (hb : bit s k = false) :
    stageMass bit s + gw k ≤ muA A := by
  classical
  let T := (Finset.range s).filter (fun j => bit s j = true)
  have hkT : k ∉ T := by simp [T, hb]
  have h1 : ∑ j ∈ insert k T, A.indicator gw j ≤ muA A :=
    (summable_indicator_gw A).sum_le_tsum _ fun j _ =>
      Set.indicator_nonneg (fun j _ => (gw_pos j).le) j
  rw [Finset.sum_insert hkT, Set.indicator_of_mem hk] at h1
  have h2 : ∑ j ∈ T, A.indicator gw j = stageMass bit s := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : bit s j = true := (Finset.mem_filter.1 hj).2
    rw [Set.indicator_of_mem ((hspec j).2 ⟨s, this⟩)]
  linarith

include hmono hbound hspec in
/-- The stage masses approach the total mass. -/
theorem exists_stageMass_gt (δ : ℝ) (hδ : 0 < δ) : ∃ s, muA A - δ < stageMass bit s := by
  classical
  obtain ⟨G, hG⟩ :=
    ((summable_indicator_gw A).hasSum.eventually (Metric.ball_mem_nhds _ hδ)).exists
  rw [Real.dist_eq, abs_sub_lt_iff] at hG
  let st : ℕ → ℕ := fun j => if h : j ∈ A then Classical.choose ((hspec j).1 h) else 0
  let s := G.sup st
  refine ⟨s, ?_⟩
  have hsub : ∑ j ∈ G, A.indicator gw j ≤ stageMass bit s := by
    rw [← Finset.sum_filter_add_sum_filter_not G (· ∈ A)]
    have hzero : ∑ j ∈ G.filter (· ∉ A), A.indicator gw j = 0 :=
      Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (Finset.mem_filter.1 hj).2 _
    rw [hzero, add_zero]
    have hcongr : ∑ j ∈ G.filter (· ∈ A), A.indicator gw j = ∑ j ∈ G.filter (· ∈ A), gw j :=
      Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (Finset.mem_filter.1 hj).2 _
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => (gw_pos j).le
    obtain ⟨hjG, hjA⟩ := Finset.mem_filter.1 hj
    have hst : bit (st j) j = true := by
      simp only [st, hjA, ↓reduceDIte]; exact Classical.choose_spec ((hspec j).1 hjA)
    have hbs : bit s j = true := hmono _ _ _ (Finset.le_sup (f := st) hjG) hst
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hbound _ _ hbs), hbs⟩
  show ∑' b, A.indicator gw b - δ < _
  linarith [hG.2]

/- `f` approximates the mass of `A`. -/
variable (f : ℕ → ℕ) (hf : ∀ n, |muA A - (f n : ℝ) / 2 ^ n| ≤ 1 / 2 ^ n)

/-- The stopping test at precision `n`: the stage-`s` mass is at least `f n / 2ⁿ - 2 / 2ⁿ`. -/
def stopTest (n s : ℕ) : Bool :=
  decide (f n * 2 ^ s ≤ stageSum bit s * 2 ^ n + 2 * 2 ^ s)

theorem stopTest_iff (n s : ℕ) :
    stopTest bit f n s = true ↔
      (f n : ℝ) / 2 ^ n - 2 / 2 ^ n ≤ stageMass bit s := by
  rw [stageMass_eq, stopTest, decide_eq_true_iff, ← @Nat.cast_le ℝ, div_sub_div_same,
    div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  constructor <;> intro h <;> nlinarith [show (0 : ℝ) < 2 ^ n by positivity,
    show (0 : ℝ) < 2 ^ s by positivity]

include hmono hbound hspec hf in
theorem exists_stop (n : ℕ) : ∃ s, stopTest bit f n s = true := by
  obtain ⟨s, hs⟩ := exists_stageMass_gt bit A hmono hbound hspec (1 / 2 ^ n) (by positivity)
  refine ⟨s, (stopTest_iff bit f n s).2 ?_⟩
  have := (abs_le.1 (hf n)).1
  have h2 : (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n := by ring
  linarith

include hspec hf in
/-- Once the test passes at precision `k + 3`, membership of `k` has been settled. -/
theorem mem_iff_of_stop (k s : ℕ) (hs : stopTest bit f (k + 3) s = true) :
    k ∈ A ↔ bit s k = true := by
  refine ⟨fun hk => ?_, fun hb => (hspec k).2 ⟨s, hb⟩⟩
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have h1 := stageMass_add_le bit A hspec s k hk hb
  have h2 := (stopTest_iff bit f (k + 3) s).1 hs
  have h3 := (abs_le.1 (hf (k + 3))).2
  have hgw : gw k = 8 * (1 / 2 ^ (k + 3)) / 2 := by
    unfold gw; rw [pow_add, pow_add]; field_simp; rw [mul_assoc, ← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 1 / 2 ^ (k + 3) := by positivity
  have h4 : (2 : ℝ) / 2 ^ (k + 3) = 2 * (1 / 2 ^ (k + 3)) := by ring
  rw [hgw] at h1
  linarith

include hmono hbound hspec hf in
/-- **A c.e. set of computable geometric mass is decidable.** -/
theorem decidable_of_computable_mass (hbit : Computable₂ bit) (hfc : Computable f) :
    ComputablePred (· ∈ A) := by
  classical
  have hstop : Computable₂ (stopTest bit f) := by
    have hl : Computable₂ fun n s => f n * 2 ^ s :=
      Primrec.nat_mul.to_comp.comp (hfc.comp Computable.fst)
        (primrec_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hr : Computable₂ fun n s => stageSum bit s * 2 ^ n + 2 * 2 ^ s :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp ((computable_stageSum bit hbit).comp Computable.snd)
          (primrec_pow.to_comp.comp (Computable.const 2) Computable.fst))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (primrec_pow.to_comp.comp (Computable.const 2) Computable.snd))
    exact Primrec.nat_le.decide.to_comp.comp hl hr
  let sk : ℕ → ℕ := fun k => Nat.find (exists_stop bit A hmono hbound hspec f hf (k + 3))
  let g : ℕ → Bool := fun k => bit (sk k) k
  have hsk : ∀ k, sk k ∈ Nat.rfind fun s => (Part.some (stopTest bit f (k + 3) s) : Part Bool) := by
    intro k
    refine Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩
    · exact Part.mem_some_iff.2
        (Nat.find_spec (exists_stop bit A hmono hbound hspec f hf (k + 3))).symm
    · have := Nat.find_min (exists_stop bit A hmono hbound hspec f hf (k + 3)) hm
      rw [Bool.not_eq_true] at this
      exact Part.mem_some_iff.2 this.symm
  have hg : Computable g := by
    have hp : Partrec₂ fun k s => (Part.some (stopTest bit f (k + 3) s) : Part Bool) :=
      Computable₂.partrec₂ (hstop.comp (Computable.succ.comp (Computable.succ.comp
        (Computable.succ.comp Computable.fst))) Computable.snd)
    have hr : Partrec fun k => (Nat.rfind fun s => (Part.some (stopTest bit f (k + 3) s))).map
        fun s => bit s k :=
      (Partrec.rfind hp).map ((hbit.comp Computable.snd Computable.fst).to₂)
    refine hr.of_eq fun k => ?_
    rw [Part.eq_some_iff.2 (hsk k)]
    rfl
  refine ComputablePred.computable_iff.2 ⟨g, hg, funext fun k => propext ?_⟩
  exact mem_iff_of_stop bit A hspec f hf k (sk k)
    (Nat.find_spec (exists_stop bit A hmono hbound hspec f hf (k + 3)))

end Core

/-! ### From codes to `ℕ` -/

/-- The geometric mass of a set of codes. -/
noncomputable def codeMass (S : Set Code) : ℝ := ∑' c, S.indicator geometricWeight c

theorem codeMass_eq_muA (S : Set Code) : codeMass S = muA {k | ofNat Code k ∈ S} := by
  rw [codeMass, muA, ← (Denumerable.eqv Code).symm.tsum_eq]
  refine tsum_congr fun k => ?_
  have hk : (Denumerable.eqv Code).symm k = ofNat Code k := rfl
  by_cases h : ofNat Code k ∈ S
  · rw [hk, Set.indicator_of_mem h, Set.indicator_of_mem (show k ∈ {k | ofNat Code k ∈ S} from h)]
    simp [geometricWeight, gw, encode_ofNat]
  · rw [hk, Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show k ∉ {k | ofNat Code k ∈ S} from h)]

/-- A c.e. set of codes has a computable, monotone, bounded stage enumeration of its indices. -/
theorem exists_stages_of_re (S : Set Code) (hre : REPred (· ∈ S)) :
    ∃ bit : ℕ → ℕ → Bool, Computable₂ bit ∧
      (∀ s t k, s ≤ t → bit s k = true → bit t k = true) ∧
      (∀ s k, bit s k = true → k < s) ∧
      (∀ k, k ∈ {k | ofNat Code k ∈ S} ↔ ∃ s, bit s k = true) := by
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.1 hre
  have hdom : ∀ k, (eval c₀ k).Dom ↔ ofNat Code k ∈ S := by
    intro k
    rw [hc₀]
    simp [Denumerable.decode_eq_ofNat]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  refine ⟨fun s k => (evaln s c₀ k).isSome, ?_, ?_, ?_, ?_⟩
  · have : Primrec fun p : ℕ × ℕ => (evaln p.1 c₀ p.2).isSome :=
      Primrec.option_isSome.comp
        (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c₀)).pair Primrec.snd))
    exact this.to_comp
  · intro s t k hst h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact Option.isSome_iff_exists.2 ⟨x, evaln_mono hst hx⟩
  · intro s k h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact evaln_bound hx
  · intro k
    show ofNat Code k ∈ S ↔ _
    rw [← hdom, Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, hs⟩ := evaln_complete.1 hx
      exact ⟨s, Option.isSome_iff_exists.2 ⟨x, hs⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨x, evaln_sound hx⟩

/-- **A c.e. set of codes of computable geometric mass is decidable.** -/
theorem decidable_of_re_of_computable (S : Set Code) (hre : REPred (· ∈ S))
    (hc : IsComputableNonneg (codeMass S)) : ComputablePred (· ∈ S) := by
  obtain ⟨bit, hbit, hmono, hbound, hspec⟩ := exists_stages_of_re S hre
  obtain ⟨_, f, hfc, hf⟩ := hc
  rw [codeMass_eq_muA] at hf
  have hA := decidable_of_computable_mass bit {k | ofNat Code k ∈ S} hmono hbound hspec f hf
    hbit hfc
  obtain ⟨g, hg, hgA⟩ := ComputablePred.computable_iff.1 hA
  refine ComputablePred.computable_iff.2 ⟨fun c => g (encode c), hg.comp Computable.encode,
    funext fun c => ?_⟩
  have := congrFun hgA (encode c)
  simp only [Set.mem_ofPred_eq, ofNat_encode] at this
  exact this

/-- **The mass of a nontrivial semantic c.e. property is not computable.** -/
theorem mass_not_computable_of_re (S : Set Code) (hsem : SemanticCode S) (hnt : Nontrivial' S)
    (hre : REPred (· ∈ S)) : ¬ IsComputableNonneg (codeMass S) := fun hc =>
  rice_codes S hsem (decidable_of_re_of_computable S hre hc) hnt

/-! ### Co-c.e. properties -/

theorem tsum_geometricWeight_code : ∑' c : Code, geometricWeight c = 1 := by
  rw [← (Denumerable.eqv Code).symm.tsum_eq]
  have : ∀ k, geometricWeight ((Denumerable.eqv Code).symm k) = (1 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    show (1 / 2 : ℝ) ^ (encode (ofNat Code k) + 1) = _
    rw [encode_ofNat, pow_succ']
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]; norm_num

theorem codeMass_compl (S : Set Code) : codeMass Sᶜ = 1 - codeMass S := by
  have hs : ∀ T : Set Code, Summable (T.indicator geometricWeight) := fun T =>
    Summable.of_nonneg_of_le
      (fun c => Set.indicator_nonneg (fun c _ => (geometricWeight_weight.1 c)) c)
      (fun c => Set.indicator_le_self' (fun c _ => geometricWeight_weight.1 c) c)
      geometricWeight_weight.2
  have h := (hs S).tsum_add (hs Sᶜ)
  rw [show (fun c => S.indicator geometricWeight c + Sᶜ.indicator geometricWeight c) =
      geometricWeight from funext fun c => Set.indicator_self_add_compl_apply S _ c,
    tsum_geometricWeight_code] at h
  rw [codeMass, codeMass]; linarith

theorem codeMass_le_one (S : Set Code) : codeMass S ≤ 1 := by
  have := codeMass_compl S
  have h0 : 0 ≤ codeMass Sᶜ :=
    tsum_nonneg fun c => Set.indicator_nonneg (fun c _ => geometricWeight_weight.1 c) c
  linarith

/-- If `x ∈ [0, 1]` is computable, so is `1 - x`. -/
theorem isComputableNonneg_one_sub (x : ℝ) (hx1 : x ≤ 1) (hx : IsComputableNonneg x) :
    IsComputableNonneg (1 - x) := by
  obtain ⟨_, f, hfc, hf⟩ := hx
  refine ⟨by linarith, fun n => 2 ^ n - f n, ?_, fun n => ?_⟩
  · exact Primrec.nat_sub.to_comp.comp (primrec_pow.to_comp.comp (Computable.const 2)
      Computable.id) hfc
  · have hpos : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨h1, h2⟩ := abs_le.1 (hf n)
    show |1 - x - ((2 ^ n - f n : ℕ) : ℝ) / 2 ^ n| ≤ 1 / 2 ^ n
    rcases le_total (f n) (2 ^ n) with hle | hle
    · rw [Nat.cast_sub hle]; push_cast
      rw [abs_le]; constructor
      · have : (1 : ℝ) - x - (2 ^ n - f n) / 2 ^ n = -(x - f n / 2 ^ n) := by field_simp; ring
        rw [this]; linarith
      · have : (1 : ℝ) - x - (2 ^ n - f n) / 2 ^ n = -(x - f n / 2 ^ n) := by field_simp; ring
        rw [this]; linarith
    · rw [Nat.sub_eq_zero_of_le hle]; simp only [Nat.cast_zero, zero_div, sub_zero]
      have hge : (1 : ℝ) ≤ f n / 2 ^ n := by
        rw [le_div_iff₀ hpos, one_mul]; exact_mod_cast hle
      rw [abs_le]; constructor <;> linarith

/-- **The mass of a nontrivial semantic co-c.e. property is not computable.** -/
theorem mass_not_computable_of_coRe (S : Set Code) (hsem : SemanticCode S)
    (hnt : Nontrivial' S) (hcore : REPred (· ∉ S)) : ¬ IsComputableNonneg (codeMass S) := by
  intro hc
  have hsemc : SemanticCode Sᶜ := fun c d h => not_congr (hsem c d h)
  have hntc : Nontrivial' Sᶜ := ⟨fun h => hnt.2 (Set.compl_empty_iff.1 h),
    fun h => hnt.1 (Set.compl_univ_iff.1 h)⟩
  have hc' : IsComputableNonneg (codeMass Sᶜ) := by
    rw [codeMass_compl]; exact isComputableNonneg_one_sub _ (codeMass_le_one S) hc
  exact mass_not_computable_of_re Sᶜ hsemc hntc hcore hc'

/-! ### Example: halting -/

/-- **The probability that a random program halts on input `n` is not a computable real**
(under the geometric measure on Mathlib's numbering). -/
theorem halting_mass_not_computable (n : ℕ) :
    ¬ IsComputableNonneg (codeMass {c | (eval c n).Dom}) := by
  have hsem : SemanticCode {c | (eval c n).Dom} := fun c d h => by
    show (eval c n).Dom ↔ (eval d n).Dom
    rw [show eval c = eval d from h]
  have hnt : Nontrivial' {c | (eval c n).Dom} := by
    constructor
    · intro h
      apply ComputablePred.halting_problem n
      refine ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, funext fun c => ?_⟩
      have : c ∉ {c | (eval c n).Dom} := by rw [h]; exact id
      exact propext ⟨fun hc => absurd hc this, fun h => absurd h (by simp)⟩
    · intro h
      apply ComputablePred.halting_problem n
      refine ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, funext fun c => ?_⟩
      have : c ∈ {c | (eval c n).Dom} := by rw [h]; trivial
      exact propext ⟨fun _ => rfl, fun _ => this⟩
  exact mass_not_computable_of_re _ hsem hnt (ComputablePred.halting_problem_re n)

end RSI
