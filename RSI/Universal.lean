import RSI.RiskAsymmetry

/-!
# The universal lower semicomputable semimeasure

A **semimeasure** on `ℕ` is a weight `ν : ℕ → ℝ≥0∞` with `∑ ν ≤ 1`; the missing mass is the
probability of producing nothing.  It is **lower semicomputable** if it is the supremum of a
computable array of dyadic rationals, `ν x = ⨆ t, f x t / 2ᵗ`.

This module builds the discrete universal semimeasure `m` of Solomonoff and Levin
(Zvonkin–Levin 1970; Li–Vitányi, *An Introduction to Kolmogorov Complexity*, §4.3) by the
mixture route, without prefix-free machines, Kraft–Chaitin or the coding theorem:

1. Every code `i` determines a lower semicomputable approximation (`lscApprox`), read off from
   step-bounded evaluation and made monotone by taking running maxima.
2. **Trimming** (`trimVal`): the approximation of code `i` is used only up to the last stage at
   which its total stays `≤ 1`.  The result is always a semimeasure (`enum_tsum_le_one`), and
   it is unchanged when code `i` already approximates a semimeasure (`enum_eq_of_codes`).  So
   `enum i` runs through all lower semicomputable semimeasures (`exists_enum_eq`).
3. `m x = ∑ᵢ 2^-(i+1) · enum i x` is a semimeasure (`mUniv_tsum_le_one`) that **dominates**
   every lower semicomputable semimeasure up to a constant (`mUniv_dominates`), and is itself
   lower semicomputable (`mUniv_isLsc`).
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable
open scoped ENNReal

/-! ### Bounded maxima and sums -/

/-- `bmax g s = max_{t ≤ s} g t`. -/
def bmax (g : ℕ → ℕ) (s : ℕ) : ℕ := Nat.rec (g 0) (fun k acc => max acc (g (k + 1))) s

theorem le_bmax (g : ℕ → ℕ) {t s : ℕ} (h : t ≤ s) : g t ≤ bmax g s := by
  induction s with
  | zero => rw [Nat.le_zero.1 h]; exact le_rfl
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h' | h'
    · exact (ih (Nat.lt_succ_iff.1 h')).trans (le_max_left _ _)
    · rw [le_antisymm h h']; exact le_max_right _ _

theorem exists_bmax (g : ℕ → ℕ) (s : ℕ) : ∃ t ≤ s, bmax g s = g t := by
  induction s with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ s ih =>
    obtain ⟨t, ht, he⟩ := ih
    show ∃ t ≤ s + 1, max (bmax g s) (g (s + 1)) = g t
    rcases le_total (bmax g s) (g (s + 1)) with h | h
    · exact ⟨s + 1, le_rfl, max_eq_right h⟩
    · exact ⟨t, ht.trans (Nat.le_succ s), (max_eq_left h).trans he⟩

theorem computable_bmax {α : Type} [Primcodable α] {g : α → ℕ → ℕ} (hg : Computable₂ g)
    {n : α → ℕ} (hn : Computable n) : Computable fun a => bmax (g a) (n a) :=
  Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0))
    ((Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂)

theorem computable_bsum {α : Type} [Primcodable α] {g : α → ℕ → ℕ} (hg : Computable₂ g)
    {n : α → ℕ} (hn : Computable n) :
    Computable fun a => ∑ k ∈ Finset.range (n a), g a k := by
  have h := Computable.nat_rec (σ := ℕ) hn (Computable.const 0)
    ((Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂ :
        Computable₂ fun a (p : ℕ × ℕ) => p.2 + g a p.1)
  refine h.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]

/-! ### Dyadic arithmetic in `ℝ≥0∞` -/

theorem two_pow_ne_zero' (s : ℕ) : (2 : ℝ≥0∞) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero

theorem two_pow_ne_top' (s : ℕ) : (2 : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top

theorem dyadic_scale (w : ℕ) {t s : ℕ} (h : t ≤ s) :
    ((w * 2 ^ (s - t) : ℕ) : ℝ≥0∞) / 2 ^ s = (w : ℝ≥0∞) / 2 ^ t := by
  have : (2 : ℝ≥0∞) ^ s = 2 ^ (s - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [this]; push_cast
  rw [mul_comm (w : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ (two_pow_ne_zero' _) (two_pow_ne_top' _)]

theorem dyadic_double {a b : ℕ} (h : 2 * a ≤ b) (s : ℕ) :
    (a : ℝ≥0∞) / 2 ^ s ≤ (b : ℝ≥0∞) / 2 ^ (s + 1) := by
  have : (a : ℝ≥0∞) / 2 ^ s = ((2 * a : ℕ) : ℝ≥0∞) / 2 ^ (s + 1) := by
    rw [pow_succ']; push_cast
    rw [ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
  rw [this]; exact ENNReal.div_le_div_right (by exact_mod_cast h) _

theorem dyadic_mono {a b : ℕ} (h : a ≤ b) (s : ℕ) : (a : ℝ≥0∞) / 2 ^ s ≤ (b : ℝ≥0∞) / 2 ^ s :=
  ENNReal.div_le_div_right (by exact_mod_cast h) _

/-! ### Lower semicomputable semimeasures -/

/-- `ν` is a **lower semicomputable semimeasure**: total mass at most `1`, and `ν x` is the
supremum of a computable array of dyadic rationals `f x t / 2ᵗ`. -/
def IsLscSemimeasure (ν : ℕ → ℝ≥0∞) : Prop :=
  (∑' x, ν x ≤ 1) ∧
    ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ x, ν x = ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t

/-! ### Step 1: the approximation read off from a code -/

/-- What code `i` has output at `(x, t)` after `s` steps, rescaled to denominator `2 ^ s`. -/
def rawApprox (i x s t : ℕ) : ℕ := (evaln s (ofNat Code i) (Nat.pair x t)).getD 0 * 2 ^ (s - t)

/-- The stage-`s` numerator for code `i` at `x`: the best of the outputs seen so far. -/
def lscApprox (i x s : ℕ) : ℕ := bmax (rawApprox i x s) s

/-- Code `i` computes the total array `f` (on paired inputs). -/
def CodesArray (i : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ x t, eval (ofNat Code i) (Nat.pair x t) = Part.some (f x t)

theorem rawApprox_succ_ge (i x s t : ℕ) (ht : t ≤ s) :
    2 * rawApprox i x s t ≤ rawApprox i x (s + 1) t := by
  unfold rawApprox
  cases h : evaln s (ofNat Code i) (Nat.pair x t) with
  | none => simp
  | some w =>
    have h' : evaln (s + 1) (ofNat Code i) (Nat.pair x t) = some w :=
      evaln_mono (Nat.le_succ s) h
    simp only [h', Option.getD_some]
    rw [show s + 1 - t = (s - t) + 1 by omega, pow_succ]
    exact le_of_eq (by ring)

theorem lscVal_le_succ (i x s : ℕ) :
    (lscApprox i x s : ℝ≥0∞) / 2 ^ s ≤ (lscApprox i x (s + 1) : ℝ≥0∞) / 2 ^ (s + 1) := by
  obtain ⟨t, ht, he⟩ := exists_bmax (rawApprox i x s) s
  apply dyadic_double
  rw [lscApprox, he]
  exact (rawApprox_succ_ge i x s t ht).trans (le_bmax _ (ht.trans (Nat.le_succ s)))

theorem lscVal_mono (i x : ℕ) : Monotone fun s => (lscApprox i x s : ℝ≥0∞) / 2 ^ s :=
  monotone_nat_of_le_succ (lscVal_le_succ i x)

/-- If code `i` computes `f`, its approximations converge to `⨆ t, f x t / 2ᵗ`. -/
theorem iSup_lscVal {i : ℕ} {f : ℕ → ℕ → ℕ} (hf : CodesArray i f) (x : ℕ) :
    ⨆ s, (lscApprox i x s : ℝ≥0∞) / 2 ^ s = ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t := by
  apply le_antisymm
  · refine iSup_le fun s => ?_
    obtain ⟨t, ht, he⟩ := exists_bmax (rawApprox i x s) s
    rw [lscApprox, he, rawApprox]
    cases h : evaln s (ofNat Code i) (Nat.pair x t) with
    | none => simp
    | some w =>
      have hw : w = f x t := by
        have := evaln_sound h
        rw [hf x t] at this
        exact Part.mem_some_iff.1 this
      rw [Option.getD_some, dyadic_scale _ ht, hw]
      exact le_iSup (fun t => (f x t : ℝ≥0∞) / 2 ^ t) t
  · refine iSup_le fun t => ?_
    obtain ⟨k, hk⟩ := evaln_complete.1 (show f x t ∈ eval (ofNat Code i) (Nat.pair x t) by
      rw [hf x t]; exact Part.mem_some _)
    let s := max k t
    have hs : evaln s (ofNat Code i) (Nat.pair x t) = some (f x t) :=
      evaln_mono (le_max_left k t) hk
    have h1 : (f x t : ℝ≥0∞) / 2 ^ t = (rawApprox i x s t : ℝ≥0∞) / 2 ^ s := by
      rw [rawApprox, hs, Option.getD_some, dyadic_scale _ (le_max_right k t)]
    rw [h1]
    exact (dyadic_mono (le_bmax _ (le_max_right k t)) s).trans
      (le_iSup (fun s => (lscApprox i x s : ℝ≥0∞) / 2 ^ s) s)

/-! ### Step 2: trimming -/

/-- The stage-`s` numerator, restricted to `x < s`. -/
def cut (i x s : ℕ) : ℕ := if x < s then lscApprox i x s else 0

/-- The total stage-`s` numerator of code `i`. -/
def stageTotal (i s : ℕ) : ℕ := ∑ x ∈ Finset.range s, lscApprox i x s

/-- Stage `s` of code `i` is accepted if its total mass is at most `1`. -/
def accept (i s : ℕ) : Bool := decide (stageTotal i s ≤ 2 ^ s)

/-- The last accepted stage of code `i` up to `s` (stage `0` is always accepted). -/
def lastAcc (i s : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (accept i (k + 1)) (k + 1) acc) s

/-- The trimmed stage-`s` approximation of code `i` at `x`. -/
noncomputable def trimVal (i x s : ℕ) : ℝ≥0∞ := (cut i x (lastAcc i s) : ℝ≥0∞) / 2 ^ lastAcc i s

/-- The `i`-th lower semicomputable semimeasure. -/
noncomputable def enum (i x : ℕ) : ℝ≥0∞ := ⨆ s, trimVal i x s

theorem lastAcc_le (i s : ℕ) : lastAcc i s ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    show cond (accept i (s + 1)) (s + 1) (lastAcc i s) ≤ s + 1
    cases accept i (s + 1) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem lastAcc_mono (i : ℕ) : Monotone (lastAcc i) := by
  refine monotone_nat_of_le_succ fun s => ?_
  show lastAcc i s ≤ cond (accept i (s + 1)) (s + 1) (lastAcc i s)
  have := lastAcc_le i s
  cases accept i (s + 1) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem accept_lastAcc (i s : ℕ) : accept i (lastAcc i s) = true := by
  induction s with
  | zero => simp [lastAcc, accept, stageTotal]
  | succ s ih =>
    show accept i (cond (accept i (s + 1)) (s + 1) (lastAcc i s)) = true
    cases h : accept i (s + 1)
    · exact ih
    · exact h

theorem cutVal_mono (i x : ℕ) : Monotone fun s => (cut i x s : ℝ≥0∞) / 2 ^ s := by
  refine monotone_nat_of_le_succ fun s => ?_
  unfold cut
  by_cases hx : x < s
  · simp only [hx, Nat.lt_succ_of_lt hx, ite_true]; exact lscVal_le_succ i x s
  · simp [hx]

theorem trimVal_mono (i x : ℕ) : Monotone (trimVal i x) :=
  fun _ _ h => cutVal_mono i x (lastAcc_mono i h)

theorem sum_trimVal_le_one (i n s : ℕ) : ∑ x ∈ Finset.range n, trimVal i x s ≤ 1 := by
  set a := lastAcc i s
  have hacc : stageTotal i a ≤ 2 ^ a := of_decide_eq_true (accept_lastAcc i s)
  have hsum : ∑ x ∈ Finset.range n, cut i x a ≤ stageTotal i a := by
    calc ∑ x ∈ Finset.range n, cut i x a ≤ ∑ x ∈ Finset.range a, cut i x a := by
          refine Finset.sum_le_sum_of_ne_zero fun x _ hx => ?_
          unfold cut at hx
          by_contra h
          exact hx (by simp [show ¬ x < a from fun h' => h (Finset.mem_range.2 h')])
      _ = stageTotal i a := Finset.sum_congr rfl fun x hx => by
          simp [cut, Finset.mem_range.1 hx]
  simp only [trimVal]
  rw [show (∑ x ∈ Finset.range n, (cut i x a : ℝ≥0∞) / 2 ^ a) =
      ((∑ x ∈ Finset.range n, cut i x a : ℕ) : ℝ≥0∞) / 2 ^ a by
    rw [Nat.cast_sum]; simp only [div_eq_mul_inv, Finset.sum_mul]]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]; exact_mod_cast hsum.trans hacc

/-- **Trimming always yields a semimeasure.** -/
theorem enum_tsum_le_one (i : ℕ) : ∑' x, enum i x ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  simp only [enum]
  rw [ENNReal.finsetSum_iSup_of_monotone fun x => trimVal_mono i x]
  exact iSup_le fun s => sum_trimVal_le_one i n s

/-- **Trimming changes nothing when the code already approximates a semimeasure.** -/
theorem enum_eq_of_codes {i : ℕ} {f : ℕ → ℕ → ℕ} (hf : CodesArray i f)
    (hν : ∑' x, ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t ≤ 1) (x : ℕ) :
    enum i x = ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t := by
  have hacc : ∀ s, accept i s = true := by
    intro s
    refine decide_eq_true ?_
    have h1 : (stageTotal i s : ℝ≥0∞) / 2 ^ s ≤ 1 := by
      rw [stageTotal, Nat.cast_sum]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      calc ∑ y ∈ Finset.range s, (lscApprox i y s : ℝ≥0∞) * (2 ^ s)⁻¹
          ≤ ∑ y ∈ Finset.range s, ⨆ t, (f y t : ℝ≥0∞) / 2 ^ t := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [← div_eq_mul_inv, ← iSup_lscVal hf y]
            exact le_iSup (fun s => (lscApprox i y s : ℝ≥0∞) / 2 ^ s) s
        _ ≤ ∑' y, ⨆ t, (f y t : ℝ≥0∞) / 2 ^ t := ENNReal.sum_le_tsum _
        _ ≤ 1 := hν
    rw [ENNReal.div_le_iff (two_pow_ne_zero' s) (two_pow_ne_top' s), one_mul] at h1
    exact_mod_cast h1
  have hlast : ∀ s, lastAcc i s = s := by
    intro s
    induction s with
    | zero => rfl
    | succ s _ =>
      show cond (accept i (s + 1)) (s + 1) (lastAcc i s) = s + 1
      rw [hacc]; rfl
  rw [← iSup_lscVal hf x, enum]
  simp only [trimVal, hlast]
  apply le_antisymm
  · refine iSup_le fun s => (dyadic_mono ?_ s).trans
      (le_iSup (fun s => (lscApprox i x s : ℝ≥0∞) / 2 ^ s) s)
    unfold cut; split_ifs <;> omega
  · refine iSup_le fun s => ?_
    have h1 : (lscApprox i x s : ℝ≥0∞) / 2 ^ s ≤
        (lscApprox i x (max s (x + 1)) : ℝ≥0∞) / 2 ^ max s (x + 1) :=
      lscVal_mono i x (le_max_left s (x + 1))
    have h2 : (lscApprox i x (max s (x + 1)) : ℝ≥0∞) / 2 ^ max s (x + 1) =
        (cut i x (max s (x + 1)) : ℝ≥0∞) / 2 ^ max s (x + 1) := by
      simp [cut, show x < max s (x + 1) by omega]
    rw [h2] at h1
    exact h1.trans (le_iSup (fun s => (cut i x s : ℝ≥0∞) / 2 ^ s) (max s (x + 1)))

/-! ### Every lower semicomputable semimeasure is enumerated -/

/-- **Every lower semicomputable semimeasure is some `enum i`.** -/
theorem exists_enum_eq {ν : ℕ → ℝ≥0∞} (hν : IsLscSemimeasure ν) : ∃ i, enum i = ν := by
  obtain ⟨hsum, f, hf, hνf⟩ := hν
  have hp : Partrec fun n : ℕ => (Part.some (f n.unpair.1 n.unpair.2) : Part ℕ) :=
    (hf.comp (Computable.fst.comp Primrec.unpair.to_comp)
      (Computable.snd.comp Primrec.unpair.to_comp)).partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hp
  have hcodes : CodesArray (encode c) f := by
    intro x t
    rw [ofNat_encode, hc]
    simp [Nat.unpair_pair]
  have hν' : ∑' x, ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t ≤ 1 := by
    rw [show (fun x => ⨆ t, (f x t : ℝ≥0∞) / 2 ^ t) = ν from (funext hνf).symm]; exact hsum
  exact ⟨encode c, funext fun x => (enum_eq_of_codes hcodes hν' x).trans (hνf x).symm⟩

/-! ### Uniform computability of the trimmed approximations -/

/-- The trimmed stage-`s` numerator, over denominator `2 ^ s`. -/
def trimNum (i x s : ℕ) : ℕ := cut i x (lastAcc i s) * 2 ^ (s - lastAcc i s)

theorem trimVal_eq (i x s : ℕ) : trimVal i x s = (trimNum i x s : ℝ≥0∞) / 2 ^ s :=
  (dyadic_scale _ (lastAcc_le i s)).symm

theorem primrec_rawApprox :
    Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => rawApprox q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hs : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => ofNat Code q.1.1 :=
    (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => Nat.pair q.1.2.1 q.2 :=
    Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have harg : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
      ((q.1.2.2, ofNat Code q.1.1), Nat.pair q.1.2.1 q.2) := (hs.pair hi).pair hn
  have he : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
      evaln q.1.2.2 (ofNat Code q.1.1) (Nat.pair q.1.2.1 q.2) := primrec_evaln.comp harg
  have hg : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
      (evaln q.1.2.2 (ofNat Code q.1.1) (Nat.pair q.1.2.1 q.2)).getD 0 :=
    Primrec.option_getD.comp he (Primrec.const 0)
  have hp : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => 2 ^ (q.1.2.2 - q.2) :=
    primrec_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp hs Primrec.snd)
  exact Primrec.nat_mul.comp hg hp

theorem computable_lscApprox : Computable fun p : ℕ × ℕ × ℕ => lscApprox p.1 p.2.1 p.2.2 := by
  have hg : Computable₂ fun (p : ℕ × ℕ × ℕ) (t : ℕ) => rawApprox p.1 p.2.1 p.2.2 t :=
    primrec_rawApprox.to_comp
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  exact (computable_bmax (g := fun (p : ℕ × ℕ × ℕ) (t : ℕ) => rawApprox p.1 p.2.1 p.2.2 t) hg hn).of_eq
    fun _ => rfl

theorem computable_stageTotal : Computable fun p : ℕ × ℕ => stageTotal p.1 p.2 := by
  have harg : Computable fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.2, q.1.2) :=
    (Computable.fst.comp Computable.fst).pair (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have hg : Computable₂ fun (p : ℕ × ℕ) (x : ℕ) => lscApprox p.1 x p.2 :=
    (computable_lscApprox.comp harg).of_eq fun _ => rfl
  exact (computable_bsum (g := fun (p : ℕ × ℕ) (x : ℕ) => lscApprox p.1 x p.2) hg
    Computable.snd).of_eq fun _ => rfl

theorem computable_accept : Computable fun p : ℕ × ℕ => accept p.1 p.2 := by
  have hp : Computable fun p : ℕ × ℕ => 2 ^ p.2 :=
    primrec_pow.to_comp.comp (Computable.const 2) Computable.snd
  exact (Primrec.nat_le.decide.to_comp.comp computable_stageTotal hp).of_eq fun _ => rfl

theorem computable_lastAcc : Computable fun p : ℕ × ℕ => lastAcc p.1 p.2 := by
  have hk : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 + 1 :=
    Computable.succ.comp (Computable.fst.comp Computable.snd)
  have hc : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => accept q.1.1 (q.2.1 + 1) :=
    (computable_accept.comp ((Computable.fst.comp Computable.fst).pair hk)).of_eq fun _ => rfl
  have hh : Computable₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) => cond (accept p.1 (q.1 + 1)) (q.1 + 1) q.2 :=
    (Computable.cond hc hk (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.nat_rec (σ := ℕ) (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => cond (accept p.1 (q.1 + 1)) (q.1 + 1) q.2)
    Computable.snd (Computable.const 0) hh).of_eq fun _ => rfl

theorem computable_trimNum : Computable fun p : ℕ × ℕ × ℕ => trimNum p.1 p.2.1 p.2.2 := by
  have hl : Computable fun p : ℕ × ℕ × ℕ => lastAcc p.1 p.2.2 :=
    (computable_lastAcc.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))).of_eq
      fun _ => rfl
  have hx : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hlt : Computable fun p : ℕ × ℕ × ℕ => decide (p.2.1 < lastAcc p.1 p.2.2) :=
    Primrec.nat_lt.decide.to_comp.comp hx hl
  have hv : Computable fun p : ℕ × ℕ × ℕ => lscApprox p.1 p.2.1 (lastAcc p.1 p.2.2) :=
    (computable_lscApprox.comp (Computable.fst.pair (hx.pair hl))).of_eq fun _ => rfl
  have hcut : Computable fun p : ℕ × ℕ × ℕ => cut p.1 p.2.1 (lastAcc p.1 p.2.2) := by
    refine (Computable.cond hlt hv (Computable.const 0)).of_eq fun p => ?_
    simp only [cut, Bool.cond_decide]
  have hp : Computable fun p : ℕ × ℕ × ℕ => 2 ^ (p.2.2 - lastAcc p.1 p.2.2) :=
    primrec_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_sub.to_comp.comp (Computable.snd.comp Computable.snd) hl)
  exact (Primrec.nat_mul.to_comp.comp hcut hp).of_eq fun _ => rfl

/-- **Each `enum i` is a lower semicomputable semimeasure.** -/
theorem enum_isLsc (i : ℕ) : IsLscSemimeasure (enum i) := by
  refine ⟨enum_tsum_le_one i, fun x s => trimNum i x s, ?_, fun x => ?_⟩
  · exact (computable_trimNum.comp ((Computable.const i).pair Computable.id)).of_eq fun _ => rfl
  · simp only [enum, trimVal_eq]

/-! ### Step 3: the universal semimeasure -/

/-- The **universal semimeasure** `m x = ∑ᵢ 2^-(i+1) · enum i x`. -/
noncomputable def mUniv (x : ℕ) : ℝ≥0∞ := ∑' i, 2⁻¹ ^ (i + 1) * enum i x

theorem tsum_two_inv_pow_succ : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **`m` is a semimeasure.** -/
theorem mUniv_tsum_le_one : ∑' x, mUniv x ≤ 1 := by
  simp only [mUniv]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  calc ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * ∑' x, enum i x ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * 1 :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (enum_tsum_le_one i)
    _ = 1 := by simp_rw [mul_one]; exact tsum_two_inv_pow_succ

theorem enum_le_mUniv (i x : ℕ) : 2⁻¹ ^ (i + 1) * enum i x ≤ mUniv x :=
  ENNReal.le_tsum (f := fun i => 2⁻¹ ^ (i + 1) * enum i x) i

/-- **Domination.**  Every lower semicomputable semimeasure is below a positive multiple of
`m`. -/
theorem mUniv_dominates {ν : ℕ → ℝ≥0∞} (hν : IsLscSemimeasure ν) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ x, c * ν x ≤ mUniv x := by
  obtain ⟨i, rfl⟩ := exists_enum_eq hν
  exact ⟨2⁻¹ ^ (i + 1), pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
    enum_le_mUniv i⟩

/-- The stage-`s` approximation of `m`, using codes `i < s`. -/
noncomputable def mStage (x s : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range s, 2⁻¹ ^ (i + 1) * trimVal i x s

theorem iSup_mStage (x : ℕ) : ⨆ s, mStage x s = mUniv x := by
  have hg : ∀ i, Monotone fun s => (2⁻¹ : ℝ≥0∞) ^ (i + 1) * trimVal i x s :=
    fun i _ _ h => mul_le_mul' le_rfl (trimVal_mono i x h)
  apply le_antisymm
  · refine iSup_le fun s => ?_
    calc mStage x s ≤ ∑ i ∈ Finset.range s, 2⁻¹ ^ (i + 1) * enum i x :=
          Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl (le_iSup (fun s => trimVal i x s) s)
      _ ≤ mUniv x := ENNReal.sum_le_tsum _
  · rw [mUniv, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    simp only [enum, ENNReal.mul_iSup]
    rw [ENNReal.finsetSum_iSup_of_monotone hg]
    refine iSup_le fun s => ?_
    calc ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ (i + 1) * trimVal i x s
        ≤ ∑ i ∈ Finset.range (max n s), 2⁻¹ ^ (i + 1) * trimVal i x (max n s) :=
          (Finset.sum_le_sum fun i _ => hg i (le_max_right n s)).trans
            (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left n s)))
      _ ≤ ⨆ s, mStage x s := le_iSup (fun s => mStage x s) (max n s)

theorem two_inv_pow_mul_div (a s i : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (i + 1) * ((a : ℝ≥0∞) / 2 ^ s) = (a : ℝ≥0∞) / 2 ^ (s + (i + 1)) := by
  calc (2⁻¹ : ℝ≥0∞) ^ (i + 1) * ((a : ℝ≥0∞) / 2 ^ s)
      = (a : ℝ≥0∞) * ((2 ^ (i + 1))⁻¹ * (2 ^ s)⁻¹) := by
        rw [← ENNReal.inv_pow, div_eq_mul_inv]; ring
    _ = (a : ℝ≥0∞) * (2 ^ (i + 1) * 2 ^ s)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (two_pow_ne_zero' _)) (Or.inl (two_pow_ne_top' _))]
    _ = (a : ℝ≥0∞) / 2 ^ (s + (i + 1)) := by rw [div_eq_mul_inv, ← pow_add, add_comm]

/-- The numerator of `mStage x s` over `2 ^ (2s)`. -/
def mNum (x s : ℕ) : ℕ := ∑ i ∈ Finset.range s, trimNum i x s * 2 ^ (s - (i + 1))

theorem mStage_eq (x s : ℕ) : mStage x s = (mNum x s : ℝ≥0∞) / 2 ^ (2 * s) := by
  rw [mStage, mNum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [trimVal_eq, two_inv_pow_mul_div, ← div_eq_mul_inv,
    ← dyadic_scale (trimNum i x s) (show s + (i + 1) ≤ 2 * s by omega),
    show 2 * s - (s + (i + 1)) = s - (i + 1) by omega]

/-- The approximation of `m` at index `t`, over `2 ^ t` (stage `t / 2`). -/
def mApprox (x t : ℕ) : ℕ := mNum x (t / 2) * 2 ^ (t - 2 * (t / 2))

theorem mApprox_val (x t : ℕ) : (mApprox x t : ℝ≥0∞) / 2 ^ t = mStage x (t / 2) := by
  rw [mApprox, dyadic_scale _ (by omega), mStage_eq]

theorem computable_mNum : Computable fun p : ℕ × ℕ => mNum p.1 p.2 := by
  have harg : Computable fun q : (ℕ × ℕ) × ℕ => (q.2, q.1.1, q.1.2) :=
    Computable.snd.pair ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.comp Computable.fst))
  have ht : Computable fun q : (ℕ × ℕ) × ℕ => trimNum q.2 q.1.1 q.1.2 :=
    (computable_trimNum.comp harg).of_eq fun _ => rfl
  have hp : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ (q.1.2 - (q.2 + 1)) :=
    primrec_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_sub.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.succ.comp Computable.snd))
  have hg : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) => trimNum i p.1 p.2 * 2 ^ (p.2 - (i + 1)) :=
    (Primrec.nat_mul.to_comp.comp ht hp).of_eq fun _ => rfl
  exact (computable_bsum (g := fun (p : ℕ × ℕ) (i : ℕ) => trimNum i p.1 p.2 * 2 ^ (p.2 - (i + 1)))
    hg Computable.snd).of_eq fun _ => rfl

theorem computable_mApprox : Computable₂ mApprox := by
  have hhalf : Computable fun p : ℕ × ℕ => p.2 / 2 :=
    Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)
  have hn : Computable fun p : ℕ × ℕ => mNum p.1 (p.2 / 2) :=
    (computable_mNum.comp (Computable.fst.pair hhalf)).of_eq fun _ => rfl
  have hp : Computable fun p : ℕ × ℕ => 2 ^ (p.2 - 2 * (p.2 / 2)) :=
    primrec_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_sub.to_comp.comp Computable.snd
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hhalf))
  exact (Primrec.nat_mul.to_comp.comp hn hp).of_eq fun _ => rfl

/-- **`m` is lower semicomputable**, hence itself a lower semicomputable semimeasure. -/
theorem mUniv_isLsc : IsLscSemimeasure mUniv := by
  refine ⟨mUniv_tsum_le_one, mApprox, computable_mApprox, fun x => ?_⟩
  simp only [mApprox_val]
  rw [← iSup_mStage x]
  apply le_antisymm
  · exact iSup_le fun s => (congrArg (mStage x) (by omega : s = (2 * s) / 2)).le.trans
      (le_iSup (fun t => mStage x (t / 2)) (2 * s))
  · exact iSup_le fun t => le_iSup (fun s => mStage x s) (t / 2)

/-! ### `m` gives every point positive weight -/

/-- The geometric semimeasure `2^-(x+1)`, in lower semicomputable form. -/
def geomApprox (x t : ℕ) : ℕ := if x + 1 ≤ t then 2 ^ (t - (x + 1)) else 0

theorem iSup_geomApprox (x : ℕ) :
    ⨆ t, (geomApprox x t : ℝ≥0∞) / 2 ^ t = 2⁻¹ ^ (x + 1) := by
  have hval : ∀ t, x + 1 ≤ t → (geomApprox x t : ℝ≥0∞) / 2 ^ t = 2⁻¹ ^ (x + 1) := by
    intro t ht
    simp only [geomApprox, ht, ite_true]
    rw [show 2 ^ (t - (x + 1)) = 1 * 2 ^ (t - (x + 1)) by ring,
      dyadic_scale 1 ht, Nat.cast_one, one_div, ENNReal.inv_pow]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    by_cases ht : x + 1 ≤ t
    · rw [hval t ht]
    · simp [geomApprox, ht]
  · exact (hval (x + 1) le_rfl).symm.le.trans
      (le_iSup (fun t => (geomApprox x t : ℝ≥0∞) / 2 ^ t) (x + 1))

theorem geom_isLsc : IsLscSemimeasure fun x => 2⁻¹ ^ (x + 1) := by
  refine ⟨tsum_two_inv_pow_succ.le, geomApprox, ?_, fun x => (iSup_geomApprox x).symm⟩
  have h := Computable.cond
    (Primrec.nat_le.decide.to_comp.comp (Computable.succ.comp Computable.fst) Computable.snd)
    (primrec_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.succ.comp Computable.fst)))
    (Computable.const 0)
  refine h.of_eq fun p => ?_
  simp only [geomApprox, Bool.cond_decide]

/-- **`m` is positive everywhere.** -/
theorem mUniv_pos (x : ℕ) : 0 < mUniv x := by
  obtain ⟨c, hc, hdom⟩ := mUniv_dominates geom_isLsc
  refine lt_of_lt_of_le ?_ (hdom x)
  exact ENNReal.mul_pos hc (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)) |>.bot_lt
    |> fun h => h

end RSI
