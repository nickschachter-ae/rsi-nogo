import RSI.AgentMass

/-!
# Risk can be bounded from below, safety cannot

Under independent proposals from the geometric weight on agents (`Survival.iidKernel geomW`),
a property `S` survives `N` steps with probability exactly `w ^ N`, where `w = w(S)` is its
mass (`Survival.iid_geometric_survival`), so the probability of having left `S` within `N`
steps is `F_N = 1 - w ^ N`.  `AgentMass` shows that `w` is not a computable real when `S` is a
nontrivial semantic property that is c.e. or co-c.e.

This module shows that for a **co-c.e.** `S` (one whose violations are finitely witnessed, the
usual form of a safety property such as "never outputs `x`"), the failure probability is
approximable from one side only:

* `IsLeftCe F_N`: a single program computes an increasing sequence of dyadic rationals, each a
  lower bound on `F_N`, converging to `F_N`.  So ever-better certified lower bounds on risk are
  available.
* `¬ IsRightCe F_N` for `N ≥ 1`: no program computes a sequence of upper bounds on `F_N` that
  converges to `F_N`, monotone or not.  Equivalently there is no convergent computable sequence of
  lower bounds on the survival probability `w ^ N`.  So any computable certificate of safety
  stays bounded away from the truth along some subsequence.
* Hence `F_N` is not a computable real.

The lower bounds come from enumerating violations.  The impossibility is a decision procedure:
from convergent upper bounds on `F_N`, together with the enumeration, one decides `Sᶜ`, against
Rice's theorem.  The procedure compares exact dyadic quantities, so no `N`-th roots are needed.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable
open Filter Topology
open scoped ENNReal

/-! ### One-sided computability -/

/-- The value of the dyadic rational `(m, e)`, namely `m / 2ᵉ`. -/
noncomputable def dy (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / 2 ^ p.2

/-- `x` is **left-c.e.** (lower semicomputable): a computable increasing sequence of dyadic
lower bounds converges to `x`. -/
def IsLeftCe (x : ℝ) : Prop :=
  ∃ f : ℕ → ℕ × ℕ, Computable f ∧ Monotone (fun s => dy (f s)) ∧ (∀ s, dy (f s) ≤ x) ∧
    Tendsto (fun s => dy (f s)) atTop (𝓝 x)

/-- `x` is **right-c.e.** (upper semicomputable): a computable sequence of dyadic upper bounds
converges to `x`.  Monotonicity is not required, which makes the negative results stronger. -/
def IsRightCe (x : ℝ) : Prop :=
  ∃ f : ℕ → ℕ × ℕ, Computable f ∧ (∀ t, x ≤ dy (f t)) ∧ Tendsto (fun t => dy (f t)) atTop (𝓝 x)

/-- A computable nonnegative real is right-c.e. -/
theorem isRightCe_of_computable {x : ℝ} (hx : IsComputableNonneg x) : IsRightCe x := by
  obtain ⟨_, f, hf, happrox⟩ := hx
  have hlow : ∀ n, x ≤ dy (f n + 1, n) := by
    intro n
    have := (abs_le.1 (happrox n)).2
    simp only [dy]; push_cast; rw [add_div]; linarith
  have hup : ∀ n, dy (f n + 1, n) ≤ x + 2 * (1 / 2 ^ n) := by
    intro n
    have := (abs_le.1 (happrox n)).1
    simp only [dy]; push_cast; rw [add_div]; linarith
  have h0 : Tendsto (fun n : ℕ => x + 2 * (1 / (2 : ℝ) ^ n)) atTop (𝓝 x) := by
    have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (this.const_mul 2).const_add x
    simp only [mul_zero, add_zero, one_div_pow] at this
    simpa only [one_div] using this
  refine ⟨fun n => (f n + 1, n), (Primrec.succ.to_comp.comp hf).pair Computable.id, hlow, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hlow hup

/-! ### Facts about the geometric mass on `ℕ` -/

theorem tsum_gw : ∑' k, gw k = 1 := by
  have : (fun k => gw k) = fun k => (1 / 2 : ℝ) * (1 / 2) ^ k :=
    funext fun k => by unfold gw; rw [pow_succ']
  rw [this, tsum_mul_left, tsum_geometric_two]; norm_num

theorem muA_add_compl (A : Set ℕ) : muA A + muA Aᶜ = 1 := by
  rw [muA, muA, ← (summable_indicator_gw A).tsum_add (summable_indicator_gw Aᶜ)]
  simp_rw [Set.indicator_self_add_compl_apply]
  exact tsum_gw

theorem muA_nonneg (A : Set ℕ) : 0 ≤ muA A :=
  tsum_nonneg fun k => Set.indicator_nonneg (fun k _ => (gw_pos k).le) k

theorem muA_le_one (A : Set ℕ) : muA A ≤ 1 := by
  linarith [muA_add_compl A, muA_nonneg Aᶜ]

theorem gw_le_muA (A : Set ℕ) (k : ℕ) (hk : k ∈ A) : gw k ≤ muA A := by
  have := (summable_indicator_gw A).le_tsum k fun j _ =>
    Set.indicator_nonneg (fun j _ => (gw_pos j).le) j
  rwa [Set.indicator_of_mem hk] at this

/-- A set missing a point has mass `< 1`. -/
theorem muA_lt_one (A : Set ℕ) (k : ℕ) (hk : k ∉ A) : muA A < 1 := by
  have := gw_le_muA Aᶜ k hk
  linarith [muA_add_compl A, gw_pos k]

/-! ### The core argument on `ℕ` -/

section Core

variable (bit : ℕ → ℕ → Bool) (A : Set ℕ)
variable (hmono : ∀ s t k, s ≤ t → bit s k = true → bit t k = true)
variable (hbound : ∀ s k, bit s k = true → k < s)
variable (hspec : ∀ k, k ∈ A ↔ ∃ s, bit s k = true)

include hspec in
theorem stageMass_le_muA (s : ℕ) : stageMass bit s ≤ muA A := by
  have h1 : ∑ j ∈ (Finset.range s).filter (fun k => bit s k = true), A.indicator gw j ≤ muA A :=
    (summable_indicator_gw A).sum_le_tsum _ fun j _ =>
      Set.indicator_nonneg (fun j _ => (gw_pos j).le) j
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Set.indicator_of_mem ((hspec j).2 ⟨s, (Finset.mem_filter.1 hj).2⟩)]

include hmono hbound in
theorem stageMass_mono : Monotone (stageMass bit) := by
  intro s t hst
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    have := hmono s t j hst (Finset.mem_filter.1 hj).2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hbound _ _ this), this⟩
  · intro j _ _; exact (gw_pos j).le

include hmono hbound hspec in
theorem tendsto_stageMass : Tendsto (stageMass bit) atTop (𝓝 (muA A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_stageMass_gt bit A hmono hbound hspec ε hε
  refine ⟨s, fun n hn => ?_⟩
  have h1 := stageMass_mono bit hmono hbound hn
  have h2 := stageMass_le_muA bit A hspec n
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

include hspec in
theorem stageSum_le (s : ℕ) : stageSum bit s ≤ 2 ^ s := by
  have h := (stageMass_le_muA bit A hspec s).trans (muA_le_one A)
  rw [stageMass_eq, div_le_one (by positivity)] at h
  exact_mod_cast h

/-! #### Lower bounds on the failure probability -/

/-- The stage-`s` lower bound on `1 - (1 - μ(A)) ^ N`, as a dyadic `(numerator, exponent)`. -/
def riskLow (N s : ℕ) : ℕ × ℕ := (2 ^ (s * N) - (2 ^ s - stageSum bit s) ^ N, s * N)

include hspec in
theorem dy_riskLow (N s : ℕ) : dy (riskLow bit N s) = 1 - (1 - stageMass bit s) ^ N := by
  have hS := stageSum_le bit A hspec s
  have hP : (2 ^ s - stageSum bit s) ^ N ≤ 2 ^ (s * N) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.sub_le _ _) N
  simp only [dy, riskLow]
  rw [Nat.cast_sub hP, stageMass_eq]
  push_cast [Nat.cast_sub hS]
  rw [pow_mul, sub_div, div_self (by positivity), ← div_pow, sub_div, div_self (by positivity)]

theorem computable_riskLow (hbit : Computable₂ bit) (N : ℕ) : Computable (riskLow bit N) := by
  have hs := computable_stageSum bit hbit
  have pw : Computable₂ fun a b : ℕ => a ^ b := primrec_pow.to_comp
  have hsN : Computable fun s : ℕ => s * N :=
    Primrec.nat_mul.to_comp.comp Computable.id (Computable.const N)
  refine Computable.pair ?_ hsN
  exact Primrec.nat_sub.to_comp.comp (pw.comp (Computable.const 2) hsN)
    (pw.comp (Primrec.nat_sub.to_comp.comp (pw.comp (Computable.const 2) Computable.id) hs)
      (Computable.const N))

include hmono hbound hspec in
/-- **Risk is left-c.e.**  `1 - (1 - μ(A)) ^ N` is the limit of a computable increasing sequence
of dyadic lower bounds, for every c.e. `A` and every `N`. -/
theorem isLeftCe_risk (hbit : Computable₂ bit) (N : ℕ) : IsLeftCe (1 - (1 - muA A) ^ N) := by
  refine ⟨riskLow bit N, computable_riskLow bit hbit N, fun s t hst => ?_, fun s => ?_, ?_⟩
  · show dy _ ≤ dy _
    rw [dy_riskLow bit A hspec, dy_riskLow bit A hspec]
    have h1 := stageMass_mono bit hmono hbound hst
    have h2 := stageMass_le_muA bit A hspec t
    have h0 : 0 ≤ 1 - stageMass bit t := by linarith [muA_le_one A]
    exact sub_le_sub_left (pow_le_pow_left₀ h0 (by linarith) N) 1
  · rw [dy_riskLow bit A hspec]
    have h2 := stageMass_le_muA bit A hspec s
    have h0 : 0 ≤ 1 - muA A := by linarith [muA_le_one A]
    exact sub_le_sub_left (pow_le_pow_left₀ h0 (by linarith) N) 1
  · have := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (tendsto_stageMass bit A hmono hbound hspec)).pow N)
    refine this.congr fun s => ?_
    rw [dy_riskLow bit A hspec]

/-! #### No convergent upper bounds -/

/-- A comparison of dyadic quantities in `ℕ`, read in `ℝ`. -/
theorem nat_test_iff (B D U E N : ℕ) (hD : 0 < D) :
    B ^ N * 2 ^ E < (2 ^ E - U) * D ^ N ↔ ((B : ℝ) / D) ^ N < 1 - dy (U, E) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  simp only [dy]
  rcases le_total U (2 ^ E) with h | h
  · rw [← @Nat.cast_lt ℝ]
    push_cast [Nat.cast_sub h]
    rw [div_pow, one_sub_div hE.ne', div_lt_div_iff₀ (by positivity) hE]
  · rw [Nat.sub_eq_zero_of_le h, zero_mul]
    simp only [Nat.not_lt_zero, false_iff, not_lt]
    have : 1 - (U : ℝ) / 2 ^ E ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hE, one_mul]; exact_mod_cast h
    exact this.trans (by positivity)

include hspec in
/-- The numerator of the test, read in `ℝ`: the stage-`s` upper bound on `1 - μ(A)`, lowered by
the weight of `k`, cut off at `0`. -/
theorem riskB_eq (s k : ℕ) :
    ((((2 ^ s - stageSum bit s) * 2 ^ (k + 1) - 2 ^ s : ℕ)) : ℝ) / (2 ^ s * 2 ^ (k + 1) : ℕ) =
      max 0 ((1 - stageMass bit s) - gw k) := by
  have hS := stageSum_le bit A hspec s
  have hpos : (0 : ℝ) < 2 ^ s * 2 ^ (k + 1) := by positivity
  have key : (1 - stageMass bit s) - gw k =
      (((2 ^ s - stageSum bit s : ℕ) : ℝ) * 2 ^ (k + 1) - 2 ^ s) / (2 ^ s * 2 ^ (k + 1)) := by
    rw [stageMass_eq, Nat.cast_sub hS, show gw k = 1 / 2 ^ (k + 1) by unfold gw; rw [one_div_pow]]
    push_cast; field_simp
  rw [key]
  rcases le_total (2 ^ s) ((2 ^ s - stageSum bit s) * 2 ^ (k + 1)) with h | h
  · have h' : (2 : ℝ) ^ s ≤ ((2 ^ s - stageSum bit s : ℕ) : ℝ) * 2 ^ (k + 1) := by
      exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (div_nonneg (by linarith) hpos.le)]
    push_cast; ring
  · have h' : ((2 ^ s - stageSum bit s : ℕ) : ℝ) * 2 ^ (k + 1) ≤ 2 ^ s := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hpos.le)]
    simp

/-- The test for `k` at stage `s` of the enumeration and term `t` of the upper bounds: the
failure probability that `k ∈ A` would force exceeds the upper bound `u t`. -/
def riskTest' (u : ℕ → ℕ × ℕ) (N k s t : ℕ) : Bool :=
  decide (((2 ^ s - stageSum bit s) * 2 ^ (k + 1) - 2 ^ s) ^ N * 2 ^ (u t).2 <
    (2 ^ (u t).2 - (u t).1) * (2 ^ s * 2 ^ (k + 1)) ^ N)

/-- The test, searching over pairs `p = ⟨s, t⟩`. -/
def riskTest (u : ℕ → ℕ × ℕ) (N k p : ℕ) : Bool := riskTest' bit u N k p.unpair.1 p.unpair.2

include hspec in
theorem riskTest'_iff (u : ℕ → ℕ × ℕ) (N k s t : ℕ) :
    riskTest' bit u N k s t = true ↔
      (max 0 ((1 - stageMass bit s) - gw k)) ^ N < 1 - dy (u t) := by
  rw [riskTest', decide_eq_true_iff, nat_test_iff _ _ _ _ N (by positivity), riskB_eq bit A hspec]

include hspec in
/-- Once the test passes, membership of `k` has been settled at stage `s`. -/
theorem mem_iff_of_riskTest (u : ℕ → ℕ × ℕ) (N : ℕ)
    (hub : ∀ t, 1 - (1 - muA A) ^ N ≤ dy (u t)) (k s t : ℕ)
    (h : riskTest' bit u N k s t = true) : k ∈ A ↔ bit s k = true := by
  refine ⟨fun hk => ?_, fun hb => (hspec k).2 ⟨s, hb⟩⟩
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have h1 := stageMass_add_le bit A hspec s k hk hb
  have hw0 : 0 ≤ 1 - muA A := by linarith [muA_le_one A]
  have h2 : 1 - muA A ≤ max 0 ((1 - stageMass bit s) - gw k) :=
    le_max_of_le_right (by linarith)
  have h3 := pow_le_pow_left₀ hw0 h2 N
  have h4 := (riskTest'_iff bit A hspec u N k s t).1 h
  have h5 := hub t
  linarith

include hmono hbound hspec in
theorem exists_riskTest (u : ℕ → ℕ × ℕ) (N : ℕ) (hN : N ≠ 0)
    (hconv : Tendsto (fun t => dy (u t)) atTop (𝓝 (1 - (1 - muA A) ^ N)))
    (hA : ∃ j, j ∉ A) (k : ℕ) : ∃ p, riskTest bit u N k p = true := by
  obtain ⟨j, hj⟩ := hA
  have hw : 0 < 1 - muA A := by linarith [muA_lt_one A j hj]
  let φ : ℝ → ℝ := fun x => (max 0 (x - gw k)) ^ N
  have hφc : Continuous φ := by fun_prop
  have hlim1 : Tendsto (fun s => φ (1 - stageMass bit s)) atTop (𝓝 (φ (1 - muA A))) :=
    (hφc.tendsto _).comp
      (tendsto_const_nhds.sub (tendsto_stageMass bit A hmono hbound hspec))
  have hlim2 : Tendsto (fun t => 1 - dy (u t)) atTop (𝓝 ((1 - muA A) ^ N)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hconv
    simpa using this
  have hlt : φ (1 - muA A) < (1 - muA A) ^ N := by
    rcases le_or_gt (1 - muA A - gw k) 0 with h | h
    · simp only [φ, max_eq_left h]; rw [zero_pow hN]; positivity
    · simp only [φ, max_eq_right h.le]
      exact pow_lt_pow_left₀ (by linarith [gw_pos k]) h.le hN
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  obtain ⟨s, hs⟩ := (hlim1.eventually (gt_mem_nhds hc1)).exists
  obtain ⟨t, ht⟩ := (hlim2.eventually (lt_mem_nhds hc2)).exists
  refine ⟨Nat.pair s t, ?_⟩
  rw [riskTest, Nat.unpair_pair, riskTest'_iff bit A hspec]
  exact hs.trans ht

include hmono hbound hspec in
/-- **Convergent upper bounds on risk decide the c.e. set.**  If `A` is c.e., misses a point,
and `1 - (1 - μ(A)) ^ N` (with `N ≥ 1`) is right-c.e., then `A` is decidable. -/
theorem decidable_of_rightCe_risk (hbit : Computable₂ bit) (N : ℕ) (hN : N ≠ 0)
    (hA : ∃ j, j ∉ A) (hr : IsRightCe (1 - (1 - muA A) ^ N)) : ComputablePred (· ∈ A) := by
  classical
  obtain ⟨u, hu, hub, hconv⟩ := hr
  have hex := exists_riskTest bit A hmono hbound hspec u N hN hconv hA
  have htest : Computable₂ (riskTest bit u N) := by
    have pw : Computable₂ fun a b : ℕ => a ^ b := primrec_pow.to_comp
    have mul : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp
    have sub : Computable₂ fun a b : ℕ => a - b := Primrec.nat_sub.to_comp
    have two : Computable fun _ : ℕ × ℕ => 2 := Computable.const 2
    have hS : Computable fun x : ℕ × ℕ => x.2.unpair.1 :=
      Computable.fst.comp (Primrec.unpair.to_comp.comp Computable.snd)
    have hT : Computable fun x : ℕ × ℕ => x.2.unpair.2 :=
      Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)
    have hss := (computable_stageSum bit hbit).comp hS
    have hu1 := Computable.fst.comp (hu.comp hT)
    have hu2 := Computable.snd.comp (hu.comp hT)
    have p2S := pw.comp two hS
    have p2K := pw.comp two (Computable.succ.comp Computable.fst)
    have lhs := mul.comp (pw.comp (sub.comp (mul.comp (sub.comp p2S hss) p2K) p2S)
      (Computable.const N)) (pw.comp two hu2)
    have rhs := mul.comp (sub.comp (pw.comp two hu2) hu1)
      (pw.comp (mul.comp p2S p2K) (Computable.const N))
    exact Primrec.nat_lt.decide.to_comp.comp lhs rhs
  let sk : ℕ → ℕ := fun k => Nat.find (hex k)
  have hsk : ∀ k, sk k ∈ Nat.rfind fun p => (Part.some (riskTest bit u N k p) : Part Bool) := by
    intro k
    refine Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec (hex k)).symm, fun {m} hm => ?_⟩
    have := Nat.find_min (hex k) hm
    rw [Bool.not_eq_true] at this
    exact Part.mem_some_iff.2 this.symm
  have hg : Computable fun k => bit (sk k).unpair.1 k := by
    have hp : Partrec₂ fun k p => (Part.some (riskTest bit u N k p) : Part Bool) :=
      Computable₂.partrec₂ htest
    have hr : Partrec fun k => (Nat.rfind fun p => (Part.some (riskTest bit u N k p))).map
        fun p => bit p.unpair.1 k :=
      (Partrec.rfind hp).map ((hbit.comp (Computable.fst.comp
        (Primrec.unpair.to_comp.comp Computable.snd)) Computable.fst).to₂)
    refine hr.of_eq fun k => ?_
    rw [Part.eq_some_iff.2 (hsk k)]
    rfl
  refine ComputablePred.computable_iff.2 ⟨_, hg, funext fun k => propext ?_⟩
  exact mem_iff_of_riskTest bit A hspec u N hub k _ _ (Nat.find_spec (hex k))

end Core

/-! ### Random unbounded RSI -/

/-- **Risk asymmetry under random unbounded RSI.**  Let `S` be a nontrivial semantic property of
agents whose violations are c.e. (`S` co-c.e.).  Under independent proposals from the geometric
weight, always installed, let `F_N = 1 - w ^ N` be the probability of having left `S` within `N`
steps, from any start in `S`.  Then

1. survival from any `a ∈ S` is `w ^ N`, so `F_N` is the failure probability;
2. `F_N` is left-c.e. for every `N`: certified lower bounds on risk converge to it;
3. for `N ≥ 1`, `F_N` is not right-c.e.: no computable sequence of upper bounds on risk
   (equivalently, of lower bounds on survival) converges to it;
4. for `N ≥ 1`, `F_N` is not a computable real. -/
theorem risk_asymmetry (S : Set Agent) (hsem : SemanticAgent S) (hnt : Nontrivial' S)
    (hcore : REPred (· ∉ S)) :
    (∀ N, ∀ a ∈ S, (surv (iidKernel geomW) S N a).toReal = (massOf geomW S).toReal ^ N) ∧
    (∀ N, IsLeftCe (1 - (massOf geomW S).toReal ^ N)) ∧
    (∀ N, N ≠ 0 → ¬ IsRightCe (1 - (massOf geomW S).toReal ^ N)) ∧
    (∀ N, N ≠ 0 → ¬ IsComputableNonneg (1 - (massOf geomW S).toReal ^ N)) := by
  obtain ⟨_, hsurv⟩ := iid_geometric_survival S hnt.2
  obtain ⟨bit, hbit, hmono, hbound, hspec⟩ := exists_stages_of_re_agent Sᶜ hcore
  have hm : (massOf geomW S).toReal = 1 - muA {k | ofNat Agent k ∈ Sᶜ} := by
    rw [massOf_geomW_toReal, ← agentMass_eq_muA, agentMass_compl]; ring
  have hA : ∃ j, j ∉ {k | ofNat Agent k ∈ Sᶜ} := by
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hnt.1
    refine ⟨encode a, ?_⟩
    show ¬ (ofNat Agent (encode a) ∈ Sᶜ)
    rw [ofNat_encode]; exact fun h => h ha
  have hdec : ¬ ComputablePred (· ∈ {k | ofNat Agent k ∈ Sᶜ}) := by
    intro h
    obtain ⟨g, hg, hgA⟩ := ComputablePred.computable_iff.1 h
    have hc : ComputablePred (· ∈ Sᶜ) := by
      refine ComputablePred.computable_iff.2 ⟨fun a => g (encode a), hg.comp Computable.encode,
        funext fun a => ?_⟩
      have := congrFun hgA (encode a)
      simp only [Set.mem_ofPred_eq, ofNat_encode] at this
      exact this
    have hsemc : SemanticAgent Sᶜ := fun a b h => not_congr (hsem a b h)
    have hntc : Nontrivial' Sᶜ := ⟨fun h => hnt.2 (Set.compl_empty_iff.1 h),
      fun h => hnt.1 (Set.compl_univ_iff.1 h)⟩
    exact rice_agents Sᶜ hsemc hc hntc
  have hright : ∀ N, N ≠ 0 → ¬ IsRightCe (1 - (massOf geomW S).toReal ^ N) := by
    intro N hN hr
    rw [hm] at hr
    exact hdec (decidable_of_rightCe_risk bit _ hmono hbound hspec hbit N hN hA hr)
  refine ⟨fun N a ha => ?_, fun N => ?_, hright, fun N hN hc => hright N hN
    (isRightCe_of_computable hc)⟩
  · rw [hsurv N a ha, ENNReal.toReal_pow]
  · rw [hm]; exact isLeftCe_risk bit _ hmono hbound hspec hbit N

end RSI
