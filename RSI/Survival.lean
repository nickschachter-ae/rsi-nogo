import RSI.MeasureRice

/-!
# Survival of a property under random self-modification

A probabilistic counterpart of T1.  Self-modification is modelled by a transition kernel
`K : α → α → ℝ≥0∞`: `K a b` is the probability that agent `a` is replaced by `b`.  The kernel
may be sub-stochastic (`∑' b, K a b ≤ 1`); the missing mass is the probability that the
modifier diverges and the trajectory stops.

`surv K S N a` is the probability that the trajectory from `a` reaches step `N` and is in `S`
at every step `0, …, N`.  It is defined by the usual backward recursion, so no measure on path
space is needed.  A trajectory that stops early does not count as surviving, so the upper
bounds below also hold when stopping is possible.  For a stochastic kernel (no stopping),
`1 - surv K S N a` is exactly the probability of having left `S` by step `N`.

* `surv_eq_one_of_closed`: if every agent in `S` moves inside `S` with probability `1`, then
  `S` survives with probability `1` forever — the counterpart of the structural filter.
* `surv_le_pow`: if from every agent in `S` the chain stays in `S` with probability at most
  `c`, survival over `N` steps is at most `c ^ N`.
* `surv_le_pow_of_witness`: one agent `x₀ ∉ S` that every agent of `S` proposes with
  probability at least `δ` gives the explicit bound `(1 - δ) ^ N`.
* `surv_le_pow_of_lowerBound`: in particular, under a kernel with a uniform lower bound
  `2 ^ -(r x) ≤ K a x`, any single agent outside `S` gives the bound `(1 - 2 ^ -(r x₀)) ^ N`.
* `surv_tendsto_zero_*`: in each of these cases survival tends to `0`.
* `surv_iid` and `iid_geometric_*`: for independent proposals from a weight `w`, survival is
  exactly `w(S) ^ N`; under the geometric weight on agents `w(S) < 1` for every `S ≠ univ`, so
  survival decays to `0` exponentially.  (By `MeasureRice`, for nontrivial semantic `S` the
  rate `w(S)` cannot be computed uniformly to arbitrary precision when `S` is c.e. or co-c.e.;
  that link is argued on paper only.)
-/

namespace RSI

open scoped ENNReal
open Encodable Filter Topology

variable {α : Type}

/-! ### Kernels and survival -/

/-- A sub-stochastic kernel: from every state, total transition mass at most `1`. -/
def SubKernel (K : α → α → ℝ≥0∞) : Prop := ∀ a, ∑' b, K a b ≤ 1

/-- A stochastic kernel: from every state, total transition mass exactly `1`. -/
def StochKernel (K : α → α → ℝ≥0∞) : Prop := ∀ a, ∑' b, K a b = 1

/-- The probability that the chain moves from `a` to a state in `S`. -/
noncomputable def stayMass (K : α → α → ℝ≥0∞) (S : Set α) (a : α) : ℝ≥0∞ :=
  ∑' b, S.indicator (K a) b

/-- `surv K S N a`: the probability that the trajectory from `a` is in `S` at steps
`0, …, N`. -/
noncomputable def surv (K : α → α → ℝ≥0∞) (S : Set α) : ℕ → α → ℝ≥0∞
  | 0 => S.indicator 1
  | n + 1 => S.indicator fun a => ∑' b, K a b * surv K S n b

@[simp] theorem surv_zero (K : α → α → ℝ≥0∞) (S : Set α) :
    surv K S 0 = S.indicator 1 := rfl

theorem surv_succ (K : α → α → ℝ≥0∞) (S : Set α) (n : ℕ) :
    surv K S (n + 1) = S.indicator fun a => ∑' b, K a b * surv K S n b := rfl

theorem surv_of_not_mem (K : α → α → ℝ≥0∞) (S : Set α) (n : ℕ) {a : α} (ha : a ∉ S) :
    surv K S n a = 0 := by
  cases n <;> simp [surv, Set.indicator_of_notMem ha]

/-! ### Closed sets survive with probability one -/

/-- **Closed sets survive.**  If the kernel is stochastic and never leaves `S` from inside
`S`, the trajectory from any agent of `S` stays in `S` with probability `1` at every horizon. -/
theorem surv_eq_one_of_closed (K : α → α → ℝ≥0∞) (S : Set α) (hK : StochKernel K)
    (hclosed : ∀ a ∈ S, ∀ b ∉ S, K a b = 0) : ∀ n, ∀ a ∈ S, surv K S n a = 1 := by
  intro n
  induction n with
  | zero => intro a ha; simp [Set.indicator_of_mem ha]
  | succ n ih =>
    intro a ha
    rw [surv_succ, Set.indicator_of_mem ha]
    have : ∀ b, K a b * surv K S n b = K a b := by
      intro b
      by_cases hb : b ∈ S
      · rw [ih b hb, mul_one]
      · rw [hclosed a ha b hb, zero_mul]
    simp only [this]
    exact hK a

/-! ### Leaky sets decay -/

/-- **Geometric decay.**  If from every agent of `S` the chain stays in `S` with probability at
most `c`, then survival for `N` steps is at most `c ^ N` (and `0` outside `S`). -/
theorem surv_le_indicator_pow (K : α → α → ℝ≥0∞) (S : Set α) (c : ℝ≥0∞)
    (hstay : ∀ a ∈ S, stayMass K S a ≤ c) :
    ∀ n b, surv K S n b ≤ S.indicator (fun _ => c ^ n) b := by
  intro n
  induction n with
  | zero =>
    intro b
    by_cases hb : b ∈ S <;> simp [hb]
  | succ n ih =>
    intro b
    by_cases hb : b ∈ S
    · rw [surv_succ, Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      calc ∑' x, K b x * surv K S n x
          ≤ ∑' x, K b x * S.indicator (fun _ => c ^ n) x :=
            ENNReal.tsum_le_tsum fun x => by gcongr; exact ih x
        _ = ∑' x, S.indicator (K b) x * c ^ n := by
            congr 1; funext x
            by_cases hx : x ∈ S <;> simp [hx]
        _ = stayMass K S b * c ^ n := by rw [stayMass, ENNReal.tsum_mul_right]
        _ ≤ c * c ^ n := by gcongr; exact hstay b hb
        _ = c ^ (n + 1) := by rw [pow_succ']
    · simp [surv_of_not_mem K S _ hb, hb]

theorem surv_le_pow (K : α → α → ℝ≥0∞) (S : Set α) (c : ℝ≥0∞)
    (hstay : ∀ a ∈ S, stayMass K S a ≤ c) (n : ℕ) (a : α) : surv K S n a ≤ c ^ n := by
  refine (surv_le_indicator_pow K S c hstay n a).trans ?_
  by_cases ha : a ∈ S <;> simp [ha]

/-- Survival tends to `0` when the stay probability is uniformly below `1`. -/
theorem surv_tendsto_zero (K : α → α → ℝ≥0∞) (S : Set α) (c : ℝ≥0∞) (hc : c < 1)
    (hstay : ∀ a ∈ S, stayMass K S a ≤ c) (a : α) :
    Tendsto (fun n => surv K S n a) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (fun _ => bot_le)
    (fun n => surv_le_pow K S c hstay n a)

/-! ### An explicit bound from a single counterexample -/

/-- Mass staying in `S` plus mass sent to one point outside `S` is at most the total. -/
theorem stayMass_add_le (K : α → α → ℝ≥0∞) (S : Set α) (a x₀ : α) (hx₀ : x₀ ∉ S) :
    stayMass K S a + K a x₀ ≤ ∑' b, K a b := by
  classical
  have hsingle : ∑' b, (if b = x₀ then K a x₀ else 0) = K a x₀ := tsum_ite_eq x₀ _
  rw [stayMass, ← hsingle, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b = x₀
  · subst hb; simp [Set.indicator_of_notMem hx₀]
  · by_cases hbS : b ∈ S <;> simp [hb, hbS]

/-- **One counterexample suffices.**  If some `x₀ ∉ S` is proposed with probability at least
`δ` from every agent of `S`, survival for `N` steps is at most `(1 - δ) ^ N`. -/
theorem surv_le_pow_of_witness (K : α → α → ℝ≥0∞) (S : Set α) (hK : SubKernel K)
    (x₀ : α) (hx₀ : x₀ ∉ S) (δ : ℝ≥0∞) (hδ : ∀ a ∈ S, δ ≤ K a x₀) (n : ℕ) (a : α) :
    surv K S n a ≤ (1 - δ) ^ n := by
  refine surv_le_pow K S (1 - δ) (fun b hb => ?_) n a
  have h1 : stayMass K S b + δ ≤ 1 := by
    calc stayMass K S b + δ ≤ stayMass K S b + K b x₀ := by gcongr; exact hδ b hb
      _ ≤ ∑' x, K b x := stayMass_add_le K S b x₀ hx₀
      _ ≤ 1 := hK b
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_add_le_right h1)
  exact ENNReal.le_sub_of_add_le_right hδtop h1

theorem surv_tendsto_zero_of_witness (K : α → α → ℝ≥0∞) (S : Set α) (hK : SubKernel K)
    (x₀ : α) (hx₀ : x₀ ∉ S) (δ : ℝ≥0∞) (hδpos : 0 < δ) (hδ : ∀ a ∈ S, δ ≤ K a x₀) (a : α) :
    Tendsto (fun n => surv K S n a) atTop (𝓝 0) := by
  have hc : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδpos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (fun _ => bot_le)
    (fun n => surv_le_pow_of_witness K S hK x₀ hx₀ δ hδ n a)

/-- A kernel with a uniform computable lower bound: every agent is proposed from every agent
with probability at least `2 ^ -(r x)`, for a computable `r`.  This is the probabilistic form of
"the search reaches every agent". -/
def KernelLowerBound [Primcodable α] (K : α → α → ℝ≥0∞) : Prop :=
  ∃ r : α → ℕ, Computable r ∧ ∀ a x, (2⁻¹ : ℝ≥0∞) ^ r x ≤ K a x

/-- **Explicit decay under unbounded random search.**  Under a kernel with a uniform lower
bound `2 ^ -(r x)`, any single agent `x₀` outside `S` bounds survival by
`(1 - 2 ^ -(r x₀)) ^ N`, a bound computable from `x₀`. -/
theorem surv_le_pow_of_lowerBound (K : α → α → ℝ≥0∞) (S : Set α) (hK : SubKernel K)
    (r : α → ℕ) (hr : ∀ a x, (2⁻¹ : ℝ≥0∞) ^ r x ≤ K a x) (x₀ : α) (hx₀ : x₀ ∉ S)
    (n : ℕ) (a : α) : surv K S n a ≤ (1 - (2⁻¹ : ℝ≥0∞) ^ r x₀) ^ n :=
  surv_le_pow_of_witness K S hK x₀ hx₀ _ (fun b _ => hr b x₀) n a

theorem surv_tendsto_zero_of_lowerBound (K : α → α → ℝ≥0∞) (S : Set α) (hK : SubKernel K)
    (r : α → ℕ) (hr : ∀ a x, (2⁻¹ : ℝ≥0∞) ^ r x ≤ K a x) (hS : S ≠ Set.univ) (a : α) :
    Tendsto (fun n => surv K S n a) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  exact surv_tendsto_zero_of_witness K S hK x₀ hx₀ _
    (ENNReal.pow_pos (by norm_num) _) (fun b _ => hr b x₀) a

/-- **Probabilistic T1.**  Under any sub-stochastic kernel with a uniform computable lower bound
(random search that can reach every agent), the probability of staying in any property other
than "all agents" for `N` steps tends to `0`.  For a stochastic kernel this means `S` is left
with probability tending to `1`. -/
theorem surv_tendsto_zero_of_kernelLowerBound [Primcodable α] (K : α → α → ℝ≥0∞) (S : Set α)
    (hK : SubKernel K) (hlb : KernelLowerBound K) (hS : S ≠ Set.univ) (a : α) :
    Tendsto (fun n => surv K S n a) atTop (𝓝 0) := by
  obtain ⟨r, _, hr⟩ := hlb
  exact surv_tendsto_zero_of_lowerBound K S hK r hr hS a

/-! ### Independent proposals -/

/-- The kernel of independent proposals from a weight `w`: the successor does not depend on the
current agent. -/
def iidKernel (w : α → ℝ≥0∞) : α → α → ℝ≥0∞ := fun _ b => w b

/-- The `w`-mass of `S`. -/
noncomputable def massOf (w : α → ℝ≥0∞) (S : Set α) : ℝ≥0∞ := ∑' b, S.indicator w b

/-- **Exact survival under independent proposals:** `w(S) ^ N` from inside `S`. -/
theorem surv_iid (w : α → ℝ≥0∞) (S : Set α) :
    ∀ n, surv (iidKernel w) S n = S.indicator fun _ => massOf w S ^ n := by
  intro n
  induction n with
  | zero => funext a; by_cases ha : a ∈ S <;> simp [ha]
  | succ n ih =>
    funext a
    rw [surv_succ, ih]
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      calc ∑' b, iidKernel w a b * S.indicator (fun _ => massOf w S ^ n) b
          = ∑' b, S.indicator w b * massOf w S ^ n := by
            congr 1; funext b
            by_cases hb : b ∈ S <;> simp [iidKernel, hb]
        _ = massOf w S ^ (n + 1) := by rw [ENNReal.tsum_mul_right, massOf, pow_succ']
    · simp [ha]

/-- If `w` is a probability weight and gives positive mass to some point outside `S`, then
`w(S) < 1`. -/
theorem massOf_lt_one (w : α → ℝ≥0∞) (hw : ∑' b, w b = 1) (S : Set α) (x₀ : α) (hx₀ : x₀ ∉ S)
    (hpos : 0 < w x₀) : massOf w S < 1 := by
  have h := stayMass_add_le (iidKernel w) S x₀ x₀ hx₀
  simp only [stayMass, iidKernel, hw] at h
  have hfin : massOf w S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_add_le_left h)
  calc massOf w S < massOf w S + w x₀ := ENNReal.lt_add_right hfin hpos.ne'
    _ ≤ 1 := h

/-! ### The geometric weight on agents -/

/-- The geometric weight `2 ^ -(encode x + 1)` in `ℝ≥0∞`. -/
noncomputable def geomW [Encodable α] (x : α) : ℝ≥0∞ := 2⁻¹ ^ (encode x + 1)

theorem tsum_geomW [Denumerable α] : ∑' x : α, geomW x = 1 := by
  have h : ∑' x : α, geomW x = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
    (Denumerable.eqv α).tsum_eq (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1))
  rw [h]
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem geomW_pos [Encodable α] (x : α) : 0 < geomW x :=
  ENNReal.pow_pos (by norm_num) _

/-- **Random unbounded RSI.**  Proposals drawn independently from the geometric weight on
agents (every agent can be proposed) and always installed.  For every property `S` that is not
all agents, survival from inside `S` for `N` steps is exactly `w(S) ^ N` with `w(S) < 1`, so it
decays to `0` exponentially. -/
theorem iid_geometric_survival (S : Set Agent) (hS : S ≠ Set.univ) :
    massOf geomW S < 1 ∧
      ∀ n, ∀ a ∈ S, surv (iidKernel geomW) S n a = massOf geomW S ^ n := by
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  refine ⟨massOf_lt_one geomW tsum_geomW S x₀ hx₀ (geomW_pos x₀), fun n a ha => ?_⟩
  rw [surv_iid, Set.indicator_of_mem ha]

theorem iid_geometric_tendsto_zero (S : Set Agent) (hS : S ≠ Set.univ) (a : Agent) :
    Tendsto (fun n => surv (iidKernel geomW) S n a) atTop (𝓝 0) := by
  obtain ⟨hlt, _⟩ := iid_geometric_survival S hS
  refine surv_tendsto_zero _ S (massOf geomW S) hlt (fun b _ => le_of_eq ?_) a
  rfl

end RSI
