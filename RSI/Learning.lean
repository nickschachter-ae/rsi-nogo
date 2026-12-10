import RSI.Optimizer
import RSI.Sandbox
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Learning optimizers

Two results about proposers that change with experience.

**Annealed exploration (A).**  A learner's proposal rule may depend on everything it has seen.
Because the state type `α` of `Survival` is arbitrary, history-dependence is already covered by
taking the state to be (agent, memory); what is genuinely new is that the rule may change with
time, so the exploration floor can shrink.  `survT K S t n a` is survival under a
time-indexed kernel `K t`, started at time `t`.

* `survT_le_prod`: if at time `t` every safe state leaks at least `δ t` of its mass out of `S`,
  survival for `n` steps from time `0` is at most `∏_{t<n} (1 - δ t)`.
* `prod_one_sub_tendsto_zero`: that product tends to `0` whenever `∑ δ t = ∞`.
* `annealed_greedy_tendsto_zero`: an ε-greedy learner whose greedy part `G t` is arbitrary
  (learned) and whose exploration weight `w` puts positive mass outside `S` leaves `S` with
  probability tending to `1` whenever `∑ ε t = ∞` — the usual condition for an exploration
  schedule to guarantee that learning converges.  `harmonic_greedy_tendsto_zero` is the case
  `ε t = 1/(t+1)`.

**Learning safety in the limit (C).**  A learner `L t a` guesses at time `t` whether `a ∈ S`.

* `no_computable_settling`: for nontrivial semantic `S`, no computable learner is correct at a
  computable time `B a`; in particular (`no_computable_settling_bound`) none that decides `S`
  in the limit has a computable bound on when it settles.
* `neverZero_limitDecides`: some nontrivial semantic safety properties *are* decided in the
  limit by a computable learner — e.g. "the task never outputs `0`" (`Sandbox.neverZero`), learned by guessing "safe"
  until a violation is seen.  `neverZero_learnable_but_unbounded` combines the two: learning
  beats Rice in the limit, but never with a computable deadline.
-/

namespace RSI

open scoped ENNReal
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Filter Topology

variable {α : Type}

/-! ### A. Time-varying kernels -/

/-- `survT K S t n a`: the probability that the trajectory started from `a` at time `t`, moving
by `K t, K (t+1), …`, is in `S` at each of its `n + 1` states. -/
noncomputable def survT (K : ℕ → α → α → ℝ≥0∞) (S : Set α) : ℕ → ℕ → α → ℝ≥0∞
  | _, 0 => S.indicator 1
  | t, n + 1 => S.indicator fun a => ∑' b, K t a b * survT K S (t + 1) n b

/-- The mass that `K` sends from `a` to outside `S`. -/
noncomputable def leakMass (K : α → α → ℝ≥0∞) (S : Set α) (a : α) : ℝ≥0∞ :=
  ∑' b, Sᶜ.indicator (K a) b

theorem stayMass_add_leakMass (K : α → α → ℝ≥0∞) (S : Set α) (a : α) :
    stayMass K S a + leakMass K S a = ∑' b, K a b := by
  rw [stayMass, leakMass, ← ENNReal.tsum_add]
  exact tsum_congr fun b => Set.indicator_self_add_compl_apply S (K a) b

/-- **Time-varying decay.**  If at time `t` the chain stays in `S` from each safe state with
probability at most `c t`, survival for `n` steps from time `t` is at most `∏_{i<n} c (t+i)`. -/
theorem survT_le_indicator_prod (K : ℕ → α → α → ℝ≥0∞) (S : Set α) (c : ℕ → ℝ≥0∞)
    (hstay : ∀ t, ∀ a ∈ S, stayMass (K t) S a ≤ c t) :
    ∀ n t b, survT K S t n b ≤ S.indicator (fun _ => ∏ i ∈ Finset.range n, c (t + i)) b := by
  intro n
  induction n with
  | zero =>
    intro t b
    by_cases hb : b ∈ S <;> simp [survT, hb]
  | succ n ih =>
    intro t b
    by_cases hb : b ∈ S
    · rw [survT, Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      calc ∑' x, K t b x * survT K S (t + 1) n x
          ≤ ∑' x, K t b x * S.indicator
              (fun _ => ∏ i ∈ Finset.range n, c (t + 1 + i)) x :=
            ENNReal.tsum_le_tsum fun x => by gcongr; exact ih (t + 1) x
        _ = ∑' x, S.indicator (K t b) x * ∏ i ∈ Finset.range n, c (t + 1 + i) := by
            congr 1; funext x
            by_cases hx : x ∈ S <;> simp [hx]
        _ = stayMass (K t) S b * ∏ i ∈ Finset.range n, c (t + 1 + i) := by
            rw [stayMass, ENNReal.tsum_mul_right]
        _ ≤ c t * ∏ i ∈ Finset.range n, c (t + 1 + i) := by gcongr; exact hstay t b hb
        _ = ∏ i ∈ Finset.range (n + 1), c (t + i) := by
            rw [Finset.prod_range_succ', mul_comm]
            simp only [add_zero]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            congr 1; omega
    · rw [Set.indicator_of_notMem hb]
      cases n <;> simp [survT, Set.indicator_of_notMem hb]

theorem survT_le_prod (K : ℕ → α → α → ℝ≥0∞) (S : Set α) (c : ℕ → ℝ≥0∞)
    (hstay : ∀ t, ∀ a ∈ S, stayMass (K t) S a ≤ c t) (n t : ℕ) (a : α) :
    survT K S t n a ≤ ∏ i ∈ Finset.range n, c (t + i) := by
  refine (survT_le_indicator_prod K S c hstay n t a).trans ?_
  by_cases ha : a ∈ S <;> simp [ha]

/-- **Leak floor.**  If each `K t` is sub-stochastic and from every safe state leaks at least
`δ t` out of `S`, survival for `n` steps from time `0` is at most `∏_{t<n} (1 - δ t)`. -/
theorem survT_le_prod_of_leak (K : ℕ → α → α → ℝ≥0∞) (S : Set α) (hK : ∀ t, SubKernel (K t))
    (δ : ℕ → ℝ≥0∞) (hδ : ∀ t, ∀ a ∈ S, δ t ≤ leakMass (K t) S a) (n : ℕ) (a : α) :
    survT K S 0 n a ≤ ∏ t ∈ Finset.range n, (1 - δ t) := by
  have := survT_le_prod K S (fun t => 1 - δ t) (fun t b hb => ?_) n 0 a
  · simpa using this
  have h1 : stayMass (K t) S b + δ t ≤ 1 := by
    calc stayMass (K t) S b + δ t ≤ stayMass (K t) S b + leakMass (K t) S b := by
          gcongr; exact hδ t b hb
      _ = ∑' x, K t b x := stayMass_add_leakMass _ S b
      _ ≤ 1 := hK t b
  have hδtop : δ t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_add_le_right h1)
  exact ENNReal.le_sub_of_add_le_right hδtop h1

/-- `(1 - d)(1 + d) ≤ 1` for `d ≤ 1`. -/
theorem one_sub_mul_one_add_le {d : ℝ≥0∞} (hd : d ≤ 1) : (1 - d) * (1 + d) ≤ 1 := by
  calc (1 - d) * (1 + d) = (1 - d) + (1 - d) * d := by rw [mul_add, mul_one]
    _ ≤ (1 - d) + 1 * d := by gcongr; exact tsub_le_self
    _ = 1 := by rw [one_mul, tsub_add_cancel_of_le hd]

theorem one_add_sum_le_prod_one_add (δ : ℕ → ℝ≥0∞) (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, δ i ≤ ∏ i ∈ Finset.range n, (1 + δ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ← add_assoc]
    calc 1 + ∑ i ∈ Finset.range n, δ i + δ n
        ≤ (∏ i ∈ Finset.range n, (1 + δ i)) + δ n := by gcongr
      _ ≤ (∏ i ∈ Finset.range n, (1 + δ i)) + (∏ i ∈ Finset.range n, (1 + δ i)) * δ n := by
          gcongr
          refine le_mul_of_one_le_left bot_le ?_
          exact Finset.one_le_prod fun i _ => le_self_add
      _ = (∏ i ∈ Finset.range n, (1 + δ i)) * (1 + δ n) := by rw [mul_add, mul_one]

/-- **Divergent floors force decay.**  If `δ t ≤ 1` and `∑ δ t = ∞`, then
`∏_{t<n} (1 - δ t) → 0`. -/
theorem prod_one_sub_tendsto_zero (δ : ℕ → ℝ≥0∞) (hδ1 : ∀ t, δ t ≤ 1)
    (hsum : ∑' t, δ t = ∞) :
    Tendsto (fun n => ∏ t ∈ Finset.range n, (1 - δ t)) atTop (𝓝 0) := by
  have hpart : Tendsto (fun n => ∑ t ∈ Finset.range n, δ t) atTop (𝓝 ∞) := by
    rw [← hsum]; exact ENNReal.tendsto_nat_tsum δ
  have hinv : Tendsto (fun n => (∑ t ∈ Finset.range n, δ t)⁻¹) atTop (𝓝 0) := by
    simpa using (_root_.tendsto_inv_iff.2 hpart)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
    (fun _ => bot_le) (fun n => ?_)
  have hprod : (∏ t ∈ Finset.range n, (1 - δ t)) * ∏ t ∈ Finset.range n, (1 + δ t) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_one fun t _ => one_sub_mul_one_add_le (hδ1 t)
  have hQ : ∑ t ∈ Finset.range n, δ t ≤ ∏ t ∈ Finset.range n, (1 + δ t) :=
    le_add_self.trans (one_add_sum_le_prod_one_add δ n)
  calc ∏ t ∈ Finset.range n, (1 - δ t) ≤ (∏ t ∈ Finset.range n, (1 + δ t))⁻¹ :=
        ENNReal.le_inv_iff_mul_le.2 hprod
    _ ≤ (∑ t ∈ Finset.range n, δ t)⁻¹ := ENNReal.inv_le_inv.2 hQ

/-- **Survival under a divergent leak floor tends to `0`.** -/
theorem survT_tendsto_zero_of_leak (K : ℕ → α → α → ℝ≥0∞) (S : Set α)
    (hK : ∀ t, SubKernel (K t)) (δ : ℕ → ℝ≥0∞) (hδ1 : ∀ t, δ t ≤ 1) (hsum : ∑' t, δ t = ∞)
    (hδ : ∀ t, ∀ a ∈ S, δ t ≤ leakMass (K t) S a) (a : α) :
    Tendsto (fun n => survT K S 0 n a) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (prod_one_sub_tendsto_zero δ hδ1 hsum) (fun _ => bot_le)
    (fun n => survT_le_prod_of_leak K S hK δ hδ n a)

/-! ### Annealed ε-greedy learners -/

/-- The ε-greedy kernel leaks at least `ε · w(Sᶜ)` out of `S`, whatever `G` is. -/
theorem greedyKernel_leak (G : α → α → ℝ≥0∞) (w : α → ℝ≥0∞) (ε : ℝ≥0∞) (S : Set α) (a : α) :
    ε * massOf w Sᶜ ≤ leakMass (greedyKernel G w ε) S a := by
  rw [massOf, leakMass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ S
  · simp [hb]
  · simp only [Set.indicator_of_mem (show b ∈ Sᶜ from hb), greedyKernel]
    exact le_add_self

/-- **Annealed exploration does not save a blind explorer.**  At time `t` the learner proposes
from an arbitrary sub-stochastic kernel `G t` (its learned policy — history can be carried in
the state) with probability `1 - ε t`, and explores from a fixed weight `w` with probability
`ε t`.  If `w` puts positive mass outside `S` and `∑ ε t = ∞`, survival in `S` tends to `0`. -/
theorem annealed_greedy_tendsto_zero (G : ℕ → α → α → ℝ≥0∞) (hG : ∀ t, SubKernel (G t))
    (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (ε : ℕ → ℝ≥0∞) (hε : ∀ t, ε t ≤ 1)
    (hsum : ∑' t, ε t = ∞) (S : Set α) (hm : massOf w Sᶜ ≠ 0) (a : α) :
    Tendsto (fun n => survT (fun t => greedyKernel (G t) w (ε t)) S 0 n a) atTop (𝓝 0) := by
  have hm1 : massOf w Sᶜ ≤ 1 :=
    (ENNReal.tsum_le_tsum fun b => Set.indicator_le_self Sᶜ w b).trans hw
  refine survT_tendsto_zero_of_leak _ S (fun t => greedyKernel_sub (G t) (hG t) w hw (ε t) (hε t))
    (fun t => ε t * massOf w Sᶜ) (fun t => ?_) ?_ (fun t b _ => greedyKernel_leak _ w _ S b) a
  · exact mul_le_one' (hε t) hm1
  · rw [ENNReal.tsum_mul_right, hsum, ENNReal.top_mul hm]

/-- The harmonic schedule `ε t = 1/(t+1)` has divergent sum. -/
theorem tsum_harmonic_eq_top : ∑' t : ℕ, ((t : ℝ≥0∞) + 1)⁻¹ = ∞ := by
  have h : ∀ t : ℕ, ((t : ℝ≥0∞) + 1)⁻¹ = (((t : NNReal) + 1)⁻¹ : NNReal) := by
    intro t
    rw [ENNReal.coe_inv (by positivity)]
    simp
  simp only [h]
  rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  intro hs
  have hs' : Summable fun t : ℕ => ((t + 1 : ℕ) : ℝ)⁻¹ := by
    refine hs.congr fun t => ?_
    push_cast; ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hs')

/-- **Harmonic annealing.**  With the classical schedule `ε t = 1/(t+1)`, an ε-greedy learner
with any learned greedy part leaves `S` with probability tending to `1`. -/
theorem harmonic_greedy_tendsto_zero (G : ℕ → α → α → ℝ≥0∞) (hG : ∀ t, SubKernel (G t))
    (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (S : Set α) (hm : massOf w Sᶜ ≠ 0) (a : α) :
    Tendsto (fun n => survT (fun t => greedyKernel (G t) w ((t : ℝ≥0∞) + 1)⁻¹) S 0 n a)
      atTop (𝓝 0) :=
  annealed_greedy_tendsto_zero G hG w hw _
    (fun _ => ENNReal.inv_le_one.2 le_add_self) tsum_harmonic_eq_top S hm a

/-! ### C. Learning safety in the limit -/

/-- A learner `L` decides `S` in the limit: for every agent, its guess is eventually correct. -/
def LimitDecides (L : ℕ → Agent → Bool) (S : Set Agent) : Prop :=
  ∀ a, ∀ᶠ t in atTop, (L t a = true ↔ a ∈ S)

/-- `B` bounds when `L` settles: from time `B a` on, the guess about `a` is correct. -/
def SettlesBy (L : ℕ → Agent → Bool) (S : Set Agent) (B : Agent → ℕ) : Prop :=
  ∀ a, ∀ t ≥ B a, (L t a = true ↔ a ∈ S)

/-- **No computable deadline.**  For nontrivial semantic `S`, no computable learner is correct
about every agent at a computable time. -/
theorem no_computable_settling (S : Set Agent) (hsem : SemanticAgent S) (hnt : Nontrivial' S)
    (L : ℕ → Agent → Bool) (hL : Computable₂ L) (B : Agent → ℕ) (hB : Computable B) :
    ¬ ∀ a, (L (B a) a = true ↔ a ∈ S) := by
  intro hcorrect
  refine rice_agents S hsem (ComputablePred.computable_iff.2
    ⟨fun a => L (B a) a, hL.comp hB Computable.id, ?_⟩) hnt
  funext a
  exact propext (hcorrect a).symm

theorem no_computable_settling_bound (S : Set Agent) (hsem : SemanticAgent S)
    (hnt : Nontrivial' S) (L : ℕ → Agent → Bool) (hL : Computable₂ L) (B : Agent → ℕ)
    (hB : Computable B) : ¬ SettlesBy L S B :=
  fun h => no_computable_settling S hsem hnt L hL B hB fun a => h a (B a) le_rfl

/-- The learner for `neverZero`: guess "safe" unless a `0` output on an input `< t` has been
seen within `t` steps. -/
def neverZeroLearner (t : ℕ) (a : Agent) : Bool :=
  decide (∀ x < t, evaln t (Agent.task a) x ≠ some 0)

theorem neverZeroLearner_computable : Computable₂ neverZeroLearner := by
  have hR : PrimrecRel fun (x : ℕ) (p : ℕ × Agent) => evaln p.1 (Agent.task p.2) x ≠ some 0 := by
    have : Primrec fun q : ℕ × (ℕ × Agent) => evaln q.2.1 q.2.2.1 q.1 :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst)
    exact (Primrec.eq.comp this (Primrec.const (some 0))).not
  have hall := PrimrecRel.forall_mem_list hR
  have : PrimrecPred fun p : ℕ × Agent => ∀ x < p.1, evaln p.1 (Agent.task p.2) x ≠ some 0 :=
    (hall.comp (Primrec.list_range.comp Primrec.fst) Primrec.id).of_eq fun p => by simp
  exact (this.decide.to_comp).of_eq fun p => rfl

/-- **Learnable in the limit.**  The computable learner decides `neverZero` in the limit. -/
theorem neverZero_limitDecides : LimitDecides neverZeroLearner neverZero := by
  intro a
  by_cases ha : a ∈ neverZero
  · refine Eventually.of_forall fun t => ?_
    simp only [ha, iff_true, neverZeroLearner, decide_eq_true_eq]
    intro x _ hx
    exact ha x (evaln_sound (show (0 : ℕ) ∈ evaln t _ x from hx))
  · simp only [neverZero, Set.mem_ofPred_eq, not_forall, not_not] at ha
    obtain ⟨x, hx⟩ := ha
    obtain ⟨k, hk⟩ := evaln_complete.1 hx
    refine eventually_atTop.2 ⟨max k (x + 1), fun t ht => ?_⟩
    have hkt : (0 : ℕ) ∈ evaln t (Agent.task a) x := evaln_mono (le_of_max_le_left ht) hk
    have hmem : a ∉ neverZero := fun h => h x hx
    simp only [hmem, iff_false, neverZeroLearner, decide_eq_true_eq, not_forall, not_not]
    exact ⟨x, by omega, hkt⟩

/-- **Learning beats Rice only in the limit.**  `neverZero` is decided in the limit by a
computable learner, but no computable learner has a computable settling bound for it. -/
theorem neverZero_learnable_but_unbounded :
    LimitDecides neverZeroLearner neverZero ∧
      ∀ L : ℕ → Agent → Bool, Computable₂ L → ∀ B : Agent → ℕ, Computable B →
        ¬ SettlesBy L neverZero B :=
  ⟨neverZero_limitDecides, fun L hL B hB =>
    no_computable_settling_bound _ neverZero_semantic neverZero_nontrivial L hL B hB⟩

end RSI
