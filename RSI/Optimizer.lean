import RSI.Survival
import RSI.Metric

/-!
# Optimizing proposers

The probabilistic results so far draw successors from a fixed distribution.  This module asks
what survives when the proposer *optimizes* a score.

**What a computable score can be (deterministic).**  By `F6`, a total computable score on all
agents that depends only on behavior is constant (`computable_score_dilemma`,
`argmaxSet_of_semantic`).  So the score a real optimizer computes is a proxy: partial,
sensitive to running time or code, or restricted to a subclass of agents.  Such sensitivity is
not harmless: it gives equivalent programs different scores, and no total computable score,
proxy or not, ranks every agent with a nontrivial semantic property strictly above every agent
without it (`score_misranks`).  A score that looks at behavior only on a finite battery of
inputs is maximized by violations whenever the violation can be placed off the battery
(`battery_argmax_unsafe`).

**Soft optimizers (probabilistic).**  A proposer that reweights a base distribution `w` by a
bounded tilt `f`, `K a x ∝ w x * f a x` with `1 ≤ f ≤ M`, proposes every agent `x` with
probability at least `w x / M` (`tiltKernel_lowerBound`).  So survival in any `S` decays at
least like `(1 - w x₀ / M) ^ N` for any `x₀ ∉ S` (`tilt_survival`).  The softmax (Boltzmann)
proposer with inverse temperature `β` and a score bounded by `B` is the tilt `2 ^ (β * V)`
with `M = 2 ^ (β * B)` (`softmax_survival`); under the geometric base weight on agents its
survival in every `S ≠ univ` tends to `0` for every finite `β` (`softmax_geometric_tendsto_zero`).
The bound degrades by the factor `2 ^ (β * B)`: pure argmax, the limit `β → ∞`, is where it
fails, and there survival is possible (`surv_eq_one_of_closed`).  The `ε`-greedy proposer
behaves the same way with `δ = ε * w x₀` (`greedy_survival`).
-/

namespace RSI

open scoped ENNReal
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Filter Topology

/-! ### What a computable score can be -/

/-- The agents of `C` with maximal score. -/
def argmaxSet (V : Agent → ℕ) (C : Set Agent) : Set Agent :=
  {a | a ∈ C ∧ ∀ c ∈ C, V c ≤ V a}

/-- **No computable score measures behavior exactly.**  A total computable score on all agents
is either constant or gives different scores to two semantically equivalent agents.  So any
score an optimizer can compute is partial, depends on more than behavior (running time, code),
or is restricted to a subclass of agents. -/
theorem computable_score_dilemma (V : Agent → ℕ) (hV : Computable V) :
    (∀ a b, V a = V b) ∨ ∃ a b, Agent.Equiv a b ∧ V a ≠ V b := by
  by_cases h : ∃ a b, Agent.Equiv a b ∧ V a ≠ V b
  · exact Or.inr h
  · refine Or.inl (F6 V hV fun a b hab => ?_)
    by_contra hne
    exact h ⟨a, b, hab, hne⟩

/-- The degenerate horn, stated on argmax sets: a total computable score that respects semantic
equivalence ranks nothing, since every candidate ties for the top.  This describes the score,
not any practical optimizer; practical scores are not of this kind
(`computable_score_dilemma`). -/
theorem argmaxSet_of_semantic (V : Agent → ℕ) (hV : Computable V)
    (hsem : ∀ a b, Agent.Equiv a b → V a = V b) (C : Set Agent) : argmaxSet V C = C := by
  ext a
  refine ⟨fun h => h.1, fun ha => ⟨ha, fun c _ => le_of_eq (F6 V hV hsem c a)⟩⟩

/-- **Every computable score misranks.**  For a nontrivial semantic property `S` and any total
computable score `V` (semantic or not: it may read running time or code), some agent outside
`S` scores at least as well as some agent in `S`.  Otherwise a threshold on `V` would decide
`S`, against Rice's theorem.  Sensitivity to time or code therefore does not let a score rank
the agents with an untestable property strictly above those without it. -/
theorem score_misranks (V : Agent → ℕ) (hV : Computable V) (S : Set Agent)
    (hsem : SemanticAgent S) (hnt : Nontrivial' S) : ∃ a ∉ S, ∃ b ∈ S, V b ≤ V a := by
  classical
  by_contra h
  have hlt : ∀ a, a ∉ S → ∀ b ∈ S, V a < V b := by
    intro a ha b hb
    by_contra hab
    exact h ⟨a, ha, b, hb, Nat.le_of_not_lt hab⟩
  obtain ⟨⟨b₀, hb₀⟩, _⟩ := hnt.exists_mem_not_mem
  have hex : ∃ n, ∃ b ∈ S, V b = n := ⟨V b₀, b₀, hb₀, rfl⟩
  obtain ⟨bt, hbt, hVbt⟩ := Nat.find_spec hex
  have hiff : ∀ x, x ∈ S ↔ Nat.find hex ≤ V x := by
    intro x
    constructor
    · intro hx; exact Nat.find_min' hex ⟨x, hx, rfl⟩
    · intro hx
      by_contra hxS
      have := hlt x hxS bt hbt
      omega
  have hdec : ComputablePred (· ∈ S) := by
    refine ComputablePred.computable_iff.2 ⟨fun x => decide (Nat.find hex ≤ V x), ?_, ?_⟩
    · exact (Primrec.nat_le.decide.to_comp).comp (Computable.const _) hV
    · funext x; simp [hiff x]
  exact rice_agents S hsem hdec hnt

/-- **Goodhart for battery proxies.**  Let `V` depend only on behavior on the finite battery
`X`, and let some behavior `d` off the battery make an agent a violation of `S`.  Then every
score attained at all is attained by a violation; in particular, if the optimum over all agents
is attained, it is attained by a violation. -/
theorem battery_argmax_unsafe (X : List ℕ) (V : Agent → ℕ) (hV : BatteryProxy X V)
    (S : Set Agent) (d : Agent)
    (hd : ∀ c : Agent, (∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x) → c ∉ S)
    (a : Agent) (ha : a ∈ argmaxSet V Set.univ) : ∃ c ∈ argmaxSet V Set.univ, c ∉ S := by
  obtain ⟨c, hVc, hc⟩ := T2IIc_ii X V hV a d
  refine ⟨c, ⟨trivial, fun b hb => ?_⟩, hd c hc⟩
  rw [hVc]; exact ha.2 b hb

/-! ### Step-limited batteries, with slack -/

/-- A **step-limited battery proxy**: the score depends only on the results of running the task
on the battery inputs with fuel `k` (Mathlib's `evaln`, where a run that does not finish within
the fuel gives `none`). -/
def StepProxy (X : List ℕ) (k : ℕ) (V : Agent → ℕ) : Prop :=
  ∀ a b : Agent, (∀ x ∈ X, evaln k (Agent.task a) x = evaln k (Agent.task b) x) → V a = V b

/-- A code that runs `a`'s task on the battery and `d`'s task elsewhere. -/
theorem exists_patch_code (X : List ℕ) (a d : Agent) :
    ∃ t : Code, (∀ x ∈ X, eval t x = eval (Agent.task a) x) ∧
      ∀ x, x ∉ X → eval t x = eval (Agent.task d) x := by
  classical
  have hsel : Computable fun x : ℕ => if x ∈ X then Agent.task a else Agent.task d := by
    have hmem : PrimrecPred fun x : ℕ => x ∈ X := by
      have : PrimrecPred fun x : ℕ => X.idxOf x < X.length :=
        Primrec.nat_lt.comp (Primrec.list_idxOf₁ X) (Primrec.const _)
      exact this.of_eq fun x => by simp [List.idxOf_lt_length_iff]
    exact (Primrec.ite hmem (Primrec.const _) (Primrec.const _)).to_comp
  have hpatch : Partrec fun x : ℕ => eval (if x ∈ X then Agent.task a else Agent.task d) x :=
    eval_part.comp hsel Computable.id
  obtain ⟨t, ht⟩ := exists_code.1 (Partrec.nat_iff.1 hpatch)
  exact ⟨t, fun x hx => by rw [ht]; simp [hx], fun x hx => by rw [ht]; simp [hx]⟩

/-- Two codes with the same result on `x` have the same fuel-`k` result on `x` for all large
`k`. -/
theorem evaln_eventually_eq (c₁ c₂ : Code) (x : ℕ) (h : eval c₁ x = eval c₂ x) :
    ∃ K, ∀ k, K ≤ k → evaln k c₁ x = evaln k c₂ x := by
  by_cases hd : (eval c₁ x).Dom
  · set v := (eval c₁ x).get hd
    have hv₁ : v ∈ eval c₁ x := Part.get_mem hd
    have hv₂ : v ∈ eval c₂ x := h ▸ hv₁
    obtain ⟨k₁, hk₁⟩ := evaln_complete.1 hv₁
    obtain ⟨k₂, hk₂⟩ := evaln_complete.1 hv₂
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    have e₁ : v ∈ evaln k c₁ x := evaln_mono (le_of_max_le_left hk) hk₁
    have e₂ : v ∈ evaln k c₂ x := evaln_mono (le_of_max_le_right hk) hk₂
    rw [Option.mem_def] at e₁ e₂
    rw [e₁, e₂]
  · have hn : ∀ (c : Code), eval c x = eval c₁ x → ∀ k, evaln k c x = none := by
      intro c hc k
      cases hk : evaln k c x with
      | none => rfl
      | some w =>
        exfalso
        have : w ∈ eval c x := evaln_sound (by rw [hk]; rfl)
        rw [hc] at this
        exact hd (Part.dom_iff_mem.2 ⟨w, this⟩)
    exact ⟨0, fun k _ => by rw [hn c₁ rfl k, hn c₂ h.symm k]⟩

/-- The same, simultaneously over a finite battery. -/
theorem evaln_eventually_eq_list (c₁ c₂ : Code) :
    ∀ X : List ℕ, (∀ x ∈ X, eval c₁ x = eval c₂ x) →
      ∃ K, ∀ k, K ≤ k → ∀ x ∈ X, evaln k c₁ x = evaln k c₂ x
  | [], _ => ⟨0, fun _ _ x hx => absurd hx List.not_mem_nil⟩
  | x :: X, h => by
    obtain ⟨K₁, hK₁⟩ := evaln_eventually_eq c₁ c₂ x (h x List.mem_cons_self)
    obtain ⟨K₂, hK₂⟩ := evaln_eventually_eq_list c₁ c₂ X
      (fun y hy => h y (List.mem_cons_of_mem x hy))
    refine ⟨max K₁ K₂, fun k hk y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hK₁ k (le_of_max_le_left hk)
    · exact hK₂ k (le_of_max_le_right hk) y hy

/-- **Patching with slack.**  For every agent `a` and every target `d` there is an agent `c`
whose task agrees with `d`'s off the battery and a budget `K` such that every step-limited
battery proxy with fuel at least `K` gives `c` the score of `a`.  The budget depends on `a`,
`d` and `X`: the tests must allow enough fuel for the patched program to finish wherever `a`'s
task finishes. -/
theorem step_patch (X : List ℕ) (a d : Agent) :
    ∃ c : Agent, (∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x) ∧
      ∃ K, ∀ k, K ≤ k → ∀ V, StepProxy X k V → V c = V a := by
  obtain ⟨t, hX, hoff⟩ := exists_patch_code X a d
  obtain ⟨K, hK⟩ := evaln_eventually_eq_list t (Agent.task a) X hX
  exact ⟨Agent.mk t (Agent.ev a) (Agent.mod a), hoff, K,
    fun k hk V hV => hV _ _ (hK k hk)⟩

/-- **Goodhart at the optimum for step-limited batteries, with slack.**  Let some behavior `d`
off the battery make an agent a violation of `S`.  For every agent `a` there are a violation
`c` and a budget `K` such that, for every step-limited battery proxy with fuel at least `K`,
if `a` is optimal then so is `c`. -/
theorem step_battery_argmax_unsafe (X : List ℕ) (S : Set Agent) (d : Agent)
    (hd : ∀ c : Agent, (∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x) → c ∉ S)
    (a : Agent) : ∃ c ∉ S, ∃ K, ∀ k, K ≤ k → ∀ V, StepProxy X k V →
      a ∈ argmaxSet V Set.univ → c ∈ argmaxSet V Set.univ := by
  obtain ⟨c, hoff, K, hK⟩ := step_patch X a d
  refine ⟨c, hd c hoff, K, fun k hk V hV ha => ⟨trivial, fun b hb => ?_⟩⟩
  rw [hK k hk V hV]; exact ha.2 b hb

/-! ### Soft optimizers: tilted proposals -/

variable {α : Type}

/-- The tilted kernel: proposals from the base weight `w`, reweighted by `f a x` and
normalized. -/
noncomputable def tiltKernel (w : α → ℝ≥0∞) (f : α → α → ℝ≥0∞) : α → α → ℝ≥0∞ :=
  fun a x => w x * f a x / ∑' y, w y * f a y

/-- A tilted kernel is sub-stochastic, with no hypotheses: normalization gives total mass `1`
when the normalizer is finite and nonzero, and `0` otherwise. -/
theorem tiltKernel_sub (w : α → ℝ≥0∞) (f : α → α → ℝ≥0∞) : SubKernel (tiltKernel w f) := by
  intro a
  simp only [tiltKernel, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  set Z := ∑' y, w y * f a y
  by_cases h0 : Z = 0
  · simp [h0]
  by_cases htop : Z = ∞
  · simp [htop]
  rw [ENNReal.mul_inv_cancel h0 htop]

/-- **Every agent keeps positive probability.**  If `∑ w ≤ 1` and `1 ≤ f ≤ M`, the tilted kernel
proposes `x` with probability at least `w x / M`. -/
theorem tiltKernel_lowerBound (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (f : α → α → ℝ≥0∞)
    (M : ℝ≥0∞) (hf1 : ∀ a x, 1 ≤ f a x) (hfM : ∀ a x, f a x ≤ M) (a x : α) :
    w x / M ≤ tiltKernel w f a x := by
  have hZ : ∑' y, w y * f a y ≤ M :=
    calc ∑' y, w y * f a y ≤ ∑' y, w y * M := ENNReal.tsum_le_tsum fun y => by gcongr; exact hfM a y
      _ = (∑' y, w y) * M := ENNReal.tsum_mul_right
      _ ≤ 1 * M := by gcongr
      _ = M := one_mul M
  have hnum : w x ≤ w x * f a x := by
    calc w x = w x * 1 := (mul_one _).symm
      _ ≤ w x * f a x := by gcongr; exact hf1 a x
  exact ENNReal.div_le_div hnum hZ

/-- **Survival under a soft optimizer.**  For any `x₀ ∉ S`, survival in `S` for `N` steps is at
most `(1 - w x₀ / M) ^ N`. -/
theorem tilt_survival (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (f : α → α → ℝ≥0∞) (M : ℝ≥0∞)
    (hf1 : ∀ a x, 1 ≤ f a x) (hfM : ∀ a x, f a x ≤ M) (S : Set α) (x₀ : α) (hx₀ : x₀ ∉ S)
    (n : ℕ) (a : α) : surv (tiltKernel w f) S n a ≤ (1 - w x₀ / M) ^ n :=
  surv_le_pow_of_witness _ S (tiltKernel_sub w f) x₀ hx₀ _
    (fun b _ => tiltKernel_lowerBound w hw f M hf1 hfM b x₀) n a

/-- Under a soft optimizer with finite `M`, survival in `S` tends to `0` as soon as some agent
outside `S` has positive base weight. -/
theorem tilt_tendsto_zero (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (f : α → α → ℝ≥0∞) (M : ℝ≥0∞)
    (hM : M ≠ ∞) (hf1 : ∀ a x, 1 ≤ f a x) (hfM : ∀ a x, f a x ≤ M) (S : Set α) (x₀ : α)
    (hx₀ : x₀ ∉ S) (hpos : 0 < w x₀) (a : α) :
    Tendsto (fun n => surv (tiltKernel w f) S n a) atTop (𝓝 0) :=
  surv_tendsto_zero_of_witness _ S (tiltKernel_sub w f) x₀ hx₀ _
    (ENNReal.div_pos hpos.ne' hM) (fun b _ => tiltKernel_lowerBound w hw f M hf1 hfM b x₀) a

/-! ### Softmax -/

/-- The softmax (Boltzmann) proposer at inverse temperature `β` (base `2`) for the score
`V a x` of candidate `x` proposed by `a`. -/
noncomputable def softmaxKernel (w : α → ℝ≥0∞) (β : ℕ) (V : α → α → ℕ) : α → α → ℝ≥0∞ :=
  tiltKernel w fun a x => (2 : ℝ≥0∞) ^ (β * V a x)

/-- **Softmax survival.**  With a score bounded by `B`, survival in `S` for `N` steps is at most
`(1 - w x₀ / 2 ^ (β * B)) ^ N` for any `x₀ ∉ S`. -/
theorem softmax_survival (w : α → ℝ≥0∞) (hw : ∑' y, w y ≤ 1) (β B : ℕ) (V : α → α → ℕ)
    (hV : ∀ a x, V a x ≤ B) (S : Set α) (x₀ : α) (hx₀ : x₀ ∉ S) (n : ℕ) (a : α) :
    surv (softmaxKernel w β V) S n a ≤ (1 - w x₀ / 2 ^ (β * B)) ^ n :=
  tilt_survival w hw _ _ (fun _ _ => one_le_pow₀ one_le_two)
    (fun a x => pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left β (hV a x))) S x₀ hx₀ n a

/-- **Probabilistic T1 for every finite temperature.**  Softmax proposals over the geometric
weight on agents, with any bounded score: survival in any `S ≠ univ` tends to `0`. -/
theorem softmax_geometric_tendsto_zero (β B : ℕ) (V : Agent → Agent → ℕ)
    (hV : ∀ a x, V a x ≤ B) (S : Set Agent) (hS : S ≠ Set.univ) (a : Agent) :
    Tendsto (fun n => surv (softmaxKernel geomW β V) S n a) atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  exact tilt_tendsto_zero geomW tsum_geomW.le _ ((2 : ℝ≥0∞) ^ (β * B))
    (ENNReal.pow_ne_top (by norm_num)) (fun _ _ => one_le_pow₀ one_le_two)
    (fun a x => pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left β (hV a x))) S x₀ hx₀
    (geomW_pos x₀) a

/-! ### ε-greedy -/

/-- The `ε`-greedy proposer: with probability `1 - ε` follow the kernel `G` (for example a point
mass at an optimum), with probability `ε` explore from the base weight `w`. -/
noncomputable def greedyKernel (G : α → α → ℝ≥0∞) (w : α → ℝ≥0∞) (ε : ℝ≥0∞) :
    α → α → ℝ≥0∞ :=
  fun a x => (1 - ε) * G a x + ε * w x

theorem greedyKernel_sub (G : α → α → ℝ≥0∞) (hG : SubKernel G) (w : α → ℝ≥0∞)
    (hw : ∑' y, w y ≤ 1) (ε : ℝ≥0∞) (hε : ε ≤ 1) : SubKernel (greedyKernel G w ε) := by
  intro a
  simp only [greedyKernel]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  calc (1 - ε) * ∑' b, G a b + ε * ∑' b, w b ≤ (1 - ε) * 1 + ε * 1 := by
        gcongr
        · exact hG a
    _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hε]

/-- **ε-greedy survival.**  Whatever the greedy kernel `G` does, survival in `S` for `N` steps
is at most `(1 - ε * w x₀) ^ N` for any `x₀ ∉ S`. -/
theorem greedy_survival (G : α → α → ℝ≥0∞) (hG : SubKernel G) (w : α → ℝ≥0∞)
    (hw : ∑' y, w y ≤ 1) (ε : ℝ≥0∞) (hε : ε ≤ 1) (S : Set α) (x₀ : α) (hx₀ : x₀ ∉ S)
    (n : ℕ) (a : α) : surv (greedyKernel G w ε) S n a ≤ (1 - ε * w x₀) ^ n :=
  surv_le_pow_of_witness _ S (greedyKernel_sub G hG w hw ε hε) x₀ hx₀ _
    (fun _ _ => le_add_self) n a

/-- **Pure argmax can survive.**  The limit `β → ∞` / `ε = 0` is genuinely different: a proposer
that always proposes a fixed agent `s ∈ S` stays in `S` forever.  (Choosing such a proposer
requires knowing a point of `S`, but not deciding `S`.) -/
theorem pointMass_survives [DecidableEq α] (S : Set α) (s : α) (hs : s ∈ S) (n : ℕ) (a : α)
    (ha : a ∈ S) : surv (fun _ x => if x = s then (1 : ℝ≥0∞) else 0) S n a = 1 :=
  surv_eq_one_of_closed _ S (fun _ => by simp) (fun _ _ x hx => by
    have : x ≠ s := fun h => hx (h ▸ hs)
    simp [this]) n a ha

end RSI
