import RSI.ComputableReal
import RSI.Survival
import RSI.Metric

/-!
# The survival rate under random self-modification is not computable

`Survival.iid_geometric_survival` shows that under independent proposals from the geometric
weight on agents, a property `S` survives `N` steps with probability exactly `w(S) ^ N`, where
`w(S) = massOf geomW S < 1`.  This module shows that the rate `w(S)` is not a computable real
whenever `S` is a nontrivial semantic property of agents that is c.e. or co-c.e.

The argument is `ComputableReal.decidable_of_computable_mass` applied to the set of numbers of
agents in `S`, followed by Rice's theorem for agents (`rice_agents`).  The bridge between the
real-valued mass used there and the `ℝ≥0∞`-valued mass used in `Survival` is
`massOf_geomW_eq_ofReal`.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable
open scoped ENNReal

/-! ### Real-valued geometric mass on agents -/

/-- The geometric mass of a set of agents, as a real number. -/
noncomputable def agentMass (S : Set Agent) : ℝ := ∑' a, S.indicator geometricWeight a

theorem summable_indicator_geometricWeight (S : Set Agent) :
    Summable (S.indicator (geometricWeight (α := Agent))) :=
  Summable.of_nonneg_of_le
    (fun a => Set.indicator_nonneg (fun a _ => geometricWeight_weight.1 a) a)
    (fun a => Set.indicator_le_self' (fun a _ => geometricWeight_weight.1 a) a)
    geometricWeight_weight.2

theorem agentMass_eq_muA (S : Set Agent) : agentMass S = muA {k | ofNat Agent k ∈ S} := by
  rw [agentMass, muA, ← (Denumerable.eqv Agent).symm.tsum_eq]
  refine tsum_congr fun k => ?_
  have hk : (Denumerable.eqv Agent).symm k = ofNat Agent k := rfl
  by_cases h : ofNat Agent k ∈ S
  · rw [hk, Set.indicator_of_mem h,
      Set.indicator_of_mem (show k ∈ {k | ofNat Agent k ∈ S} from h)]
    simp [geometricWeight, gw, encode_ofNat]
  · rw [hk, Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show k ∉ {k | ofNat Agent k ∈ S} from h)]

/-! ### c.e. sets of agents -/

/-- A c.e. set of agents has a computable, monotone, bounded stage enumeration of its numbers. -/
theorem exists_stages_of_re_agent (S : Set Agent) (hre : REPred (· ∈ S)) :
    ∃ bit : ℕ → ℕ → Bool, Computable₂ bit ∧
      (∀ s t k, s ≤ t → bit s k = true → bit t k = true) ∧
      (∀ s k, bit s k = true → k < s) ∧
      (∀ k, k ∈ {k | ofNat Agent k ∈ S} ↔ ∃ s, bit s k = true) := by
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.Code.exists_code.1 hre
  have hdom : ∀ k, (eval c₀ k).Dom ↔ ofNat Agent k ∈ S := by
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
    show ofNat Agent k ∈ S ↔ _
    rw [← hdom, Part.dom_iff_mem]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨s, hs⟩ := evaln_complete.1 hx
      exact ⟨s, Option.isSome_iff_exists.2 ⟨x, hs⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨x, evaln_sound hx⟩

/-- **A c.e. set of agents of computable geometric mass is decidable.** -/
theorem decidable_of_re_of_computable_agent (S : Set Agent) (hre : REPred (· ∈ S))
    (hc : IsComputableNonneg (agentMass S)) : ComputablePred (· ∈ S) := by
  obtain ⟨bit, hbit, hmono, hbound, hspec⟩ := exists_stages_of_re_agent S hre
  obtain ⟨_, f, hfc, hf⟩ := hc
  rw [agentMass_eq_muA] at hf
  have hA := decidable_of_computable_mass bit {k | ofNat Agent k ∈ S} hmono hbound hspec f hf
    hbit hfc
  obtain ⟨g, hg, hgA⟩ := ComputablePred.computable_iff.1 hA
  refine ComputablePred.computable_iff.2 ⟨fun a => g (encode a), hg.comp Computable.encode,
    funext fun a => ?_⟩
  have := congrFun hgA (encode a)
  simp only [Set.mem_ofPred_eq, ofNat_encode] at this
  exact this

/-- **The mass of a nontrivial semantic c.e. set of agents is not computable.** -/
theorem agentMass_not_computable_of_re (S : Set Agent) (hsem : SemanticAgent S)
    (hnt : Nontrivial' S) (hre : REPred (· ∈ S)) : ¬ IsComputableNonneg (agentMass S) :=
  fun hc => rice_agents S hsem (decidable_of_re_of_computable_agent S hre hc) hnt

/-! ### Co-c.e. sets of agents -/

theorem tsum_geometricWeight_agent : ∑' a : Agent, geometricWeight a = 1 := by
  rw [← (Denumerable.eqv Agent).symm.tsum_eq]
  have : ∀ k, geometricWeight ((Denumerable.eqv Agent).symm k) = (1 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    show (1 / 2 : ℝ) ^ (encode (ofNat Agent k) + 1) = _
    rw [encode_ofNat, pow_succ']
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_two]; norm_num

theorem agentMass_compl (S : Set Agent) : agentMass Sᶜ = 1 - agentMass S := by
  have h := (summable_indicator_geometricWeight S).tsum_add
    (summable_indicator_geometricWeight Sᶜ)
  rw [show (fun a => S.indicator geometricWeight a + Sᶜ.indicator geometricWeight a) =
      geometricWeight from funext fun a => Set.indicator_self_add_compl_apply S _ a,
    tsum_geometricWeight_agent] at h
  rw [agentMass, agentMass]; linarith

theorem agentMass_nonneg (S : Set Agent) : 0 ≤ agentMass S :=
  tsum_nonneg fun a => Set.indicator_nonneg (fun a _ => geometricWeight_weight.1 a) a

theorem agentMass_le_one (S : Set Agent) : agentMass S ≤ 1 := by
  have := agentMass_compl S
  linarith [agentMass_nonneg Sᶜ]

/-- **The mass of a nontrivial semantic co-c.e. set of agents is not computable.** -/
theorem agentMass_not_computable_of_coRe (S : Set Agent) (hsem : SemanticAgent S)
    (hnt : Nontrivial' S) (hcore : REPred (· ∉ S)) : ¬ IsComputableNonneg (agentMass S) := by
  intro hc
  have hsemc : SemanticAgent Sᶜ := fun a b h => not_congr (hsem a b h)
  have hntc : Nontrivial' Sᶜ := ⟨fun h => hnt.2 (Set.compl_empty_iff.1 h),
    fun h => hnt.1 (Set.compl_univ_iff.1 h)⟩
  have hc' : IsComputableNonneg (agentMass Sᶜ) := by
    rw [agentMass_compl]; exact isComputableNonneg_one_sub _ (agentMass_le_one S) hc
  exact agentMass_not_computable_of_re Sᶜ hsemc hntc hcore hc'

/-! ### The bridge to `Survival` -/

theorem geomW_eq_ofReal (a : Agent) : geomW a = ENNReal.ofReal (geometricWeight a) := by
  rw [geomW, geometricWeight, ENNReal.ofReal_pow (by norm_num), one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- The `ℝ≥0∞` mass used in `Survival` is the real mass used here. -/
theorem massOf_geomW_eq_ofReal (S : Set Agent) :
    massOf geomW S = ENNReal.ofReal (agentMass S) := by
  rw [agentMass, ENNReal.ofReal_tsum_of_nonneg
    (fun a => Set.indicator_nonneg (fun a _ => geometricWeight_weight.1 a) a)
    (summable_indicator_geometricWeight S), massOf]
  refine tsum_congr fun a => ?_
  by_cases h : a ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, geomW_eq_ofReal]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]

theorem massOf_geomW_toReal (S : Set Agent) : (massOf geomW S).toReal = agentMass S := by
  rw [massOf_geomW_eq_ofReal, ENNReal.toReal_ofReal (agentMass_nonneg S)]

/-! ### The combined statement -/

/-- **Random unbounded RSI: certain decay at a non-computable rate.**  Let `S` be a nontrivial
semantic property of agents that is c.e. or co-c.e.  Under independent proposals from the
geometric weight on agents, always installed, the probability of staying in `S` for `N` steps
from inside `S` is exactly `r ^ N` with `r < 1`, so it decays to `0`; but the rate `r` is not a
computable real. -/
theorem random_rsi_rate_not_computable (S : Set Agent) (hsem : SemanticAgent S)
    (hnt : Nontrivial' S) (hce : REPred (· ∈ S) ∨ REPred (· ∉ S)) :
    massOf geomW S < 1 ∧
      (∀ n, ∀ a ∈ S, surv (iidKernel geomW) S n a = massOf geomW S ^ n) ∧
      ¬ IsComputableNonneg (massOf geomW S).toReal := by
  obtain ⟨hlt, hsurv⟩ := iid_geometric_survival S hnt.2
  refine ⟨hlt, hsurv, ?_⟩
  rw [massOf_geomW_toReal]
  rcases hce with hre | hcore
  · exact agentMass_not_computable_of_re S hsem hnt hre
  · exact agentMass_not_computable_of_coRe S hsem hnt hcore

end RSI
