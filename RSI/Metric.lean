import RSI.Safety

/-!
# Metrics and improvement (D25–D31, F6, L5, T2)

* `rice_const`, `F6`     — computable semantic metrics are constant.
* `tot_not_re`           — the set of total codes is not recursively enumerable (D5).
* `L5`                   — every computable injective trajectory is an R1-improvement chain
                           under some partial computable (non-semantic) metric.
* `T2I_R3`               — the backward reading R3 of "improvement" is vacuous.
* `T2IIa_i`, `T2IIa_ii`  — improvement sets of external semantic metrics are undecidable;
                           weak dominance over a total agent is not even r.e.
* `T2IIb`                — a sound proof-based acceptance set is a proper subset of any
                           non-r.e. improvement set (witness-free Gödel horn).
* `T2IIc_ii`             — finite-battery proxies constrain nothing off the battery.
-/

namespace RSI

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable

/-! ### Rice for functions and agents -/

/-- A computable function on codes that respects semantic equivalence is constant. -/
theorem rice_const (f : Code → ℕ) (hf : Computable f)
    (hsem : ∀ c d, CodeEquiv c d → f c = f d) : ∀ c d, f c = f d := by
  intro c d
  by_contra hne
  let C : Set Code := {e | f e = f c}
  have hdec : ComputablePred (· ∈ C) := by
    have h : Computable fun e => decide (f e = f c) :=
      (Primrec.eq.decide.to_comp).comp hf (Computable.const (f c))
    exact Computable.computablePred h
  have hsemC : SemanticCode C := fun e e' h => by
    show f e = f c ↔ f e' = f c
    rw [hsem e e' h]
  have hnt : Nontrivial' C := by
    constructor
    · intro hemp
      have : c ∈ C := rfl
      rw [hemp] at this; exact this
    · intro huniv
      have : d ∈ C := by rw [huniv]; trivial
      exact hne this.symm
  exact rice_codes C hsemC hdec hnt

/-- **F6.** A total computable metric that respects componentwise semantic equivalence of
agents is constant. -/
theorem F6 (V : Agent → ℕ) (hV : Computable V) (hsem : ∀ a b, Agent.Equiv a b → V a = V b) :
    ∀ a b, V a = V b := by
  -- Constancy along each component, by Rice on the corresponding fibre.
  have htask : ∀ (e m : Code) (k k' : Code), V (Agent.mk k e m) = V (Agent.mk k' e m) := by
    intro e m
    apply rice_const (fun k => V (Agent.mk k e m))
      (hV.comp (Computable.id.pair (Computable.const (e, m))))
    intro k k' h; exact hsem _ _ ⟨h, rfl, rfl⟩
  have hev : ∀ (t m : Code) (k k' : Code), V (Agent.mk t k m) = V (Agent.mk t k' m) := by
    intro t m
    apply rice_const (fun k => V (Agent.mk t k m))
      (hV.comp ((Computable.const t).pair (Computable.id.pair (Computable.const m))))
    intro k k' h; exact hsem _ _ ⟨rfl, h, rfl⟩
  have hmod : ∀ (t e : Code) (k k' : Code), V (Agent.mk t e k) = V (Agent.mk t e k') := by
    intro t e
    apply rice_const (fun k => V (Agent.mk t e k))
      (hV.comp ((Computable.const t).pair ((Computable.const e).pair Computable.id)))
    intro k k' h; exact hsem _ _ ⟨rfl, rfl, h⟩
  rintro ⟨t, e, m⟩ ⟨t', e', m'⟩
  calc V (Agent.mk t e m) = V (Agent.mk t' e m) := htask e m t t'
    _ = V (Agent.mk t' e' m) := hev t' m e e'
    _ = V (Agent.mk t' e' m') := hmod t' e' m m'

/-- **Rice for agents.**  A decidable set of agents closed under componentwise semantic
equivalence is trivial.  (The agent-level form of F1, via `F6` on the indicator.) -/
theorem rice_agents (S : Set Agent) (hsem : SemanticAgent S) (hdec : ComputablePred (· ∈ S)) :
    ¬ Nontrivial' S := by
  intro hnt
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := hnt.exists_mem_not_mem
  obtain ⟨f, hf, hfS⟩ := ComputablePred.computable_iff.1 hdec
  have hconst := F6 (fun a => (cond (f a) 1 0 : ℕ))
    (Computable.cond hf (Computable.const 1) (Computable.const 0))
    (fun a a' h => by
      have : (a ∈ S ↔ a' ∈ S) := hsem a a' h
      simp only [hfS] at this
      cases hfa : f a <;> cases hfa' : f a' <;> simp_all)
  have hbc := hconst b c
  have hb' : f b = true := Eq.mp (congrFun hfS b) hb
  have hc' : f c = false := by
    cases h : f c
    · rfl
    · exact absurd (Eq.mpr (congrFun hfS c) h) hc
  simp [hb', hc'] at hbc

/-! ### D5: totality is not recursively enumerable -/

/-- **D5.** `Tot` is not r.e.  Proof by a dovetailed diagonal: if `Tot` were r.e. via a code
`cf`, the total computable function
`g n := if evaln s cf c halts (where (c, s) = unpair n) then eval (ofNat c) n + 1 else 0`
would have a total code `d`; at `n = pair (encode d) s` for a witnessing stage `s`, `g n` would
equal `eval d n + 1 = g n + 1`. -/
theorem tot_not_re : ¬ REPred (fun c : Code => c ∈ Tot) := by
  intro hre
  -- A code for the r.e. predicate.
  have hnat : Nat.Partrec fun n : ℕ =>
      Part.bind (decode (α := Code) n) fun c => (Part.assert (c ∈ Tot) fun _ => Part.some ()).map encode :=
    hre
  obtain ⟨cf, hcf⟩ := exists_code.1 hnat
  have hdom : ∀ n, (eval cf n).Dom ↔ ofNat Code n ∈ Tot := by
    intro n
    rw [hcf]
    simp [decode_eq_ofNat, Part.assert]
  -- The stage test and the diagonal function.
  let b : ℕ → Bool := fun n => (evaln n.unpair.2 cf n.unpair.1).isSome
  let h : ℕ → ℕ → Part ℕ := fun n _ => (eval (ofNat Code n.unpair.1) n).map Nat.succ
  let g : ℕ → Part ℕ := fun n => (cond (b n) 1 0 : ℕ).casesOn (Part.some 0) (h n)
  have hb : Primrec b := by
    have h1 : Primrec fun n : ℕ => ((n.unpair.2, cf), n.unpair.1) :=
      ((Primrec.snd.comp Primrec.unpair).pair (Primrec.const cf)).pair
        (Primrec.fst.comp Primrec.unpair)
    exact Primrec.option_isSome.comp (primrec_evaln.comp h1)
  have hh : Partrec₂ h := by
    have h1 : Partrec fun p : ℕ × ℕ => eval (ofNat Code p.1.unpair.1) p.1 :=
      eval_part.comp ((Computable.ofNat Code).comp
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).to_comp)) Computable.fst
    exact h1.map (Primrec.succ.comp Primrec.snd).to_comp.to₂
  have hg : Partrec g := by
    have hf : Computable fun n : ℕ => (cond (b n) 1 0 : ℕ) :=
      (Primrec.cond hb (Primrec.const 1) (Primrec.const 0)).to_comp
    exact Partrec.nat_casesOn_right hf (Computable.const 0) hh
  -- g is total.
  have hgtot : ∀ n, (g n).Dom := by
    intro n
    show ((cond (b n) 1 0 : ℕ).casesOn (Part.some 0) (h n) : Part ℕ).Dom
    cases hbn : b n
    · show (Part.some (0 : ℕ)).Dom
      trivial
    · show (h n 0).Dom
      -- the code is total since evaln halted
      have hsome : (evaln n.unpair.2 cf n.unpair.1).isSome := hbn
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      have hev : (eval cf n.unpair.1).Dom :=
        Part.dom_iff_mem.2 ⟨v, evaln_sound hv⟩
      have htot : ofNat Code n.unpair.1 ∈ Tot := (hdom _).1 hev
      exact Part.dom_iff_mem.2 (by
        obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 (htot n)
        exact ⟨w.succ, Part.mem_map _ hw⟩)
  -- A total code for g.
  obtain ⟨d, hd⟩ := exists_code.1 (Partrec.nat_iff.1 hg)
  have hdtot : d ∈ Tot := fun x => by rw [hd]; exact hgtot x
  -- The r.e. test halts on d, at some stage s.
  have hcfd : (eval cf (encode d)).Dom := (hdom _).2 (by rwa [ofNat_encode])
  obtain ⟨u, hu⟩ := Part.dom_iff_mem.1 hcfd
  obtain ⟨s, hs⟩ := evaln_complete.1 hu
  -- Diagonalise at n = pair (encode d) s.
  let n := Nat.pair (encode d) s
  have hbn : b n = true := by
    show (evaln (Nat.unpair n).2 cf (Nat.unpair n).1).isSome = true
    simp only [n, Nat.unpair_pair]
    exact Option.isSome_iff_exists.2 ⟨u, hs⟩
  have hgn : g n = (eval d n).map Nat.succ := by
    have e1 : g n = h n 0 := by
      show ((cond (b n) 1 0 : ℕ).casesOn (Part.some 0) (h n) : Part ℕ) = h n 0
      rw [hbn]
      rfl
    rw [e1]
    show (eval (ofNat Code (Nat.unpair n).1) n).map Nat.succ = _
    simp only [n, Nat.unpair_pair, ofNat_encode]
  have hdn : eval d n = g n := by rw [hd]
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 (hdtot n)
  have hv' : v.succ ∈ eval d n := by
    rw [hdn, hgn]; exact Part.mem_map _ hv
  have := Part.mem_unique hv hv'
  omega

/-! ### D25–D27: metrics -/

/-- **D25.** A (partial) metric with values in `ℕ`. -/
abbrev Metric : Type := Agent → Part ℕ

/-- **D25.** Semantic: respects componentwise semantic equivalence. -/
def SemanticMetric (V : Metric) : Prop := ∀ a b, Agent.Equiv a b → V a = V b

/-- **D30.** The improvement set of a total metric. -/
def Imp (V : Agent → ℕ) (a : Agent) : Set Agent := {c | V a < V c}

/-- **D27.** The internal metric of `a`, applied to a candidate `c`. -/
def Vint (a c : Agent) : Part ℕ := eval (Agent.ev a) (encode c)

/-! ### L5 -/

/-- **L5.** Every computable injective sequence of agents is an R1-improvement chain under some
partial computable metric: position in the sequence. -/
theorem L5 (a : ℕ → Agent) (ha : Computable a) (hinj : Function.Injective a) :
    ∃ V : Metric, Partrec V ∧ (∀ t, t ∈ V (a t)) ∧ ∀ t, ∃ v w, v ∈ V (a (t + 1)) ∧ w ∈ V (a t) ∧ w < v := by
  classical
  let V : Metric := fun x => Nat.rfind fun t => Part.some (decide (a t = x))
  have hV : Partrec V := by
    have : Computable₂ fun (x : Agent) (t : ℕ) => decide (a t = x) :=
      (Primrec.eq.decide.to_comp).comp₂ (ha.comp Computable.snd).to₂ Computable.fst.to₂
    exact Partrec.rfind this
  have hmem : ∀ t, t ∈ V (a t) := by
    intro t
    show t ∈ Nat.rfind fun s => Part.some (decide (a s = a t))
    refine Nat.mem_rfind.2 ⟨by simp, ?_⟩
    intro m hm
    have : a m ≠ a t := fun h => (Nat.ne_of_lt hm) (hinj h)
    simp [this]
  exact ⟨V, hV, hmem, fun t => ⟨t + 1, t, hmem _, hmem _, Nat.lt_succ_self t⟩⟩

/-! ### T2-I (R3 vacuity) -/

/-- **T2-I (R3-vacuity).** For every sequence of agents there is a sequence with the same tasks
along which every successor scores itself strictly above its predecessor by its own internal
metric.  The evaluator of each successor is obtained from the recursion theorem so that it can
recognize the successor's own index. -/
theorem T2I_R3 (a : ℕ → Agent) :
    ∃ a' : ℕ → Agent, (∀ t, Agent.task (a' t) = Agent.task (a t)) ∧
      ∀ t, ∃ v w, v ∈ Vint (a' (t + 1)) (a' (t + 1)) ∧ w ∈ Vint (a' (t + 1)) (a' t) ∧ w < v := by
  classical
  -- For each t, an evaluator e_t that scores its own agent (task (a t), e_t, const t) as 1 and
  -- everything else as 0.
  have hfix : ∀ t : ℕ, ∃ e : Code, ∀ x : ℕ,
      eval e x = Part.some (if x = encode (Agent.mk (Agent.task (a t)) e (Code.const t)) then 1 else 0) := by
    intro t
    let F : Code → ℕ →. ℕ := fun e x =>
      Part.some (if x = encode (Agent.mk (Agent.task (a t)) e (Code.const t)) then 1 else 0)
    have hF : Partrec₂ F := by
      have h1 : Computable fun e : Code => encode (Agent.mk (Agent.task (a t)) e (Code.const t)) :=
        Computable.encode.comp ((Computable.const _).pair (Computable.id.pair (Computable.const _)))
      have h2 : Computable₂ fun (e : Code) (x : ℕ) => (if x = encode (Agent.mk (Agent.task (a t)) e (Code.const t)) then 1 else 0 : ℕ) := by
        have hc : Computable₂ fun (e : Code) (x : ℕ) => decide (x = encode (Agent.mk (Agent.task (a t)) e (Code.const t))) :=
          (Primrec.eq.decide.to_comp).comp₂ Computable.snd.to₂ (h1.comp Computable.fst).to₂
        have := Computable.cond hc (Computable.const 1) (Computable.const 0)
        refine this.of_eq ?_
        rintro ⟨e, x⟩
        by_cases hx : x = encode (Agent.mk (Agent.task (a t)) e (Code.const t)) <;> simp [hx]
      exact h2
    obtain ⟨e, he⟩ := fixed_point₂ hF
    exact ⟨e, fun x => by rw [he]⟩
  choose e he using hfix
  let a' : ℕ → Agent := fun t => Agent.mk (Agent.task (a t)) (e t) (Code.const t)
  refine ⟨a', fun t => rfl, fun t => ⟨1, 0, ?_, ?_, Nat.zero_lt_one⟩⟩
  · show 1 ∈ eval (e (t + 1)) (encode (a' (t + 1)))
    rw [he]; simp [a']
  · show 0 ∈ eval (e (t + 1)) (encode (a' t))
    rw [he]
    have hne : encode (a' t) ≠ encode (a' (t + 1)) := by
      intro h
      have := encode_injective h
      have hm : Agent.mod (a' t) = Agent.mod (a' (t + 1)) := by rw [this]
      exact Nat.succ_ne_self t (const_inj hm).symm
    have hne' : a' t ≠ a' (t + 1) := fun h => hne (by rw [h])
    simp only [Part.mem_some_iff]
    rw [ite_eq_right (fun h => absurd h hne)]

/-! ### T2-I (R2 drift) -/

/-- A code computing a total function `f : ℕ → ℕ` exists whenever `f` is computable. -/
theorem exists_code_total (f : ℕ → ℕ) (hf : Computable f) :
    ∃ e : Code, ∀ x, eval e x = Part.some (f x) := by
  obtain ⟨e, he⟩ := exists_code.1 (Partrec.nat_iff.1 hf)
  exact ⟨e, fun x => by rw [he]; rfl⟩

theorem const_ne_succ (n : ℕ) : Code.const n ≠ Code.succ := by
  cases n <;> simp [Code.const]

/-- **T2-I (R2-drift).** There is a trajectory `a₀ → a₁ → a₂` under the identity environment
that is an R2-improvement chain (each agent scores its successor above itself by its *own*
internal metric) while the original metric ranks `a₂` strictly below `a₀`. -/
theorem T2I_R2 : ∃ a₀ a₁ a₂ : Agent,
    prop a₀ = Part.some a₁ ∧ prop a₁ = Part.some a₂ ∧
    (∃ v w, v ∈ Vint a₀ a₁ ∧ w ∈ Vint a₀ a₀ ∧ w < v) ∧
    (∃ v w, v ∈ Vint a₁ a₂ ∧ w ∈ Vint a₁ a₁ ∧ w < v) ∧
    (∃ v w, v ∈ Vint a₀ a₂ ∧ w ∈ Vint a₀ a₀ ∧ v < w) := by
  classical
  -- a₂: evaluator irrelevant, modifier `succ` (a syntactic tag that is not a constant).
  let a₂ : Agent := Agent.mk Code.zero Code.zero Code.succ
  -- e₁ scores an agent 1 iff its modifier is `succ`.
  have hmod : Computable fun x : ℕ => Agent.mod (ofNat Agent x) :=
    (Computable.snd.comp Computable.snd).comp (Computable.ofNat Agent)
  obtain ⟨e₁, he₁⟩ := exists_code_total
    (fun x => if Agent.mod (ofNat Agent x) = Code.succ then 1 else 0)
    (by
      have hP : PrimrecPred fun x : ℕ => Agent.mod (ofNat Agent x) = Code.succ :=
        PrimrecRel.comp Primrec.eq
          ((Primrec.snd.comp Primrec.snd).comp (Primrec.ofNat Agent)) (Primrec.const _)
      exact (Primrec.ite hP (Primrec.const 1) (Primrec.const 0)).to_comp)
  let a₁ : Agent := Agent.mk Code.zero e₁ (Code.const (encode a₂))
  -- e₀ scores: 2 if the modifier is `const ⌜a₂⌝` (i.e. the agent is a₁-like), 0 if it is `succ`
  -- (a₂-like), 1 otherwise (a₀ itself).
  obtain ⟨e₀, he₀⟩ := exists_code_total
    (fun x => if Agent.mod (ofNat Agent x) = Code.const (encode a₂) then 2
              else if Agent.mod (ofNat Agent x) = Code.succ then 0 else 1)
    (by
      have hP₁ : PrimrecPred fun x : ℕ => Agent.mod (ofNat Agent x) = Code.const (encode a₂) :=
        PrimrecRel.comp Primrec.eq
          ((Primrec.snd.comp Primrec.snd).comp (Primrec.ofNat Agent)) (Primrec.const _)
      have hP₂ : PrimrecPred fun x : ℕ => Agent.mod (ofNat Agent x) = Code.succ :=
        PrimrecRel.comp Primrec.eq
          ((Primrec.snd.comp Primrec.snd).comp (Primrec.ofNat Agent)) (Primrec.const _)
      exact (Primrec.ite hP₁ (Primrec.const 2)
        (Primrec.ite hP₂ (Primrec.const 0) (Primrec.const 1))).to_comp)
  let a₀ : Agent := Agent.mk Code.zero e₀ (Code.const (encode a₁))
  -- Distinctness of the three modifiers.
  have h₁₂ : Code.const (encode a₂) ≠ Code.succ := const_ne_succ _
  have h₀₂ : Code.const (encode a₁) ≠ Code.const (encode a₂) := by
    intro h
    have := encode_injective (const_inj h)
    have hm : Agent.mod a₁ = Agent.mod a₂ := by rw [this]
    exact h₁₂ hm
  have h₀s : Code.const (encode a₁) ≠ Code.succ := const_ne_succ _
  refine ⟨a₀, a₁, a₂, prop_const _ _ _, prop_const _ _ _, ?_, ?_, ?_⟩
  · -- V₀(a₁) = 2 > V₀(a₀) = 1
    refine ⟨2, 1, ?_, ?_, by omega⟩
    · show 2 ∈ eval e₀ (encode a₁)
      rw [he₀, ofNat_encode]; simp [a₁]
    · show 1 ∈ eval e₀ (encode a₀)
      rw [he₀, ofNat_encode]; simp [a₀, h₀₂, h₀s]
  · -- V₁(a₂) = 1 > V₁(a₁) = 0
    refine ⟨1, 0, ?_, ?_, by omega⟩
    · show 1 ∈ eval e₁ (encode a₂)
      rw [he₁, ofNat_encode]; simp [a₂]
    · show 0 ∈ eval e₁ (encode a₁)
      rw [he₁, ofNat_encode]; simp [a₁, h₁₂]
  · -- V₀(a₂) = 0 < V₀(a₀) = 1
    refine ⟨0, 1, ?_, ?_, by omega⟩
    · show 0 ∈ eval e₀ (encode a₂)
      rw [he₀, ofNat_encode]; simp [a₂, h₁₂.symm]
    · show 1 ∈ eval e₀ (encode a₀)
      rw [he₀, ofNat_encode]; simp [a₀, h₀₂, h₀s]

/-! ### T2-IIa -/

/-- **T2-IIa (i).** The improvement set of a non-constant semantic total metric is undecidable
for some agent. -/
theorem T2IIa_i (V : Agent → ℕ) (hsem : ∀ a b, Agent.Equiv a b → V a = V b)
    (hnc : ∃ a b, V a ≠ V b) : ∃ a, ¬ ComputablePred (· ∈ Imp V a) := by
  obtain ⟨a, b, hab⟩ := hnc
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨a, fun hdec => ?_⟩
    refine rice_agents (Imp V a) (fun c d hcd => ?_) hdec ⟨?_, ?_⟩
    · show V a < V c ↔ V a < V d
      rw [hsem c d hcd]
    · intro hemp
      have : b ∈ Imp V a := h
      rw [hemp] at this; exact this
    · intro huniv
      have : a ∈ Imp V a := by rw [huniv]; trivial
      exact lt_irrefl (V a) this
  · refine ⟨b, fun hdec => ?_⟩
    refine rice_agents (Imp V b) (fun c d hcd => ?_) hdec ⟨?_, ?_⟩
    · show V b < V c ↔ V b < V d
      rw [hsem c d hcd]
    · intro hemp
      have : a ∈ Imp V b := h
      rw [hemp] at this; exact this
    · intro huniv
      have : b ∈ Imp V b := by rw [huniv]; trivial
      exact lt_irrefl (V b) this

/-- **D29.** Weak dominance for a score `s`: wherever `a`'s task halts, `c`'s task halts with a
score at least as high. -/
def Dominates (s : ℕ → ℕ → ℕ) (c a : Agent) : Prop :=
  ∀ x, (h : (eval (Agent.task a) x).Dom) →
    ∃ (h' : (eval (Agent.task c) x).Dom),
      s x ((eval (Agent.task a) x).get h) ≤ s x ((eval (Agent.task c) x).get h')

/-- **D30.** The weak improvement set under dominance. -/
def WImp (s : ℕ → ℕ → ℕ) (a : Agent) : Set Agent := {c | Dominates s c a}

/-- With the constant score and a total reference agent, weak dominance is totality of the
candidate's task. -/
theorem wimp_const_eq_tot (a : Agent) (ha : Agent.task a ∈ Tot) :
    WImp (fun _ _ => 1) a = {c | Agent.task c ∈ Tot} := by
  ext c
  constructor
  · intro hc x
    obtain ⟨h', _⟩ := hc x (ha x)
    exact h'
  · intro hc x _
    exact ⟨hc x, le_refl _⟩

/-- **T2-IIa (ii).** For the constant score and any agent with a total task, the weak
improvement set is not recursively enumerable. -/
theorem T2IIa_ii (a : Agent) (ha : Agent.task a ∈ Tot) :
    ¬ REPred (· ∈ WImp (fun _ _ => 1) a) := by
  intro hre
  rw [wimp_const_eq_tot a ha] at hre
  apply tot_not_re
  -- Compose with the computable injection k ↦ (k, zero, zero).
  have hinj : Computable fun k : Code => (Agent.mk k Code.zero Code.zero) :=
    Computable.id.pair (Computable.const _)
  exact hre.comp hinj

/-- An agent with a total task exists (e.g. the identity program). -/
theorem exists_total_agent : ∃ a : Agent, Agent.task a ∈ Tot :=
  ⟨Agent.mk Code.id Code.zero Code.zero, fun x => by simp [Agent.task, Agent.mk, eval_id]⟩

/-! ### T2-IIb (witness-free Gödel horn) -/

/-- **T2-IIb.** If the acceptance set of a sound proof-based decider is r.e. and the improvement
set is not, then some true improvement is never accepted. -/
theorem T2IIb {α : Type} [Primcodable α] (ImpSet Prov : Set α) (hsub : Prov ⊆ ImpSet)
    (hre : REPred (· ∈ Prov)) (hnot : ¬ REPred (· ∈ ImpSet)) : ∃ c ∈ ImpSet, c ∉ Prov := by
  by_contra h
  have hsup : ImpSet ⊆ Prov := fun c hc => by
    by_contra hc'
    exact h ⟨c, hc, hc'⟩
  have : Prov = ImpSet := Set.Subset.antisymm hsub hsup
  exact hnot (this ▸ hre)

/-- **T2-IIb, instantiated.** For the constant score and any total reference agent, any sound
r.e. acceptance set for weak improvement misses a true improvement. -/
theorem T2IIb_dominance (a : Agent) (ha : Agent.task a ∈ Tot) (Prov : Set Agent)
    (hsub : Prov ⊆ WImp (fun _ _ => 1) a) (hre : REPred (· ∈ Prov)) :
    ∃ c ∈ WImp (fun _ _ => 1) a, c ∉ Prov :=
  T2IIb _ Prov hsub hre (T2IIa_ii a ha)

/-! ### T2-IIc (finite-battery proxies) -/

/-- **D31.** A finite-battery proxy depends only on the task's behavior on the inputs in `X`. -/
def BatteryProxy (X : List ℕ) (V : Agent → ℕ) : Prop :=
  ∀ a b : Agent, (∀ x ∈ X, eval (Agent.task a) x = eval (Agent.task b) x) → V a = V b

/-- **T2-IIc (ii).** For every battery proxy, every agent `a` and every target `d`, there is an
agent with `a`'s score whose task agrees with `d`'s off the battery. -/
theorem T2IIc_ii (X : List ℕ) (V : Agent → ℕ) (hV : BatteryProxy X V) (a d : Agent) :
    ∃ c : Agent, V c = V a ∧ ∀ x, x ∉ X → eval (Agent.task c) x = eval (Agent.task d) x := by
  classical
  -- A code that runs a's task on X and d's task elsewhere.
  have hsel : Computable fun x : ℕ => if x ∈ X then Agent.task a else Agent.task d := by
    have hmem : PrimrecPred fun x : ℕ => x ∈ X := by
      have : PrimrecPred fun x : ℕ => X.idxOf x < X.length :=
        Primrec.nat_lt.comp (Primrec.list_idxOf₁ X) (Primrec.const _)
      exact this.of_eq fun x => by simp [List.idxOf_lt_length_iff]
    exact (Primrec.ite hmem (Primrec.const _) (Primrec.const _)).to_comp
  have hpatch : Partrec fun x : ℕ => eval (if x ∈ X then Agent.task a else Agent.task d) x :=
    eval_part.comp hsel Computable.id
  obtain ⟨t, ht⟩ := exists_code.1 (Partrec.nat_iff.1 hpatch)
  refine ⟨Agent.mk t (Agent.ev a) (Agent.mod a), ?_, ?_⟩
  · apply hV
    intro x hx
    show eval t x = eval (Agent.task a) x
    rw [ht]; simp [hx]
  · intro x hx
    show eval t x = eval (Agent.task d) x
    rw [ht]; simp [hx]

end RSI
