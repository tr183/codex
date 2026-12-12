/-
Lex.WitnessesA: the headline theorems are not vacuous (first part).

For each headline theorem of `Lex.Derived` listed here, a theorem `<headline>_nonvacuous` shows that some model meets
every hypothesis of the headline at once: the premises, the justification of the law where the headline asks for it,
the feasibility conditions and the structure hypotheses. A headline whose hypotheses could never hold together would
say nothing; these theorems show that each one says something. Most witnesses reuse the models already built in the
modules (the joint models of `Lex.Joint`, the model of `Lex.Model`, the modules' own `Models`); where a model is
degenerate (the conclusion then holds trivially), its docstring says so.
-/
import Lex.Joint

namespace Lex.Witnesses

open Finset

/-! ## The principles -/

/-- **P1 among the alike** (`Derived.p1_equalRights`): a justified law and P1's premise hold together in the joint model
with bite (`Joint.V3.contractV`, where the bad law breaks P1). -/
theorem p1_equalRights_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ EqualRights.PremiseAmong C (C.Alike l) :=
  ⟨_, Joint.V3.contractV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.equal_rights⟩

/-- **P3 with a different holder** (`Derived.p3_checks`): a justified law and the premise of checks hold together in
the first joint model (`Joint.contract`). There the premise is met because every feasible law is already checked
(`Joint.checkPremiseH_iff_of_triage`): the hypotheses hold, but P3's conclusion has no bite in this model; the form with
common control (`p3_checksC_nonvacuous`) has a model with bite. -/
theorem p3_checks_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Checks.CheckPremiseH C I.holder :=
  ⟨_, Joint.contract, Joint.inst, true, Joint.justified_true, Joint.checkPremiseH⟩

/-- **P4, subsidiarity** (`Derived.p4_subsidiarity`): a justified law and premises R, H and U hold together in the joint
model with bite (`Joint.V3.contractV`). -/
theorem p4_subsidiarity_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧
      Subsidiarity.Reassign C I.move I.can ∧ Subsidiarity.DevolutionC C I.move I.can ∧
      Subsidiarity.UnableC C I.move I.can :=
  ⟨_, Joint.V3.contractV, Joint.V3.instV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.reassign,
    Joint.V3.premisesV3.devolution, Joint.V3.premisesV3.unable⟩

/-- **P5, the weak form** (`Derived.p5_weak`): its only hypothesis, a justified law, holds in the joint model. -/
theorem p5_weak_nonvacuous : ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l :=
  ⟨_, Joint.V3.contractV, Joint.V3.lStar, Joint.V3.justified_star⟩

/-- **P5 in a triage among equals** (`Derived.p5_triage`): a justified law and the global triage hold together in the
first joint model (`Joint.contract`, where the bad law makes a being suffer). -/
theorem p5_triage_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ Suffering.Triage C :=
  ⟨_, Joint.contract, true, Joint.justified_true, Joint.triage⟩

/-- **P5 for maximin choosers** (`Derived.p5_maximin`): in the first joint model (`Joint.contract`) the good law keeps
the worst-off position as high as any feasible law, whoever suffers more is worse off, every feasible law has a
worst-off position, and suffering does not depend on the state. -/
theorem p5_maximin_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), Suffering.MaxFloor C l ∧ Suffering.SufferingFirst C ∧
      Suffering.FloorAttained C ∧ Suffering.Stateless C := by
  refine ⟨_, Joint.contract, true, ⟨Set.mem_univ _, fun l' _ m hm s c => (hm s c).trans (Joint.le_true l' s c)⟩,
    Joint.triage.suffering_first, fun l _ => ⟨0, 0, fun s' c => ?_⟩, Joint.triage.stateless⟩
  show 1 - Joint.sufferingJ l 0 ≤ 1 - Joint.sufferingJ l c
  unfold Joint.sufferingJ
  split_ifs <;> simp_all

/-- **E4 for good** (`Derived.e4_environment`): a justified law, one Earth, the present environment, the margin and a
feasible law at the sustainable welfare hold together in the first joint model (`Joint.contract`). -/
theorem e4_environment_nonvacuous :
    ∃ (W : World) (C : Contract W) (l lS : C.Law) (e0 t a c ρ : ℝ), C.Justified l ∧ Environment.OneEarth C ∧
      PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧ lS ∈ C.feasible ∧ C.Floor t lS :=
  ⟨_, Joint.contract, true, true, 1, 1, 1, 1, 1, Joint.justified_true, Joint.oneEarth, Joint.presentEnv,
    Joint.mattersEnough, Set.mem_univ _, fun s b => (Joint.welfare_true s b).ge⟩

/-- **P3 with common control** (`Derived.p3_checksC`): a justified law and the premise of checks read with common
control hold together in the joint model with bite (`Joint.V3.contractV`: a law without the check is feasible and
rejected). -/
theorem p3_checksC_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Checks.CheckPremiseC C I.holder I.toControl :=
  ⟨_, Joint.V3.contractV, Joint.V3.instV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.checks⟩

/-! ## The cascade and the order of decision -/

/-- **The cascade leaves a choice** (`Derived.cascade_nonempty`): finitely many feasible laws, at least one, in the
model of `Lex.Model` (two laws, `Model.contract`). -/
theorem cascade_nonempty_nonvacuous :
    ∃ (W : World) (C : Contract W), C.feasible.Finite ∧ C.feasible.Nonempty :=
  ⟨_, Model.contract, Set.toFinite _, ⟨true, Set.mem_univ _⟩⟩

/-- **A freest justified law exists** (`Derived.freestJustified_exists`): finitely many laws and a justified one, in
`Model.contract`. -/
theorem freestJustified_exists_nonvacuous :
    ∃ (W : World) (C : Contract W), Finite C.Law ∧ ∃ l, C.Justified l :=
  ⟨_, Model.contract, inferInstance, true, Model.good_law_justified⟩

/-- **The order of decision** (`Derived.order_of_decision`): finitely many feasible laws, at least one, in
`Model.contract` (where the order admits exactly the good law, `Model.order_eq`). -/
theorem order_of_decision_nonvacuous :
    ∃ (W : World) (C : Contract W), C.feasible.Finite ∧ C.feasible.Nonempty :=
  cascade_nonempty_nonvacuous

/-- **The six steps of the cascade** (`Derived.cascade_six_steps`): a law that steps 0–4 admit, in `Model.contract`
(the good law, `Model.cascade_eq`). -/
theorem cascade_six_steps_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ) (S : Set C.Law) (l : C.Law),
      l ∈ Contract.stepFloor C I t S := by
  refine ⟨_, Model.contract, Model.inst, 1, {l | Model.contract.Justified l}, true, ?_⟩
  have h : true ∈ Model.contract.Cascade Model.inst 1 := by rw [Model.cascade_eq]; rfl
  exact h

/-- **Step 5 picks the Condorcet winner** (`Derived.decision_eq_of_winner`): in `Model.contract` the good law is in
the order, and it beats every other law of the order (there is none: `Model.order_eq`). -/
theorem decision_eq_of_winner_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
      (E : Finset W.Being) (l : C.Law), l ∈ Contract.Order C I t bySurrender irreversible ∧
      ∀ l' ∈ Contract.Order C I t bySurrender irreversible, l' ≠ l →
        0 < Contract.margin C (Contract.electorate C task j E) l l' := by
  refine ⟨_, Model.contract, Model.inst, 1, fun _ _ _ => False, fun _ _ _ => False, (), 0, ∅, true, ?_, ?_⟩
  · rw [Model.order_eq]; rfl
  · intro l' hl' hne
    rw [Model.order_eq] at hl'
    exact absurd hl' hne

/-- **Bad actors are never a minority of two** (`Derived.badMinority_not_two`): an impossibility theorem, whose
hypotheses can never hold together (its conclusion is `False`). It is not vacuous in the other sense: each half of its
hypotheses holds on its own. Bad actors are a minority in the joint model (`Joint.V3.badMinority`), and a world has
exactly two actors (`Worlds.humans 2`). -/
theorem badMinority_not_two_nonvacuous :
    (∃ (W : World) (C : Contract W), BadMinority C) ∧
      ∃ (W : World) (a b : W.Being), W.actor a ∧ W.actor b ∧ ∀ x, W.actor x → x = a ∨ x = b :=
  ⟨⟨_, Joint.V3.contractV, Joint.V3.badMinority⟩, ⟨Worlds.humans 2, 0, 1, trivial, trivial, fun x _ => by
    fin_cases x <;> simp⟩⟩

/-- **One transfers premise** (`Derived.transfers_unify`): transfers among all the beings, with a state, in model R of
`Lex.BasicIncome` (`BasicIncome.Models.r_results`). -/
theorem transfers_unify_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being), C.Transfers G ∧ Nonempty C.State :=
  ⟨_, BasicIncome.Models.cR, Finset.univ, BasicIncome.Models.r_results.1, inferInstance⟩

/-! ## Votes and social choice -/

/-- **The veil's majority** (`Derived.const_veil_majority`): a majority rule by chance among two beings of the joint
model, a nonnegative weight on every roll of voters, and a chooser. -/
theorem const_veil_majority_nonvacuous :
    ∃ (E : Finset ℕ) (g : Majority.Decision E) (μ : Finset E → ℝ) (φ : ℝ → ℝ),
      Majority.IsMajority (fun b : E => Joint.contract.chance b.1) g ∧ (∀ S, 0 ≤ μ S) ∧ Chooser φ := by
  refine ⟨{0, 1}, fun S => decide (∑ v ∈ Sᶜ, Joint.contract.chance v.1 <
    ∑ v ∈ S, Joint.contract.chance v.1), fun _ => 0, id, fun S => ⟨fun h => by simpa using h, fun h => ?_⟩,
    fun _ => le_rfl, chooser_id⟩
  simpa using h.le

/-- The dictatorship of one voter: society ranks as that voter does (ties only between equals). -/
def dictatorSWF {ι α : Type*} (d : ι) : Arrow.SWF ι α where
  R P a b := a = b ∨ (P d).rel a b
  total P a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · rcases (P d).total h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  trans P {a b c} h1 h2 := by
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ((P d).trans h1 h2)

/-- **Arrow's theorem** (`Derived.const_arrow`): three alternatives and a rule that is weakly Pareto and independent of
irrelevant alternatives, here the dictatorship of the one voter (so the conclusion holds of it, as it must). -/
theorem const_arrow_nonvacuous :
    ∃ (ι α : Type) (_ : Fintype ι) (F : Arrow.SWF ι α), (∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
      F.WeakPareto ∧ F.IIA :=
  ⟨Unit, Fin 3, inferInstance, dictatorSWF (), ⟨0, 1, 2, by decide, by decide, by decide⟩,
    fun P a b h hba => by
      rcases hba with rfl | hba
      · exact (P ()).irrefl _ (h ())
      · exact (P ()).asymm (h ()) hba,
    fun P P' a b h => by
      show a = b ∨ (P ()).rel a b ↔ a = b ∨ (P' ()).rel a b
      rw [(h ()).1]⟩

/-- A voter whose favourite on the line is `0`: nearer is better. -/
def natUp : Arrow.Pref ℕ := Arrow.Pref.ofEmb (Function.Embedding.refl ℕ)

/-- **Black's theorem** (`Derived.const_black`): one voter (an odd number) with a single-peaked preference on the
line. -/
theorem const_black_nonvacuous :
    ∃ (ι : Type) (_ : Fintype ι) (P : Arrow.Profile ι ℕ) (pk : ι → ℕ),
      (∀ i, Arrow.SinglePeaked (P i) (pk i)) ∧ Odd (Fintype.card ι) :=
  ⟨Unit, inferInstance, fun _ => natUp, fun _ => 0,
    fun _ => ⟨fun x y hyx hx => by simp only at hx; omega, fun x y hxy _ => hxy⟩, by decide⟩

/-- Every strict preference over a finite set has a favourite. -/
theorem exists_first {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : ∃ t, p.First t := by
  have : IsTrans α p.rel := ⟨fun _ _ _ h1 h2 => p.trans h1 h2⟩
  have : Std.Irrefl p.rel := ⟨p.irrefl⟩
  obtain ⟨t, -, ht⟩ := (Finite.wellFounded_of_trans_of_irrefl p.rel).has_min Set.univ ⟨Classical.arbitrary α,
    trivial⟩
  exact ⟨t, fun x hx => ((p.total (Ne.symm hx)).resolve_right fun h => ht x trivial h)⟩

/-- The favourite of a strict preference over a finite set. -/
noncomputable def topOf {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : α :=
  Classical.choose (exists_first p)

theorem topOf_first {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : p.First (topOf p) :=
  Classical.choose_spec (exists_first p)

theorem first_unique {α : Type*} {p : Arrow.Pref α} {a b : α} (ha : p.First a) (hb : p.First b) : a = b := by
  by_contra h
  exact p.asymm (ha b (Ne.symm h)) (hb a h)

/-- **The Gibbard–Satterthwaite theorem** (`Derived.const_gibbard_satterthwaite`): three alternatives and a choice rule
that is onto and strategy-proof, here the favourite of the one voter. -/
theorem const_gibbard_satterthwaite_nonvacuous :
    ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : Arrow.SCF ι α),
      (∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ Arrow.Onto f ∧ Arrow.StrategyProof f := by
  refine ⟨Unit, Fin 3, inferInstance, inferInstance, fun P => topOf (P ()),
    ⟨0, 1, 2, by decide, by decide, by decide⟩, fun a => ?_, fun P i q h => ?_⟩
  · refine ⟨fun _ => (Arrow.Pref.base (Fin 3)).toFirst a, first_unique (topOf_first _) ?_⟩
    exact Arrow.Pref.toFirst_first _ a
  · cases i
    change (P ()).rel (topOf (Function.update P () q ())) (topOf (P ())) at h
    have ht := topOf_first (P ())
    by_cases hx : topOf ((Function.update P () q) ()) = topOf (P ())
    · rw [hx] at h; exact (P ()).irrefl _ h
    · exact (P ()).asymm (ht _ hx) h

/-- **Arrow's theorem with weights** (`Derived.const_weighted_impossibility`): Arrow's theorem for two voters and three
alternatives, nonnegative weights, and no lineage with more than half the standing (two voters of weight 1, each its
own lineage). -/
theorem const_weighted_impossibility_nonvacuous :
    ∃ (w : Fin 2 → ℝ) (ℓ : Fin 2 → Fin 2), WeightedVoting.ArrowHolds (Fin 2) (Fin 3) ∧
      (∀ i, 0 ≤ w i) ∧ WeightedVoting.NoLineageMajority w ℓ := by
  refine ⟨fun _ => 1, id, WeightedVoting.arrowHolds ⟨0, 1, 2, by decide, by decide, by decide⟩,
    fun _ => zero_le_one, fun L => ?_⟩
  fin_cases L <;> norm_num [WeightedVoting.standing, WeightedVoting.total, Finset.sum_filter, Fin.sum_univ_two] <;> decide

/-- A single-peaked voter on the line in the weighted module's terms. -/
def natUpW : WeightedVoting.Pref ℕ := WeightedVoting.Pref.ofEmb (Function.Embedding.refl ℕ)

/-- **Weighted majority is transitive on single-peaked profiles** (`Derived.const_weighted_single_peaked`): one voter
of weight 1, single-peaked at `0`; it beats `1` with `0` and `2` with `1`. -/
theorem const_weighted_single_peaked_nonvacuous :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (P : WeightedVoting.Profile ι ℕ) (pk : ι → ℕ) (a b c : ℕ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, WeightedVoting.SinglePeaked (P i) (pk i)) ∧ WeightedVoting.WMaj w P a b ∧
        WeightedVoting.WMaj w P b c := by
  classical
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => natUpW, fun _ => 0, 0, 1, 2, fun _ => zero_le_one,
    fun _ => ⟨fun x y hyx hx => by simp only at hx; omega, fun x y hxy _ => hxy⟩, ?_, ?_⟩ <;>
  simp [WeightedVoting.WMaj, WeightedVoting.wfor, natUpW, WeightedVoting.Pref.ofEmb]

/-- **Black's theorem with weights** (`Derived.const_weighted_black`): one voter of weight 1 (generic weights), a
single-peaked preference. -/
theorem const_weighted_black_nonvacuous :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (P : WeightedVoting.Profile ι ℕ) (pk : ι → ℕ),
      (∀ i, 0 ≤ w i) ∧ WeightedVoting.Generic w ∧ Nonempty ι ∧
        ∀ i, WeightedVoting.SinglePeaked (P i) (pk i) := by
  classical
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => natUpW, fun _ => 0, fun _ => zero_le_one, fun S => ?_,
    ⟨()⟩, fun _ => ⟨fun x y hyx hx => by simp only at hx; omega, fun x y hxy _ => hxy⟩⟩
  rcases Finset.eq_empty_or_nonempty S with rfl | hS
  · simp [WeightedVoting.standing, WeightedVoting.total]
  · have : S = Finset.univ := Finset.eq_univ_of_forall fun x => by
      obtain ⟨y, hy⟩ := hS; cases x; cases y; exact hy
    subst this
    simp [WeightedVoting.standing, WeightedVoting.total]

/-- **The optimal quota** (`Derived.const_optimal_quota`): two states, one with no voter in favour and one with one,
each of chance 1; costs `a = b = 1`; the quota 1. -/
theorem const_optimal_quota_nonvacuous :
    ∃ (σ : Type) (S : Finset σ) (pr : σ → ℝ) (cnt : σ → ℕ) (n : ℕ) (a b : ℝ) (q : ℕ),
      (∀ s ∈ S, 0 ≤ pr s) ∧ (∀ s ∈ S, cnt s ≤ n) ∧ 0 ≤ a + b ∧
        (∀ k ≤ n, 0 < Supermajority.mass S pr cnt k) ∧ q ≤ n + 1 := by
  refine ⟨Fin 2, Finset.univ, fun _ => 1, fun i => i.val, 1, 1, 1, 1, fun _ _ => zero_le_one,
    fun s _ => by have := s.isLt; simp only; omega, by norm_num, fun k hk => ?_, by norm_num⟩
  interval_cases k <;> norm_num [Supermajority.mass, Finset.sum_filter, Fin.sum_univ_two] <;> decide

/-- **Entrenchment by unanimity** (`Derived.const_entrenchment`): in the five-voter model of `Lex.Supermajority`
(wrongful passage 1, wrongful rejection 0 to others, `a = 5`, `b = 1`) every hypothesis holds, with unanimity justified
(`Supermajority.Models.entrenchment_model`). -/
theorem const_entrenchment_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : Supermajority.QuotaVote C) (q : ℕ), Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b ≤ Q.a ∧
      ((Q.n : ℝ) - 1) * Q.b < Q.a ∧ 0 < Q.n ∧ Q.AllSplits ∧ (∀ q, Q.law q ∈ C.feasible) ∧
        C.Justified (Q.law q) :=
  ⟨_, _, Supermajority.Models.vote 5 1 0 0, 5, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    Supermajority.Models.vote_allSplits _ _ _ _, fun _ => Set.mem_univ _,
    (Supermajority.Models.entrenchment_model 5).2 rfl⟩

/-- **The weighted band** (`Derived.const_weighted_band`): every hypothesis holds in the weighted vote model of
`Lex.WeightedSupermajority` with `a = 3`, `b = 1` (`WeightedSupermajority.Models.tie_model`). -/
theorem const_weighted_band_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : WeightedSupermajority.WVote C), Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b < Q.a ∧
      0 < Q.tot ∧ (∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') ∧ ∀ θ, Q.law θ ∈ C.feasible :=
  ⟨_, _, WeightedSupermajority.Models.vote 3 1 0 0, rfl, by norm_num, by norm_num,
    WeightedSupermajority.Models.vote_tot_pos _ _ _ _, WeightedSupermajority.Models.vote_only _ _ _ _,
    WeightedSupermajority.Models.vote_feas _ _ _ _⟩

/-- **Weighted entrenchment** (`Derived.const_weighted_entrenchment`): in the same model the smallest dissent is `1/2`,
and a state with standing `3/2` in favour of the total `2` leaves exactly that dissent. -/
theorem const_weighted_entrenchment_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : WeightedSupermajority.WVote C) (w₀ : ℝ) (s₁ : C.State),
      Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b < Q.a ∧ 0 < w₀ ∧ Q.MinDissent w₀ ∧ Q.fv s₁ + w₀ = Q.tot ∧
        (∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') ∧ ∀ θ, Q.law θ ∈ C.feasible :=
  ⟨_, _, WeightedSupermajority.Models.vote 3 1 0 0, 1 / 2, (3, 0), rfl, by norm_num, by norm_num, by norm_num,
    WeightedSupermajority.Models.vote_minDissent _ _ _ _,
    by rw [WeightedSupermajority.Models.vote_fv, WeightedSupermajority.Models.vote_tot,
      WeightedSupermajority.Models.fvM_3]; norm_num,
    WeightedSupermajority.Models.vote_only _ _ _ _, WeightedSupermajority.Models.vote_feas _ _ _ _⟩

/-- **Term limits** (`Derived.const_term_limits`): its one hypothesis, `m + 1 < N`, holds for `m = 0`, `N = 2`. -/
theorem const_term_limits_nonvacuous : ∃ m N : ℕ, m + 1 < N := ⟨0, 2, by norm_num⟩

/-- **Sunset clauses** (`Derived.const_sunset`): its one hypothesis, `0 < K`, holds for `K = 1`. -/
theorem const_sunset_nonvacuous : ∃ K : ℝ, 0 < K := ⟨1, one_pos⟩

/-- **Blackwell's theorem** (`Derived.const_blackwell`): the identity garbling of a one-signal experiment is
stochastic. -/
theorem const_blackwell_nonvacuous : ∃ M : Unit → Unit → ℝ, Speech.Stochastic M :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

/-- **The boundary of free speech** (`Derived.const_speech_boundary`): in the regime world of `Lex.Speech` where the
speech harms the dolphin by 2 and is worth nothing more to its speaker, the interested censor's law is justified, free
speech is feasible, the censor is interested, and the speech harms directly only the dolphin
(`Speech.Models.direct_harm_needed`). The conclusion has bite: the dolphin is the being protected. -/
theorem const_speech_boundary_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (k t : W.Being) (D : Set W.Being), C.Justified l ∧
      l' ∈ C.feasible ∧ Speech.InterestedCensor C l l' k t ∧ Speech.DirectHarmOnly C l l' t D := by
  refine ⟨_, Speech.Models.regimeM {Speech.Models.Regime.free, .censor} 0 2, .censor, .free, 1, 0, {2},
    Speech.Models.direct_harm_needed.1, Or.inl rfl, Speech.Models.direct_harm_needed.2.2, ?_⟩
  intro φ _ c hc hD
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  have h1 : c = 1 := by
    simp only [Set.mem_singleton_iff] at hD
    fin_cases c <;> simp_all
  subst h1
  show (1 : ℝ) * φ (Speech.Models.regimeW 0 2 .censor s 1) = 1 * φ (Speech.Models.regimeW 0 2 .free s 1)
  simp [Speech.Models.regimeW]

/-- **Privacy** (`Derived.const_privacy`): exposure and no direct harm to others hold together in the privacy world of
`Lex.Speech` (`Speech.Models.privacy_consistent`). -/
theorem const_privacy_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (a d : W.Being), Speech.Exposure C l l' a d ∧
      Speech.DirectHarmOnly C l l' d ∅ :=
  ⟨_, Speech.Models.privM 1 0, false, true, 1, 0, (Speech.Models.privacy_consistent one_pos).1,
    (Speech.Models.privacy_consistent one_pos).2.1⟩

/-- **One veil across borders** (`Derived.intl_one_veil`): its one hypothesis, a chooser, holds of the utilitarian. -/
theorem intl_one_veil_nonvacuous : ∃ φ : ℝ → ℝ, Chooser φ := ⟨id, chooser_id⟩

/-! ## Courts -/

/-- **Court reform** (`Derived.courts_reform`): a publicly funded reform that lowers errors from `1/2` to `1/4` with
progressive funding, in the court model of `Lex.Courts` (`Courts.RD`, as in `Courts.parts_consistent`). -/
theorem courts_reform_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive ∧ R.Lowers :=
  ⟨_, _, _, _, Courts.RD (1 / 8) (by norm_num) Set.univ,
    Courts.RD_progressive (by norm_num) (by norm_num) Set.univ,
    (Courts.RD (1 / 8) (by norm_num) Set.univ).lowers_of_rates (case := fun _ => 1)
      (Courts.RD_rates (by norm_num) Set.univ) (by norm_num) fun _ _ => zero_le_one⟩

/-- **Legal aid** (`Derived.courts_legal_aid`): its hypotheses `0 < τ < 1/4` hold for `τ = 1/8`. -/
theorem courts_legal_aid_nonvacuous : ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 4 := ⟨1 / 8, by norm_num, by norm_num⟩

/-- **The ladder of appeals** (`Derived.courts_ladder`): in the appeal model of `Lex.Courts` (layers costing `3/16`,
`Courts.LA`) every hypothesis holds with `k = 1` (as in `Courts.model_appeal_layers`). -/
theorem courts_ladder_nonvacuous :
    ∃ (W : World) (C : Contract W) (Lad : Courts.Ladder C) (k n : ℕ), Lad.Progressive ∧ StrictAnti Lad.E ∧
      Antitone (Courts.drop Lad.E) ∧ 0 < Lad.stake ∧ (∀ j < k, Lad.perRung ≤ Lad.stake * Courts.drop Lad.E j) ∧
        Lad.stake * Courts.drop Lad.E k < Lad.perRung ∧ n ≤ Lad.K := by
  have hD : (0 : ℝ) < 1 / 2 * (1 / 2) - (1 - 1 / 2) * 0 := by norm_num
  have hρ0 : (0 : ℝ) < 1 - 1 / 2 - 0 := by norm_num
  refine ⟨_, _, Courts.LA (3 / 16) (by norm_num), 1, 1, Courts.LA_progressive (by norm_num) (by norm_num),
    Courts.errAfter_strictAnti hD hρ0, Courts.drop_errAfter_antitone hD.le hρ0.le (by norm_num),
    by rw [Courts.LA_stake]; norm_num, fun j hj => ?_, ?_, by norm_num [Courts.LA]⟩
  · obtain rfl : j = 0 := by omega
    rw [Courts.LA_perRung, Courts.LA_stake,
      show (Courts.LA (3 / 16) (by norm_num)).E = Courts.errAfter (1 / 2) (1 / 2) 0 from rfl,
      Courts.drop_errAfter_zero]
    norm_num
  · rw [Courts.LA_perRung, Courts.LA_stake,
      show (Courts.LA (3 / 16) (by norm_num)).E = Courts.errAfter (1 / 2) (1 / 2) 0 from rfl,
      Courts.drop_errAfter]
    norm_num

/-! ## Civil law -/

/-- **Consent defects** (`Derived.civil_consent`): every hypothesis holds in the capacity world of `Lex.Family`
(`Family.Small.capacity_world`): a being without capacity binds itself, and in every state in which its counterparty
is bad the pair loses. -/
theorem civil_consent_nonvacuous :
    ∃ (W : World) (C : Contract W) (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV ∧ x ≠ y ∧
      C.chance x = C.chance y ∧ W.actor x ∧
      (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) ∧
      lV ∈ C.feasible := by
  refine ⟨_, Family.Small.cM, 0, 3, .enforce, .voidable, Family.Small.capacity_world.1, by decide,
    by simp [Worlds.Small.ch], by decide, ?_, Set.mem_univ _⟩
  rintro ⟨i, j⟩ hs
  fin_cases i <;> fin_cases j <;> simp_all [Family.Small.cW, Worlds.Small.bad]

/-- **The Hand rule** (`Derived.civil_hand_rule`): one level of care, no accident. -/
theorem civil_hand_rule_nonvacuous :
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (π : X → ℝ) (h : ℝ), ∀ x, 0 ≤ π x * h :=
  ⟨Unit, inferInstance, inferInstance, fun _ => 0, 0, fun _ => by norm_num⟩

/-- **The commons** (`Derived.civil_commons`): premise `Commons` holds in the commons model of `Lex.Property`
(`Property.Models.commons_premise`). -/
theorem civil_commons_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ)
      (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Property.Commons C G lo lq A c Xs d e κ :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, Property.Models.commons_premise Set.univ⟩

/-- **Takings** (`Derived.civil_takings`): premise `Takings` holds in the takings model of `Lex.Property`
(`Property.Models.takings_premise`), with equal starting positions `0`. -/
theorem civil_takings_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being)
      (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ) (w0 : ℝ),
      Property.Takings C G lk lu official target V v w ∧ ∀ b ∈ G, w b = w0 :=
  ⟨_, _, _, _, _, _, _, _, _, _, 0, Property.Models.takings_premise (fun _ => 0) 0, fun _ _ => rfl⟩

/-- **Terms by need, blind to kind** (`Derived.civil_ip_kind_blind`): in model 3 of `Lex.IP` with two works of the same
data (an individual's and an AI's, each needing protection), the policy family, transfers and a justified law hold
together, every work has a unique optimal term, and the two works are alike (`IP.Models.m3_family`,
`IP.Models.m3_exists`). -/
theorem civil_ip_kind_blind_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (base : C.State → ℝ) (wk : Fin 2 → IP.Work)
      (pol : (Fin 2 → ℝ) → C.Law) (policy : C.Law → Fin 2 → ℝ) (l : C.Law) (i j : Fin 2),
      IP.PolicyFamily C G {τ : Fin 2 → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (IP.Work.ruleTotal wk) base ∧
      C.Shareable G ∧ C.Justified l ∧ (∀ i, (wk i).UniqueOpt) ∧ i ≠ j ∧ wk i = wk j :=
  ⟨_, _, _, _, IP.Models.wk2 IP.Models.wNeed IP.Models.wNeed, _, _, _, 0, 1,
    IP.Models.m3_family IP.Models.wNeed_small IP.Models.wNeed_small,
    IP.Models.shareableT (IP.Models.g4_bounded IP.Models.wNeed_small IP.Models.wNeed_small),
    IP.Models.m3_exists IP.Models.wNeed_small IP.Models.wNeed_small IP.Models.wNeed_unique IP.Models.wNeed_unique,
    fun i => by fin_cases i <;> exact IP.Models.wNeed_unique, by decide, rfl⟩

/-- **No standing for an entity** (`Derived.civil_no_entity_standing`): a feasible law Pareto-better than another, in
the first joint model (`Joint.true_paretoBetter_false`). -/
theorem civil_no_entity_standing_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law), l ∈ C.feasible ∧ C.ParetoBetter l l' :=
  ⟨_, Joint.contract, true, false, Set.mem_univ _, Joint.true_paretoBetter_false⟩

open Classical in
/-- **Common control** (`Derived.civil_common_control`): premise B and equal aggregate power for two feasible laws, in
the model of `Lex.Corporations` (`Corporations.Models.badHands_lineage_consistent`). Degenerate: nothing the laws
change matters there, so the two laws are equally justified trivially. -/
theorem civil_common_control_nonvacuous :
    ∃ (W : World) (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
      (F : C.State → W.Being → (Domain → ℝ) → ℝ) (l l' : C.Law), Corporations.BadHands C owner H F ∧
      l ∈ C.feasible ∧ l' ∈ C.feasible ∧ l ≠ l' ∧
      ∀ s d c, Contract.ctrlPower C owner H l' s d c = Contract.ctrlPower C owner H l s d c :=
  ⟨_, _, _, _, _, true, false, Corporations.Models.badHands_lineage_consistent.1, Set.mem_univ _,
    Set.mem_univ _, by decide, fun _ _ _ => rfl⟩

/-! ## Criminal law -/

/-- **Deterrence** (`Derived.crim_deterrence`, `Derived.crim_never_convict`): convicting on the evidence of the crime
deters, the harm is the more severe loss and deterrence pays, in the deterrence model of `Lex.Criminal`
(`Criminal.deterrence_consistent`, sanction 1, harm 2). -/
theorem crim_deterrence_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Type) (D : Criminal.DeterCase C R) (r : R),
      D.Deters r ∧ D.HarmSevere ∧ D.Pays r := by
  obtain ⟨P, h1, h2, h3, -⟩ := Criminal.deterrence_consistent (fun _ => .human) (fun _ => by decide)
  exact ⟨_, _, _, _, _, h1, h2, h3⟩

/-- **Never convicting is rejected** (`Derived.crim_never_convict`): the same hypotheses as `crim_deterrence`. -/
theorem crim_never_convict_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Type) (D : Criminal.DeterCase C R) (r : R),
      D.Deters r ∧ D.HarmSevere ∧ D.Pays r :=
  crim_deterrence_nonvacuous

end Lex.Witnesses
