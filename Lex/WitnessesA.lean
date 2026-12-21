import Lex.Joint

namespace Lex.Witnesses

open Finset

theorem p1_equalRights_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ EqualRights.PremiseAmong C C.AlikeV :=
  ⟨_, Joint.V3.contractV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.equal_rights⟩

theorem p3_checks_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Checks.CheckPremiseH C I.holder :=
  ⟨_, Joint.contract, Joint.inst, Joint.gd, Joint.justified_true, Joint.checkPremiseH⟩

theorem p4_subsidiarity_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law), C.Justified l ∧
      Subsidiarity.Reassign C I.move I.can ∧ Subsidiarity.DevolutionC C I.move I.can ∧
      Subsidiarity.UnableC C I.move I.can :=
  ⟨_, Joint.V3.contractV, Joint.V3.instV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.reassign,
    Joint.V3.premisesV3.devolution, Joint.V3.premisesV3.unable⟩

theorem p5_weak_nonvacuous : ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l :=
  ⟨_, Joint.V3.contractV, Joint.V3.lStar, Joint.V3.justified_star⟩

theorem p5_triage_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), C.Justified l ∧ Suffering.Triage C :=
  ⟨_, Joint.contract, Joint.gd, Joint.justified_true, Joint.triage⟩

theorem p5_maximin_nonvacuous :
    ∃ (W : World) (C : Contract W) (l : C.Law), Suffering.MaxFloor C l ∧ Suffering.SufferingFirst C ∧
      Suffering.FloorAttained C ∧ Suffering.Stateless C ∧ Suffering.OneVictim C := by
  refine ⟨_, Joint.contract, Joint.gd, ⟨Set.mem_univ _, fun l' _ m hm s c => (hm s c).trans (Joint.le_true l' s c)⟩,
    Joint.triage.suffering_first, fun l _ => ⟨0, 0, fun s' c => ?_⟩, Joint.triage.stateless, Joint.triage.one_victim⟩
  show 1 - Joint.sufferingJ l 0 ≤ 1 - Joint.sufferingJ l c
  unfold Joint.sufferingJ
  split_ifs <;> simp_all <;> norm_num

theorem e4_environment_nonvacuous :
    ∃ (W : World) (C : Contract W) (l lS : C.Law) (e0 t a c ρ : ℝ), C.Justified l ∧ Environment.OneEarth C ∧
      PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧ lS ∈ C.feasible ∧ C.Floor t lS :=
  ⟨_, Joint.contract, Joint.gd, Joint.gd, 1, 1, 1, 1, 1, Joint.justified_true, Joint.oneEarth, Joint.presentEnv,
    Joint.mattersEnough, Set.mem_univ _, fun s b => (Joint.welfare_true s b).ge⟩

theorem p3_checksC_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law),
      C.Justified l ∧ Checks.CheckPremiseC C I.holder I.toControl :=
  ⟨_, Joint.V3.contractV, Joint.V3.instV, Joint.V3.lStar, Joint.V3.justified_star, Joint.V3.premisesV3.checks⟩

theorem cascade_nonempty_nonvacuous :
    ∃ (W : World) (C : Contract W), C.feasible.Finite ∧ C.feasible.Nonempty :=
  ⟨_, Model.contract, Set.toFinite _, ⟨true, Set.mem_univ _⟩⟩

theorem freestJustified_exists_nonvacuous :
    ∃ (W : World) (C : Contract W), Finite C.Law ∧ ∃ l, C.Justified l :=
  ⟨_, Model.contract, inferInstance, true, Model.good_law_justified⟩

theorem order_of_decision_nonvacuous :
    ∃ (W : World) (C : Contract W), C.feasible.Finite ∧ C.feasible.Nonempty :=
  cascade_nonempty_nonvacuous

theorem cascade_six_steps_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ) (S : Set C.Law) (l : C.Law),
      l ∈ Contract.stepFloor C I t S := by
  refine ⟨_, Model.contract, Model.inst, 1, {l | Model.contract.Justified l}, some true, ?_⟩
  have h : (some true : Option Bool) ∈ Model.contract.Cascade Model.inst 1 := by rw [Model.cascade_eq]; rfl
  exact h

theorem decision_eq_of_winner_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
      (E : Finset W.Being) (l : C.Law), l ∈ Contract.Order C I t bySurrender irreversible ∧
      ∀ l' ∈ Contract.Order C I t bySurrender irreversible, l' ≠ l →
        0 < Contract.margin C (Contract.electorate C task j E) l l' := by
  refine ⟨_, Model.contract, Model.inst, 1, fun _ _ _ => False, fun _ _ _ => False, (), 0, ∅, some true, ?_, ?_⟩
  · rw [Model.order_eq]; rfl
  · intro l' hl' hne
    rw [Model.order_eq] at hl'
    exact absurd hl' hne

theorem badMinority_not_two_nonvacuous :
    (∃ (W : World) (C : Contract W), BadMinority C) ∧
      ∃ (W : World) (a b : W.Being), W.actor a ∧ W.actor b ∧ ∀ x, W.actor x → x = a ∨ x = b :=
  ⟨⟨_, Joint.V3.contractV, Joint.V3.badMinority⟩, ⟨Worlds.humans 2, 0, 1, trivial, trivial, fun x _ => by
    fin_cases x <;> simp⟩⟩

theorem transfers_unify_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being), C.Transfers G ∧ Nonempty C.State :=
  ⟨_, BasicIncome.Models.cR, Finset.univ, BasicIncome.Models.r_results.1, inferInstance⟩

theorem const_veil_majority_nonvacuous :
    ∃ (E : Finset ℕ) (g : Majority.Decision E) (μ : Finset E → ℝ) (φ : ℝ → ℝ),
      Majority.IsMajority (fun b : E => Joint.contract.chance b.1) g ∧ (∀ S, 0 ≤ μ S) ∧ Chooser φ := by
  refine ⟨{0, 1}, fun S => decide (∑ v ∈ Sᶜ, Joint.contract.chance v.1 <
    ∑ v ∈ S, Joint.contract.chance v.1), fun _ => 0, id, fun S => ⟨fun h => by simpa using h, fun h => ?_⟩,
    fun _ => le_rfl, chooser_id⟩
  simpa using h.le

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

def natUp : Arrow.Pref ℕ := Arrow.Pref.ofEmb (Function.Embedding.refl ℕ)

theorem const_black_nonvacuous :
    ∃ (ι : Type) (_ : Fintype ι) (P : Arrow.Profile ι ℕ) (pk : ι → ℕ),
      (∀ i, Arrow.SinglePeaked (P i) (pk i)) ∧ Odd (Fintype.card ι) :=
  ⟨Unit, inferInstance, fun _ => natUp, fun _ => 0,
    fun _ => ⟨fun x y hyx hx => by simp only at hx; omega, fun x y hxy _ => hxy⟩, by decide⟩

theorem exists_first {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : ∃ t, p.First t := by
  have : IsTrans α p.rel := ⟨fun _ _ _ h1 h2 => p.trans h1 h2⟩
  have : Std.Irrefl p.rel := ⟨p.irrefl⟩
  obtain ⟨t, -, ht⟩ := (Finite.wellFounded_of_trans_of_irrefl p.rel).has_min Set.univ ⟨Classical.arbitrary α,
    trivial⟩
  exact ⟨t, fun x hx => ((p.total (Ne.symm hx)).resolve_right fun h => ht x trivial h)⟩

noncomputable def topOf {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : α :=
  Classical.choose (exists_first p)

theorem topOf_first {α : Type*} [Finite α] [Nonempty α] (p : Arrow.Pref α) : p.First (topOf p) :=
  Classical.choose_spec (exists_first p)

theorem first_unique {α : Type*} {p : Arrow.Pref α} {a b : α} (ha : p.First a) (hb : p.First b) : a = b := by
  by_contra h
  exact p.asymm (ha b (Ne.symm h)) (hb a h)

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

theorem const_weighted_impossibility_nonvacuous :
    ∃ (w : Fin 2 → ℝ) (ℓ : Fin 2 → Fin 2), WeightedVoting.ArrowHolds (Fin 2) (Fin 3) ∧
      (∀ i, 0 ≤ w i) ∧ WeightedVoting.NoLineageMajority w ℓ := by
  refine ⟨fun _ => 1, id, WeightedVoting.arrowHolds ⟨0, 1, 2, by decide, by decide, by decide⟩,
    fun _ => zero_le_one, fun L => ?_⟩
  fin_cases L <;> norm_num [WeightedVoting.standing, WeightedVoting.total, Finset.sum_filter, Fin.sum_univ_two] <;> decide

def natUpW : WeightedVoting.Pref ℕ := WeightedVoting.Pref.ofEmb (Function.Embedding.refl ℕ)

theorem const_weighted_single_peaked_nonvacuous :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (P : WeightedVoting.Profile ι ℕ) (pk : ι → ℕ) (a b c : ℕ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, WeightedVoting.SinglePeaked (P i) (pk i)) ∧ WeightedVoting.WMaj w P a b ∧
        WeightedVoting.WMaj w P b c := by
  classical
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => natUpW, fun _ => 0, 0, 1, 2, fun _ => zero_le_one,
    fun _ => ⟨fun x y hyx hx => by simp only at hx; omega, fun x y hxy _ => hxy⟩, ?_, ?_⟩ <;>
  simp [WeightedVoting.WMaj, WeightedVoting.wfor, natUpW, WeightedVoting.Pref.ofEmb, Lex.Arrow.Pref.ofEmb]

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

theorem const_optimal_quota_nonvacuous :
    ∃ (σ : Type) (S : Finset σ) (pr : σ → ℝ) (cnt : σ → ℕ) (n : ℕ) (a b : ℝ) (q : ℕ),
      (∀ s ∈ S, 0 ≤ pr s) ∧ (∀ s ∈ S, cnt s ≤ n) ∧ 0 ≤ a + b ∧
        (∀ k ≤ n, 0 < Supermajority.mass S pr cnt k) ∧ q ≤ n + 1 := by
  refine ⟨Fin 2, Finset.univ, fun _ => 1, fun i => i.val, 1, 1, 1, 1, fun _ _ => zero_le_one,
    fun s _ => by have := s.isLt; simp only; omega, by norm_num, fun k hk => ?_, by norm_num⟩
  interval_cases k <;> norm_num [Supermajority.mass, Finset.sum_filter, Fin.sum_univ_two] <;> decide

theorem const_entrenchment_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : Supermajority.QuotaVote C) (q : ℕ), Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b ≤ Q.a ∧
      ((Q.n : ℝ) - 1) * Q.b < Q.a ∧ 0 < Q.n ∧ Q.AllSplits ∧ (∀ q, Q.law q ∈ C.feasible) ∧
        C.Justified (Q.law q) :=
  ⟨_, _, Supermajority.Models.vote 5 1 0 0, 5, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    Supermajority.Models.vote_allSplits _ _ _ _, fun _ => Set.mem_univ _,
    (Supermajority.Models.entrenchment_model 5).2 rfl⟩

theorem const_weighted_band_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : WeightedSupermajority.WVote C), Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b < Q.a ∧
      0 < Q.tot ∧ (∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') ∧ ∀ θ, Q.law θ ∈ C.feasible :=
  ⟨_, _, WeightedSupermajority.Models.vote 3 1 0 0, rfl, by norm_num, by norm_num,
    WeightedSupermajority.Models.vote_tot_pos _ _ _ _, WeightedSupermajority.Models.vote_only _ _ _ _,
    WeightedSupermajority.Models.vote_feas _ _ _ _⟩

theorem const_weighted_entrenchment_nonvacuous :
    ∃ (W : World) (C : Contract W) (Q : WeightedSupermajority.WVote C) (w₀ : ℝ) (s₁ : C.State),
      Q.F₁ = Q.F₂ ∧ 0 < Q.b ∧ Q.b < Q.a ∧ 0 < w₀ ∧ Q.MinDissent w₀ ∧ Q.fv s₁ + w₀ = Q.tot ∧
        (∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') ∧ ∀ θ, Q.law θ ∈ C.feasible :=
  ⟨_, _, WeightedSupermajority.Models.vote 3 1 0 0, 1 / 2, (3, 0), rfl, by norm_num, by norm_num, by norm_num,
    WeightedSupermajority.Models.vote_minDissent _ _ _ _,
    by rw [WeightedSupermajority.Models.vote_fv, WeightedSupermajority.Models.vote_tot,
      WeightedSupermajority.Models.fvM_3]; norm_num,
    WeightedSupermajority.Models.vote_only _ _ _ _, WeightedSupermajority.Models.vote_feas _ _ _ _⟩

theorem const_term_limits_nonvacuous : ∃ m N : ℕ, m + 1 < N := ⟨0, 2, by norm_num⟩

theorem const_sunset_nonvacuous : ∃ K : ℝ, 0 < K := ⟨1, one_pos⟩

theorem const_blackwell_nonvacuous : ∃ M : Unit → Unit → ℝ, Speech.Stochastic M :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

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

theorem const_privacy_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (a d : W.Being), Speech.Exposure C l l' a d ∧
      Speech.DirectHarmOnly C l l' d ∅ :=
  ⟨_, Speech.Models.privM 1 0, false, true, 1, 0, (Speech.Models.privacy_consistent one_pos).1,
    (Speech.Models.privacy_consistent one_pos).2.1⟩

theorem intl_one_veil_nonvacuous : ∃ φ : ℝ → ℝ, Chooser φ := ⟨id, chooser_id⟩

theorem courts_reform_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive ∧ R.Lowers :=
  ⟨_, _, _, _, Courts.RD (1 / 8) (by norm_num) Set.univ,
    Courts.RD_progressive (by norm_num) (by norm_num) Set.univ,
    (Courts.RD (1 / 8) (by norm_num) Set.univ).lowers_of_rates (case := fun _ => 1)
      (Courts.RD_rates (by norm_num) Set.univ) (by norm_num) fun _ _ => zero_le_one⟩

theorem courts_legal_aid_nonvacuous : ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 4 := ⟨1 / 8, by norm_num, by norm_num⟩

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

theorem civil_consent_nonvacuous :
    ∃ (W : World) (C : Contract W) (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV ∧ x ≠ y ∧
      C.chance x = C.chance y ∧ W.actor x ∧
      (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) ∧
      lV ∈ C.feasible := by
  refine ⟨_, Family.Small.cM, 0, 3, .enforce, .voidable, Family.Small.capacity_world.1, by decide,
    by simp [Worlds.Small.ch], by decide, ?_, Set.mem_univ _⟩
  rintro ⟨i, j⟩ hs
  fin_cases i <;> fin_cases j <;> simp_all [Family.Small.cW, Worlds.Small.bad]

theorem civil_hand_rule_nonvacuous :
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (π : X → ℝ) (h : ℝ), ∀ x, 0 ≤ π x * h :=
  ⟨Unit, inferInstance, inferInstance, fun _ => 0, 0, fun _ => by norm_num⟩

theorem civil_commons_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ)
      (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Property.Commons C G lo lq A c Xs d e κ :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, Property.Models.commons_premise Set.univ⟩

theorem civil_takings_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being)
      (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ) (w0 : ℝ),
      Property.Takings C G lk lu official target V v w ∧ ∀ b ∈ G, w b = w0 :=
  ⟨_, _, _, _, _, _, _, _, _, _, 0, Property.Models.takings_premise (fun _ => 0) 0, fun _ _ => rfl⟩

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

theorem civil_no_entity_standing_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law), l ∈ C.feasible ∧ C.ParetoBetter l l' :=
  ⟨_, Joint.contract, Joint.gd, Joint.bd, Set.mem_univ _, Joint.true_paretoBetter_false⟩

open Classical in

theorem civil_common_control_nonvacuous :
    ∃ (W : World) (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
      (F : C.State → W.Being → (Domain → ℝ) → ℝ) (l l' : C.Law), Corporations.BadHands C owner H F ∧
      l ∈ C.feasible ∧ l' ∈ C.feasible ∧ l ≠ l' ∧
      ∀ s d c, Contract.ctrlPower C owner H l' s d c = Contract.ctrlPower C owner H l s d c :=
  ⟨_, _, _, _, _, true, false, Corporations.Models.badHands_lineage_consistent.1, Set.mem_univ _,
    Set.mem_univ _, by decide, fun _ _ _ => rfl⟩

theorem crim_deterrence_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Type) (D : Criminal.DeterCase C R) (r : R),
      D.Deters r ∧ D.HarmSevere ∧ D.Pays r := by
  obtain ⟨P, h1, h2, h3, -⟩ := Criminal.deterrence_consistent (fun _ => .human) (fun _ => by decide)
  exact ⟨_, _, _, _, _, h1, h2, h3⟩

theorem crim_never_convict_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Type) (D : Criminal.DeterCase C R) (r : R),
      D.Deters r ∧ D.HarmSevere ∧ D.Pays r :=
  crim_deterrence_nonvacuous

end Lex.Witnesses
