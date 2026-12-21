import Lex.TortureSanction
import Lex.CascadeOrder
import Lex.HybridRisk
import Lex.Joint
import Lex.PremiseUT
import Lex.Unverifiable

open Finset Filter

namespace Lex.TRulesCut

open Contract

section JointV9

open Joint.V3 Joint.V4

theorem star_mem_orderL9 : lStar ∈ contractV.OrderL instV 2 (contractV.TRulesV9 permitsV) := by
  have hP := Derived.justified_principlesV3 instV justified_star premisesV3
  exact Contract.mem_orderL_tRulesV9 justified_star (by simp [permitsV, lStar]) star_veiled
    (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl) hP.checks_and_balances hP.equal_rights floor_star

theorem torture_binds9 :
    (∃ l ∈ contractV.feasible, permitsV l) ∧
      ∀ l ∈ contractV.OrderL instV 2 (contractV.TRulesV9 permitsV), ¬ permitsV l :=
  ⟨⟨lNoCheck, Set.mem_univ _, rfl⟩, fun _ hl =>
    Contract.orderL_tRulesV9_mem hl ⟨lStar, Set.mem_univ _, by simp [permitsV, lStar]⟩⟩

theorem bad_not_in_orderL9 : lBad ∉ contractV.OrderL instV 2 (contractV.TRulesV9 permitsV) :=
  Contract.not_mem_orderL_tRulesV9_of_superior (Set.mem_univ _) (by simp [permitsV, lStar])
    (superior_of_paretoBetter star_paretoBetter_bad)

theorem measure_on_paretoBetter (r ch li su : Bool) (lv : Fin 2) :
    contractV.ParetoBetter (⟨r, true, ch, lv, li, su⟩ : LawV) ⟨r, false, ch, lv, li, su⟩ := by
  refine ⟨fun s b => ?_, 0, (0, false), ?_⟩
  · have e : contractV.welfare (⟨r, false, ch, lv, li, su⟩ : LawV) s b =
        contractV.welfare (⟨r, true, ch, lv, li, su⟩ : LawV) s b - if b = (0, false) then 1 else 0 :=
      welfare_measure (l := (⟨r, true, ch, lv, li, su⟩ : LawV)) rfl s b
    rw [e]
    split_ifs <;> linarith
  · have e : contractV.welfare (⟨r, false, ch, lv, li, su⟩ : LawV) 0 (0, false) =
        contractV.welfare (⟨r, true, ch, lv, li, su⟩ : LawV) 0 (0, false) - if ((0, false) : ℕ × Bool) = (0, false)
          then 1 else 0 :=
      welfare_measure (l := (⟨r, true, ch, lv, li, su⟩ : LawV)) rfl 0 (0, false)
    rw [e]
    simp

theorem kill_excluded9 :
    (∃ l ∈ contractV.feasible, Joint.V5.killsV l) ∧
      ∀ l ∈ contractV.OrderL instV 2 (contractV.TRulesV9 permitsV), ¬ Joint.V5.killsV l := by
  refine ⟨⟨{lStar with measure := false}, Set.mem_univ _, rfl⟩, fun l hl hk => ?_⟩
  by_cases hp : permitsV l
  · exact Contract.orderL_tRulesV9_mem hl ⟨lStar, Set.mem_univ _, by simp [permitsV, lStar]⟩ hp
  · obtain ⟨r, m, ch, lv, li, su⟩ := l
    simp only [Joint.V5.killsV] at hk
    subst hk
    exact Contract.not_mem_orderL_tRulesV9_of_superior (C := contractV) (l' := (⟨r, true, ch, lv, li, su⟩ : LawV))
      (Set.mem_univ _)
      (by simpa [permitsV] using hp) (superior_of_paretoBetter (measure_on_paretoBetter r ch li su lv)) hl

end JointV9

section DT

variable {W : World} {C : Contract W}

structure DT (C : Contract W) (permits : C.Law → Prop) : Prop where
  reversible : ∀ lT ∈ C.feasible, permits lT → ∃ lR ∈ C.feasible, ¬ permits lR ∧
    ∃ R : TortureSanction.Regime C lT lR, (∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) ∧ ∃ s b, 0 < R.gain s b

variable {permits : C.Law → Prop}

theorem DT.dominated (h : DT C permits) :
    ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l := fun l hl hp => by
  obtain ⟨lR, hR, hn, R, h0, hpos⟩ := h.reversible l hl hp
  exact ⟨lR, hR, hn, R.superior_of_ds h0 hpos⟩

theorem torture_rank_idle (h : DT C permits) (I : Institutions C) (t : ℝ) :
    OrderL C I t (TRulesV9 C permits) = Cascade C I t :=
  orderL_tRulesV9_eq_cascade I t permits h.dominated

theorem torture_rank_idle_decision (h : DT C permits) (I : Institutions C) (t : ℝ) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) :
    DecisionL C I t (TRulesV9 C permits) task j E =
      filterOr C (Cascade C I t) (Unbeaten C (electorate C task j E) (Cascade C I t)) :=
  decisionL_tRulesV9_eq I t permits task j E h.dominated

theorem verdict_independent (h : DT C permits) (I : Institutions C) (t : ℝ) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) (l : C.Law) :
    (l ∈ OrderL C I t (TRulesV9 C permits) ↔ l ∈ Cascade C I t) ∧
      (l ∈ DecisionL C I t (TRulesV9 C permits) task j E ↔ l ∈ DecisionL C I t [] task j E) := by
  refine ⟨by rw [torture_rank_idle h], ?_⟩
  rw [torture_rank_idle_decision h]
  unfold DecisionL
  rw [orderL_nil]

theorem cascade_no_torture (h : DT C permits) {I : Institutions C} {t : ℝ} {l : C.Law} (hl : l ∈ Cascade C I t) :
    ¬ permits l := fun hp => by
  obtain ⟨lR, hR, -, R, h0, hpos⟩ := h.reversible l (cascade_justified hl).1 hp
  exact (cascade_justified hl).2 lR hR (R.superior_of_ds h0 hpos)

theorem rank_binds_without_derivation {I : Institutions C} {t : ℝ} {l : C.Law} (hl : l ∈ Cascade C I t)
    (hp : permits l) (hex : ∃ l' ∈ C.feasible, ¬ permits l') : OrderL C I t (TRulesV9 C permits) ≠ Cascade C I t :=
  fun he => orderL_tRulesV9_mem (he ▸ hl) hex hp

end DT

section Sure

variable {W : World} {C : Contract W} {K : Type*}

open Classical in

theorem cmean_of_sure (κ : W.Being → C.State → K) {w : C.State → W.Being → ℝ} {b : W.Being}
    (h : ∀ s s', w s b = w s' b) (s : C.State) : HybridRisk.cmean C κ w s b = w s b := by
  unfold HybridRisk.cmean
  have hpos : 0 < ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' :=
    Finset.sum_pos' (fun s' _ => (C.prob_pos s').le)
      ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, rfl⟩, C.prob_pos s⟩
  have e : ∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s' * w s' b =
      (∑ s' ∈ C.states.filter (fun s' => κ b s' = κ b s), C.prob s') * w s b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s' _ => by rw [h s' s]
  rw [e, mul_div_cancel_left₀ _ hpos.ne']

theorem valueK_eq_of_sure (κ : W.Being → C.State → K) {w : C.State → W.Being → ℝ}
    (h : ∀ s s' b, w s b = w s' b) (T : ℕ) (φ : ℝ → ℝ) :
    HybridRisk.valueK C κ T φ w = Contract.valueP C T φ w := by
  have : HybridRisk.cmean C κ w = w := by
    funext s b
    exact cmean_of_sure κ (fun s s' => h s s' b) s
  unfold HybridRisk.valueK
  rw [this]

end Sure

namespace W5

open Suffering StepOrder

noncomputable abbrev spec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = true then (if x = 0 then 0 else 2) else (if x = 1 then 2 else 3)
  suffering l _ x := if l = true then (if x = 0 then 1 else 0) else (if x = 1 then 4 else 0)
  animalChance := 1 / 2
  cap := 8
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> simp [Fin.sum_univ_three] <;> norm_num

noncomputable abbrev soc : Contract (world spec.kind) :=
  { contract spec with free := fun l c _ => l = false ∨ c ≠ .inr 0 }

noncomputable def inst : Institutions soc where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    cases l
    · exact absurd (Or.inl rfl) hx
    · obtain rfl : b = .inr 0 := by by_contra h; exact hx (Or.inr h)
      exact ⟨Or.inl rfl, fun c y h => iff_of_true (Or.inl rfl) (Or.inr fun e => h ⟨e, Subsingleton.elim _ _⟩),
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
  competent _ _ := True
  holder _ := .inl 0
  holder_actor _ := by simp [kindX]
  move l _ _ := l
  move_assigned _ t _ := t.elim
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := .inl 0
  owner_member _ := trivial

theorem welfare_sure (l : Bool) : ∀ s s' b, (contract spec).welfare l s b = (contract spec).welfare l s' b := by
  intro s s' b
  rcases b with i | x
  · simp [extX]
  · simp [extX]

theorem negS_sure (l : Bool) :
    ∀ s s' b, Contract.negS (contract spec) l s b = Contract.negS (contract spec) l s' b := by
  intro s s' b
  rcases b with i | x
  · simp [Contract.negS, extX]
  · simp [Contract.negS, extX]

theorem valueK_welfare {K : Type*} (κ : (world spec.kind).Being → (contract spec).State → K) (T : ℕ) (φ : ℝ → ℝ)
    (l : Bool) :
    HybridRisk.valueK (contract spec) κ T φ ((contract spec).welfare l) = (contract spec).value T φ l :=
  valueK_eq_of_sure κ (welfare_sure l) T φ

theorem valueK_suffering {K : Type*} (κ : (world spec.kind).Being → (contract spec).State → K) (T : ℕ)
    (φ : ℝ → ℝ) (l : Bool) :
    HybridRisk.valueK (contract spec) κ T φ (Contract.negS (contract spec) l) =
      Contract.valueP (contract spec) T φ (Contract.negS (contract spec) l) :=
  valueK_eq_of_sure κ (negS_sure l) T φ

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_three]⟩
  · exact ⟨fun x => min x (-1), chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_three]⟩
  · exact absurd rfl h

theorem J_eq : J soc = Set.univ := Set.eq_univ_of_forall justified_all

theorem conf_vSuperior : VSuperior (contract spec) true false := by
  have e : ∀ φ : ℝ → ℝ, sval spec φ true = 2 * φ (-1) + 4 * φ 0 ∧ sval spec φ false = 2 * φ (-4) + 4 * φ 0 :=
    fun φ => ⟨by simp [sval, Fin.sum_univ_three]; ring,
      by simp [sval, Fin.sum_univ_three]; ring⟩
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [(e φ).1, (e φ).2]
    have := hφ.1 (show (-4 : ℝ) ≤ -1 by norm_num)
    linarith
  · rw [(e id).1, (e id).2]
    norm_num

theorem conf_passes_veiled : VeiledProtects soc true := by
  refine Contract.veiledProtects_of_not fun l' _ hs => ?_
  cases l'
  · exact vSuperior_asymm (C := contract spec) conf_vSuperior hs
  · exact vSuperior_irrefl (C := contract spec) _ hs

theorem fines_fail_veiled : ¬ VeiledProtects soc false :=
  fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h true (Set.mem_univ _) conf_vSuperior

theorem conf_fails_weighing : ¬ WeighedFreedomStrict soc inst.competent inst.lift true := by
  refine ChoicesSettled.weighing_fails (lF := false) (b := .inr 0) (x := ()) (by simp) rfl (Set.mem_univ _) ?_
  refine Eventually.of_forall fun T => ?_
  change (contract spec).value T id true ≤ (contract spec).value T id false
  rw [Suffering.value_eq, Suffering.value_eq]
  norm_num [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_three]

theorem fines_pass_weighing : WeighedFreedomStrict soc inst.competent inst.lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem conflict : Conflict (J soc) (VeiledProtects soc) (WeighedFreedomStrict soc inst.competent inst.lift) := by
  refine ⟨⟨true, justified_all true, conf_passes_veiled⟩, ⟨false, justified_all false, fines_pass_weighing⟩, ?_⟩
  rintro ⟨l, -, hp, hw⟩
  cases l
  · exact fines_fail_veiled hp
  · exact conf_fails_weighing hw

theorem suffering_first :
    filterOr soc (filterOr soc (J soc) (VeiledProtects soc)) (WeighedFreedomStrict soc inst.competent inst.lift) =
      {true} := by
  have h1 : filterOr soc (J soc) (VeiledProtects soc) = {true} := by
    rw [J_eq]
    refine General.filterOr_eq_singleton trivial conf_passes_veiled fun l' _ hp => ?_
    cases l'
    · exact absurd hp fines_fail_veiled
    · rfl
  rw [h1]
  exact General.filterOr_singleton _ _

theorem freedom_first :
    filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift)) (VeiledProtects soc) =
      {false} := by
  have h2 : filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift) = {false} := by
    rw [J_eq]
    refine General.filterOr_eq_singleton trivial fines_pass_weighing fun l' _ hw => ?_
    cases l'
    · rfl
    · exact absurd hw conf_fails_weighing
  rw [h2]
  exact General.filterOr_singleton _ _

theorem apK_order_decides {K : Type*} (κ : (world spec.kind).Being → (contract spec).State → K) :
    (∀ T φ l, HybridRisk.valueK (contract spec) κ T φ ((contract spec).welfare l) = (contract spec).value T φ l) ∧
      (∀ T φ l, HybridRisk.valueK (contract spec) κ T φ (Contract.negS (contract spec) l) =
        Contract.valueP (contract spec) T φ (Contract.negS (contract spec) l)) ∧
      Conflict (J soc) (VeiledProtects soc) (WeighedFreedomStrict soc inst.competent inst.lift) ∧
      filterOr soc (filterOr soc (J soc) (VeiledProtects soc)) (WeighedFreedomStrict soc inst.competent inst.lift) ≠
        filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift))
          (VeiledProtects soc) := by
  refine ⟨fun T φ l => valueK_welfare κ T φ l, fun T φ l => valueK_suffering κ T φ l, conflict, ?_⟩
  rw [suffering_first, freedom_first]
  intro h
  have : (true : Bool) ∈ ({false} : Set Bool) := h ▸ Set.mem_singleton true
  simp at this

end W5

section Lexical

open StepOrder StepOrder.W4

theorem lexical_cautious_is_suffering_first :
    UtilEnd soc (Cautious soc (J soc)) =
      filterOr soc (filterOr soc (J soc) (VeiledProtects soc)) (WeighedFreedomStrict soc inst.competent inst.lift) := by
  rw [cautious_first]
  have h1 : filterOr soc (J soc) (VeiledProtects soc) = {true} := by
    rw [J_eq]
    refine General.filterOr_eq_singleton trivial conf_passes_veiled fun l' _ hp => ?_
    cases l'
    · exact absurd hp fines_fail_veiled
    · rfl
  rw [h1, General.filterOr_singleton]

theorem lexical_util_is_freedom_first :
    Cautious soc (UtilEnd soc (J soc)) =
      filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift)) (VeiledProtects soc) := by
  rw [util_first, freedom_first]

theorem lexical_orders_both_justified :
    (∀ l ∈ UtilEnd soc (Cautious soc (J soc)), soc.Justified l) ∧
      (∀ l ∈ Cautious soc (UtilEnd soc (J soc)), soc.Justified l) ∧
      UtilEnd soc (Cautious soc (J soc)) ≠ Cautious soc (UtilEnd soc (J soc)) := by
  refine ⟨fun l _ => justified_all l, fun l _ => justified_all l, ?_⟩
  rw [cautious_first, util_first]
  intro h
  have : (true : Bool) ∈ ({false} : Set Bool) := h ▸ Set.mem_singleton true
  simp at this

end Lexical

section V10

section JointV10

open Joint.V3 Joint.V4

theorem joint_dominated :
    ∀ l ∈ contractV.feasible, permitsV l → ∃ l' ∈ contractV.feasible, ¬ permitsV l' ∧ contractV.Superior l' l :=
  fun l _ hp => ⟨{l with check := true}, Set.mem_univ _, by simp [permitsV],
    (remedyV l hp).superior (progressive l hp) (worth l hp)⟩

theorem joint_unchanged10 :
    contractV.OrderL instV 2 (contractV.TRulesV9 permitsV) = contractV.OrderL instV 2 (contractV.TRules permitsV) :=
  Contract.orderL_tRulesV9_eq_tRules instV 2 permitsV joint_dominated

theorem joint_verdicts10 :
    lStar ∈ contractV.OrderL instV 2 (contractV.TRules permitsV) ∧
      (∀ l ∈ contractV.OrderL instV 2 (contractV.TRules permitsV), ¬ permitsV l) ∧
      lBad ∉ contractV.OrderL instV 2 (contractV.TRules permitsV) ∧
      ∀ l ∈ contractV.OrderL instV 2 (contractV.TRules permitsV), ¬ Joint.V5.killsV l := by
  rw [← joint_unchanged10]
  exact ⟨star_mem_orderL9, torture_binds9.2, bad_not_in_orderL9, kill_excluded9.2⟩

end JointV10

section Derivation

variable {W : World} {C : Contract W} {permits : C.Law → Prop}

theorem dt_no_torture10 (h : DT C permits) {I : Institutions C} {t : ℝ} {l : C.Law}
    (hl : l ∈ OrderL C I t (TRules C permits)) : ¬ permits l :=
  orderL_tRules_no_torture (fun l hl hp => let ⟨l', h', _, hs⟩ := h.dominated l hl hp; ⟨l', h', hs⟩) hl

theorem dt_v9_eq_v10 (h : DT C permits) (I : Institutions C) (t : ℝ) :
    OrderL C I t (TRulesV9 C permits) = OrderL C I t (TRules C permits) :=
  orderL_tRulesV9_eq_tRules I t permits h.dominated

theorem ut_no_torture10
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ PremiseUT.Unreliable ⟨W, C, l, l'⟩)
    {I : Institutions C} {t : ℝ} {l : C.Law} (hl : l ∈ OrderL C I t (TRules C permits)) : ¬ permits l :=
  orderL_tRules_no_torture (fun l hl hp => let ⟨l', h', _, hu⟩ := h l hl hp; ⟨l', h', hu.superior⟩) hl

theorem ut_v9_eq_v10
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ PremiseUT.Unreliable ⟨W, C, l, l'⟩)
    (I : Institutions C) (t : ℝ) :
    OrderL C I t (TRulesV9 C permits) = OrderL C I t (TRules C permits) :=
  orderL_tRulesV9_eq_tRules I t permits fun l hl hp => let ⟨l', h', hn, hu⟩ := h l hl hp; ⟨l', h', hn, hu.superior⟩

end Derivation

theorem perm_not_in_order10 {M : RulesAbove.PairModel} (hu : PremiseUT.Unreliable M) (hB : M.lB ∈ M.C.feasible)
    (I : Institutions M.C) (t : ℝ) (permits : M.C.Law → Prop) : M.lP ∉ OrderL M.C I t (TRules M.C permits) :=
  not_mem_orderL_tRules_of_superior hB hu.superior

theorem nv_perm_not_in_order10 {M : RulesAbove.PairModel} (Ic : Unverifiable.CertInstance M)
    (hnv : 1 - Ic.e ≤ Ic.breakEven) (hB : M.lB ∈ M.C.feasible) (I : Institutions M.C) (t : ℝ)
    (permits : M.C.Law → Prop) : M.lP ∉ OrderL M.C I t (TRules M.C permits) :=
  perm_not_in_order10 (Unverifiable.unreliable_of_nv Ic hnv) hB I t permits

theorem nv_no_torture10 {W : World} {C : Contract W} {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧
      ((∃ T : RankedRules.Torture C l l', T.Unreliable) ∨
        ∃ Ic : Unverifiable.CertInstance ⟨W, C, l, l'⟩, 1 - Ic.e ≤ Ic.breakEven))
    {I : Institutions C} {t : ℝ} {l : C.Law} (hl : l ∈ OrderL C I t (TRules C permits)) : ¬ permits l :=
  ut_no_torture10 (fun l hl hp => let ⟨l', h', hn, hx⟩ := h l hl hp; ⟨l', h', hn, by
    rcases hx with hU | ⟨Ic, hI⟩
    · exact Or.inl hU
    · exact Unverifiable.unreliable_of_nv Ic hI⟩) hl

section Consent

variable {W : World} {C : Contract W} {permits : C.Law → Prop} {lP lB : C.Law}

theorem consented_admitted10 (hj : C.Justified lP) (hc : ∀ l' ∈ C.feasible, ConsentExcused C lP l')
    {I : Institutions C} {t : ℝ} (h1 : WeighedFreedomStrict C I.competent I.lift lP)
    (h2 : CheckedC C I.holder I.toControl lP) (h3 : EqualRightsAmong C (AlikeV C) lP) (h4 : Floor C t lP) :
    lP ∈ OrderL C I t (TRules C permits) :=
  mem_orderL_tRules hj (veiledProtects_of_consent hc) h1 h2 h3 h4

theorem consented_excluded9 (hp : permits lP) (hex : ∃ l' ∈ C.feasible, ¬ permits l') {I : Institutions C} {t : ℝ} :
    lP ∉ OrderL C I t (TRulesV9 C permits) :=
  fun h => orderL_tRulesV9_mem h hex hp

theorem consented_verdict_changes (hj : C.Justified lP) (hc : ∀ l' ∈ C.feasible, ConsentExcused C lP l')
    {I : Institutions C} {t : ℝ} (h1 : WeighedFreedomStrict C I.competent I.lift lP)
    (h2 : CheckedC C I.holder I.toControl lP) (h3 : EqualRightsAmong C (AlikeV C) lP) (h4 : Floor C t lP)
    (hp : permits lP) (hex : ∃ l' ∈ C.feasible, ¬ permits l') :
    lP ∈ OrderL C I t (TRules C permits) ∧ lP ∉ OrderL C I t (TRulesV9 C permits) :=
  ⟨consented_admitted10 hj hc h1 h2 h3 h4, consented_excluded9 hp hex⟩

theorem third_party_excluded10 (hB : lB ∈ C.feasible) (hle : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering lB s₀ x < C.suffering lP s₀ x) (hnc : ¬ C.consents lP s₀ x)
    (h1 : ∃ l, C.Justified l ∧ VeiledProtects C l) {I : Institutions C} {t : ℝ} :
    lP ∉ OrderL C I t (TRules C permits) := fun h =>
  TortureSanction.perm_fails_third_party hB hle hx hnc (orderL_tRules_suffering h h1)

theorem office_substitute_excluded10 (hO : ResidueRules.OfficeConsent C lP lB) (ha : ∃ s b, 0 < hO.a s b)
    (hB : lB ∈ C.feasible) {I : Institutions C} {t : ℝ} : lP ∉ OrderL C I t (TRules C permits) :=
  not_mem_orderL_tRules_of_superior hB (hO.superior ha)

end Consent

end V10

end Lex.TRulesCut
