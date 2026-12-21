import Lex.MinCascade
import Lex.StepOrder

open Filter

namespace Lex.MinCascadeModels

open Contract Suffering StepOrder MinCascade

namespace Twin1

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = false ∧ x = 0 then 1 else 0
  suffering l _ x := if l = false ∧ x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 1
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

theorem welfare_eq : (contract spec).welfare true = (contract spec).welfare false := by
  funext s b
  rcases b with i | x
  · simp
  · rw [welfare_inr, welfare_inr]
    fin_cases x <;> norm_num

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l'
  · exact absurd hs (vSuperior_irrefl_superior _)
  · exact not_superior_of_welfare_eq welfare_eq hs
  · exact not_superior_of_welfare_eq welfare_eq.symm hs
  · exact absurd hs (vSuperior_irrefl_superior _)
where
  vSuperior_irrefl_superior (l : Bool) : ¬ (contract spec).Superior l l :=
    not_superior_of_welfare_eq rfl

theorem J_eq : J (contract spec) = Set.univ := Set.eq_univ_of_forall justified_all

theorem vSup : VSuperior (contract spec) true false := by
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · simp only [sval, Fin.sum_univ_two]
    norm_num
    linarith [hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)]
  · simp only [sval, Fin.sum_univ_two]
    norm_num

theorem true_passes : VeiledProtects (contract spec) true := by
  refine Contract.veiledProtects_of_not fun l' _ hs => ?_
  cases l'
  · exact (vSuperior_asymm (C := contract spec) vSup) hs
  · exact vSuperior_irrefl (C := contract spec) _ hs

theorem false_fails : ¬ VeiledProtects (contract spec) false :=
  fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h true (Set.mem_univ _) vSup

theorem twin1_step1 : filterOr (contract spec) (J (contract spec)) (VeiledProtects (contract spec)) = {true} := by
  rw [J_eq]
  refine General.filterOr_eq_singleton trivial true_passes fun l' _ hp => ?_
  cases l'
  · exact absurd hp false_fails
  · rfl

theorem step1_not_profileBased :
    ¬ ProfileBased (contract spec) (fun S => filterOr (contract spec) S (VeiledProtects (contract spec))) := by
  intro h
  have h1 : true ∈ filterOr (contract spec) (J (contract spec)) (VeiledProtects (contract spec)) := by
    rw [twin1_step1]; rfl
  have := (h (J (contract spec)) true false (by rw [J_eq]; trivial) (by rw [J_eq]; trivial) welfare_eq).1 h1
  change false ∈ filterOr (contract spec) (J (contract spec)) (VeiledProtects (contract spec)) at this
  rw [twin1_step1] at this
  exact Bool.noConfusion (Set.mem_singleton_iff.1 this)

end Twin1

namespace Twin2

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering _ _ _ := 0
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := le_rfl
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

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

theorem welfare_eq : soc.welfare true = soc.welfare false := by
  funext s b
  change (contract spec).welfare true s b = (contract spec).welfare false s b
  rcases b with i | x <;> simp

theorem justified_all (l : Bool) : soc.Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l'
  · exact not_superior_of_welfare_eq rfl hs
  · exact not_superior_of_welfare_eq welfare_eq hs
  · exact not_superior_of_welfare_eq welfare_eq.symm hs
  · exact not_superior_of_welfare_eq rfl hs

theorem J_eq : J soc = Set.univ := Set.eq_univ_of_forall justified_all

theorem true_fails : ¬ WeighedFreedomStrict soc inst.competent inst.lift true :=
  not_wfs_of_tie (b := .inr 0) (x := ()) (by simp) (Set.mem_univ _) welfare_eq.symm

theorem false_passes : WeighedFreedomStrict soc inst.competent inst.lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem provisionsComplete : ProvisionsComplete soc := fun l₁ _ l₂ _ _ => by
  cases l₁ <;> cases l₂
  · rfl
  · exact welfare_eq.symm
  · exact welfare_eq
  · rfl

theorem true_fails_test : ¬ FreedomTest soc inst.competent true := fun h =>
  true_fails ((weighedFreedomStrict_lift_iff soc inst.toLiberties provisionsComplete (Set.mem_univ _)).2 h)

theorem false_passes_test : FreedomTest soc inst.competent false :=
  freedomTest_of_free _ fun _ _ => Or.inl rfl

theorem twin2_step2 : filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift) = {false} := by
  rw [J_eq]
  refine General.filterOr_eq_singleton trivial false_passes fun l' _ hw => ?_
  cases l'
  · rfl
  · exact absurd hw true_fails

theorem step2_not_profileBased :
    ¬ ProfileBased soc (fun S => filterOr soc S (WeighedFreedomStrict soc inst.competent inst.lift)) := by
  intro h
  have h1 : false ∈ filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift) := by
    rw [twin2_step2]; rfl
  have := (h (J soc) false true (by rw [J_eq]; trivial) (by rw [J_eq]; trivial) welfare_eq.symm).1 h1
  change true ∈ filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift) at this
  rw [twin2_step2] at this
  exact Bool.noConfusion (Set.mem_singleton_iff.1 this)

end Twin2

namespace W4D

open StepOrder.W4

theorem conf_floor : Floor soc (-1) true := by
  intro s b
  change (-1 : ℝ) ≤ (contract spec).welfare true s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]
    fin_cases x <;> norm_num

theorem fines_not_floor : ¬ Floor soc (-1) false := by
  intro h
  have := h 0 (.inr 1)
  change (-1 : ℝ) ≤ (contract spec).welfare false 0 (.inr 1) at this
  rw [welfare_inr] at this
  norm_num at this

theorem w4_undom :
    undom [VeiledProtects soc, WeighedFreedomStrict soc inst.competent inst.lift] {true, false} = {true, false} :=
  undom_conflict _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    conf_passes_veiled fines_fail_veiled fines_pass_weighing conf_fails_weighing

theorem w4_undom_floor :
    undom [VeiledProtects soc, WeighedFreedomStrict soc inst.competent inst.lift, Floor soc (-1)] {true, false} =
      {true, false} :=
  undom_conflict _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    conf_passes_veiled fines_fail_veiled fines_pass_weighing conf_fails_weighing

end W4D

namespace FW

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then (if l = true then 1 else 0) else (if l = true then 0 else 3)
  suffering _ _ x := if x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 3
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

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

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact ⟨fun x => min x 0, chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem J_eq : J soc = Set.univ := Set.eq_univ_of_forall justified_all

theorem passes1 (l : Bool) : VeiledProtects soc l := by
  refine Contract.veiledProtects_of_not fun l' _ hs => ?_
  have e : ∀ φ, sval spec φ l' = sval spec φ l := fun φ => by simp only [sval]
  obtain ⟨-, φ, -, hlt⟩ := (vSuperior_iff_sval spec).1 hs
  rw [e] at hlt
  exact lt_irrefl _ hlt

theorem curt_fails2 : ¬ WeighedFreedomStrict soc inst.competent inst.lift true := by
  refine ChoicesSettled.weighing_fails (lF := false) (b := .inr 0) (x := ()) (by simp) rfl (Set.mem_univ _) ?_
  refine Eventually.of_forall fun T => ?_
  change (contract spec).value T id true ≤ (contract spec).value T id false
  rw [Suffering.value_eq, Suffering.value_eq]
  norm_num [Suffering.val, Fin.sum_univ_two]

theorem free_passes2 : WeighedFreedomStrict soc inst.competent inst.lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem curt_floor : Floor soc 0 true := by
  intro s b
  change (0 : ℝ) ≤ (contract spec).welfare true s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]
    fin_cases x <;> norm_num

theorem free_not_floor : ¬ Floor soc 0 false := by
  intro h
  have := h 0 (.inr 0)
  change (0 : ℝ) ≤ (contract spec).welfare false 0 (.inr 0) at this
  rw [welfare_inr] at this
  norm_num at this

theorem step1_univ : stepSuffering soc (J soc) = Set.univ := by
  rw [J_eq]
  exact filterOr_idle fun l _ => passes1 l

theorem step2_eq : stepFreedom soc inst (J soc) = {false} := by
  show filterOr soc (stepSuffering soc (J soc)) _ = _
  rw [step1_univ]
  refine General.filterOr_eq_singleton trivial free_passes2 fun l' _ hw => ?_
  cases l'
  · rfl
  · exact absurd hw curt_fails2

theorem fw_cascade : stepFloor soc inst 0 (J soc) = {false} := by
  show filterOr soc (stepRights soc inst (J soc)) _ = _
  have h : stepRights soc inst (J soc) = {false} := by
    show filterOr soc (stepChecks soc inst (J soc)) _ = _
    have h3 : stepChecks soc inst (J soc) = {false} := by
      show filterOr soc (stepFreedom soc inst (J soc)) _ = _
      rw [step2_eq]
      exact General.filterOr_singleton _ _
    rw [h3]
    exact General.filterOr_singleton _ _
  rw [h]
  exact General.filterOr_singleton _ _

theorem fw_floor_first :
    filterOr soc (filterOr soc (J soc) (Floor soc 0)) (WeighedFreedomStrict soc inst.competent inst.lift) =
      {true} := by
  have h : filterOr soc (J soc) (Floor soc 0) = {true} := by
    rw [J_eq]
    refine General.filterOr_eq_singleton trivial curt_floor fun l' _ hf => ?_
    cases l'
    · exact absurd hf free_not_floor
    · rfl
  rw [h]
  exact General.filterOr_singleton _ _

theorem fw_undom :
    undom [WeighedFreedomStrict soc inst.competent inst.lift, Floor soc 0] {true, false} = {true, false} :=
  undom_conflict _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (List.mem_cons_self ..)
    curt_floor free_not_floor free_passes2 curt_fails2

end FW

end Lex.MinCascadeModels

#print axioms Lex.MinCascade.step_unique
#print axioms Lex.MinCascade.idle_or_decides
#print axioms Lex.MinCascade.undom_eq_step_of_single
#print axioms Lex.MinCascade.undom_conflict
#print axioms Lex.MinCascade.step_is_contract_iff
#print axioms Lex.MinCascade.apG_profileBased
#print axioms Lex.MinCascade.step1_idle_of_const
#print axioms Lex.MinCascade.not_wfs_of_tie
#print axioms Lex.MinCascade.not_wfs_of_util
#print axioms Lex.MinCascade.step3worth_idle
#print axioms Lex.MinCascade.checkedC_iff_worth
#print axioms Lex.MinCascade.worth_of_checkPremise
#print axioms Lex.MinCascade.stepFloor_reduced_const
#print axioms Lex.MinCascade.floor_binds_on_J
#print axioms Lex.MinCascade.floor_valueBased
#print axioms Lex.MinCascade.not_prefers_of_floor
#print axioms Lex.MinCascadeModels.Twin1.step1_not_profileBased
#print axioms Lex.MinCascadeModels.Twin2.step2_not_profileBased
#print axioms Lex.MinCascadeModels.W4D.w4_undom_floor
#print axioms Lex.MinCascadeModels.FW.fw_cascade
#print axioms Lex.MinCascadeModels.FW.fw_floor_first
#print axioms Lex.MinCascadeModels.FW.fw_undom
