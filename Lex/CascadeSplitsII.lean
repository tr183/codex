import Lex.CascadePlain
import Lex.CostBenefit
import Lex.Associations
import Lex.CopiesPair
import Lex.ContractsII
import Lex.SocialInsurance
import Lex.TaxAdmin
import Lex.GeneralTheorems
import Lex.CriminalGaps
import Lex.Torts

namespace Lex.CascadeSplitsII

open Contract MinCascade CascadePlain

variable {W : World}

theorem undom_pair_band {C : Contract W} (hP : Plain C) (I : Institutions C) {a b : C.Law} (ja : C.Justified a)
    (jb : C.Justified b) (h0 : VeiledProtects C a ↔ VeiledProtects C b) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma < mb) :
    (∀ t, t ≤ ma → undom (TieBreaks.tests C I t) {a, b} = {a, b}) ∧
      (∀ t, mb < t → undom (TieBreaks.tests C I t) {a, b} = {a, b}) ∧
      (∀ t, ma < t → t ≤ mb → undom (TieBreaks.tests C I t) {a, b} = {b}) := by
  refine ⟨fun t ht => hP.undom_pair_tie I t ja jb h0 ?_, fun t ht => hP.undom_pair_tie I t ja jb h0 ?_,
    fun t h1 h2 => hP.undom_pair_floor I t ja jb h0 (fun h => absurd ((hfa t).1 h) (by linarith)) ((hfb t).2 h2)⟩
  · rw [hfa, hfb]; exact iff_of_true ht (by linarith)
  · rw [hfa, hfb]; exact iff_of_false (by linarith) (by linarith)

section KaldorHicks

open CostBenefit.Models

theorem kh_plain : Plain khC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem kh_J : {l | khC.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [kaldorHicks_split.1, kaldorHicks_split.2.1]

theorem kh_welfare_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ khC.welfare l s b := by
  show 0 ≤ wK l s b
  cases l <;> fin_cases b <;> norm_num [wK]

theorem kh_vp (l : Bool) : VeiledProtects khC l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wK l s b)) 0 = 0
    exact max_eq_right (by linarith [kh_welfare_nonneg l s b])

theorem kh_floor (l : Bool) (t : ℝ) : Floor khC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := khC) (l := l) (kh_welfare_nonneg l) (0 : Fin 3) (2 : Fin 3)
    (by show wK l 0 2 = 0; cases l <;> simp [wK]) t

theorem kh_cascade (I : Institutions khC) (t : ℝ) : khC.Cascade I t = ({false, true} : Set Bool) :=
  kh_plain.cascade_pair_tie I t kh_J (iff_of_true (kh_vp _) (kh_vp _)) (by rw [kh_floor, kh_floor])

theorem kh_undom (I : Institutions khC) (t : ℝ) :
    undom (TieBreaks.tests khC I t) ({false, true} : Set Bool) = {false, true} :=
  kh_plain.undom_pair_tie I t kaldorHicks_split.1 kaldorHicks_split.2.1 (iff_of_true (kh_vp _) (kh_vp _))
    (by rw [kh_floor, kh_floor])

end KaldorHicks

section FairRepresentation

open Associations.Models

theorem dfr_plain : Plain cU2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem dfr_J : {l | cU2.Justified l} = ({LU.noDuty, LU.duty} : Set LU) := by
  ext l; cases l <;> simp [cU2_results.1, cU2_results.2.1]

theorem dfr_welfare_nonneg (l : LU) (s : Fin 3) (b : Fin 3) : 0 ≤ cU2.welfare l s b := by
  show 0 ≤ wU2 l s b
  cases l <;> simp only [wU2] <;> split_ifs <;> norm_num

theorem dfr_vp (l : LU) : VeiledProtects cU2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wU2 l s b)) 0 = 0
    exact max_eq_right (by linarith [dfr_welfare_nonneg l s b])

theorem dfr_floor_noDuty (t : ℝ) : Floor cU2 t LU.noDuty ↔ t ≤ 0 :=
  floor_iff_of_min (C := cU2) (l := LU.noDuty) (dfr_welfare_nonneg _) (0 : Fin 3) (1 : Fin 3)
    (by show wU2 LU.noDuty 0 1 = 0; simp [wU2]) t

theorem dfr_floor_duty (t : ℝ) : Floor cU2 t LU.duty ↔ t ≤ 1 :=
  floor_iff_of_min (C := cU2) (l := LU.duty)
    (fun s b => by show (1 : ℝ) ≤ wU2 LU.duty s b; simp only [wU2]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wU2 LU.duty 0 0 = 1; simp [wU2]) t

theorem dfr_cascade (I : Institutions cU2) :
    (∀ t, t ≤ 0 → cU2.Cascade I t = {LU.noDuty, LU.duty}) ∧
      (∀ t, 1 < t → cU2.Cascade I t = {LU.noDuty, LU.duty}) ∧
      (∀ t, 0 < t → t ≤ 1 → cU2.Cascade I t = {LU.duty}) :=
  dfr_plain.cascade_pair_band I dfr_J (iff_of_true (dfr_vp _) (dfr_vp _)) dfr_floor_noDuty dfr_floor_duty
    (by norm_num)

theorem dfr_floor_settles (I : Institutions cU2) {t : ℝ} (hA : Floor cU2 t LU.duty) (hB : ¬ Floor cU2 t LU.noDuty) :
    cU2.Cascade I t = {LU.duty} := by
  have hJ : {l | cU2.Justified l} = ({LU.duty, LU.noDuty} : Set LU) := by rw [dfr_J, Set.pair_comm]
  exact dfr_plain.cascade_pair_floor I t hJ (iff_of_true (dfr_vp _) (dfr_vp _)) hA hB

end FairRepresentation

section Support

open CopiesPair CopiesPair.Models

theorem support_plain : Plain supportC :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem support_J : {l | supportC.Justified l} = ({0, 1} : Set (Fin 2)) := by
  ext l
  fin_cases l <;> simp [support_results.2.2.2.1, support_results.2.2.2.2]

theorem support_vp {l : Fin 2} (hl : supportC.Justified l) : VeiledProtects supportC l :=
  veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) hl

theorem support_floor0 (t : ℝ) : Floor supportC t 0 ↔ t ≤ -2 :=
  floor_iff_of_min (C := supportC) (l := 0)
    (fun s b => by show (-2 : ℝ) ≤ -supportσ 0 s b; unfold supportσ; split_ifs <;> norm_num) (0 : Fin 4) (3 : B)
    (by show -supportσ 0 0 3 = -2; norm_num [supportσ]) t

theorem support_floor1 (t : ℝ) : Floor supportC t 1 ↔ t ≤ -1 :=
  floor_iff_of_min (C := supportC) (l := 1)
    (fun s b => by show (-1 : ℝ) ≤ -supportσ 1 s b; unfold supportσ; split_ifs <;> norm_num at *) (0 : Fin 4) (3 : B)
    (by show -supportσ 1 0 3 = -1; norm_num [supportσ]) t

theorem support_cascade (I : Institutions supportC) :
    (∀ t, t ≤ -2 → supportC.Cascade I t = {0, 1}) ∧ (∀ t, -1 < t → supportC.Cascade I t = {0, 1}) ∧
      (∀ t, -2 < t → t ≤ -1 → supportC.Cascade I t = {1}) :=
  support_plain.cascade_pair_band I support_J
    (iff_of_true (support_vp support_results.2.2.2.1) (support_vp support_results.2.2.2.2)) support_floor0
    support_floor1 (by norm_num)

theorem support_undom (I : Institutions supportC) :
    (∀ t, t ≤ -2 → undom (TieBreaks.tests supportC I t) ({0, 1} : Set (Fin 2)) = {0, 1}) ∧
      (∀ t, -1 < t → undom (TieBreaks.tests supportC I t) ({0, 1} : Set (Fin 2)) = {0, 1}) ∧
      (∀ t, -2 < t → t ≤ -1 → undom (TieBreaks.tests supportC I t) ({0, 1} : Set (Fin 2)) = {1}) :=
  undom_pair_band support_plain I support_results.2.2.2.1 support_results.2.2.2.2
    (iff_of_true (support_vp support_results.2.2.2.1) (support_vp support_results.2.2.2.2)) support_floor0
    support_floor1 (by norm_num)

end Support

section Hadley

open ContractsII.Models

theorem hn_plain : Plain cHN := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem hn_J : {l | cHN.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [hadley_no_transfers.2.1, hadley_no_transfers.2.2.1]

theorem hn_welfare_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ cHN.welfare l s b := by
  show 0 ≤ hnW l s b
  cases l <;> simp only [hnW] <;> split_ifs <;> norm_num

theorem hn_vp (l : Bool) : VeiledProtects cHN l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(hnW l s b)) 0 = 0
    exact max_eq_right (by linarith [hn_welfare_nonneg l s b])

theorem hn_floor (l : Bool) (t : ℝ) : Floor cHN t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cHN) (l := l) (hn_welfare_nonneg l) (0 : Fin 3) (2 : Fin 3)
    (by show hnW l 0 2 = 0; cases l <;> simp [hnW]) t

theorem hn_cascade (I : Institutions cHN) (t : ℝ) : cHN.Cascade I t = ({false, true} : Set Bool) :=
  hn_plain.cascade_pair_tie I t hn_J (iff_of_true (hn_vp _) (hn_vp _)) (by rw [hn_floor, hn_floor])

theorem hn_undom (I : Institutions cHN) (t : ℝ) :
    undom (TieBreaks.tests cHN I t) ({false, true} : Set Bool) = {false, true} :=
  hn_plain.undom_pair_tie I t hadley_no_transfers.2.1 hadley_no_transfers.2.2.1 (iff_of_true (hn_vp _) (hn_vp _))
    (by rw [hn_floor, hn_floor])

end Hadley

section CashKind

open SocialInsurance SocialInsurance.Models

theorem cashKind_plain : Plain (cK 2) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cashKind_J : {l | (cK 2).Justified l} = ({LK.cash, LK.screen} : Set LK) := by
  ext l; cases l <;> simp [k1_results.1, k1_results.2.1]

theorem cashKind_welfare_nonneg (l : LK) (s : Fin 3) (b : Fin 3) : 0 ≤ (cK 2).welfare l s b := by
  show 0 ≤ wK 2 l s b
  cases l <;> simp only [wK] <;> split_ifs <;> norm_num

theorem cashKind_vp (l : LK) : VeiledProtects (cK 2) l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wK 2 l s b)) 0 = 0
    exact max_eq_right (by linarith [cashKind_welfare_nonneg l s b])

theorem cashKind_floor_cash (t : ℝ) : Floor (cK 2) t LK.cash ↔ t ≤ 3 :=
  floor_iff_of_min (C := cK 2) (l := LK.cash)
    (fun s b => by show (3 : ℝ) ≤ wK 2 LK.cash s b; simp only [wK]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wK 2 LK.cash 0 0 = 3; simp [wK]) t

theorem cashKind_floor_screen (t : ℝ) : Floor (cK 2) t LK.screen ↔ t ≤ 4 :=
  floor_iff_of_min (C := cK 2) (l := LK.screen)
    (fun s b => by show (4 : ℝ) ≤ wK 2 LK.screen s b; simp only [wK]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wK 2 LK.screen 0 0 = 4; simp [wK]; norm_num) t

theorem cashKind_cascade (I : Institutions (cK 2)) :
    (∀ t, t ≤ 3 → (cK 2).Cascade I t = {LK.cash, LK.screen}) ∧
      (∀ t, 4 < t → (cK 2).Cascade I t = {LK.cash, LK.screen}) ∧
      (∀ t, 3 < t → t ≤ 4 → (cK 2).Cascade I t = {LK.screen}) :=
  cashKind_plain.cascade_pair_band I cashKind_J (iff_of_true (cashKind_vp _) (cashKind_vp _)) cashKind_floor_cash
    cashKind_floor_screen (by norm_num)

end CashKind

section Publication

open TaxAdmin Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cPB : Contract (pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 1 2) (fun _ _ _ => ()) (fun _ _ => True)

theorem pb_justified_false : (cPB (kd := kd) (hna := hna)).Justified false := by
  refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 0)
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]

theorem pb_justified_true : (cPB (kd := kd) (hna := hna)).Justified true := by
  refine (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
  norm_num

theorem pb_J : {l | (cPB (kd := kd) (hna := hna)).Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [pb_justified_false, pb_justified_true]

theorem pb_suffering_false (s : Fin 3 × Unit) (b : Fin 3) : (cPB (kd := kd) (hna := hna)).suffering false s b = 0 := by
  show max (-(wPB 1 2 false s b)) 0 = 0
  fin_cases b <;> simp [wPB]

theorem pb_vp_false : VeiledProtects (cPB (kd := kd) (hna := hna)) false :=
  veiledProtects_of_suffering_zero pb_suffering_false

theorem pb_not_vp_true : ¬ VeiledProtects (cPB (kd := kd) (hna := hna)) true := by
  refine not_veiledProtects_of_lt (l' := false) (Set.mem_univ _) (fun s b => ?_) (s₀ := ((2 : Fin 3), ()))
    (x := (0 : Fin 3)) ?_ (fun h => h)
  · rw [pb_suffering_false]; exact (cPB (kd := kd) (hna := hna)).suffering_nonneg _ _ _
  · rw [pb_suffering_false]
    show (0 : ℝ) < max (-(wPB 1 2 true ((2 : Fin 3), ()) 0)) 0
    norm_num [wPB]

theorem publication_cascade (I : Institutions (cPB (kd := kd) (hna := hna))) (t : ℝ) :
    (cPB (kd := kd) (hna := hna)).Cascade I t = {false} :=
  General.step1_settles_pair pb_J pb_vp_false pb_not_vp_true

end Publication

section Entity

open CriminalGaps CriminalGaps.Models Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cEN : Contract (pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Unit wEN (fun _ _ _ => ()) (fun _ _ => True)

theorem en_plain : Plain (cEN (kd := kd) (hna := hna)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem en_justified_false : (cEN (kd := kd) (hna := hna)).Justified false := by
  refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp [wEN]
  norm_num

theorem en_justified_true : (cEN (kd := kd) (hna := hna)).Justified true := by
  refine (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min 5)
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp [wEN]
  norm_num

theorem en_J : {l | (cEN (kd := kd) (hna := hna)).Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [en_justified_false, en_justified_true]

theorem en_welfare_nonneg (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    0 ≤ (cEN (kd := kd) (hna := hna)).welfare l s b := by
  show 0 ≤ wEN l s b
  unfold wEN; split_ifs <;> norm_num

theorem en_vp (l : Bool) : VeiledProtects (cEN (kd := kd) (hna := hna)) l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wEN l s b)) 0 = 0
    exact max_eq_right (by linarith [en_welfare_nonneg (kd := kd) (hna := hna) l s b])

theorem en_floor_person (t : ℝ) : Floor (cEN (kd := kd) (hna := hna)) t false ↔ t ≤ 2 :=
  floor_iff_of_min (C := cEN (kd := kd) (hna := hna)) (l := false)
    (fun s b => by show (2 : ℝ) ≤ wEN false s b; unfold wEN; split_ifs <;> norm_num) ((0 : Fin 3), ()) (2 : Fin 3)
    (by show wEN false ((0 : Fin 3), ()) 2 = 2; simp [wEN]) t

theorem en_floor_entity (t : ℝ) : Floor (cEN (kd := kd) (hna := hna)) t true ↔ t ≤ 5 :=
  floor_iff_of_min (C := cEN (kd := kd) (hna := hna)) (l := true)
    (fun s b => by show (5 : ℝ) ≤ wEN true s b; unfold wEN; split_ifs <;> norm_num at *) ((0 : Fin 3), ()) (0 : Fin 3)
    (by show wEN true ((0 : Fin 3), ()) 0 = 5; simp [wEN]) t

theorem entity_cascade (I : Institutions (cEN (kd := kd) (hna := hna))) :
    (∀ t, t ≤ 2 → (cEN (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
      (∀ t, 5 < t → (cEN (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
      (∀ t, 2 < t → t ≤ 5 → (cEN (kd := kd) (hna := hna)).Cascade I t = {true}) :=
  en_plain.cascade_pair_band I en_J (iff_of_true (en_vp _) (en_vp _)) en_floor_person en_floor_entity (by norm_num)

end Entity

section Retreat

open ForceDefence ForceDefence.Models Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cRS : Contract (pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wRS (fun _ _ _ => ()) (fun _ _ => True)

theorem rs_plain : Plain (cRS (kd := kd) (hna := hna)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem rs_justified_false : (cRS (kd := kd) (hna := hna)).Justified false := by
  refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [wRS]

theorem rs_justified_true : (cRS (kd := kd) (hna := hna)).Justified true := by
  refine (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min (-1))
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [wRS]

theorem rs_J : {l | (cRS (kd := kd) (hna := hna)).Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [rs_justified_false, rs_justified_true]

theorem wRS_nonpos (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : wRS l s b ≤ 0 := by
  unfold wRS; split_ifs <;> norm_num

theorem rs_welfare_neg (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) :
    (cRS (kd := kd) (hna := hna)).welfare l s b = -(cRS (kd := kd) (hna := hna)).suffering l s b := by
  show wRS l s b = -max (-(wRS l s b)) 0
  rw [max_eq_left (by linarith [wRS_nonpos l s b])]
  ring

theorem rs_vp (l : Bool) : VeiledProtects (cRS (kd := kd) (hna := hna)) l :=
  veiledProtects_of_justified_welfare_neg (fun l s b => rs_welfare_neg l s b)
    (by cases l; exacts [rs_justified_false, rs_justified_true])

theorem rs_floor_stand (t : ℝ) : Floor (cRS (kd := kd) (hna := hna)) t false ↔ t ≤ -2 :=
  floor_iff_of_min (C := cRS (kd := kd) (hna := hna)) (l := false)
    (fun s b => by show (-2 : ℝ) ≤ wRS false s b; unfold wRS; split_ifs <;> norm_num at *)
    ((0 : Fin 3), (0 : Fin 3)) (0 : Fin 3) (by show wRS false ((0 : Fin 3), (0 : Fin 3)) 0 = -2; simp [wRS]) t

theorem rs_floor_duty (t : ℝ) : Floor (cRS (kd := kd) (hna := hna)) t true ↔ t ≤ -1 :=
  floor_iff_of_min (C := cRS (kd := kd) (hna := hna)) (l := true)
    (fun s b => by show (-1 : ℝ) ≤ wRS true s b; unfold wRS; split_ifs <;> norm_num at *)
    ((0 : Fin 3), (0 : Fin 3)) (1 : Fin 3) (by show wRS true ((0 : Fin 3), (0 : Fin 3)) 1 = -1; simp [wRS]) t

theorem retreat_cascade (I : Institutions (cRS (kd := kd) (hna := hna))) :
    (∀ t, t ≤ -2 → (cRS (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
      (∀ t, -1 < t → (cRS (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
      (∀ t, -2 < t → t ≤ -1 → (cRS (kd := kd) (hna := hna)).Cascade I t = {true}) :=
  rs_plain.cascade_pair_band I rs_J (iff_of_true (rs_vp _) (rs_vp _)) rs_floor_stand rs_floor_duty (by norm_num)

theorem retreat_undom (I : Institutions (cRS (kd := kd) (hna := hna))) :
    (∀ t, t ≤ -2 → undom (TieBreaks.tests (cRS (kd := kd) (hna := hna)) I t) ({false, true} : Set Bool) =
        {false, true}) ∧
      (∀ t, -1 < t → undom (TieBreaks.tests (cRS (kd := kd) (hna := hna)) I t) ({false, true} : Set Bool) =
        {false, true}) ∧
      (∀ t, -2 < t → t ≤ -1 → undom (TieBreaks.tests (cRS (kd := kd) (hna := hna)) I t) ({false, true} : Set Bool) =
        {true}) :=
  undom_pair_band rs_plain I rs_justified_false rs_justified_true (iff_of_true (rs_vp _) (rs_vp _)) rs_floor_stand
    rs_floor_duty (by norm_num)

end Retreat

section TortsB

open Torts Torts.Models

theorem tortsB_plain : Plain modelB := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem tortsB_J : {l | modelB.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [modelB_none_justified, modelB_insured_justified]

theorem tortsB_vp (l : Bool) : VeiledProtects modelB l := veiledProtects_of_suffering_zero fun _ _ => rfl

theorem tortsB_floor_none (t : ℝ) : Floor modelB t false ↔ t ≤ 0 :=
  floor_iff_of_min (C := modelB) (l := false)
    (fun s b => by show (0 : ℝ) ≤ wB false s b; unfold wB; split_ifs <;> norm_num at *) (0 : Fin 4) (1 : Fin 3)
    (by show wB false 0 1 = 0; simp [wB]) t

theorem tortsB_floor_liability (t : ℝ) : Floor modelB t true ↔ t ≤ -1 :=
  floor_iff_of_min (C := modelB) (l := true)
    (fun s b => by show (-1 : ℝ) ≤ wB true s b; unfold wB; split_ifs <;> norm_num at *) (0 : Fin 4) (1 : Fin 3)
    (by show wB true 0 1 = -1; simp [wB]) t

theorem tortsB_cascade (I : Institutions modelB) :
    (∀ t, t ≤ -1 → modelB.Cascade I t = {true, false}) ∧ (∀ t, 0 < t → modelB.Cascade I t = {true, false}) ∧
      (∀ t, -1 < t → t ≤ 0 → modelB.Cascade I t = {false}) := by
  have hJ : {l | modelB.Justified l} = ({true, false} : Set Bool) := by rw [tortsB_J, Set.pair_comm]
  exact tortsB_plain.cascade_pair_band I hJ (iff_of_true (tortsB_vp _) (tortsB_vp _)) tortsB_floor_liability
    tortsB_floor_none (by norm_num)

theorem tortsB_undom (I : Institutions modelB) :
    (∀ t, t ≤ -1 → undom (TieBreaks.tests modelB I t) ({true, false} : Set Bool) = {true, false}) ∧
      (∀ t, 0 < t → undom (TieBreaks.tests modelB I t) ({true, false} : Set Bool) = {true, false}) ∧
      (∀ t, -1 < t → t ≤ 0 → undom (TieBreaks.tests modelB I t) ({true, false} : Set Bool) = {false}) :=
  undom_pair_band tortsB_plain I modelB_insured_justified modelB_none_justified
    (iff_of_true (tortsB_vp _) (tortsB_vp _)) tortsB_floor_liability tortsB_floor_none (by norm_num)

end TortsB

end Lex.CascadeSplitsII
