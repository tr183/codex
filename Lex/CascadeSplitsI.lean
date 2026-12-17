import Lex.CascadePlain
import Lex.OrderOnSplits
import Lex.EqualityII
import Lex.Education
import Lex.Resources
import Lex.CostBenefit
import Lex.PropertyII
import Lex.GlobalGoods
import Lex.BasicIncome

namespace Lex.CascadeSplitsI

open Contract MinCascade CascadePlain

section EqualityS

open EqualityII EqualityII.Models

theorem cS_plain : Plain cS := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cS_J : {l | cS.Justified l} = ({LS.surplus, LS.equal} : Set LS) := by
  ext l; cases l <;> simp [split_results.1, split_results.2.1]

theorem cS_vp (l : LS) : VeiledProtects cS l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wS l s b)) 0 = 0
    cases l <;> simp only [wS] <;> split_ifs <;> norm_num

theorem cS_floor_surplus (t : ℝ) : Floor cS t LS.surplus ↔ t ≤ 0 :=
  floor_iff_of_min (C := cS) (l := LS.surplus)
    (fun s b => by show (0:ℝ) ≤ wS LS.surplus s b; simp only [wS]; split_ifs <;> norm_num) (0 : Fin 3) (1 : Fin 3)
    (by show wS LS.surplus 0 1 = 0; simp [wS]) t

theorem cS_floor_equal (t : ℝ) : Floor cS t LS.equal ↔ t ≤ 1 :=
  floor_iff_of_min (C := cS) (l := LS.equal)
    (fun s b => by show (1:ℝ) ≤ wS LS.equal s b; simp only [wS]; split_ifs <;> norm_num) (0 : Fin 3) (1 : Fin 3)
    (by show wS LS.equal 0 1 = 1; simp [wS]) t

theorem cS_cascade (I : Institutions cS) :
    (∀ t, t ≤ 0 → cS.Cascade I t = {LS.surplus, LS.equal}) ∧
    (∀ t, 1 < t → cS.Cascade I t = {LS.surplus, LS.equal}) ∧
    (∀ t, 0 < t → t ≤ 1 → cS.Cascade I t = {LS.equal}) :=
  cS_plain.cascade_pair_band I cS_J (iff_of_true (cS_vp _) (cS_vp _)) cS_floor_surplus cS_floor_equal
    (by norm_num)

theorem cS_undom (I : Institutions cS) :
    (∀ t, (t ≤ 0 ∨ 1 < t) → undom (TieBreaks.tests cS I t) {LS.surplus, LS.equal} = {LS.surplus, LS.equal}) ∧
    (∀ t, 0 < t → t ≤ 1 → undom (TieBreaks.tests cS I t) {LS.surplus, LS.equal} = {LS.equal}) := by
  have ja := split_results.1
  have jb := split_results.2.1
  refine ⟨fun t ht => cS_plain.undom_pair_tie I t ja jb (iff_of_true (cS_vp _) (cS_vp _)) ?_,
    fun t h1 h2 => cS_plain.undom_pair_floor I t ja jb (iff_of_true (cS_vp _) (cS_vp _)) ?_ ?_⟩
  · rw [cS_floor_surplus, cS_floor_equal]
    rcases ht with h | h
    · exact iff_of_true h (by linarith)
    · exact iff_of_false (by linarith) (by linarith)
  · rw [cS_floor_surplus]; linarith
  · rw [cS_floor_equal]; exact h2

end EqualityS

section Vouchers

open Education Education.Models

theorem cV2_plain : Plain cV2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cV2_J : {l | cV2.Justified l} = ({LP.prov, LP.vouchers} : Set LP) := by
  ext l; cases l <;> simp [v2_results.1, v2_results.2.1]

theorem cV2_vp (l : LP) : VeiledProtects cV2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wV2 l s b)) 0 = 0
    cases l <;> simp only [wV2] <;> (try split_ifs) <;> norm_num

theorem cV2_floor_prov (t : ℝ) : Floor cV2 t LP.prov ↔ t ≤ 4 :=
  floor_iff_of_min (C := cV2) (l := LP.prov)
    (fun s b => by show (4:ℝ) ≤ wV2 LP.prov s b; simp only [wV2]; split_ifs <;> norm_num) (2 : Fin 3) (0 : Fin 3)
    (by show wV2 LP.prov 2 0 = 4; simp [wV2]) t

theorem cV2_floor_vouchers (t : ℝ) : Floor cV2 t LP.vouchers ↔ t ≤ 6 :=
  floor_iff_of_min (C := cV2) (l := LP.vouchers)
    (fun s b => by show (6:ℝ) ≤ wV2 LP.vouchers s b; simp [wV2]) (0 : Fin 3) (0 : Fin 3)
    (by show wV2 LP.vouchers 0 0 = 6; simp [wV2]) t

theorem cV2_cascade (I : Institutions cV2) :
    (∀ t, t ≤ 4 → cV2.Cascade I t = {LP.prov, LP.vouchers}) ∧
    (∀ t, 6 < t → cV2.Cascade I t = {LP.prov, LP.vouchers}) ∧
    (∀ t, 4 < t → t ≤ 6 → cV2.Cascade I t = {LP.vouchers}) :=
  cV2_plain.cascade_pair_band I cV2_J (iff_of_true (cV2_vp _) (cV2_vp _)) cV2_floor_prov cV2_floor_vouchers
    (by norm_num)

end Vouchers

section Support

open Resources Resources.Models

theorem supC_plain : Plain supC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem supC_J : {l | supC.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [support_needs_transfers.2.1, support_needs_transfers.2.2.1]

theorem wSup_nonneg (l : Bool) (s : Fin 3) (b : Worlds.Gen3.B3) : 0 ≤ wSup l s b := by
  unfold wSup; cases l <;> fin_cases b <;> norm_num

theorem supC_vp (l : Bool) : VeiledProtects supC l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wSup l s b)) 0 = 0
    have := wSup_nonneg l s b
    exact max_eq_right (by linarith)

theorem supC_floor (l : Bool) (t : ℝ) : Floor supC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := supC) (l := l) (fun s b => wSup_nonneg l s b) (0 : Fin 3) (1 : Worlds.Gen3.B3)
    (by show wSup l 0 1 = 0; cases l <;> simp [wSup]) t

theorem supC_cascade (I : Institutions supC) (t : ℝ) : supC.Cascade I t = {false, true} :=
  supC_plain.cascade_pair_same I t supC_J (iff_of_true (supC_vp _) (supC_vp _)) (supC_floor false) (supC_floor true)

theorem supC_undom (I : Institutions supC) (t : ℝ) :
    undom (TieBreaks.tests supC I t) {false, true} = {false, true} :=
  supC_plain.undom_pair_tie I t support_needs_transfers.2.1 support_needs_transfers.2.2.1
    (iff_of_true (supC_vp _) (supC_vp _)) (by rw [supC_floor, supC_floor])

end Support

section KaldorHicks

open CostBenefit CostBenefit.Models

theorem khC_plain : Plain khC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem khC_J : {l | khC.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [kaldorHicks_split.1, kaldorHicks_split.2.1]

theorem wK_nonneg (l : Bool) (s : Fin 3) (b : Worlds.Gen3.B3) : 0 ≤ wK l s b := by
  unfold wK; cases l <;> fin_cases b <;> norm_num

theorem khC_vp (l : Bool) : VeiledProtects khC l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wK l s b)) 0 = 0
    have := wK_nonneg l s b
    exact max_eq_right (by linarith)

theorem khC_floor (l : Bool) (t : ℝ) : Floor khC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := khC) (l := l) (fun s b => wK_nonneg l s b) (0 : Fin 3) (2 : Worlds.Gen3.B3)
    (by show wK l 0 2 = 0; cases l <;> simp [wK]) t

theorem khC_cascade (I : Institutions khC) (t : ℝ) : khC.Cascade I t = {false, true} :=
  khC_plain.cascade_pair_same I t khC_J (iff_of_true (khC_vp _) (khC_vp _)) (khC_floor false) (khC_floor true)

theorem khC_undom (I : Institutions khC) (t : ℝ) :
    undom (TieBreaks.tests khC I t) {false, true} = {false, true} :=
  khC_plain.undom_pair_tie I t kaldorHicks_split.1 kaldorHicks_split.2.1
    (iff_of_true (khC_vp _) (khC_vp _)) (by rw [khC_floor, khC_floor])

end KaldorHicks

section Pool

open CopiesPair CopiesPair.Models

theorem poolC_plain : Plain poolC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem poolC_J : {l | poolC.Justified l} = ({0, 1} : Set (Fin 2)) := by
  ext l; fin_cases l <;> simp [pool_results.2.2.2.2.1, pool_results.2.2.2.2.2]

theorem poolC_vp {l : Fin 2} (hl : poolC.Justified l) : VeiledProtects poolC l :=
  veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) hl

theorem poolC_floor0 (t : ℝ) : Floor poolC t 0 ↔ t ≤ -2 :=
  floor_iff_of_min (C := poolC) (l := 0)
    (fun s b => by show (-2:ℝ) ≤ -poolσ 0 s b; unfold poolσ; split_ifs <;> norm_num) (0 : Fin 4) (3 : B)
    (by show -poolσ 0 0 3 = -2; simp [poolσ]) t

theorem poolσ1_le (s : Fin 4) (b : B) : poolσ 1 s b ≤ 1 := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  unfold poolσ
  simp only [h10, ite_false]
  split_ifs <;> norm_num

theorem poolC_floor1 (t : ℝ) : Floor poolC t 1 ↔ t ≤ -1 :=
  floor_iff_of_min (C := poolC) (l := 1)
    (fun s b => by show (-1:ℝ) ≤ -poolσ 1 s b; linarith [poolσ1_le s b]) (0 : Fin 4) (3 : B)
    (by show -poolσ 1 0 3 = -1; simp [poolσ]) t

theorem poolC_cascade (I : Institutions poolC) :
    (∀ t, t ≤ -2 → poolC.Cascade I t = {0, 1}) ∧ (∀ t, -1 < t → poolC.Cascade I t = {0, 1}) ∧
      (∀ t, -2 < t → t ≤ -1 → poolC.Cascade I t = {1}) :=
  poolC_plain.cascade_pair_band I poolC_J
    (iff_of_true (poolC_vp pool_results.2.2.2.2.1) (poolC_vp pool_results.2.2.2.2.2)) poolC_floor0 poolC_floor1
    (by norm_num)

end Pool

section Uninsurable

open OrderOnSplits Worlds.Space4 Transitions.Models

theorem cU_plain : Plain cU := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cU_vp (l : Bool) : VeiledProtects cU l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wU l s b)) 0 = 0
    have := wU_nonneg l s b
    exact max_eq_right (by linarith)

theorem cU_cascade (I : Institutions cU) (t : ℝ) : cU.Cascade I t = ({true, false} : Set Bool) :=
  cU_plain.cascade_pair_same I t uninsurable_J (iff_of_true (cU_vp _) (cU_vp _)) (uninsurable_floor true)
    (uninsurable_floor false)

end Uninsurable

section Zoning

open PropertyII PropertyII.Models Worlds.Space4

noncomputable abbrev cZ := spaceC Bool Set.univ (wZon 3 1) fun _ _ => 2

theorem cZ_plain : Plain cZ := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cZ_J : {l | cZ.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [exclusion_band.1, exclusion_band.2]

theorem wZon_nonneg (l : Bool) (s : Fin 4) (b : B4) : 0 ≤ wZon 3 1 l s b := by
  unfold wZon; split_ifs <;> norm_num

theorem cZ_vp (l : Bool) : VeiledProtects cZ l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wZon 3 1 l s b)) 0 = 0
    have := wZon_nonneg l s b
    exact max_eq_right (by linarith)

theorem cZ_floor_restrict (t : ℝ) : Floor cZ t true ↔ t ≤ 0 :=
  floor_iff_of_min (C := cZ) (l := true) (fun s b => wZon_nonneg true s b) (0 : Fin 4) (2 : B4)
    (by show wZon 3 1 true 0 2 = 0; simp [wZon]) t

theorem cZ_floor_open (t : ℝ) : Floor cZ t false ↔ t ≤ 1 :=
  floor_iff_of_min (C := cZ) (l := false)
    (fun s b => by show (1:ℝ) ≤ wZon 3 1 false s b; unfold wZon; split_ifs <;> simp_all) (0 : Fin 4) (2 : B4)
    (by show wZon 3 1 false 0 2 = 1; simp [wZon]) t

theorem cZ_cascade (I : Institutions cZ) :
    (∀ t, t ≤ 0 → cZ.Cascade I t = {true, false}) ∧ (∀ t, 1 < t → cZ.Cascade I t = {true, false}) ∧
      (∀ t, 0 < t → t ≤ 1 → cZ.Cascade I t = {false}) :=
  cZ_plain.cascade_pair_band I (by rw [cZ_J, Set.pair_comm]) (iff_of_true (cZ_vp _) (cZ_vp _)) cZ_floor_restrict
    cZ_floor_open (by norm_num)

end Zoning

section Aid

open GlobalGoods GlobalGoods.Models

theorem cR3_plain : Plain (cR 3) := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cR3_J : {l | (cR 3).Justified l} = ({LR.direct, LR.gov} : Set LR) := by
  ext l; cases l <;> simp [direct_costly_split.1, direct_costly_split.2.1]

theorem cR3_vp (l : LR) : VeiledProtects (cR 3) l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wRd 3 l s b)) 0 = 0
    cases l <;> simp only [wRd] <;> (try split_ifs) <;> norm_num

theorem cR3_floor_direct (t : ℝ) : Floor (cR 3) t LR.direct ↔ t ≤ 3 :=
  floor_iff_of_min (C := cR 3) (l := LR.direct) (fun s b => by show (3:ℝ) ≤ wRd 3 LR.direct s b; simp [wRd])
    (0 : Fin 3) (0 : Fin 3) (by show wRd 3 LR.direct 0 0 = 3; simp [wRd]) t

theorem cR3_floor_gov (t : ℝ) : Floor (cR 3) t LR.gov ↔ t ≤ 1 :=
  floor_iff_of_min (C := cR 3) (l := LR.gov)
    (fun s b => by show (1:ℝ) ≤ wRd 3 LR.gov s b; simp only [wRd]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wRd 3 LR.gov 0 0 = 1; simp [wRd]) t

theorem cR3_cascade (I : Institutions (cR 3)) :
    (∀ t, t ≤ 1 → (cR 3).Cascade I t = {LR.gov, LR.direct}) ∧
    (∀ t, 3 < t → (cR 3).Cascade I t = {LR.gov, LR.direct}) ∧
    (∀ t, 1 < t → t ≤ 3 → (cR 3).Cascade I t = {LR.direct}) :=
  cR3_plain.cascade_pair_band I (by rw [cR3_J, Set.pair_comm]) (iff_of_true (cR3_vp _) (cR3_vp _)) cR3_floor_gov
    cR3_floor_direct (by norm_num)

end Aid

section Automation

open BasicIncome BasicIncome.Models

noncomputable abbrev cA := autoC 1 (3 / 2) 1

theorem cA_plain : Plain cA := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cA_J : {l | cA.Justified l} = ({(1 / 2 : ℝ), 3 / 2} : Set ℝ) := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [auto_instances.2.1 p]
  norm_num

theorem welA_keep_val (b : Worlds.Gen3.B3) : (2 / 3 : ℝ) ≤ welA 1 (3 / 2) 1 (1 / 2) b := by
  fin_cases b <;> simp [welA, floorP, nWork] <;> norm_num

theorem welA_ubi_val (b : Worlds.Gen3.B3) : welA 1 (3 / 2) 1 (3 / 2) b = 5 / 6 := by
  rw [welA_equal one_pos b]; norm_num

theorem cA_vp (p : ℝ) (hp : p = 1 / 2 ∨ p = 3 / 2) : VeiledProtects cA p :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(welA 1 (3 / 2) 1 p b)) 0 = 0
    rcases hp with rfl | rfl
    · have := welA_keep_val b; exact max_eq_right (by linarith)
    · rw [welA_ubi_val]; norm_num

theorem cA_floor_keep (t : ℝ) : Floor cA t (1 / 2) ↔ t ≤ 2 / 3 :=
  floor_iff_of_min (C := cA) (l := (1 / 2 : ℝ)) (fun _ b => welA_keep_val b) (0 : Fin 3) (2 : Worlds.Gen3.B3)
    (by show welA 1 (3 / 2) 1 (1 / 2) 2 = 2 / 3; simp [welA, floorP, nWork]; norm_num) t

theorem cA_floor_ubi (t : ℝ) : Floor cA t (3 / 2) ↔ t ≤ 5 / 6 :=
  floor_iff_of_min (C := cA) (l := (3 / 2 : ℝ)) (fun _ b => (welA_ubi_val b).ge) (0 : Fin 3) (2 : Worlds.Gen3.B3)
    (welA_ubi_val 2) t

theorem cA_cascade (I : Institutions cA) :
    (∀ t, t ≤ 2 / 3 → cA.Cascade I t = {1 / 2, 3 / 2}) ∧ (∀ t, 5 / 6 < t → cA.Cascade I t = {1 / 2, 3 / 2}) ∧
      (∀ t, 2 / 3 < t → t ≤ 5 / 6 → cA.Cascade I t = {3 / 2}) :=
  cA_plain.cascade_pair_band I cA_J (iff_of_true (cA_vp _ (Or.inl rfl)) (cA_vp _ (Or.inr rfl))) cA_floor_keep
    cA_floor_ubi (by norm_num)

end Automation

end Lex.CascadeSplitsI
