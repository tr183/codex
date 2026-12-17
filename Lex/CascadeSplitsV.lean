import Lex.CascadePlain
import Lex.OrderOnSplits
import Lex.Education
import Lex.BasicIncome
import Lex.Regulation
import Lex.Succession
import Lex.TaxAdmin
import Lex.Concentration
import Lex.StandardsBurdens

namespace Lex.CascadeSplitsV

open Contract MinCascade CascadePlain

theorem filterOr_singleton {W : World} {C : Contract W} (x : C.Law) (P : C.Law → Prop) : filterOr C {x} P = {x} :=
  filterOr_eq_self fun a ha b hb => by
    rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact Iff.rfl

section Heir

open Worlds.Space4 Rectification Rectification.Models OrderOnSplits

theorem heir_plain : Plain cD := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem heir_vp (l : Bool) : VeiledProtects cD l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wD l s b)) 0 = 0
    rw [max_eq_right (by linarith [wD_nonneg l s b])]

theorem heir_cascade (I : Institutions cD) :
    (∀ t, t ≤ 0 → cD.Cascade I t = {false, true}) ∧ (∀ t, 5 < t → cD.Cascade I t = {false, true}) ∧
      (∀ t, 0 < t → t ≤ 5 → cD.Cascade I t = {true}) :=
  heir_plain.cascade_pair_band I (by rw [heir_J, Set.pair_comm]) (iff_of_true (heir_vp _) (heir_vp _))
    heir_floor_false heir_floor_true (by norm_num)

end Heir

section Vouchers

open Education Education.Models

theorem v2_plain : Plain cV2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem v2_J : {l | cV2.Justified l} = ({LP.prov, LP.vouchers} : Set LP) := by
  ext l; cases l <;> simp [v2_results.1, v2_results.2.1]

theorem v2_vp (l : LP) : VeiledProtects cV2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wV2 l s b)) 0 = 0
    cases l <;> simp only [wV2] <;> (try split_ifs) <;> norm_num

theorem v2_floor_prov (t : ℝ) : Floor cV2 t LP.prov ↔ t ≤ 4 :=
  floor_iff_of_min (C := cV2) (l := LP.prov)
    (fun s b => by show (4 : ℝ) ≤ wV2 LP.prov s b; simp only [wV2]; split_ifs <;> norm_num) (2 : Fin 3) (0 : Fin 3)
    (by show wV2 LP.prov 2 0 = 4; simp [wV2]) t

theorem v2_floor_vouchers (t : ℝ) : Floor cV2 t LP.vouchers ↔ t ≤ 6 :=
  floor_iff_of_min (C := cV2) (l := LP.vouchers)
    (fun s b => by show (6 : ℝ) ≤ wV2 LP.vouchers s b; simp [wV2]) (2 : Fin 3) (0 : Fin 3)
    (by show wV2 LP.vouchers 2 0 = 6; simp [wV2]) t

theorem v2_cascade (I : Institutions cV2) :
    (∀ t, t ≤ 4 → cV2.Cascade I t = {LP.prov, LP.vouchers}) ∧
      (∀ t, 6 < t → cV2.Cascade I t = {LP.prov, LP.vouchers}) ∧
      (∀ t, 4 < t → t ≤ 6 → cV2.Cascade I t = {LP.vouchers}) :=
  v2_plain.cascade_pair_band I v2_J (iff_of_true (v2_vp _) (v2_vp _)) v2_floor_prov v2_floor_vouchers (by norm_num)

theorem v2_undom (I : Institutions cV2) (t : ℝ) :
    ((t ≤ 4 ∨ 6 < t) → undom (TieBreaks.tests cV2 I t) {LP.prov, LP.vouchers} = {LP.prov, LP.vouchers}) ∧
      (4 < t → t ≤ 6 → undom (TieBreaks.tests cV2 I t) {LP.prov, LP.vouchers} = {LP.vouchers}) := by
  refine ⟨fun h => v2_plain.undom_pair_tie I t v2_results.1 v2_results.2.1 (iff_of_true (v2_vp _) (v2_vp _)) ?_,
    fun h1 h2 => v2_plain.undom_pair_floor I t v2_results.1 v2_results.2.1 (iff_of_true (v2_vp _) (v2_vp _))
      (by rw [v2_floor_prov]; linarith) ((v2_floor_vouchers t).2 h2)⟩
  rw [v2_floor_prov, v2_floor_vouchers]
  rcases h with h | h
  · exact iff_of_true h (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

theorem v1_cascade (I : Institutions cV1) (t : ℝ) : cV1.Cascade I t = {LV.openAd} := by
  have hJ : {l | cV1.Justified l} = ({LV.openAd} : Set LV) := by
    ext l; cases l <;> simp [v1_results.1, v1_results.2.1, v1_results.2.2.1]
  show stepFloor cV1 I t {l | cV1.Justified l} = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [hJ]
  iterate 5 erw [filterOr_singleton]

end Vouchers

section Basic

open Education Education.Models

theorem e2_plain : Plain cE2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem e2_J : {l | cE2.Justified l} = ({LE.priv, LE.basic} : Set LE) := by
  ext l; cases l <;> simp [e2_results.1, e2_results.2.1]

theorem e2_vp (l : LE) : VeiledProtects cE2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wE2 l s b)) 0 = 0
    cases l <;> simp only [wE2] <;> (try split_ifs) <;> norm_num

theorem e2_floor_priv (t : ℝ) : Floor cE2 t LE.priv ↔ t ≤ 2 :=
  floor_iff_of_min (C := cE2) (l := LE.priv)
    (fun s b => by show (2 : ℝ) ≤ wE2 LE.priv s b; simp only [wE2]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wE2 LE.priv 0 0 = 2; simp [wE2]) t

theorem e2_floor_basic (t : ℝ) : Floor cE2 t LE.basic ↔ t ≤ 6 :=
  floor_iff_of_min (C := cE2) (l := LE.basic)
    (fun s b => by show (6 : ℝ) ≤ wE2 LE.basic s b; simp [wE2]) (0 : Fin 3) (0 : Fin 3)
    (by show wE2 LE.basic 0 0 = 6; simp [wE2]) t

theorem e2_cascade (I : Institutions cE2) :
    (∀ t, t ≤ 2 → cE2.Cascade I t = {LE.priv, LE.basic}) ∧
      (∀ t, 6 < t → cE2.Cascade I t = {LE.priv, LE.basic}) ∧
      (∀ t, 2 < t → t ≤ 6 → cE2.Cascade I t = {LE.basic}) :=
  e2_plain.cascade_pair_band I e2_J (iff_of_true (e2_vp _) (e2_vp _)) e2_floor_priv e2_floor_basic (by norm_num)

end Basic

section Income

open BasicIncome BasicIncome.Models

noncomputable abbrev cA2 := K3 Bool Set.univ vA2

theorem a2_plain : Plain cA2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem a2_J : {l | cA2.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [a2_results.1, a2_results.2.1]

theorem vA2_nonneg (l : Bool) (b : Fin 3) : 0 ≤ vA2 l b := by
  cases l <;> fin_cases b <;> norm_num [vA2]

theorem a2_vp (l : Bool) : VeiledProtects cA2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(vA2 l b)) 0 = 0
    rw [max_eq_right (by linarith [vA2_nonneg l b])]

theorem a2_floor_false (t : ℝ) : Floor cA2 t false ↔ t ≤ 3 / 10 :=
  floor_iff_of_min (C := cA2) (l := false)
    (fun s b => by show (3 / 10 : ℝ) ≤ vA2 false b; fin_cases b <;> norm_num [vA2]) (0 : Fin 3) (2 : Fin 3)
    (by show vA2 false 2 = 3 / 10; norm_num [vA2]) t

theorem a2_floor_true (t : ℝ) : Floor cA2 t true ↔ t ≤ 5 / 6 :=
  floor_iff_of_min (C := cA2) (l := true)
    (fun s b => by show (5 / 6 : ℝ) ≤ vA2 true b; fin_cases b <;> norm_num [vA2]) (0 : Fin 3) (2 : Fin 3)
    (by show vA2 true 2 = 5 / 6; norm_num [vA2]) t

theorem a2_cascade (I : Institutions cA2) :
    (∀ t, t ≤ 3 / 10 → cA2.Cascade I t = {false, true}) ∧ (∀ t, 5 / 6 < t → cA2.Cascade I t = {false, true}) ∧
      (∀ t, 3 / 10 < t → t ≤ 5 / 6 → cA2.Cascade I t = {true}) :=
  a2_plain.cascade_pair_band I a2_J (iff_of_true (a2_vp _) (a2_vp _)) a2_floor_false a2_floor_true (by norm_num)

theorem a2_undom (I : Institutions cA2) (t : ℝ) :
    ((t ≤ 3 / 10 ∨ 5 / 6 < t) → undom (TieBreaks.tests cA2 I t) {false, true} = {false, true}) ∧
      (3 / 10 < t → t ≤ 5 / 6 → undom (TieBreaks.tests cA2 I t) {false, true} = {true}) := by
  refine ⟨fun h => a2_plain.undom_pair_tie I t a2_results.2.1 a2_results.1 (iff_of_true (a2_vp _) (a2_vp _)) ?_,
    fun h1 h2 => a2_plain.undom_pair_floor I t a2_results.2.1 a2_results.1 (iff_of_true (a2_vp _) (a2_vp _))
      (by rw [a2_floor_false]; linarith) ((a2_floor_true t).2 h2)⟩
  rw [a2_floor_false, a2_floor_true]
  rcases h with h | h
  · exact iff_of_true h (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

end Income

section Hearing

open ThreeActors.Courts3

noncomputable abbrev cH := CD (1 / 2) (by norm_num) ({0, 1} : Set (Fin 3))

theorem hearing_plain : Plain cH := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem hearing_J : {l | cH.Justified l} = ({0, 1} : Set (Fin 3)) := by
  ext l
  refine ⟨fun h => h.1, ?_⟩
  rintro (rfl | h)
  · exact Regulation.Models.hearing_band_model.2.1
  · rw [Set.mem_singleton_iff] at h; subst h; exact Regulation.Models.hearing_band_model.2.2

theorem hearing_vp {l : Fin 3} (h : l ∈ ({0, 1} : Set (Fin 3))) : VeiledProtects cH l := by
  rw [← hearing_J] at h
  exact veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) h

theorem hearing_floor0 (t : ℝ) : Floor cH t 0 ↔ t ≤ -2 :=
  floor_iff_of_min (C := cH) (l := 0)
    (fun s b => by show (-2 : ℝ) ≤ -σD (1 / 2) 0 s b; unfold σD; split_ifs <;> norm_num at *)
    ((0 : Fin 3), (0 : Fin 4)) (0 : Fin 3) (by show -σD (1 / 2) 0 ((0 : Fin 3), (0 : Fin 4)) 0 = -2; norm_num [σD]) t

theorem hearing_floor1 (t : ℝ) : Floor cH t 1 ↔ t ≤ -2 :=
  floor_iff_of_min (C := cH) (l := 1)
    (fun s b => by show (-2 : ℝ) ≤ -σD (1 / 2) 1 s b; unfold σD; split_ifs <;> norm_num at *)
    ((0 : Fin 3), (0 : Fin 4)) (0 : Fin 3) (by show -σD (1 / 2) 1 ((0 : Fin 3), (0 : Fin 4)) 0 = -2; norm_num [σD]) t

theorem hearing_cascade (I : Institutions cH) (t : ℝ) : cH.Cascade I t = ({0, 1} : Set (Fin 3)) :=
  hearing_plain.cascade_pair_same I t hearing_J
    (iff_of_true (hearing_vp (Or.inl rfl)) (hearing_vp (Or.inr rfl))) hearing_floor0 hearing_floor1

theorem hearing_undom (I : Institutions cH) (t : ℝ) :
    undom (TieBreaks.tests cH I t) ({0, 1} : Set (Fin 3)) = {0, 1} :=
  hearing_plain.undom_pair_tie I t Regulation.Models.hearing_band_model.2.1
    Regulation.Models.hearing_band_model.2.2 (iff_of_true (hearing_vp (Or.inl rfl)) (hearing_vp (Or.inr rfl)))
    (by rw [hearing_floor0, hearing_floor1])

end Hearing

section ForcedShare

open Worlds.Space4 Succession Succession.Models

noncomputable abbrev cF2 := spaceC Bool Set.univ wF2 fun _ _ => 2

theorem forced_plain : Plain cF2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem forced_J : {l | cF2.Justified l} = ({false, true} : Set Bool) := by
  have hfree : cF2.Justified false := ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact forcedShare_needs_transfers.2⟩
  ext l; cases l <;> simp [hfree, forcedShare_needs_transfers.1]

theorem wF2_nonneg (l : Bool) (s : Fin 4) (b : B4) : 0 ≤ wF2 l s b := by
  unfold wF2; split_ifs <;> norm_num

theorem forced_vp (l : Bool) : VeiledProtects cF2 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wF2 l s b)) 0 = 0
    rw [max_eq_right (by linarith [wF2_nonneg l s b])]

theorem forced_floor_free (t : ℝ) : Floor cF2 t false ↔ t ≤ 0 :=
  floor_iff_of_min (C := cF2) (l := false) (fun s b => wF2_nonneg false s b) (0 : Fin 4) (2 : B4)
    (by show wF2 false 0 2 = 0; norm_num [wF2]) t

theorem forced_floor_share (t : ℝ) : Floor cF2 t true ↔ t ≤ 1 :=
  floor_iff_of_min (C := cF2) (l := true)
    (fun s b => by show (1 : ℝ) ≤ wF2 true s b; unfold wF2; split_ifs <;> norm_num at *) (0 : Fin 4) (2 : B4)
    (by show wF2 true 0 2 = 1; norm_num [wF2]) t

theorem forced_cascade (I : Institutions cF2) :
    (∀ t, t ≤ 0 → cF2.Cascade I t = {false, true}) ∧ (∀ t, 1 < t → cF2.Cascade I t = {false, true}) ∧
      (∀ t, 0 < t → t ≤ 1 → cF2.Cascade I t = {true}) :=
  forced_plain.cascade_pair_band I forced_J (iff_of_true (forced_vp _) (forced_vp _)) forced_floor_free
    forced_floor_share (by norm_num)

end ForcedShare

section Publication

open TaxAdmin Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cPB (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 1 2) (fun _ _ _ => ()) (fun _ _ => True)

theorem pb_J : {l | (cPB kd hna).Justified l} = ({false, true} : Set Bool) := by
  have hid : ∀ T, (cPB kd hna).value T id false < (cPB kd hna).value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
    norm_num
  have hmin : ∀ T, (cPB kd hna).value T (fun x => min x 0) true < (cPB kd hna).value T (fun x => min x 0) false :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
  have j0 : (cPB kd hna).Justified false :=
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin))
  have j1 : (cPB kd hna).Justified true :=
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid))
  ext l; cases l <;> simp [j0, j1]

theorem pb_vp_secrecy : VeiledProtects (cPB kd hna) false :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wPB 1 2 false s b)) 0 = 0
    fin_cases b <;> simp [wPB]

theorem pb_not_vp_publication : ¬ VeiledProtects (cPB kd hna) true := by
  refine not_veiledProtects_of_lt (l' := false) (Set.mem_univ _) (fun s b => ?_) (s₀ := ((2 : Fin 3), ()))
    (x := (0 : Fin 3)) ?_ (fun h => h)
  · show max (-(wPB 1 2 false s b)) 0 ≤ max (-(wPB 1 2 true s b)) 0
    rw [show max (-(wPB 1 2 false s b)) 0 = 0 by fin_cases b <;> simp [wPB]]
    exact le_max_right _ _
  · show max (-(wPB 1 2 false ((2 : Fin 3), ()) 0)) 0 < max (-(wPB 1 2 true ((2 : Fin 3), ()) 0)) 0
    norm_num [wPB]

theorem pb_cascade (I : Institutions (cPB kd hna)) (t : ℝ) : (cPB kd hna).Cascade I t = {false} := by
  show stepFloor (cPB kd hna) I t {l | (cPB kd hna).Justified l} = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [pb_J, SettledFamilies.filterOr_pair pb_vp_secrecy pb_not_vp_publication]
  iterate 4 erw [filterOr_singleton]

end Publication

section Monopoly

open Concentration Concentration.Models

noncomputable abbrev cMon := contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩

theorem mon_J : {l | cMon.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [monopoly_open.1, monopoly_open.2]

theorem mon_vp_many : VeiledProtects cMon false :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wel gM wM false s)) 0 = 0
    unfold wel; split_ifs <;> norm_num [gM, wM]

theorem mon_not_vp_one : ¬ VeiledProtects cMon true := by
  refine not_veiledProtects_of_lt (l' := false) (Set.mem_univ _) (fun s b => ?_) (s₀ := ((0 : Fin 2), (1 : Fin 2)))
    (x := (0 : Fin 2)) ?_ (fun h => h)
  · show max (-(wel gM wM false s)) 0 ≤ max (-(wel gM wM true s)) 0
    rw [show max (-(wel gM wM false s)) 0 = 0 by unfold wel; split_ifs <;> norm_num [gM, wM]]
    exact le_max_right _ _
  · show max (-(wel gM wM false ((0 : Fin 2), (1 : Fin 2)))) 0 < max (-(wel gM wM true ((0 : Fin 2), (1 : Fin 2)))) 0
    norm_num [wel, gM, wM]

theorem mon_cascade (I : Institutions cMon) (t : ℝ) : cMon.Cascade I t = {false} := by
  show stepFloor cMon I t {l | cMon.Justified l} = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [mon_J, SettledFamilies.filterOr_pair mon_vp_many mon_not_vp_one]
  iterate 4 erw [filterOr_singleton]

end Monopoly

section Defence

open StandardsBurdens

variable {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal}

theorem defW_nonpos (l : Bool) (s : Fin 2 × Unit) (b : Fin 2) : defW l s b ≤ 0 := by
  unfold defW; split_ifs <;> norm_num

theorem def_plain : Plain (defC kd hna) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem def_J : {l | (defC kd hna).Justified l} = ({true, false} : Set Bool) := by
  have hc : ∀ s, (defB kd hna).claim s ↔ (defC kd hna).bad s (defB kd hna).defendant := by
    intro s
    show s.1 = 1 ↔ (1 : Fin 2) = s.1
    exact eq_comm
  have hx : ∀ s, (defC kd hna).bad s (defB kd hna).claimant ↔ ¬ (defC kd hna).bad s (defB kd hna).defendant := by
    intro s
    show (0 : Fin 2) = s.1 ↔ ¬ (1 : Fin 2) = s.1
    rcases s with ⟨j, u⟩
    fin_cases j <;> simp
  have hb := no_burden_of_balanced (defB kd hna)
    (PV_eq_PN_of_one_aggressor (fun b b' _ _ => by convert Criminal.mk2_chance_eq (fun _ : Unit => (1 : ℝ)) b b') _ hc hx
      trivial trivial)
  have h1 : ¬ (defC kd hna).Superior false true := hb.2
  have h2 : ¬ (defC kd hna).Superior true false := hb.1
  have j1 : (defC kd hna).Justified true := ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact h1
    · exact superior_irrefl _⟩
  have j0 : (defC kd hna).Justified false := ⟨Set.mem_univ _, fun l' _ => by
    cases l'
    · exact superior_irrefl _
    · exact h2⟩
  ext l; cases l <;> simp [j0, j1]

theorem def_welfare_neg (l : Bool) (s : (defC kd hna).State) (b : Fin 2) :
    (defC kd hna).welfare l s b = -(defC kd hna).suffering l s b := by
  show defW l s b = -max (-(defW l s b)) 0
  rw [max_eq_left (by linarith [defW_nonpos l s b])]; ring

theorem def_vp {l : Bool} : VeiledProtects (defC kd hna) l := by
  have h : l ∈ {l | (defC kd hna).Justified l} := by rw [def_J]; cases l <;> simp
  exact veiledProtects_of_justified_welfare_neg (fun l s b => def_welfare_neg l s b) h

theorem def_floor (l : Bool) (t : ℝ) : Floor (defC kd hna) t l ↔ t ≤ -1 := by
  cases l
  · exact floor_iff_of_min (C := defC kd hna) (l := false)
      (fun s b => by show (-1 : ℝ) ≤ defW false s b; unfold defW; split_ifs <;> norm_num)
      ((0 : Fin 2), ()) (1 : Fin 2) (by show defW false ((0 : Fin 2), ()) 1 = -1; norm_num [defW]) t
  · exact floor_iff_of_min (C := defC kd hna) (l := true)
      (fun s b => by show (-1 : ℝ) ≤ defW true s b; unfold defW; split_ifs <;> norm_num)
      ((1 : Fin 2), ()) (0 : Fin 2) (by show defW true ((1 : Fin 2), ()) 0 = -1; norm_num [defW]) t

theorem def_cascade (I : Institutions (defC kd hna)) (t : ℝ) : (defC kd hna).Cascade I t = {true, false} :=
  def_plain.cascade_pair_same I t def_J (iff_of_true def_vp def_vp) (def_floor true) (def_floor false)

theorem def_undom (I : Institutions (defC kd hna)) (t : ℝ) :
    undom (TieBreaks.tests (defC kd hna) I t) {true, false} = {true, false} := by
  have h : ∀ l : Bool, (defC kd hna).Justified l := fun l => by
    have : l ∈ {l | (defC kd hna).Justified l} := by rw [def_J]; cases l <;> simp
    exact this
  exact def_plain.undom_pair_tie I t (h true) (h false) (iff_of_true def_vp def_vp)
    (by rw [def_floor, def_floor])

end Defence

end Lex.CascadeSplitsV
