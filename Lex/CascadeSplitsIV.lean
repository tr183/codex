import Lex.CascadePlain
import Lex.CriminalGaps
import Lex.TaxBases
import Lex.DoubleDistortion
import Lex.SocialInsurance
import Lex.CorporationsIII
import Lex.Insurance

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Lex.CascadeSplitsIV

open Contract MinCascade CascadePlain Filter

section Generic

variable {W : World} {C : Contract W}

theorem cascade_eq_floor_of_plain (hP : Plain C) (I : Institutions C) (t : ℝ)
    (h0 : ∀ l, C.Justified l → VeiledProtects C l) :
    C.Cascade I t = filterOr C {l | C.Justified l} (Floor C t) := by
  have all : ∀ {P : C.Law → Prop}, (∀ l, C.Justified l → P l) →
      filterOr C {l | C.Justified l} P = {l | C.Justified l} := fun h =>
    filterOr_eq_self fun a ha b hb => iff_of_true (h a ha) (h b hb)
  show filterOr C (stepRights C I {l | C.Justified l}) (Floor C t) = _
  unfold stepRights stepChecks stepFreedom stepSuffering
  rw [all h0, all fun l _ => hP.wfs _ _ l,
    filterOr_eq_self fun a ha b hb => hP.checkedC_iff I.holder I.toControl ha hb,
    all (P := fun l => EqualRightsAmong C (Alike C l) l) fun l _ => hP.rights l]

end Generic

section Entity

open CriminalGaps.Models Worlds

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cEN : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wEN (fun _ _ _ => ()) (fun _ _ => True)

theorem cEN_plain : Plain (cEN (kd := kd) (hna := hna)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cEN_justified (l : Bool) : (cEN (kd := kd) (hna := hna)).Justified l := by
  rw [mk3_justified_iff]
  intro h
  cases l
  ·
    obtain ⟨T, hT⟩ := (h.1.apply _ chooser_id).exists
    rw [mk3_value, mk3_value] at hT
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at hT
    norm_num [wEN] at hT
  ·
    obtain ⟨T, hT⟩ := (h.1.apply _ (chooser_min 5)).exists
    rw [mk3_value, mk3_value] at hT
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at hT
    norm_num [wEN] at hT

theorem cEN_J : {l | (cEN (kd := kd) (hna := hna)).Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [cEN_justified]

theorem wEN_ge (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : 2 ≤ wEN l s b := by
  unfold wEN; split_ifs <;> norm_num

theorem cEN_vp (l : Bool) : VeiledProtects (cEN (kd := kd) (hna := hna)) l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wEN l s b)) 0 = 0
    exact max_eq_right (by linarith [wEN_ge l s b])

theorem cEN_floor_person (t : ℝ) : Floor (cEN (kd := kd) (hna := hna)) t false ↔ t ≤ 2 :=
  floor_iff_of_min (C := cEN (kd := kd) (hna := hna)) (l := false) (fun s b => wEN_ge false s b)
    ((0 : Fin 3), ()) (2 : Fin 3) (by show wEN false ((0 : Fin 3), ()) 2 = 2; simp [wEN]) t

theorem cEN_floor_entity (t : ℝ) : Floor (cEN (kd := kd) (hna := hna)) t true ↔ t ≤ 5 :=
  floor_iff_of_min (C := cEN (kd := kd) (hna := hna)) (l := true)
    (fun s b => by show (5 : ℝ) ≤ wEN true s b; unfold wEN; split_ifs <;> simp_all <;> norm_num)
    ((0 : Fin 3), ()) (2 : Fin 3) (by show wEN true ((0 : Fin 3), ()) 2 = 5; simp [wEN]) t

theorem entity_cascade (I : Institutions (cEN (kd := kd) (hna := hna))) :
    (∀ t, t ≤ 2 → (cEN (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
    (∀ t, 5 < t → (cEN (kd := kd) (hna := hna)).Cascade I t = {false, true}) ∧
    (∀ t, 2 < t → t ≤ 5 → (cEN (kd := kd) (hna := hna)).Cascade I t = {true}) :=
  cEN_plain.cascade_pair_band I cEN_J (iff_of_true (cEN_vp _) (cEN_vp _)) cEN_floor_person cEN_floor_entity
    (by norm_num)

end Entity

section Saez

open TaxBases.Models Worlds.Gen3

noncomputable abbrev cSz : Contract world := econS Bool Set.univ wSz

theorem cSz_plain : Plain cSz := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cSz_J : {l | cSz.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [saez_split.1, saez_split.2.1]

theorem wSz_ge (l : Bool) (s : Fin 3) (b : B3) : 1 ≤ wSz l s b := by
  unfold wSz; fin_cases b <;> cases l <;> norm_num

theorem cSz_vp (l : Bool) : VeiledProtects cSz l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wSz l s b)) 0 = 0
    exact max_eq_right (by linarith [wSz_ge l s b])

theorem cSz_floor_credit (t : ℝ) : Floor cSz t true ↔ t ≤ 1 :=
  floor_iff_of_min (C := cSz) (l := true) (fun s b => wSz_ge true s b) (0 : Fin 3) (2 : B3)
    (by show wSz true 0 2 = 1; simp [wSz]) t

theorem cSz_floor_nit (t : ℝ) : Floor cSz t false ↔ t ≤ 6 / 5 :=
  floor_iff_of_min (C := cSz) (l := false)
    (fun s b => by show (6 / 5 : ℝ) ≤ wSz false s b; unfold wSz; fin_cases b <;> norm_num) (0 : Fin 3) (2 : B3)
    (by show wSz false 0 2 = 6 / 5; simp [wSz]) t

theorem saez_cascade (I : Institutions cSz) :
    (∀ t, t ≤ 1 → cSz.Cascade I t = {true, false}) ∧ (∀ t, 6 / 5 < t → cSz.Cascade I t = {true, false}) ∧
      (∀ t, 1 < t → t ≤ 6 / 5 → cSz.Cascade I t = {false}) := by
  have hJ : {l | cSz.Justified l} = ({true, false} : Set Bool) := by rw [cSz_J, Set.pair_comm]
  exact cSz_plain.cascade_pair_band I hJ (iff_of_true (cSz_vp _) (cSz_vp _)) cSz_floor_credit cSz_floor_nit
    (by norm_num)

end Saez

section Exception

open DoubleDistortion.Models Worlds.Gen3

noncomputable abbrev cX : Contract world := econS Bool Set.univ wX

theorem cX_plain : Plain cX := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cX_J : {l | cX.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [exception_split.1, exception_split.2.1]

theorem wX_nonneg (l : Bool) (s : Fin 3) (b : B3) : 0 ≤ wX l s b := by
  unfold wX; fin_cases b <;> cases l <;> norm_num

theorem cX_vp (l : Bool) : VeiledProtects cX l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wX l s b)) 0 = 0
    exact max_eq_right (by linarith [wX_nonneg l s b])

theorem cX_floor (l : Bool) (t : ℝ) : Floor cX t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cX) (l := l) (fun s b => wX_nonneg l s b) (0 : Fin 3) (2 : B3)
    (by show wX l 0 2 = 0; cases l <;> simp [wX]) t

theorem exception_cascade (I : Institutions cX) (t : ℝ) : cX.Cascade I t = {false, true} :=
  cX_plain.cascade_pair_same I t cX_J (iff_of_true (cX_vp _) (cX_vp _)) (cX_floor false) (cX_floor true)

theorem exception_undom (I : Institutions cX) (t : ℝ) :
    undom (TieBreaks.tests cX I t) {false, true} = {false, true} :=
  cX_plain.undom_pair_tie I t exception_split.1 exception_split.2.1 (iff_of_true (cX_vp _) (cX_vp _))
    (by rw [cX_floor, cX_floor])

end Exception

section Pensions

open SocialInsurance.GenModels Worlds.Gens

theorem cP3_plain : Plain cP3 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cP3_J : {l | cP3.Justified l} = ({LP.payg, LP.funded} : Set LP) := by
  ext l; cases l <;> simp [p3_results.1, p3_results.2.1]

theorem wP3_ge (l : LP) (s : Fin 3) (b : ℕ × Fin 3) : 6 ≤ wP3 l s b := by
  cases l <;> simp only [wP3] <;> split_ifs <;> norm_num

theorem cP3_vp (l : LP) : VeiledProtects cP3 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wP3 l s b)) 0 = 0
    exact max_eq_right (by linarith [wP3_ge l s b])

theorem cP3_floor_funded (t : ℝ) : Floor cP3 t LP.funded ↔ t ≤ 6 :=
  floor_iff_of_min (C := cP3) (l := LP.funded) (fun s b => wP3_ge LP.funded s b) (0 : Fin 3) ((0 : ℕ), (0 : Fin 3))
    (by show wP3 LP.funded 0 (0, 0) = 6; simp [wP3]) t

theorem cP3_floor_payg (t : ℝ) : Floor cP3 t LP.payg ↔ t ≤ 7 :=
  floor_iff_of_min (C := cP3) (l := LP.payg)
    (fun s b => by show (7 : ℝ) ≤ wP3 LP.payg s b; simp only [wP3]; split_ifs <;> norm_num)
    (0 : Fin 3) ((0 : ℕ), (0 : Fin 3)) (by show wP3 LP.payg 0 (0, 0) = 7; simp [wP3]) t

theorem pensions_cascade (I : Institutions cP3) :
    (∀ t, t ≤ 6 → cP3.Cascade I t = {LP.funded, LP.payg}) ∧
    (∀ t, 7 < t → cP3.Cascade I t = {LP.funded, LP.payg}) ∧
    (∀ t, 6 < t → t ≤ 7 → cP3.Cascade I t = {LP.payg}) := by
  have hJ : {l | cP3.Justified l} = ({LP.funded, LP.payg} : Set LP) := by rw [cP3_J, Set.pair_comm]
  exact cP3_plain.cascade_pair_band I hJ (iff_of_true (cP3_vp _) (cP3_vp _)) cP3_floor_funded cP3_floor_payg
    (by norm_num)

theorem cP4_plain : Plain cP4 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cP4_justified (l : LB) : cP4.Justified l := by
  cases l
  · exact p4_results.2.2.1
  · exact p4_results.2.2.2.2.1
  · exact p4_results.2.2.2.1

theorem wP4_ge (l : LB) (s : Fin 3) (b : ℕ × Fin 3) : 9 ≤ wP4 l s b := by
  cases l <;> simp only [wP4] <;> (try split_ifs) <;> norm_num

theorem cP4_vp (l : LB) : VeiledProtects cP4 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wP4 l s b)) 0 = 0
    exact max_eq_right (by linarith [wP4_ge l s b])

theorem cP4_floor_keep (t : ℝ) : Floor cP4 t LB.keep ↔ t ≤ 10 :=
  floor_iff_of_min (C := cP4) (l := LB.keep) (fun _ _ => le_rfl) (0 : Fin 3) ((0 : ℕ), (0 : Fin 3)) rfl t

theorem cP4_floor_compensated (t : ℝ) : Floor cP4 t LB.compensated ↔ t ≤ 10 :=
  floor_iff_of_min (C := cP4) (l := LB.compensated) (fun _ _ => le_rfl) (0 : Fin 3) ((0 : ℕ), (0 : Fin 3)) rfl t

theorem cP4_floor_abolish (t : ℝ) : Floor cP4 t LB.abolish ↔ t ≤ 9 :=
  floor_iff_of_min (C := cP4) (l := LB.abolish) (fun s b => wP4_ge LB.abolish s b) (0 : Fin 3)
    ((0 : ℕ), (0 : Fin 3)) (by show wP4 LB.abolish 0 (0, 0) = 9; simp [wP4]) t

theorem breyer_cascade (I : Institutions cP4) :
    (∀ t, t ≤ 9 → cP4.Cascade I t = Set.univ) ∧ (∀ t, 10 < t → cP4.Cascade I t = Set.univ) ∧
      (∀ t, 9 < t → t ≤ 10 → cP4.Cascade I t = {LB.keep, LB.compensated}) := by
  have hJ : {l | cP4.Justified l} = Set.univ := Set.eq_univ_of_forall cP4_justified
  have e := fun t => cascade_eq_floor_of_plain cP4_plain I t fun l _ => cP4_vp l
  have fl : ∀ t (l : LB), Floor cP4 t l ↔ t ≤ (match l with | .abolish => 9 | _ => 10) := by
    intro t l; cases l
    · exact cP4_floor_keep t
    · exact cP4_floor_abolish t
    · exact cP4_floor_compensated t
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · rw [e, hJ]
    exact filterOr_eq_self fun a _ b _ => by
      rw [fl, fl]
      exact iff_of_true (by cases a <;> dsimp only <;> linarith) (by cases b <;> dsimp only <;> linarith)
  · rw [e, hJ]
    exact filterOr_eq_self fun a _ b _ => by
      rw [fl, fl]
      exact iff_of_false (by cases a <;> dsimp only <;> linarith) (by cases b <;> dsimp only <;> linarith)
  · rw [e, hJ]
    have hk : Floor cP4 t LB.keep := (cP4_floor_keep t).2 h2
    ext l
    cases l
    · exact iff_of_true ⟨Set.mem_univ _, Or.inl hk⟩ (Or.inl rfl)
    · refine iff_of_false (fun h => ?_) (by simp)
      rcases h.2 with h | h
      · exact absurd ((cP4_floor_abolish t).1 h) (not_le.2 h1)
      · exact h _ (Set.mem_univ _) hk
    · exact iff_of_true ⟨Set.mem_univ _, Or.inl ((cP4_floor_compensated t).2 h2)⟩ (Or.inr rfl)

end Pensions

section Freezeout

open CorporationsIII.Models Insolvency.Models

theorem cFO0_plain : Plain cFO0 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cFO0_J : {l | cFO0.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [tunnel_needed.2.1, tunnel_needed.2.2.1]

theorem wFO0_ge (l : Bool) (s : Fin 3) (b : B) : 2 ≤ wFO0 l s b := by
  cases l <;> simp only [wFO0] <;> split_ifs <;> norm_num

theorem cFO0_vp (l : Bool) : VeiledProtects cFO0 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wFO0 l s b)) 0 = 0
    exact max_eq_right (by linarith [wFO0_ge l s b])

theorem cFO0_floor_controller (t : ℝ) : Floor cFO0 t false ↔ t ≤ 2 :=
  floor_iff_of_min (C := cFO0) (l := false) (fun s b => wFO0_ge false s b) (0 : Fin 3) (1 : B)
    (by show wFO0 false 0 1 = 2; simp [wFO0]) t

theorem cFO0_floor_fair (t : ℝ) : Floor cFO0 t true ↔ t ≤ 4 :=
  floor_iff_of_min (C := cFO0) (l := true)
    (fun s b => by show (4 : ℝ) ≤ wFO0 true s b; simp only [wFO0]; split_ifs <;> norm_num) (0 : Fin 3) (1 : B)
    (by show wFO0 true 0 1 = 4; simp [wFO0]) t

theorem freezeout_cascade (I : Institutions cFO0) :
    (∀ t, t ≤ 2 → cFO0.Cascade I t = {false, true}) ∧ (∀ t, 4 < t → cFO0.Cascade I t = {false, true}) ∧
      (∀ t, 2 < t → t ≤ 4 → cFO0.Cascade I t = {true}) :=
  cFO0_plain.cascade_pair_band I cFO0_J (iff_of_true (cFO0_vp _) (cFO0_vp _)) cFO0_floor_controller
    cFO0_floor_fair (by norm_num)

end Freezeout

section Loaded

open Insurance.Models

theorem c3_plain : Plain c3 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem c3_J : {l | c3.Justified l} = ({L3.rated, L3.loaded} : Set L3) := by
  ext l; cases l <;> simp [m3_results.2.1, m3_results.2.2.1]

theorem w3_ge (l : L3) (s : Fin 3) (b : Worlds.Kinds.B) : 4 ≤ w3 l s b := by
  cases l <;> simp only [w3] <;> (try split_ifs) <;> norm_num

theorem c3_vp (l : L3) : VeiledProtects c3 l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(w3 l s b)) 0 = 0
    exact max_eq_right (by linarith [w3_ge l s b])

theorem c3_floor_rated (t : ℝ) : Floor c3 t L3.rated ↔ t ≤ 4 :=
  floor_iff_of_min (C := c3) (l := L3.rated) (fun s b => w3_ge L3.rated s b) (0 : Fin 3) (0 : Worlds.Kinds.B)
    (by show w3 L3.rated 0 0 = 4; simp [w3]) t

theorem c3_floor_loaded (t : ℝ) : Floor c3 t L3.loaded ↔ t ≤ 11 / 2 :=
  floor_iff_of_min (C := c3) (l := L3.loaded) (fun _ _ => le_rfl) (0 : Fin 3) (0 : Worlds.Kinds.B) rfl t

theorem loaded_cascade (I : Institutions c3) :
    (∀ t, t ≤ 4 → c3.Cascade I t = {L3.rated, L3.loaded}) ∧
    (∀ t, 11 / 2 < t → c3.Cascade I t = {L3.rated, L3.loaded}) ∧
    (∀ t, 4 < t → t ≤ 11 / 2 → c3.Cascade I t = {L3.loaded}) :=
  c3_plain.cascade_pair_band I c3_J (iff_of_true (c3_vp _) (c3_vp _)) c3_floor_rated c3_floor_loaded (by norm_num)

theorem loaded_undom_band (I : Institutions c3) {t : ℝ} (h1 : 4 < t) (h2 : t ≤ 11 / 2) :
    undom (TieBreaks.tests c3 I t) {L3.rated, L3.loaded} = {L3.loaded} :=
  c3_plain.undom_pair_floor I t m3_results.2.1 m3_results.2.2.1 (iff_of_true (c3_vp _) (c3_vp _))
    (fun h => absurd ((c3_floor_rated t).1 h) (not_le.2 h1)) ((c3_floor_loaded t).2 h2)

end Loaded

end Lex.CascadeSplitsIV
