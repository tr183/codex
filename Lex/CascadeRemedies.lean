import Lex.CascadePlain
import Lex.EqualityII
import Lex.TaxAdmin
import Lex.Policing
import Lex.DoubleDistortion

namespace Lex.CascadeRemedies

open Contract MinCascade CascadePlain Finset

variable {W : World} {C : Contract W}

theorem filterOr_singleton (a : C.Law) (P : C.Law → Prop) : filterOr C {a} P = {a} := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, ?_⟩⟩
  rw [Set.mem_singleton_iff] at hl
  subst hl
  by_cases h : P l
  · exact Or.inl h
  · exact Or.inr fun l' hl' hp => h (by rw [Set.mem_singleton_iff] at hl'; exact hl' ▸ hp)

theorem cascade_of_single (I : Institutions C) (t : ℝ) {a : C.Law} (hJ : {k | C.Justified k} = {a}) :
    C.Cascade I t = {a} := by
  show stepFloor C I t _ = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [hJ, filterOr_singleton, filterOr_singleton, filterOr_singleton, filterOr_singleton, filterOr_singleton]

theorem cascade_of_step1 (I : Institutions C) (t : ℝ) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (ha : VeiledProtects C a) (hb : ¬ VeiledProtects C b) : C.Cascade I t = {a} := by
  show stepFloor C I t _ = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [hJ, SettledFamilies.filterOr_pair ha hb, filterOr_singleton, filterOr_singleton, filterOr_singleton,
    filterOr_singleton]

theorem undom_pair_single {α : Type*} {Ps : List (α → Prop)} {Q : α → Prop} (hQ : Q ∈ Ps) {a b : α}
    (same : ∀ P ∈ Ps, P ≠ Q → (P a ↔ P b)) (ha : ¬ Q a) (hb : Q b) : undom Ps {a, b} = {b} := by
  have dom : Dom Ps a b := by
    refine ⟨fun P hP hPa => ?_, Q, hQ, hb, ha⟩
    by_cases e : P = Q
    · subst e; exact hb
    · exact (same P hP e).1 hPa
  have ndom : ¬ Dom Ps b a := fun ⟨h, _⟩ => ha (h _ hQ hb)
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | rfl, hnd⟩
    · exact absurd dom (hnd _ (Or.inr rfl))
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro c (rfl | rfl)
    · exact ndom
    · rintro ⟨-, P, -, hP, hn⟩; exact hn hP

section Remedial

open EqualityII EqualityII.Models

theorem cS_plain : Plain cS := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cS_J : {l | cS.Justified l} = ({LS.surplus, LS.equal} : Set LS) := by
  ext l; cases l <;> simp [split_results.1, split_results.2.1]

theorem cS_suffering_zero (l : LS) (s : Fin 3) (b : Fin 3) : cS.suffering l s b = 0 := by
  show max (-(wS l s b)) 0 = 0
  cases l <;> simp only [wS] <;> split_ifs <;> norm_num

theorem cS_vp (l : LS) : VeiledProtects cS l := veiledProtects_of_suffering_zero (cS_suffering_zero l)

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

theorem cS_cascade_alike (I : Institutions cS) {t : ℝ} (ht : t ≤ 0 ∨ 1 < t) :
    cS.Cascade I t = {l | cS.Justified l} := by
  rw [cS_J]
  rcases ht with ht | ht
  · exact (cS_cascade I).1 t ht
  · exact (cS_cascade I).2.1 t ht

end Remedial

section Separation

open EqualityII EqualityII.Models

theorem cF_J : {l | cF.Justified l} = ({LF.indiv} : Set LF) := by
  ext l; cases l <;> simp [f_results.1, f_results.2.1]

theorem cF_cascade (I : Institutions cF) (t : ℝ) : cF.Cascade I t = {LF.indiv} := cascade_of_single I t cF_J

end Separation

section Gaar

open Worlds TaxAdmin

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cGA : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit (wGA 2) (fun _ _ _ => ()) (fun _ _ => True)

theorem gaar_J : {l | (cGA (kd := kd) (hna := hna)).Justified l} = ({true, false} : Set Bool) := by
  have hid : ∀ T, (cGA (kd := kd) (hna := hna)).value T id true < (cGA (kd := kd) (hna := hna)).value T id false :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp [wGA]
      norm_num
  have hmin : ∀ T, (cGA (kd := kd) (hna := hna)).value T (fun x => min x (-2)) false <
      (cGA (kd := kd) (hna := hna)).value T (fun x => min x (-2)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp [wGA]
    norm_num
  have j0 := (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid))
  have j1 := (mk3_justified_iff _ _ _ true).2
    (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin))
  ext l; cases l <;> simp [j0, j1]

theorem gaar_valueP (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 × Unit → Fin 3 → ℝ) :
    valueP (cGA (kd := kd) (hna := hna)) T φ v = ∑ s : Fin 3 × Unit, (φ (v s 0) + φ (v s 1) + φ (v s 2)) := by
  simp only [valueP, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by simp

theorem gaar_negS_false (s : Fin 3 × Unit) :
    negS (cGA (kd := kd) (hna := hna)) false s 0 = -3 ∧ negS (cGA (kd := kd) (hna := hna)) false s 1 = 0 ∧
      negS (cGA (kd := kd) (hna := hna)) false s 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> show -max (-(wGA 2 false s _)) 0 = _ <;> norm_num [wGA]

theorem gaar_negS_true (s : Fin 3 × Unit) :
    negS (cGA (kd := kd) (hna := hna)) true s 0 = 0 ∧ negS (cGA (kd := kd) (hna := hna)) true s 1 = -2 ∧
      negS (cGA (kd := kd) (hna := hna)) true s 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> show -max (-(wGA 2 true s _)) 0 = _ <;> norm_num [wGA]

theorem gaar_vSuperior : VSuperior (cGA (kd := kd) (hna := hna)) true false := by
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [gaar_valueP, gaar_valueP]
    refine sum_le_sum fun s _ => ?_
    obtain ⟨a0, a1, a2⟩ := gaar_negS_false (kd := kd) (hna := hna) s
    obtain ⟨b0, b1, b2⟩ := gaar_negS_true (kd := kd) (hna := hna) s
    rw [a0, a1, a2, b0, b1, b2]
    have := hφ.1 (show (-3 : ℝ) ≤ -2 by norm_num)
    linarith
  · rw [gaar_valueP, gaar_valueP]
    refine sum_lt_sum_of_nonempty univ_nonempty fun s _ => ?_
    obtain ⟨a0, a1, a2⟩ := gaar_negS_false (kd := kd) (hna := hna) s
    obtain ⟨b0, b1, b2⟩ := gaar_negS_true (kd := kd) (hna := hna) s
    rw [a0, a1, a2, b0, b1, b2]
    norm_num

theorem gaar_not_vp_specific : ¬ VeiledProtects (cGA (kd := kd) (hna := hna)) false := by
  refine not_veiledProtects (Set.mem_univ true) gaar_vSuperior (s₀ := ((0 : Fin 3), ())) (x := (0 : Fin 3)) ?_
    (fun h => h)
  show max (-(wGA 2 true _ 0)) 0 < max (-(wGA 2 false _ 0)) 0
  norm_num [wGA]

theorem gaar_vp_rule : VeiledProtects (cGA (kd := kd) (hna := hna)) true := by
  refine veiledProtects_of_not fun l' _ hs => ?_
  cases l'
  · exact vSuperior_asymm gaar_vSuperior hs
  · exact vSuperior_irrefl _ hs

theorem gaar_cascade (I : Institutions (cGA (kd := kd) (hna := hna))) (t : ℝ) :
    (cGA (kd := kd) (hna := hna)).Cascade I t = {true} :=
  cascade_of_step1 I t gaar_J gaar_vp_rule gaar_not_vp_specific

end Gaar

section Surveillance

open Worlds Policing.Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cSS : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wSS (fun _ _ _ => ()) (fun _ _ => True)

theorem cSS_plain : Plain (cSS (kd := kd) (hna := hna)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cSS_J : {l | (cSS (kd := kd) (hna := hna)).Justified l} = ({true, false} : Set Bool) := by
  have hU : ∀ T, (cSS (kd := kd) (hna := hna)).value T id true < (cSS (kd := kd) (hna := hna)).value T id false :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wSS]
  have hM : ∀ T, (cSS (kd := kd) (hna := hna)).value T (fun x => min x (-1/4)) false <
      (cSS (kd := kd) (hna := hna)).value T (fun x => min x (-1/4)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSS]
  have j1 := (mk3_justified_iff _ _ _ true).2
    (not_superior_of_lt (chooser_min (-1/4)) (Filter.Eventually.of_forall hM))
  have j0 := (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  ext l; cases l <;> simp [j0, j1]

theorem wSS_nonpos (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : wSS l s b ≤ 0 := by
  unfold wSS; split_ifs <;> norm_num

theorem cSS_welfare_neg (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    (cSS (kd := kd) (hna := hna)).welfare l s b = -(cSS (kd := kd) (hna := hna)).suffering l s b := by
  show wSS l s b = -max (-(wSS l s b)) 0
  rw [max_eq_left (by linarith [wSS_nonpos l s b])]
  ring

theorem cSS_vp (l : Bool) : VeiledProtects (cSS (kd := kd) (hna := hna)) l := by
  have hj : (cSS (kd := kd) (hna := hna)).Justified l := by
    have : l ∈ ({true, false} : Set Bool) := by cases l <;> simp
    rw [← cSS_J] at this; exact this
  exact veiledProtects_of_justified_welfare_neg (fun l s b => cSS_welfare_neg l s b) hj

theorem cSS_floor_surv (t : ℝ) : Floor (cSS (kd := kd) (hna := hna)) t true ↔ t ≤ -6/5 :=
  floor_iff_of_min (C := cSS (kd := kd) (hna := hna)) (l := true)
    (fun s b => by
      show (-6/5 : ℝ) ≤ wSS true s b
      rcases s with ⟨j, u⟩
      unfold wSS; split_ifs <;> norm_num at *)
    ((0 : Fin 3), ()) (1 : Fin 3) (by show wSS true ((0 : Fin 3), ()) 1 = -6/5; norm_num [wSS]) t

theorem cSS_floor_rule (t : ℝ) : Floor (cSS (kd := kd) (hna := hna)) t false ↔ t ≤ -1 :=
  floor_iff_of_min (C := cSS (kd := kd) (hna := hna)) (l := false)
    (fun s b => by
      show (-1 : ℝ) ≤ wSS false s b
      rcases s with ⟨j, u⟩
      unfold wSS; split_ifs <;> norm_num at *)
    ((1 : Fin 3), ()) (2 : Fin 3) (by show wSS false ((1 : Fin 3), ()) 2 = -1; norm_num [wSS]) t

theorem cSS_cascade (I : Institutions (cSS (kd := kd) (hna := hna))) :
    (∀ t, t ≤ -6/5 → (cSS (kd := kd) (hna := hna)).Cascade I t = {true, false}) ∧
    (∀ t, -1 < t → (cSS (kd := kd) (hna := hna)).Cascade I t = {true, false}) ∧
    (∀ t, -6/5 < t → t ≤ -1 → (cSS (kd := kd) (hna := hna)).Cascade I t = {false}) :=
  cSS_plain.cascade_pair_band I cSS_J (iff_of_true (cSS_vp _) (cSS_vp _)) cSS_floor_surv cSS_floor_rule
    (by norm_num)

end Surveillance

section Exception

open Worlds Worlds.Gen3 DoubleDistortion DoubleDistortion.Models

noncomputable abbrev cX : Contract world := econS Bool Set.univ wX

theorem cX_plain : Plain cX := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cX_J : {l | cX.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [exception_split.1, exception_split.2.1]

theorem wX_nonneg (l : Bool) (s : Fin 3) (b : B3) : 0 ≤ wX l s b := by
  unfold wX; cases l <;> fin_cases b <;> simp

theorem cX_vp (l : Bool) : VeiledProtects cX l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wX l s b)) 0 = 0
    exact max_eq_right (by linarith [wX_nonneg l s b])

theorem cX_floor (l : Bool) (t : ℝ) : Floor cX t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cX) (l := l) (fun s b => wX_nonneg l s b) (0 : Fin 3) (2 : B3)
    (by show wX l 0 2 = 0; cases l <;> simp [wX]) t

theorem cX_cascade (I : Institutions cX) (t : ℝ) : cX.Cascade I t = {false, true} :=
  cX_plain.cascade_pair_same I t cX_J (iff_of_true (cX_vp _) (cX_vp _)) (cX_floor false) (cX_floor true)

theorem cX_undom (I : Institutions cX) (t : ℝ) :
    undom (TieBreaks.tests cX I t) {false, true} = {false, true} :=
  cX_plain.undom_pair_tie I t exception_split.1 exception_split.2.1 (iff_of_true (cX_vp _) (cX_vp _))
    (by rw [cX_floor, cX_floor])

end Exception

end Lex.CascadeRemedies
