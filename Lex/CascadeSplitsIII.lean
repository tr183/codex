import Lex.CascadePlain
import Lex.OrderOnSplits
import Lex.SocialInsurance
import Lex.Utilities
import Lex.Resources
import Lex.ContractsII
import Lex.Education
import Lex.Bottlenecks
import Lex.Concentration
import Lex.Defences

namespace Lex.CascadeSplitsIII

open Contract MinCascade CascadePlain

variable {W : World}

theorem filterOr_singleton {C : Contract W} (a : C.Law) (P : C.Law → Prop) : filterOr C {a} P = {a} :=
  filterOr_eq_self fun x hx y hy => by
    rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact Iff.rfl

theorem cascade_of_step1 {C : Contract W} (I : Institutions C) (t : ℝ) {a : C.Law}
    (h : stepSuffering C {k | C.Justified k} = {a}) : C.Cascade I t = {a} := by
  show stepFloor C I t {k | C.Justified k} = {a}
  unfold stepFloor stepRights stepChecks stepFreedom
  rw [h, filterOr_singleton, filterOr_singleton, filterOr_singleton, filterOr_singleton]

theorem stepSuffering_pair {C : Contract W} {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (ha : VeiledProtects C a) (hb : ¬ VeiledProtects C b) : stepSuffering C {k | C.Justified k} = {a} := by
  unfold stepSuffering
  rw [hJ]
  exact General.filterOr_pair ha hb

theorem undom_pair_band {C : Contract W} (hP : Plain C) (I : Institutions C) {a b : C.Law} (ja : C.Justified a)
    (jb : C.Justified b) (h0 : VeiledProtects C a ↔ VeiledProtects C b) {ma mb : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ ma) (hfb : ∀ t, Floor C t b ↔ t ≤ mb) (hlt : ma < mb) :
    (∀ t, t ≤ ma → undom (TieBreaks.tests C I t) {a, b} = {a, b}) ∧
      (∀ t, mb < t → undom (TieBreaks.tests C I t) {a, b} = {a, b}) ∧
      (∀ t, ma < t → t ≤ mb → undom (TieBreaks.tests C I t) {a, b} = {b}) := by
  refine ⟨fun t ht => hP.undom_pair_tie I t ja jb h0 ?_, fun t ht => hP.undom_pair_tie I t ja jb h0 ?_,
    fun t h1 h2 => hP.undom_pair_floor I t ja jb h0 ?_ ?_⟩
  · rw [hfa, hfb]; exact iff_of_true ht (by linarith)
  · rw [hfa, hfb]; exact iff_of_false (by linarith) (by linarith)
  · rw [hfa]; linarith
  · rw [hfb]; exact h2

theorem pair_same {C : Contract W} (hP : Plain C) (I : Institutions C) (t : ℝ) {a b : C.Law}
    (hJ : {k | C.Justified k} = {a, b}) (h0 : VeiledProtects C a ↔ VeiledProtects C b) {m : ℝ}
    (hfa : ∀ t, Floor C t a ↔ t ≤ m) (hfb : ∀ t, Floor C t b ↔ t ≤ m) :
    C.Cascade I t = {a, b} ∧ undom (TieBreaks.tests C I t) {a, b} = {a, b} := by
  have ja : C.Justified a := by rw [Set.ext_iff] at hJ; exact (hJ a).2 (Or.inl rfl)
  have jb : C.Justified b := by rw [Set.ext_iff] at hJ; exact (hJ b).2 (Or.inr rfl)
  exact ⟨hP.cascade_pair_same I t hJ h0 hfa hfb, hP.undom_pair_tie I t ja jb h0 (by rw [hfa, hfb])⟩

theorem chooser_shift {φ : ℝ → ℝ} (hφ : Chooser φ) (c : ℝ) : Chooser fun x => φ (x + c) := by
  refine ⟨fun a b h => hφ.1 (by linarith), convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hφ.2.2 (Set.mem_univ (x + c)) (Set.mem_univ (y + c)) ha hb hab
  have e : a • (x + c) + b • (y + c) = a • x + b • y + c := by
    simp only [smul_eq_mul]; linear_combination c * hab
  rw [e] at h
  simpa using h

theorem veiledProtects_of_justified_shift {C : Contract W} {c : ℝ}
    (hc : ∀ l s b, -C.suffering l s b = C.welfare l s b + c) {l : C.Law} (h : C.Justified l) :
    VeiledProtects C l := by
  refine veiledProtects_of_not fun l' hl' hs => h.2 l' hl' ?_
  obtain ⟨hp, φ, hφ, hev⟩ := hs
  have e : ∀ (T : ℕ) (ψ : ℝ → ℝ) (k : C.Law), valueP C T ψ (negS C k) = C.value T (fun x => ψ (x + c)) k := by
    intro T ψ k
    unfold valueP Contract.value negS
    simp_rw [hc]
  refine ⟨hp.mono fun T hT ψ hψ => ?_, fun x => φ (x + c), chooser_shift hφ c, hev.mono fun T hT => ?_⟩
  · have := hT (fun x => ψ (x - c)) ⟨fun a b hab => hψ.1 (by linarith), (chooser_shift hψ (-c)).2⟩
    rw [e, e] at this
    simpa using this
  · rw [e, e] at hT
    exact hT

theorem plain_cascade_eq_floor {C : Contract W} (hP : Plain C) (I : Institutions C) (t : ℝ)
    (h0 : ∀ l, C.Justified l → VeiledProtects C l) :
    C.Cascade I t = filterOr C {k | C.Justified k} (Floor C t) := by
  show stepFloor C I t {k | C.Justified k} = _
  unfold stepFloor stepRights stepChecks stepFreedom stepSuffering
  rw [filterOr_eq_self (fun a ha b hb => iff_of_true (h0 a ha) (h0 b hb)),
    filterOr_eq_self (fun a _ b _ => iff_of_true (hP.wfs _ _ a) (hP.wfs _ _ b)),
    filterOr_eq_self (fun a ha b hb => hP.checkedC_iff I.holder I.toControl ha hb),
    filterOr_eq_self (P := fun l => EqualRightsAmong C (AlikeV C) l)
      (fun a _ b _ => iff_of_true (hP.rights a) (hP.rights b))]

section Support

open CopiesPair CopiesPair.Models

theorem support_plain : Plain supportC :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem support_vp (l : Fin 2) (hl : supportC.Justified l) : VeiledProtects supportC l :=
  veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) hl

theorem support_cascade (I : Institutions supportC) :
    (∀ t, t ≤ -2 → supportC.Cascade I t = {0, 1}) ∧ (∀ t, -1 < t → supportC.Cascade I t = {0, 1}) ∧
      (∀ t, -2 < t → t ≤ -1 → supportC.Cascade I t = {1}) := by
  have hJ : {l | supportC.Justified l} = ({0, 1} : Set (Fin 2)) := by
    rw [OrderOnSplits.support_J, Set.pair_comm]
  have j0 : supportC.Justified 0 := support_results.2.2.2.1
  have j1 : supportC.Justified 1 := support_results.2.2.2.2
  exact support_plain.cascade_pair_band I hJ (iff_of_true (support_vp 0 j0) (support_vp 1 j1))
    OrderOnSplits.support_floor0 OrderOnSplits.support_floor1 (by norm_num)

end Support

section Spread

open Worlds.Gen3 (world B3 econS)

noncomputable def spreadTable (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if s = 0 then (if l then 1 / 2 else ![-3, 3, 3] b) else 3

variable {w : Bool → Fin 3 → B3 → ℝ} (hw : w = spreadTable)
include hw

omit hw in
theorem spread_J (hj : (econS Bool Set.univ w).Justified false ∧ (econS Bool Set.univ w).Justified true) :
    {l | (econS Bool Set.univ w).Justified l} = ({true, false} : Set Bool) := by
  ext l; cases l <;> simp [hj.1, hj.2]

theorem spread_vp_true : VeiledProtects (econS Bool Set.univ w) true := by
  subst hw
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(spreadTable true s b)) 0 = 0
  fin_cases s <;> fin_cases b <;> norm_num [spreadTable]

theorem spread_not_vp_false : ¬ VeiledProtects (econS Bool Set.univ w) false := by
  subst hw
  refine not_veiledProtects_of_lt (l' := true) (Set.mem_univ _) (fun s b => ?_) (s₀ := 0) (x := (0 : B3)) ?_ id
  · show max (-(spreadTable true s b)) 0 ≤ max (-(spreadTable false s b)) 0
    have : max (-(spreadTable true s b)) 0 = 0 := by fin_cases s <;> fin_cases b <;> norm_num [spreadTable]
    rw [this]; exact le_max_right _ _
  · show max (-(spreadTable true 0 0)) 0 < max (-(spreadTable false 0 0)) 0
    norm_num [spreadTable]

theorem spread_cascade (hj : (econS Bool Set.univ w).Justified false ∧ (econS Bool Set.univ w).Justified true)
    (I : Institutions (econS Bool Set.univ w)) (t : ℝ) : (econS Bool Set.univ w).Cascade I t = {true} :=
  cascade_of_step1 I t (stepSuffering_pair (spread_J hj) (spread_vp_true hw) (spread_not_vp_false hw))

theorem spread_dom (hj : (econS Bool Set.univ w).Justified false ∧ (econS Bool Set.univ w).Justified true)
    (I : Institutions (econS Bool Set.univ w)) (t : ℝ) :
    Dom (TieBreaks.tests (econS Bool Set.univ w) I t) false true := by
  have hP : Plain (econS Bool Set.univ w) :=
    ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩
  have hfl : Floor (econS Bool Set.univ w) t false → Floor (econS Bool Set.univ w) t true := by
    subst hw
    intro h s b
    have h0 := h 0 0
    change t ≤ spreadTable false 0 0 at h0
    have hf : spreadTable false 0 0 = -3 := by norm_num [spreadTable]
    rw [hf] at h0
    show t ≤ spreadTable true s b
    fin_cases s <;> fin_cases b <;> norm_num [spreadTable] <;> linarith
  refine ⟨fun P hP' hPa => ?_, VeiledProtects _, by simp [TieBreaks.tests], spread_vp_true hw,
    spread_not_vp_false hw⟩
  simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP'
  rcases hP' with rfl | rfl | rfl | rfl | rfl
  · exact spread_vp_true hw
  · exact hP.wfs _ _ true
  · exact justified_checkedWorth hj.2
  · exact equalRights_of_holds (hP.holds true) _
  · exact hfl hPa

end Spread

section U2

open SocialInsurance SocialInsurance.Models

theorem u2_plain : Plain cU2 :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem u2_J : {l | cU2.Justified l} = ({LU.part, LU.full} : Set LU) := by
  ext l; cases l <;> simp [u2_results.1, u2_results.2.1, u2_results.2.2.1]

theorem u2_vp (l : LU) (hl : l ≠ LU.none) : VeiledProtects cU2 l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wU2 l s b)) 0 = 0
  cases l
  · exact absurd rfl hl
  · simp [wU2]; norm_num
  · simp only [wU2]; split_ifs <;> norm_num

theorem u2_floor_part (t : ℝ) : Floor cU2 t LU.part ↔ t ≤ 11 / 2 :=
  floor_iff_of_min (C := cU2) (l := LU.part)
    (fun s b => by show (11 / 2 : ℝ) ≤ wU2 LU.part s b; simp only [wU2]; split_ifs <;> norm_num)
    (0 : Fin 3) (0 : Fin 3) (by show wU2 LU.part 0 0 = 11 / 2; simp [wU2]) t

theorem u2_floor_full (t : ℝ) : Floor cU2 t LU.full ↔ t ≤ 13 / 2 :=
  floor_iff_of_min (C := cU2) (l := LU.full) (fun _ _ => le_rfl)
    (0 : Fin 3) (0 : Fin 3) rfl t

theorem u2_cascade (I : Institutions cU2) :
    (∀ t, t ≤ 11 / 2 → cU2.Cascade I t = {LU.part, LU.full}) ∧
      (∀ t, 13 / 2 < t → cU2.Cascade I t = {LU.part, LU.full}) ∧
      (∀ t, 11 / 2 < t → t ≤ 13 / 2 → cU2.Cascade I t = {LU.full}) :=
  u2_plain.cascade_pair_band I u2_J (iff_of_true (u2_vp _ (fun h => LU.noConfusion h)) (u2_vp _ (fun h => LU.noConfusion h))) u2_floor_part
    u2_floor_full (by norm_num)

theorem u2_undom (I : Institutions cU2) :
    (∀ t, t ≤ 11 / 2 → undom (TieBreaks.tests cU2 I t) {LU.part, LU.full} = {LU.part, LU.full}) ∧
      (∀ t, 13 / 2 < t → undom (TieBreaks.tests cU2 I t) {LU.part, LU.full} = {LU.part, LU.full}) ∧
      (∀ t, 11 / 2 < t → t ≤ 13 / 2 → undom (TieBreaks.tests cU2 I t) {LU.part, LU.full} = {LU.full}) := by
  have h0 : VeiledProtects cU2 LU.part ↔ VeiledProtects cU2 LU.full :=
    iff_of_true (u2_vp _ (fun h => LU.noConfusion h)) (u2_vp _ (fun h => LU.noConfusion h))
  have jp := u2_results.2.1
  have jf := u2_results.1
  refine ⟨fun t ht => u2_plain.undom_pair_tie I t jp jf h0 ?_, fun t ht => u2_plain.undom_pair_tie I t jp jf h0 ?_,
    fun t h1 h2 => u2_plain.undom_pair_floor I t jp jf h0 ?_ ?_⟩
  · rw [u2_floor_part, u2_floor_full]; exact iff_of_true ht (by linarith)
  · rw [u2_floor_part, u2_floor_full]; exact iff_of_false (by linarith) (by linarith)
  · rw [u2_floor_part]; linarith
  · rw [u2_floor_full]; exact h2

end U2

section Ramsey

open Utilities.Models
open Worlds.Gen3 (B3)

theorem ram_plain : Plain ramC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ram_J : {l | ramC.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [ramsey_needs_transfers.2.1, ramsey_needs_transfers.2.2.1]

theorem ram_vp (l : Bool) : VeiledProtects ramC l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wRam l s b)) 0 = 0
  cases l <;> fin_cases b <;> norm_num [wRam]

theorem ram_floor (l : Bool) (t : ℝ) : Floor ramC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := ramC) (l := l) (fun s b => by
      show (0 : ℝ) ≤ wRam l s b; cases l <;> fin_cases b <;> norm_num [wRam])
    (0 : Fin 3) (1 : B3) (by show wRam l 0 1 = 0; cases l <;> norm_num [wRam]) t

theorem ram_both (I : Institutions ramC) (t : ℝ) :
    ramC.Cascade I t = {false, true} ∧ undom (TieBreaks.tests ramC I t) {false, true} = {false, true} :=
  pair_same ram_plain I t ram_J (iff_of_true (ram_vp _) (ram_vp _)) (ram_floor false) (ram_floor true)

end Ramsey

section Support

open Resources.Models
open Worlds.Gen3 (B3)

theorem sup_plain : Plain supC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem sup_J : {l | supC.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [support_needs_transfers.2.1, support_needs_transfers.2.2.1]

theorem sup_vp (l : Bool) : VeiledProtects supC l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wSup l s b)) 0 = 0
  cases l <;> fin_cases b <;> norm_num [wSup]

theorem sup_floor (l : Bool) (t : ℝ) : Floor supC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := supC) (l := l) (fun s b => by
      show (0 : ℝ) ≤ wSup l s b; cases l <;> fin_cases b <;> norm_num [wSup])
    (0 : Fin 3) (1 : B3) (by show wSup l 0 1 = 0; cases l <;> norm_num [wSup]) t

theorem sup_both (I : Institutions supC) (t : ℝ) :
    supC.Cascade I t = {false, true} ∧ undom (TieBreaks.tests supC I t) {false, true} = {false, true} :=
  pair_same sup_plain I t sup_J (iff_of_true (sup_vp _) (sup_vp _)) (sup_floor false) (sup_floor true)

end Support

section Hadley

open ContractsII.Models

theorem hn_plain : Plain cHN := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem hn_J : {l | cHN.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [hadley_no_transfers.2.1, hadley_no_transfers.2.2.1]

theorem hn_vp (l : Bool) : VeiledProtects cHN l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(hnW l s b)) 0 = 0
  cases l <;> fin_cases b <;> norm_num [hnW]

theorem hn_floor (l : Bool) (t : ℝ) : Floor cHN t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cHN) (l := l) (fun s b => by
      show (0 : ℝ) ≤ hnW l s b; cases l <;> fin_cases b <;> norm_num [hnW])
    (0 : Fin 3) (2 : Fin 3) (by show hnW l 0 2 = 0; cases l <;> norm_num [hnW]) t

theorem hn_both (I : Institutions cHN) (t : ℝ) :
    cHN.Cascade I t = {false, true} ∧ undom (TieBreaks.tests cHN I t) {false, true} = {false, true} :=
  pair_same hn_plain I t hn_J (iff_of_true (hn_vp _) (hn_vp _)) (hn_floor false) (hn_floor true)

end Hadley

section School

open Education.SchoolModels

theorem s2_plain : Plain cS2 := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem s2_J : {l | cS2.Justified l} = ({LS.exam, LS.school} : Set LS) := by
  ext l; cases l <;> simp [s2_results.1, s2_results.2.1, s2_results.2.2.1]

theorem s2_vp (l : LS) : VeiledProtects cS2 l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wS2 l s b)) 0 = 0
  have : 0 ≤ wS2 l s b := by
    cases l <;> simp only [wS2, childS2] <;> split_ifs <;> norm_num
  exact max_eq_right (by linarith)

theorem s2_floor_exam (t : ℝ) : Floor cS2 t LS.exam ↔ t ≤ 1 :=
  floor_iff_of_min (C := cS2) (l := LS.exam)
    (fun s b => by show (1 : ℝ) ≤ wS2 LS.exam s b; simp only [wS2, childS2]; split_ifs <;> norm_num)
    (((0 : Fin 3), (0 : Fin 2)) : Worlds.Small.S) (3 : Fin 5)
    (by show wS2 LS.exam ((0 : Fin 3), (0 : Fin 2)) 3 = 1; simp [wS2, childS2]) t

theorem s2_floor_school (t : ℝ) : Floor cS2 t LS.school ↔ t ≤ 5 :=
  floor_iff_of_min (C := cS2) (l := LS.school)
    (fun s b => by show (5 : ℝ) ≤ wS2 LS.school s b; simp only [wS2, childS2]; split_ifs <;> norm_num)
    (((0 : Fin 3), (0 : Fin 2)) : Worlds.Small.S) (0 : Fin 5)
    (by show wS2 LS.school ((0 : Fin 3), (0 : Fin 2)) 0 = 5; simp [wS2]) t

theorem s2_order (I : Institutions cS2) :
    ((∀ t, t ≤ 1 → cS2.Cascade I t = {LS.exam, LS.school}) ∧ (∀ t, 5 < t → cS2.Cascade I t = {LS.exam, LS.school}) ∧
      (∀ t, 1 < t → t ≤ 5 → cS2.Cascade I t = {LS.school})) ∧
    ((∀ t, t ≤ 1 → undom (TieBreaks.tests cS2 I t) {LS.exam, LS.school} = {LS.exam, LS.school}) ∧
      (∀ t, 5 < t → undom (TieBreaks.tests cS2 I t) {LS.exam, LS.school} = {LS.exam, LS.school}) ∧
      (∀ t, 1 < t → t ≤ 5 → undom (TieBreaks.tests cS2 I t) {LS.exam, LS.school} = {LS.school})) :=
  ⟨s2_plain.cascade_pair_band I s2_J (iff_of_true (s2_vp _) (s2_vp _)) s2_floor_exam s2_floor_school (by norm_num),
    undom_pair_band s2_plain I s2_results.1 s2_results.2.1 (iff_of_true (s2_vp _) (s2_vp _)) s2_floor_exam
      s2_floor_school (by norm_num)⟩

end School

section ModelV

open Bottlenecks Bottlenecks.Models

theorem cv_plain : Plain CV := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cv_J : {l | CV.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [modelV.1, modelV.2]

theorem cv_vp (l : Bool) : VeiledProtects CV l := by
  refine veiledProtects_of_justified_shift (c := -1) (fun _ _ _ => by show -(1 - _) = _ + -1; ring) ?_
  cases l
  · exact modelV.2
  · exact modelV.1

theorem cv_floor_true (t : ℝ) : Floor CV t true ↔ t ≤ 1 / 2 :=
  floor_iff_of_min (C := CV) (l := true) (fun s b => by show (1 / 2 : ℝ) ≤ wV true s 0; norm_num [wV])
    ((0 : Fin 2), (0 : Fin 2)) ((), 0) (by show wV true ((0 : Fin 2), (0 : Fin 2)) 0 = 1 / 2; norm_num [wV]) t

theorem cv_floor_false (t : ℝ) : Floor CV t false ↔ t ≤ 0 :=
  floor_iff_of_min (C := CV) (l := false)
    (fun s b => by show (0 : ℝ) ≤ wV false s 0; unfold wV; split_ifs <;> norm_num)
    ((0 : Fin 2), (1 : Fin 2)) ((), 0) (by show wV false ((0 : Fin 2), (1 : Fin 2)) 0 = 0; norm_num [wV]) t

theorem cv_order (I : Institutions CV) :
    ((∀ t, t ≤ 0 → CV.Cascade I t = {false, true}) ∧ (∀ t, 1 / 2 < t → CV.Cascade I t = {false, true}) ∧
      (∀ t, 0 < t → t ≤ 1 / 2 → CV.Cascade I t = {true})) ∧
    ((∀ t, t ≤ 0 → undom (TieBreaks.tests CV I t) {false, true} = {false, true}) ∧
      (∀ t, 1 / 2 < t → undom (TieBreaks.tests CV I t) {false, true} = {false, true}) ∧
      (∀ t, 0 < t → t ≤ 1 / 2 → undom (TieBreaks.tests CV I t) {false, true} = {true})) :=
  ⟨cv_plain.cascade_pair_band I cv_J (iff_of_true (cv_vp _) (cv_vp _)) cv_floor_false cv_floor_true (by norm_num),
    undom_pair_band cv_plain I modelV.2 modelV.1 (iff_of_true (cv_vp _) (cv_vp _)) cv_floor_false cv_floor_true
      (by norm_num)⟩

end ModelV

section Monopoly

open Concentration Concentration.Models

noncomputable abbrev cM := contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩

theorem cM_J : {l | cM.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [monopoly_open.1, monopoly_open.2]

theorem cM_vp_false : VeiledProtects cM false := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(wel gM wM false s)) 0 = 0
  unfold wel; split_ifs <;> norm_num [gM, wM]

theorem cM_not_vp_true : ¬ VeiledProtects cM true := by
  refine not_veiledProtects_of_lt (l' := false) (Set.mem_univ _) (fun s b => ?_)
    (s₀ := ((0 : Fin 2), (1 : Fin 2))) (x := (0 : Fin 2)) ?_ id
  · show max (-(wel gM wM false s)) 0 ≤ max (-(wel gM wM true s)) 0
    have : max (-(wel gM wM false s)) 0 = 0 := by unfold wel; split_ifs <;> norm_num [gM, wM]
    rw [this]; exact le_max_right _ _
  · show max (-(wel gM wM false ((0 : Fin 2), (1 : Fin 2)))) 0 < max (-(wel gM wM true ((0 : Fin 2), (1 : Fin 2)))) 0
    norm_num [wel, gM, wM]

theorem cM_cascade (I : Institutions cM) (t : ℝ) : cM.Cascade I t = {false} :=
  cascade_of_step1 I t (stepSuffering_pair cM_J cM_vp_false cM_not_vp_true)

end Monopoly

section Uninsurable

open OrderOnSplits

theorem cU_plain : Plain cU := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cU_vp (l : Bool) : VeiledProtects cU l := by
  refine veiledProtects_of_suffering_zero fun s b => ?_
  show max (-(Transitions.Models.wU l s b)) 0 = 0
  exact max_eq_right (by linarith [wU_nonneg l s b])

theorem cU_both (I : Institutions cU) (t : ℝ) :
    cU.Cascade I t = {true, false} ∧ undom (TieBreaks.tests cU I t) {true, false} = {true, false} :=
  pair_same cU_plain I t uninsurable_J (iff_of_true (cU_vp _) (cU_vp _)) (uninsurable_floor true)
    (uninsurable_floor false)

end Uninsurable

section SO

open Defences Defences.Models
open Worlds (mk3 mk3_value mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable abbrev cSO (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wSO (fun _ _ _ => ()) frK

theorem so_U (T : ℕ) : (cSO kd hna).value T id false < (cSO kd hna).value T id true := by
  rw [mk3_value, mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
  norm_num [wSO]

theorem so_M (T : ℕ) :
    (cSO kd hna).value T (fun x => min x (-2)) true < (cSO kd hna).value T (fun x => min x (-2)) false := by
  rw [mk3_value, mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
  norm_num [wSO]

theorem so_jK : (cSO kd hna).Justified true :=
  (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall so_U))

theorem so_jP : (cSO kd hna).Justified false :=
  (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall so_M))

theorem so_vp (l : Bool) : VeiledProtects (cSO kd hna) l := by
  have hneg : ∀ (l : Bool) s b, (cSO kd hna).welfare l s b = -(cSO kd hna).suffering l s b := by
    intro l s b
    cases l <;> fin_cases b <;> simp [wSO]
  cases l
  · exact veiledProtects_of_justified_welfare_neg hneg so_jP
  · exact veiledProtects_of_justified_welfare_neg hneg so_jK

theorem so_floor_ban (t : ℝ) : Floor (cSO kd hna) t false ↔ t ≤ -2 :=
  floor_iff_of_min (C := cSO kd hna) (l := false)
    (fun s b => by show (-2 : ℝ) ≤ wSO false s b; fin_cases b <;> norm_num [wSO])
    ((0 : Fin 3), ()) (0 : Fin 3) (by show wSO false ((0 : Fin 3), ()) 0 = -2; norm_num [wSO]) t

theorem so_floor_perm (t : ℝ) : Floor (cSO kd hna) t true ↔ t ≤ -3 :=
  floor_iff_of_min (C := cSO kd hna) (l := true)
    (fun s b => by show (-3 : ℝ) ≤ wSO true s b; fin_cases b <;> norm_num [wSO])
    ((0 : Fin 3), ()) (2 : Fin 3) (by show wSO true ((0 : Fin 3), ()) 2 = -3; norm_num [wSO]) t

theorem so_undom (I : Institutions (cSO kd hna)) (hlift : I.lift = fun _ _ _ => true) :
    (∀ t, t ≤ -3 → undom (TieBreaks.tests (cSO kd hna) I t) {true, false} = {true}) ∧
      (∀ t, -2 < t → undom (TieBreaks.tests (cSO kd hna) I t) {true, false} = {true}) ∧
      (∀ t, -3 < t → t ≤ -2 → undom (TieBreaks.tests (cSO kd hna) I t) {true, false} = {true, false}) := by
  have wT : WeighedFreedomStrict (cSO kd hna) I.competent I.lift true :=
    weighedFreedomStrict_of_free fun b x => Or.inl rfl
  have wF : ¬ WeighedFreedomStrict (cSO kd hna) I.competent I.lift false := by
    rw [hlift]
    exact prohibition_fails_freedom_step (b := 0) (x := ()) (by simp [frK]) (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => (so_U T).le)
  have rights : ∀ l, TieBreaks.Rights (cSO kd hna) l := fun l => equalRights_of_holds (fun _ _ => trivial) _

  have dom : ∀ t, (Floor (cSO kd hna) t false → Floor (cSO kd hna) t true) →
      Dom (TieBreaks.tests (cSO kd hna) I t) false true := by
    intro t hfl
    refine ⟨fun P hP hPa => ?_, _, by simp [TieBreaks.tests], wT, wF⟩
    simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact so_vp true
    · exact wT
    · exact justified_checkedWorth so_jK
    · exact rights true
    · exact hfl hPa
  refine ⟨fun t ht => TieBreaks.undom_pair_left (dom t fun _ => (so_floor_perm t).2 ht),
    fun t ht => TieBreaks.undom_pair_left (dom t fun h => absurd ((so_floor_ban t).1 h) (by linarith)),
    fun t h1 h2 => ?_⟩
  exact undom_conflict _ (P := WeighedFreedomStrict (cSO kd hna) I.competent I.lift) (Q := Floor (cSO kd hna) t)
    (by simp [TieBreaks.tests]) (by simp [TieBreaks.tests]) wT wF ((so_floor_ban t).2 h2)
    (fun h => absurd ((so_floor_perm t).1 h) (by linarith))

theorem so_step1 : stepSuffering (cSO kd hna) {l | (cSO kd hna).Justified l} = {false, true} := by
  have hJ : {l | (cSO kd hna).Justified l} = ({false, true} : Set Bool) := by
    ext l; cases l <;> simp [so_jP, so_jK]
  unfold stepSuffering
  rw [hJ]
  exact filterOr_eq_self (pair_iff (iff_of_true (so_vp _) (so_vp _)))

end SO

section Division

open CopiesPair CopiesPair.Models

theorem div_plain : Plain divC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem div_welfare (x : ℝ) (s : Fin 4) (b : B) :
    divC.welfare x s b = -(if b = 1 then max (1 - x) 0 else if b = 4 then max x 0 else 0) := rfl

theorem div_ge (x : ℝ) (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) (s : Fin 4) (b : B) : -x ≤ divC.welfare x s b := by
  rw [div_welfare]
  split_ifs
  · rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_left (by linarith)]
  · linarith

theorem div_w1 (x : ℝ) (s : Fin 4) : divC.welfare x s 1 = -max (1 - x) 0 := by
  rw [div_welfare]; simp

theorem div_w4 (x : ℝ) (s : Fin 4) : divC.welfare x s 4 = -max x 0 := by
  rw [div_welfare]; simp [show ((4 : B) = 1) = False by decide]

theorem div_wo (x : ℝ) (s : Fin 4) (b : B) (h1 : b ≠ 1) (h4 : b ≠ 4) : divC.welfare x s b = 0 := by
  rw [div_welfare]; simp [h1, h4]

theorem div_le_of (x y : ℝ) (h1 : max (1 - y) 0 ≤ max (1 - x) 0) (h4 : max y 0 ≤ max x 0) (s : Fin 4) (b : B) :
    divC.welfare x s b ≤ divC.welfare y s b := by
  by_cases e1 : b = 1
  · subst e1; rw [div_w1, div_w1]; linarith
  · by_cases e4 : b = 4
    · subst e4; rw [div_w4, div_w4]; linarith
    · rw [div_wo x s b e1 e4, div_wo y s b e1 e4]

theorem div_J : {x | divC.Justified x} = Set.Icc (1 / 2 : ℝ) 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro hj
    by_contra hx
    rcases lt_or_ge x 0 with hneg | hpos
    · refine hj.2 0 (Set.mem_univ _) (superior_of_paretoBetter ⟨div_le_of x 0 ?_ ?_, 0, 1, ?_⟩)
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 0), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]; linarith
      · rw [max_eq_right (le_refl (0 : ℝ)), max_eq_right hneg.le]
      · rw [div_w1, div_w1, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - 0), max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]
        linarith
    · rcases lt_or_ge 1 x with hbig | hle1
      · refine hj.2 1 (Set.mem_univ _) (superior_of_paretoBetter ⟨div_le_of x 1 ?_ ?_, 0, 4, ?_⟩)
        · rw [max_eq_right (by linarith : (1 : ℝ) - 1 ≤ 0), max_eq_right (by linarith : 1 - x ≤ 0)]
        · rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by linarith : (0 : ℝ) ≤ x)]; linarith
        · rw [div_w4, div_w4, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by linarith : (0 : ℝ) ≤ x)]
          linarith
      · have hhalf : x < 1 / 2 := by
          by_contra h; exact hx ⟨not_lt.1 h, hle1⟩
        exact hj.2 (1 / 2) (Set.mem_univ _) ((division_range div_division (by
          show chanceQ 4 < chanceQ 1; norm_num [chanceQ]) hpos hle1).1 (by linarith))
  · rintro ⟨h0, h1⟩
    refine ⟨Set.mem_univ _, fun x' _ => ?_⟩
    by_cases hx' : 0 ≤ x' ∧ x' ≤ 1
    · exact (division_range div_division (by show chanceQ 4 < chanceQ 1; norm_num [chanceQ])
        (by linarith : (0 : ℝ) ≤ x) h1).2 (by linarith) x' hx'.1 hx'.2
    · refine Contract.not_superior_of_floor (t := -1) (fun s b => (div_ge x h0 h1 s b).trans' (by linarith)) ?_
      rcases not_and_or.1 hx' with h | h
      · refine ⟨0, 1, ?_⟩
        rw [div_w1, max_eq_left (by linarith)]; linarith
      · refine ⟨0, 4, ?_⟩
        rw [div_w4, max_eq_left (by linarith)]; linarith

theorem div_floor (x : ℝ) (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) (t : ℝ) : Floor divC t x ↔ t ≤ -x :=
  floor_iff_of_min (C := divC) (l := x) (div_ge x h0 h1) (0 : Fin 4) (4 : B)
    (by rw [div_w4, max_eq_left (by linarith)]) t

theorem div_vp (x : ℝ) (hx : divC.Justified x) : VeiledProtects divC x :=
  veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) hx

theorem div_cascade (I : Institutions divC) :
    (∀ t, t ≤ -1 → divC.Cascade I t = Set.Icc (1 / 2) 1) ∧
      (∀ t, -1 / 2 < t → divC.Cascade I t = Set.Icc (1 / 2) 1) ∧
      (∀ t, -1 < t → t ≤ -1 / 2 → divC.Cascade I t = Set.Icc (1 / 2) (-t)) := by
  have hc : ∀ t, divC.Cascade I t = filterOr divC (Set.Icc (1 / 2) 1) (Floor divC t) := fun t => by
    rw [plain_cascade_eq_floor div_plain I t div_vp, div_J]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · rw [hc]
    exact filterOr_eq_self fun a ha b hb =>
      iff_of_true ((div_floor a ha.1 ha.2 t).2 (by linarith [ha.2])) ((div_floor b hb.1 hb.2 t).2 (by linarith [hb.2]))
  · rw [hc]
    exact filterOr_eq_self fun a ha b hb =>
      iff_of_false (fun h => by have := (div_floor a ha.1 ha.2 t).1 h; linarith [ha.1])
        (fun h => by have := (div_floor b hb.1 hb.2 t).1 h; linarith [hb.1])
  · rw [hc]
    ext x
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hf | hall⟩
      · exact ⟨hx0, by have := (div_floor x hx0 hx1 t).1 hf; linarith⟩
      · exact absurd ((div_floor (1 / 2) le_rfl (by norm_num) t).2 (by linarith))
          (hall (1 / 2) ⟨le_rfl, by norm_num⟩)
    · rintro ⟨hx0, hx1⟩
      exact ⟨⟨hx0, by linarith⟩, Or.inl ((div_floor x hx0 (by linarith) t).2 (by linarith))⟩

end Division

end Lex.CascadeSplitsIII
