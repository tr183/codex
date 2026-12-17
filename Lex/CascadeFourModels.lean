import Lex.CascadePlain
import Lex.OrderOnSplits
import Lex.Polities
import Lex.Transport
import Lex.Employment
import Lex.Speech

namespace Lex.CascadeFourModels

open Contract MinCascade CascadePlain

section Support

open CopiesPair CopiesPair.Models

theorem support_plain : Plain supportC :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem support_J' : {l | supportC.Justified l} = ({0, 1} : Set (Fin 2)) := by
  rw [OrderOnSplits.support_J, Set.pair_comm]

theorem support_vp (l : Fin 2) : VeiledProtects supportC l := by
  have hj : supportC.Justified l := by
    have : l ∈ ({0, 1} : Set (Fin 2)) := by fin_cases l <;> simp
    rw [← support_J'] at this; exact this
  exact veiledProtects_of_justified_welfare_neg (fun _ _ _ => rfl) hj

theorem support_cascade (I : Institutions supportC) :
    (∀ t, t ≤ -2 → supportC.Cascade I t = {0, 1}) ∧ (∀ t, -1 < t → supportC.Cascade I t = {0, 1}) ∧
      (∀ t, -2 < t → t ≤ -1 → supportC.Cascade I t = {1}) :=
  support_plain.cascade_pair_band I support_J' (iff_of_true (support_vp 0) (support_vp 1))
    OrderOnSplits.support_floor0 OrderOnSplits.support_floor1 (by norm_num)

end Support

section Equalization

open Polities Polities.Models

theorem eq_plain : Plain (cE {1, 2}) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem eq_J : {l | (cE {1, 2}).Justified l} = ({1, 2} : Set (Fin 3)) := by
  ext l
  constructor
  · intro h; exact h.1
  · intro h
    rcases h with rfl | h
    · exact e_split.1
    · rw [Set.mem_singleton_iff] at h; subst h; exact e_split.2

theorem wE_nonneg (l : Fin 3) (s b : Fin 4) : 0 ≤ wE l s b := by
  fin_cases l <;> fin_cases b <;> norm_num [wE]

theorem eq_suffering_zero (l : Fin 3) (s b : Fin 4) : (cE {1, 2}).suffering l s b = 0 := by
  show max (-(wE l s b)) 0 = 0
  have := wE_nonneg l s b
  rw [max_eq_right (by linarith)]

theorem eq_floor (l : Fin 3) (t : ℝ) : Floor (cE {1, 2}) t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := cE {1, 2}) (l := l) (fun s b => wE_nonneg l s b) (0 : Fin 4) (3 : Fin 4)
    (by show wE l 0 3 = 0; fin_cases l <;> simp [wE]) t

theorem eq_cascade (I : Institutions (cE {1, 2})) (t : ℝ) :
    (cE {1, 2}).Cascade I t = {1, 2} ∧ undom (TieBreaks.tests (cE {1, 2}) I t) {1, 2} = {1, 2} := by
  have h0 : VeiledProtects (cE {1, 2}) 1 ↔ VeiledProtects (cE {1, 2}) 2 :=
    iff_of_true (veiledProtects_of_suffering_zero (eq_suffering_zero 1))
      (veiledProtects_of_suffering_zero (eq_suffering_zero 2))
  have h4 : Floor (cE {1, 2}) t 1 ↔ Floor (cE {1, 2}) t 2 := by rw [eq_floor, eq_floor]
  exact ⟨eq_plain.cascade_pair_tie I t eq_J h0 h4,
    eq_plain.undom_pair_tie I t e_split.1 e_split.2 h0 h4⟩

theorem eq_cascade_eq_J (I : Institutions (cE {1, 2})) (t : ℝ) :
    (cE {1, 2}).Cascade I t = {l | (cE {1, 2}).Justified l} := by
  rw [eq_J]; exact (eq_cascade I t).1

end Equalization

section GeneralAverage

open Worlds.Kinds Transport Transport.Models

theorem cG_neither : ¬ cG.Justified LG.noGA ∧ ¬ cG.Justified LG.costly :=
  ⟨generalAverage_consistent.2.1, fun h => h.2 LG.ga (Set.mem_univ _)
    (superior_of_paretoBetter ⟨fun s b => by show wG .costly s b ≤ wG .ga s b; norm_num [wG],
      ⟨0, 0, by show wG .costly 0 0 < wG .ga 0 0; norm_num [wG]⟩⟩)⟩

noncomputable abbrev cG2 : Contract worldK := mk LG {LG.noGA, LG.costly} wG

theorem cG2_plain : Plain cG2 :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cG2_J : {l | cG2.Justified l} = ({LG.noGA, LG.costly} : Set LG) := by
  ext l
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, fun l' hl' => ?_⟩
    rcases h with rfl | h <;> rcases hl' with rfl | hl'
    · exact superior_irrefl _
    · rw [Set.mem_singleton_iff] at hl'; subst hl'; exact costlyAdjustment.1
    · rw [Set.mem_singleton_iff] at h; subst h; exact costlyAdjustment.2.1
    · rw [Set.mem_singleton_iff] at h hl'; subst h; subst hl'; exact superior_irrefl _

theorem wG_pos (l : LG) (s b : Fin 3) : 0 < wG l s b := by
  cases l <;> simp only [wG] <;> (try split_ifs) <;> norm_num

theorem cG2_suffering_zero (l : LG) (s b : Fin 3) : cG2.suffering l s b = 0 := by
  show max (-(wG l s b)) 0 = 0
  have := wG_pos l s b
  rw [max_eq_right (by linarith)]

theorem cG2_floor_noGA (t : ℝ) : Floor cG2 t LG.noGA ↔ t ≤ 7 :=
  floor_iff_of_min (C := cG2) (l := LG.noGA)
    (fun s b => by show (7 : ℝ) ≤ wG LG.noGA s b; simp only [wG]; split_ifs <;> norm_num) (0 : Fin 3) (0 : Fin 3)
    (by show wG LG.noGA 0 0 = 7; simp [wG]) t

theorem cG2_floor_costly (t : ℝ) : Floor cG2 t LG.costly ↔ t ≤ 8 :=
  floor_iff_of_min (C := cG2) (l := LG.costly) (fun s b => by show (8 : ℝ) ≤ wG LG.costly s b; simp [wG])
    (0 : Fin 3) (0 : Fin 3) (by show wG LG.costly 0 0 = 8; simp [wG]) t

theorem cG2_h0 : VeiledProtects cG2 LG.noGA ↔ VeiledProtects cG2 LG.costly :=
  iff_of_true (veiledProtects_of_suffering_zero (cG2_suffering_zero _))
    (veiledProtects_of_suffering_zero (cG2_suffering_zero _))

theorem ga_cascade (I : Institutions cG2) :
    (∀ t, t ≤ 7 → cG2.Cascade I t = {LG.noGA, LG.costly}) ∧
      (∀ t, 8 < t → cG2.Cascade I t = {LG.noGA, LG.costly}) ∧
      (∀ t, 7 < t → t ≤ 8 → cG2.Cascade I t = {LG.costly}) :=
  cG2_plain.cascade_pair_band I cG2_J cG2_h0 cG2_floor_noGA cG2_floor_costly (by norm_num)

theorem ga_undom (I : Institutions cG2) :
    (∀ t, (t ≤ 7 ∨ 8 < t) → undom (TieBreaks.tests cG2 I t) {LG.noGA, LG.costly} = {LG.noGA, LG.costly}) ∧
      (∀ t, 7 < t → t ≤ 8 → undom (TieBreaks.tests cG2 I t) {LG.noGA, LG.costly} = {LG.costly}) := by
  have jn : cG2.Justified LG.noGA := (Set.ext_iff.1 cG2_J LG.noGA).2 (by simp)
  have jc : cG2.Justified LG.costly := (Set.ext_iff.1 cG2_J LG.costly).2 (by simp)
  refine ⟨fun t ht => cG2_plain.undom_pair_tie I t jn jc cG2_h0 ?_, fun t h1 h2 =>
    cG2_plain.undom_pair_floor I t jn jc cG2_h0 (fun h => absurd ((cG2_floor_noGA t).1 h) (by linarith))
      ((cG2_floor_costly t).2 h2)⟩
  rw [cG2_floor_noGA, cG2_floor_costly]
  rcases ht with ht | ht
  · exact iff_of_true ht (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

end GeneralAverage

section MinWage

open Worlds.Kinds Employment Employment.Models

theorem cN_plain : Plain cN :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cN_J : {l | cN.Justified l} = ({LM.free, LM.minWage} : Set LM) := by
  ext l
  constructor
  · intro _; cases l <;> simp
  · intro _; cases l
    · exact cN_results.2.2.2.1
    · exact cN_results.2.2.1

theorem wN_ge_one (l : LM) (s b : Fin 3) : 1 ≤ wN l s b := by
  cases l <;> simp only [wN] <;> split_ifs <;> norm_num

theorem cN_suffering_zero (l : LM) (s b : Fin 3) : cN.suffering l s b = 0 := by
  show max (-(wN l s b)) 0 = 0
  have := wN_ge_one l s b
  rw [max_eq_right (by linarith)]

theorem cN_floor (l : LM) (t : ℝ) : Floor cN t l ↔ t ≤ 1 := by
  cases l
  · exact floor_iff_of_min (C := cN) (l := LM.free) (fun s b => wN_ge_one LM.free s b) (0 : Fin 3) (1 : Fin 3)
      (by show wN LM.free 0 1 = 1; simp [wN]) t
  · exact floor_iff_of_min (C := cN) (l := LM.minWage) (fun s b => wN_ge_one LM.minWage s b) (0 : Fin 3) (0 : Fin 3)
      (by show wN LM.minWage 0 0 = 1; simp [wN]) t

theorem minWage_cascade (I : Institutions cN) (t : ℝ) : cN.Cascade I t = {LM.free, LM.minWage} :=
  cN_plain.cascade_pair_tie I t cN_J
    (iff_of_true (veiledProtects_of_suffering_zero (cN_suffering_zero _))
      (veiledProtects_of_suffering_zero (cN_suffering_zero _)))
    (by rw [cN_floor, cN_floor])

end MinWage

section Court

open Freedom.Small Speech Speech.Models

variable {g H : ℝ}

theorem court_suffering (s : S4) (b : B3) : (regimeM Set.univ g H).suffering .court s b = 0 := by
  show max (-(regimeW g H .court s b)) 0 = 0
  simp only [regimeW]
  split_ifs <;> norm_num

theorem free_suffering (hg : 0 ≤ g) (hH : 0 < H) (s : S4) (b : B3) :
    (regimeM Set.univ g H).suffering .free s b = if b = 2 then H else 0 := by
  show max (-(regimeW g H .free s b)) 0 = _
  fin_cases b <;> simp [regimeW] <;> linarith

theorem court_vp : VeiledProtects (regimeM Set.univ g H) .court :=
  veiledProtects_of_suffering_zero court_suffering

theorem free_not_vp (hg : 0 ≤ g) (hH : 0 < H) : ¬ VeiledProtects (regimeM Set.univ g H) .free := by
  have nc : ∀ s b, negS (regimeM Set.univ g H) .court s b = 0 := fun s b => by
    show -(regimeM Set.univ g H).suffering .court s b = 0
    rw [court_suffering]; simp
  have nf : ∀ s b, negS (regimeM Set.univ g H) .free s b = if b = 2 then -H else 0 := fun s b => by
    show -(regimeM Set.univ g H).suffering .free s b = _
    rw [free_suffering hg hH]; split_ifs <;> simp
  have hle : ∀ s b, negS (regimeM Set.univ g H) .free s b ≤ negS (regimeM Set.univ g H) .court s b := by
    intro s b
    rw [nc, nf]
    split_ifs <;> linarith
  have hsup : VSuperior (regimeM Set.univ g H) .court .free := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => valueP_le_of_le hle hφ T, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    rw [valueP_mk, valueP_mk]
    simp only [V3, nc, nf, id, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    linarith
  exact not_veiledProtects (Set.mem_univ _) hsup (s₀ := ((0 : Fin 2), (0 : Fin 2))) (x := (2 : B3))
    (by rw [court_suffering, free_suffering hg hH]; simp [hH]) (fun h => h)

theorem court_free_undom (hH : 0 < H) (h : H < 2 * g) (I : Institutions (regimeM Set.univ g H))
    (hl : I.lift = regimeLift) (hc : I.competent = capAll) (t : ℝ) :
    undom (TieBreaks.tests (regimeM Set.univ g H) I t) {Regime.court, Regime.free} =
      {Regime.court, Regime.free} := by
  have hg : 0 ≤ g := by linarith
  have hwc : ¬ WeighedFreedomStrict (regimeM Set.univ g H) I.competent I.lift .court := by
    rw [hl, hc, weighedStrict_court_iff hg]; linarith
  have hwf : WeighedFreedomStrict (regimeM Set.univ g H) I.competent I.lift .free :=
    weighedFreedomStrict_of_free fun b x => Or.inl rfl
  exact undom_conflict _ (P := VeiledProtects (regimeM Set.univ g H))
    (Q := WeighedFreedomStrict (regimeM Set.univ g H) I.competent I.lift) (by simp [TieBreaks.tests])
    (by simp [TieBreaks.tests]) court_vp (free_not_vp hg hH) hwf hwc

theorem court_free_J (hH : 0 < H) (h : H < 2 * g) :
    {l | (regimeM Set.univ g H).Justified l} = {Regime.court, Regime.free} := by
  obtain ⟨jf, jc, nc⟩ := range_justified hH h
  ext l
  cases l <;> simp [jf, jc, nc]

end Court

end Lex.CascadeFourModels
