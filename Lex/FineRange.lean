import Lex.FiniteLots
import Lex.SmallTable

namespace Lex.FineRange

open Finset Contract FiniteLots

variable {ι : Type*} {J : Finset ι} {s y : ι → ℝ} {wo H F G lo hi : ℝ}

def payer (s y : ι → ℝ) (H F : ℝ) (j : ι) : ℝ := y j - s j * (H - F)

def levels (s y : ι → ℝ) (wo H F : ℝ) (o : Option ι) : ℝ := o.elim (wo - F) (payer s y H F)

theorem sum_levels (φ : ℝ → ℝ) : ∑ o ∈ insertNone J, 1 * φ (levels s y wo H F o) =
    φ (wo - F) + ∑ j ∈ J, φ (payer s y H F j) := by
  rw [sum_insertNone]
  simp only [levels, Option.elim, one_mul]

theorem sum_min (k : ℝ) : ∑ o ∈ insertNone J, (fun _ : Option ι => (1 : ℝ)) o * min (levels s y wo H F o) k =
    min (wo - F) k + ∑ j ∈ J, min (payer s y H F j) k := sum_levels fun t => min t k

theorem payer_sub (j : ι) : payer s y H G j - payer s y H F j = s j * (G - F) := by unfold payer; ring

theorem raise_superior (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) (up : F < G)
    (below : ∀ j ∈ J, payer s y H G j ≤ wo - G) :
    Sup (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F) := by
  have hd : 0 < G - F := sub_pos.2 up
  have rise : ∀ j ∈ J, payer s y H F j < payer s y H G j := fun j hj => by
    have := payer_sub (s := s) (y := y) (H := H) (G := G) (F := F) j
    linarith [mul_pos (hs j hj) hd]
  refine ⟨fun φ hφ => ?_, _, chooser_min (wo - G), ?_⟩
  · rw [sum_levels, sum_levels]
    have each : ∀ j ∈ J, s j * (φ (wo - F) - φ (wo - G)) ≤ φ (payer s y H G j) - φ (payer s y H F j) := fun j hj => by
      have key := Chooser.secant_le' hφ (rise j hj).le (by linarith : wo - G ≤ wo - F) ((rise j hj).le.trans (below j hj))
        ((below j hj).trans (by linarith))
      rw [payer_sub, show wo - F - (wo - G) = G - F by ring] at key
      refine le_of_mul_le_mul_right ?_ hd
      linarith
    have total := sum_le_sum each
    rw [← sum_mul, one, one_mul, sum_sub_distrib] at total
    linarith
  · rw [sum_min, sum_min, min_self, min_eq_right (by linarith : wo - G ≤ wo - F)]
    have some : J.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at one
      exact zero_ne_one one
    refine (add_lt_add_iff_left _).2 (sum_lt_sum_of_nonempty some fun j hj => ?_)
    rw [min_eq_left (below j hj), min_eq_left ((rise j hj).le.trans (below j hj))]
    exact rise j hj

theorem lower_superior (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) (down : G < F)
    (above : ∀ j ∈ J, wo - G ≤ payer s y H G j) :
    Sup (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F) := by
  have hd : 0 < F - G := sub_pos.2 down
  have fall : ∀ j ∈ J, payer s y H G j < payer s y H F j := fun j hj => by
    have := payer_sub (s := s) (y := y) (H := H) (G := F) (F := G) j
    linarith [mul_pos (hs j hj) hd]
  refine ⟨fun φ hφ => ?_, _, chooser_min (wo - G), ?_⟩
  · rw [sum_levels, sum_levels]
    have each : ∀ j ∈ J, φ (payer s y H F j) - φ (payer s y H G j) ≤ s j * (φ (wo - G) - φ (wo - F)) := fun j hj => by
      have key := Chooser.secant_le' hφ (by linarith : wo - F ≤ wo - G) (fall j hj).le (by linarith [above j hj])
        ((above j hj).trans (fall j hj).le)
      rw [payer_sub, show wo - G - (wo - F) = F - G by ring] at key
      refine le_of_mul_le_mul_right ?_ hd
      linarith
    have total := sum_le_sum each
    rw [← sum_mul, one, one_mul, sum_sub_distrib] at total
    linarith
  · rw [sum_min, sum_min, min_self, min_eq_left (by linarith : wo - F ≤ wo - G)]
    have e : ∑ j ∈ J, min (payer s y H F j) (wo - G) = ∑ j ∈ J, min (payer s y H G j) (wo - G) := sum_congr rfl fun j hj => by
      rw [min_eq_right (above j hj), min_eq_right ((above j hj).trans (fall j hj).le)]
    rw [e]
    linarith

theorem not_raised (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) (up : F < G) {i : ι} (hi : i ∈ J)
    (met : wo - F ≤ payer s y H F i) : ¬ Weak (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F) := fun h => by
  have key := h _ (chooser_min (wo - F))
  rw [sum_min, sum_min, min_self, min_eq_left (by linarith : wo - G ≤ wo - F)] at key
  have hd : 0 < G - F := sub_pos.2 up
  have rise : ∀ j, payer s y H G j = payer s y H F j + s j * (G - F) := fun j => by
    linarith [payer_sub (s := s) (y := y) (H := H) (G := G) (F := F) j]
  have less : ∑ j ∈ J, (min (payer s y H G j) (wo - F) - min (payer s y H F j) (wo - F)) < ∑ j ∈ J, s j * (G - F) := by
    refine sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · rw [rise j]
      have := mul_pos (hs j hj) hd
      rcases le_total (payer s y H F j) (wo - F) with h1 | h1
      · rw [min_eq_left h1]; linarith [min_le_left (payer s y H F j + s j * (G - F)) (wo - F)]
      · rw [min_eq_right h1]; linarith [min_le_right (payer s y H F j + s j * (G - F)) (wo - F)]
    · rw [rise i, min_eq_right met]
      have := mul_pos (hs i hi) hd
      linarith [min_le_right (payer s y H F i + s i * (G - F)) (wo - F)]
  rw [← sum_mul, one, one_mul, sum_sub_distrib] at less
  linarith

theorem not_lowered (hs : ∀ j ∈ J, 0 < s j) (down : G < F) {i : ι} (hi : i ∈ J)
    (met : payer s y H F i ≤ wo - F) : ¬ Weak (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F) := fun h => by
  have key := h _ (chooser_min (payer s y H F i))
  rw [sum_min, sum_min, min_eq_right met, min_eq_right (by linarith : payer s y H F i ≤ wo - G)] at key
  have hd : 0 < F - G := sub_pos.2 down
  have fall : ∀ j ∈ J, payer s y H G j < payer s y H F j := fun j hj => by
    have := payer_sub (s := s) (y := y) (H := H) (G := F) (F := G) j
    linarith [mul_pos (hs j hj) hd]
  have less : ∑ j ∈ J, min (payer s y H G j) (payer s y H F i) < ∑ j ∈ J, min (payer s y H F j) (payer s y H F i) :=
    sum_lt_sum (fun j hj => min_le_min_right _ (fall j hj).le)
      ⟨i, hi, by rw [min_self, min_eq_left (fall i hi).le]; exact fall i hi⟩
  linarith

noncomputable def meets (s y : ι → ℝ) (wo H : ℝ) (j : ι) : ℝ := (wo - y j + s j * H) / (1 + s j)

theorem le_meets_iff {j : ι} (hs : 0 < s j) : F ≤ meets s y wo H j ↔ payer s y H F j ≤ wo - F := by
  unfold meets payer
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem meets_le_iff {j : ι} (hs : 0 < s j) : meets s y wo H j ≤ F ↔ wo - F ≤ payer s y H F j := by
  unfold meets payer
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem fine_left_iff (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) (hF : F ∈ Set.Icc lo hi) :
    (∀ G ∈ Set.Icc lo hi, ¬ Sup (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F)) ↔
      (F = hi ∨ ∃ j ∈ J, meets s y wo H j ≤ F) ∧ (F = lo ∨ ∃ j ∈ J, F ≤ meets s y wo H j) := by
  have some : J.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at one
    exact zero_ne_one one
  constructor
  · intro left
    constructor
    · by_contra hno
      rw [not_or] at hno
      obtain ⟨hne, hall⟩ := hno
      have hall' : ∀ j ∈ J, F < meets s y wo H j := fun j hj => not_le.1 fun h => hall ⟨j, hj, h⟩
      obtain ⟨j₀, hj₀, hmin⟩ := exists_min_image J (meets s y wo H) some
      have hlt : F < min hi (meets s y wo H j₀) := lt_min (lt_of_le_of_ne hF.2 hne) (hall' j₀ hj₀)
      refine left _ ⟨hF.1.trans hlt.le, min_le_left _ _⟩ (raise_superior hs one hlt fun j hj => ?_)
      exact (le_meets_iff (hs j hj)).1 ((min_le_right _ _).trans (hmin j hj))
    · by_contra hno
      rw [not_or] at hno
      obtain ⟨hne, hall⟩ := hno
      have hall' : ∀ j ∈ J, meets s y wo H j < F := fun j hj => not_le.1 fun h => hall ⟨j, hj, h⟩
      obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image J (meets s y wo H) some
      have hlt : max lo (meets s y wo H j₀) < F := max_lt (lt_of_le_of_ne hF.1 (Ne.symm hne)) (hall' j₀ hj₀)
      refine left _ ⟨le_max_left _ _, hlt.le.trans hF.2⟩ (lower_superior hs one hlt fun j hj => ?_)
      exact (meets_le_iff (hs j hj)).1 ((hmax j hj).trans (le_max_right _ _))
  · rintro ⟨h1, h2⟩ G hG hsup
    rcases lt_trichotomy F G with hlt | heq | hgt
    · rcases h1 with e | ⟨i, hi', hm⟩
      · exact absurd hG.2 (not_le.2 (e ▸ hlt))
      · exact not_raised hs one hlt hi' ((meets_le_iff (hs i hi')).1 hm) hsup.1
    · subst heq
      obtain ⟨φ, -, h⟩ := hsup.2
      exact lt_irrefl _ h
    · rcases h2 with e | ⟨i, hi', hm⟩
      · exact absurd hG.1 (not_le.2 (e ▸ hgt))
      · exact not_lowered hs hgt hi' ((le_meets_iff (hs i hi')).1 hm) hsup.1

theorem fine_range_iff (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) {first last : ι} (hf : first ∈ J) (hl : last ∈ J)
    (is_first : ∀ j ∈ J, meets s y wo H first ≤ meets s y wo H j) (is_last : ∀ j ∈ J, meets s y wo H j ≤ meets s y wo H last)
    (open_first : meets s y wo H first ∈ Set.Icc lo hi) (open_last : meets s y wo H last ∈ Set.Icc lo hi)
    (hF : F ∈ Set.Icc lo hi) :
    (∀ G ∈ Set.Icc lo hi, ¬ Sup (insertNone J) (fun _ => 1) (levels s y wo H G) (levels s y wo H F)) ↔
      meets s y wo H first ≤ F ∧ F ≤ meets s y wo H last := by
  rw [fine_left_iff hs one hF]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with e | ⟨j, hj, h⟩
      · rw [e]; exact open_first.2
      · exact (is_first j hj).trans h
    · rcases h2 with e | ⟨j, hj, h⟩
      · rw [e]; exact open_last.1
      · exact h.trans (is_last j hj)
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr ⟨first, hf, h1⟩, Or.inr ⟨last, hl, h2⟩⟩

theorem levelling_fine_beats (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1) (levels_all : ∀ j ∈ J, payer s y H F j = wo - F)
    (other : G ≠ F) : Sup (insertNone J) (fun _ => 1) (levels s y wo H F) (levels s y wo H G) := by
  rcases lt_or_gt_of_ne other with h | h
  · exact raise_superior hs one h fun j hj => (levels_all j hj).le
  · exact lower_superior hs one h fun j hj => (levels_all j hj).ge

theorem justified_iff {W : World} {C : Contract W} {law : ℝ → C.Law} (hs : ∀ j ∈ J, 0 < s j) (one : ∑ j ∈ J, s j = 1)
    (hL : ∀ G F, OnLots C (C.welfare (law G)) (C.welfare (law F)) (insertNone J) (fun _ => 1) (levels s y wo H G)
      (levels s y wo H F)) (feas : ∀ G ∈ Set.Icc lo hi, law G ∈ C.feasible) (hF : F ∈ Set.Icc lo hi) :
    C.JustifiedWithin (law '' Set.Icc lo hi) (law F) ↔
      (F = hi ∨ ∃ j ∈ J, meets s y wo H j ≤ F) ∧ (F = lo ∨ ∃ j ∈ J, F ≤ meets s y wo H j) := by
  rw [← fine_left_iff hs one hF]
  constructor
  · intro h G hG hsup
    exact h.2.2 _ (feas G hG) ⟨G, hG, rfl⟩ ((superior_iff (hL G F)).2 hsup)
  · intro h
    refine ⟨feas F hF, ⟨F, hF, rfl⟩, ?_⟩
    rintro _ - ⟨G, hG, rfl⟩ hsup
    exact h G hG ((superior_iff (hL G F)).1 hsup)

example : (∀ G ∈ Set.Icc (0 : ℝ) 10, ¬ Sup (insertNone (univ : Finset (Fin 2))) (fun _ => 1)
      (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 G) (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 5)) ∧
    ¬ ∀ G ∈ Set.Icc (0 : ℝ) 10, ¬ Sup (insertNone (univ : Finset (Fin 2))) (fun _ => 1)
      (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 G) (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 8) := by
  have m0 : meets ![1 / 4, 3 / 4] ![12, 6] 10 10 (0 : Fin 2) = 2 / 5 := by norm_num [meets]
  have m1 : meets ![1 / 4, 3 / 4] ![12, 6] 10 10 (1 : Fin 2) = 46 / 7 := by norm_num [meets]
  have key := fun (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 10) => fine_range_iff (J := univ) (s := ![1 / 4, 3 / 4]) (y := ![12, 6])
    (wo := 10) (H := 10) (F := F) (fun j _ => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (mem_univ (0 : Fin 2)) (mem_univ (1 : Fin 2))
    (fun j _ => by fin_cases j; exacts [le_rfl, by show meets _ _ _ _ (0 : Fin 2) ≤ meets _ _ _ _ (1 : Fin 2); rw [m0, m1]; norm_num])
    (fun j _ => by fin_cases j; exacts [by show meets _ _ _ _ (0 : Fin 2) ≤ meets _ _ _ _ (1 : Fin 2); rw [m0, m1]; norm_num, le_rfl])
    (by rw [m0]; constructor <;> norm_num) (by rw [m1]; constructor <;> norm_num) hF
  refine ⟨(key 5 (by constructor <;> norm_num)).2 (by rw [m0, m1]; norm_num), fun h => ?_⟩
  have := ((key 8 (by constructor <;> norm_num)).1 h).2
  rw [m1] at this
  norm_num at this

example : meets ![1 / 2, 1 / 2] ![100, 40] 100 100 (0 : Fin 2) = 100 / 3 ∧ meets ![1 / 2, 1 / 2] ![100, 40] 100 100 (1 : Fin 2) = 220 / 3 := by
  constructor <;> norm_num [meets]

example : Sup (insertNone (univ : Finset (Fin 4))) (fun _ => 1) (levels (fun _ => 1 / 4) (fun _ => 100) 100 100 20)
    (levels (fun _ => 1 / 4) (fun _ => 100) 100 100 60) :=
  levelling_fine_beats (fun _ _ => by norm_num) (by simp) (fun _ _ => by unfold payer; norm_num) (by norm_num)

example : meets ![9 / 10, 1 / 10] ![6, 5] 10 10 (1 : Fin 2) < meets ![9 / 10, 1 / 10] ![6, 5] 10 10 (0 : Fin 2) := by
  norm_num [meets]

noncomputable def exFine (F : ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 10 - F else if b = 1 then payer ![1 / 4, 3 / 4] ![12, 6] 10 F 0
    else if b = 2 then payer ![1 / 4, 3 / 4] ![12, 6] 10 F 1 else 7

example : (SmallTable.mk exFine).JustifiedWithin ((fun F : ℝ => F) '' Set.Icc (0 : ℝ) 10) (5 : ℝ) := by
  have hL : ∀ G F : ℝ, OnLots (SmallTable.mk exFine) ((SmallTable.mk exFine).welfare G) ((SmallTable.mk exFine).welfare F)
      (insertNone (univ : Finset (Fin 2))) (fun _ => 1) (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 G)
      (levels ![1 / 4, 3 / 4] ![12, 6] 10 10 F) := fun G F => by
    refine ⟨fun _ => 3, fun _ φ => 6 * φ 7, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq, sum_levels, sum_levels]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exFine G s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exFine F s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exFine] <;> ring
  refine (justified_iff (C := SmallTable.mk exFine) (law := fun F : ℝ => F) (fun j _ => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) hL (fun _ _ => Set.mem_univ _) (by constructor <;> norm_num)).2 ⟨Or.inr ⟨0, mem_univ _, ?_⟩,
    Or.inr ⟨1, mem_univ _, ?_⟩⟩ <;> norm_num [meets]

end Lex.FineRange
