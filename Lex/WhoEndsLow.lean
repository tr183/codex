import Lex.UnequalPayers

namespace Lex.WhoEndsLow

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι} {w x y s r : ι → ℝ} {m : ℝ}

private theorem cap_le (a b k : ℝ) : min b k ≤ min a k + if a ≤ k then b - a else 0 := by
  split_ifs with h
  · rw [min_eq_left h]; linarith [min_le_left b k]
  · rw [min_eq_right (not_le.1 h).le]; linarith [min_le_right b k]

theorem ends_low_weak (hw : ∀ i ∈ P, 0 ≤ w i) (H : ∀ t, ∑ i ∈ P with x i ≤ t, w i * (y i - x i) ≤ 0) : Weak P w x y := by
  rw [weak_iff_caps]
  intro k
  calc ∑ i ∈ P, w i * min (y i) k ≤ ∑ i ∈ P, (w i * min (x i) k + if x i ≤ k then w i * (y i - x i) else 0) := sum_le_sum fun i hi => by
        have := mul_le_mul_of_nonneg_left (cap_le (x i) (y i) k) (hw i hi)
        split_ifs at this ⊢ <;> linarith
    _ = ∑ i ∈ P, w i * min (x i) k + ∑ i ∈ P with x i ≤ k, w i * (y i - x i) := by rw [sum_add_distrib, sum_filter]
    _ ≤ _ := by linarith [H k]

theorem levels_enough (H : ∀ j ∈ P, ∑ i ∈ P with x i ≤ x j, w i * (y i - x i) ≤ 0) (t : ℝ) : ∑ i ∈ P with x i ≤ t, w i * (y i - x i) ≤ 0 := by
  classical
  rcases (P.filter fun i => x i ≤ t).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
  · obtain ⟨j, hj, hmax⟩ := exists_max_image _ x h
    have e : (P.filter fun i => x i ≤ t) = P.filter fun i => x i ≤ x j := filter_congr fun i hi =>
      ⟨fun h' => hmax i (mem_filter.2 ⟨hi, h'⟩), fun h' => h'.trans (mem_filter.1 hj).2⟩
    rw [e]; exact H j (mem_filter.1 hj).1

theorem ends_low_sup (hw : ∀ i ∈ P, 0 ≤ w i) (H : ∀ t, ∑ i ∈ P with x i ≤ t, w i * (y i - x i) ≤ 0) (more : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i) : Sup P w x y :=
  ⟨ends_low_weak hw H, id, chooser_id, more⟩

theorem ends_low_iff (hw : ∀ i ∈ P, 0 ≤ w i) (order : ∀ i ∈ P, ∀ j ∈ P, x i ≤ x j → y i ≤ y j) :
    Weak P w x y ↔ ∀ j ∈ P, ∑ i ∈ P with x i ≤ x j, w i * (y i - x i) ≤ 0 := by
  refine ⟨fun h j hj => ?_, fun H => ends_low_weak hw (levels_enough H)⟩
  have h1 := h _ (chooser_min (y j))
  rw [← sum_filter_add_sum_filter_not P (fun i => x i ≤ x j) fun i => w i * min (y i) (y j), ← sum_filter_add_sum_filter_not P (fun i => x i ≤ x j) fun i => w i * min (x i) (y j)] at h1
  have h2 : ∑ i ∈ P with x i ≤ x j, w i * min (y i) (y j) = ∑ i ∈ P with x i ≤ x j, w i * y i :=
    sum_congr rfl fun i hi => by rw [min_eq_left (order i (mem_filter.1 hi).1 j hj (mem_filter.1 hi).2)]
  have h3 : ∑ i ∈ P with ¬ x i ≤ x j, w i * min (y i) (y j) = ∑ i ∈ P with ¬ x i ≤ x j, w i * y j :=
    sum_congr rfl fun i hi => by rw [min_eq_right (order j hj i (mem_filter.1 hi).1 (not_le.1 (mem_filter.1 hi).2).le)]
  have h4 : ∑ i ∈ P with x i ≤ x j, w i * min (x i) (y j) ≤ ∑ i ∈ P with x i ≤ x j, w i * x i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i (mem_filter.1 hi).1)
  have h5 : ∑ i ∈ P with ¬ x i ≤ x j, w i * min (x i) (y j) ≤ ∑ i ∈ P with ¬ x i ≤ x j, w i * y j :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i (mem_filter.1 hi).1)
  simp only [mul_sub, sum_sub_distrib]
  linarith

theorem not_needed_where_overtaken : Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![9, 1] ![0, 10] ∧ ¬ ∑ i : Fin 2 with (![9, 1] : Fin 2 → ℝ) i ≤ 1, 1 * ((![0, 10] : Fin 2 → ℝ) i - (![9, 1] : Fin 2 → ℝ) i) ≤ 0 := by
  constructor
  · refine (OneHarm.weak_iff_levels fun _ _ => one_pos).2 fun j _ => ?_
    fin_cases j <;> norm_num [Fin.sum_univ_two, min_def]
  · rw [sum_filter, Fin.sum_univ_two]
    norm_num

private theorem low_get_less (hw : ∀ i ∈ P, 0 ≤ w i) (rise : ∀ i ∈ P, ∀ j ∈ P, x i < x j → s i ≤ s j) (mean : ∑ i ∈ P, w i * s i = m * ∑ i ∈ P, w i) (t : ℝ) :
    ∑ i ∈ P with x i ≤ t, w i * (s i - m) ≤ 0 := by
  have all : ∑ i ∈ P with x i ≤ t, w i * (s i - m) + ∑ i ∈ P with ¬ x i ≤ t, w i * (s i - m) = 0 := by
    rw [sum_filter_add_sum_filter_not]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mean]; ring
  by_cases h : ∀ i ∈ P, x i ≤ t → s i ≤ m
  · exact sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i (mem_filter.1 hi).1) (sub_nonpos.2 (h i (mem_filter.1 hi).1 (mem_filter.1 hi).2))
  · push Not at h
    obtain ⟨j, hj, hjt, hjm⟩ := h
    have : 0 ≤ ∑ i ∈ P with ¬ x i ≤ t, w i * (s i - m) := sum_nonneg fun i hi => mul_nonneg (hw i (mem_filter.1 hi).1)
      (sub_nonneg.2 (hjm.le.trans (rise j hj i (mem_filter.1 hi).1 (hjt.trans_lt (not_le.1 (mem_filter.1 hi).2)))))
    linarith

theorem equal_amount_iff (hw : ∀ i ∈ P, 0 ≤ w i) (order : ∀ i ∈ P, ∀ j ∈ P, x i ≤ x j → x i + s i ≤ x j + s j) :
    Weak P w (fun i => x i + m) (fun i => x i + s i) ↔ ∀ j ∈ P, ∑ i ∈ P with x i ≤ x j, w i * s i ≤ m * ∑ i ∈ P with x i ≤ x j, w i := by
  rw [ends_low_iff hw fun i hi j hj h => order i hi j hj (by linarith)]
  refine forall₂_congr fun j _ => ?_
  have e : (P.filter fun i => x i + m ≤ x j + m) = P.filter fun i => x i ≤ x j := filter_congr fun i _ => add_le_add_iff_right m
  rw [e, mul_sum, ← sub_nonpos (b := ∑ i ∈ P with x i ≤ x j, m * w i), ← sum_sub_distrib]
  exact iff_of_eq (congrArg (· ≤ (0 : ℝ)) (sum_congr rfl fun i _ => by ring))

theorem equal_amount_weak (hw : ∀ i ∈ P, 0 ≤ w i) (H : ∀ t, ∑ i ∈ P with x i ≤ t, w i * s i ≤ m * ∑ i ∈ P with x i ≤ t, w i) : Weak P w (fun i => x i + m) fun i => x i + s i := by
  refine ends_low_weak hw fun t => ?_
  have e : (P.filter fun i => x i + m ≤ t) = P.filter fun i => x i ≤ t - m := filter_congr fun i _ => by constructor <;> intro h <;> linarith
  rw [e, sum_congr rfl (g := fun i => w i * s i - m * w i) fun i _ => by ring, sum_sub_distrib, ← mul_sum]
  linarith [H (t - m)]

theorem rising_amount_weak (hw : ∀ i ∈ P, 0 ≤ w i) (rise : ∀ i ∈ P, ∀ j ∈ P, x i ≤ x j → s i ≤ s j) (mean : ∑ i ∈ P, w i * s i = m * ∑ i ∈ P, w i) :
    Weak P w (fun i => x i + m) fun i => x i + s i :=
  equal_amount_weak hw fun t => by
    have := low_get_less hw (fun i hi j hj h => rise i hi j hj h.le) mean t
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at this
    linarith

theorem rising_payment_weak (hw : ∀ i ∈ P, 0 ≤ w i) (rise : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → r i ≤ r j) (slower : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → y i - r i ≤ y j - r j)
    (same : ∑ i ∈ P, w i * r i = m * ∑ i ∈ P, w i) : Weak P w (fun i => y i - r i) fun i => y i - m := by
  refine ends_low_weak hw fun t => ?_
  have up : ∀ i ∈ P, ∀ j ∈ P, y i - r i < y j - r j → r i ≤ r j := fun i hi j hj h =>
    rise i hi j hj (le_of_not_ge fun h' => absurd (slower j hj i hi h') (not_le.2 h))
  have := low_get_less (x := fun i => y i - r i) hw up same t
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
  ring

theorem rising_payment_sup (hw : ∀ i ∈ P, 0 < w i) (rise : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → r i ≤ r j) (slower : ∀ i ∈ P, ∀ j ∈ P, y i ≤ y j → y i - r i ≤ y j - r j)
    (same : ∑ i ∈ P, w i * r i = m * ∑ i ∈ P, w i) {a : ι} (ha : a ∈ P) (low : ∀ i ∈ P, y a ≤ y i) (less : r a < m) : Sup P w (fun i => y i - r i) fun i => y i - m := by
  refine ⟨rising_payment_weak (fun i hi => (hw i hi).le) rise slower same, _, chooser_min (y a - r a), ?_⟩
  refine sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le) ⟨a, ha, mul_lt_mul_of_pos_left ?_ (hw a ha)⟩
  · rw [min_eq_right (slower a ha i hi (low i hi))]; exact min_le_right _ _
  · rw [min_self]; exact (min_le_left _ _).trans_lt (by linarith)

theorem rises_faster : ¬ Weak univ (fun _ : Fin 3 => (1 : ℝ)) (fun i => ![4, 10, 11] i - ![0, 0, 12] i) fun i => ![4, 10, 11] i - 4 := fun h => by
  have := h _ (chooser_min 0)
  norm_num [Fin.sum_univ_three, min_def] at this

section InContract

variable {W : World} {C : Contract W} {a b : C.Law} {G : Finset W.Being}

theorem ends_low_prefers (out : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (H : ∀ t, ∑ q ∈ C.states ×ˢ G with C.welfare a q.1 q.2 ≤ t, C.prob q.1 * C.chance q.2 * (C.welfare b q.1 q.2 - C.welfare a q.1 q.2) ≤ 0) : C.Prefers a b :=
  (prefersP_iff (OneHarm.onLots_of_group out)).2 (ends_low_weak (fun _ _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) H)

theorem ends_low_superior (out : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (H : ∀ t, ∑ q ∈ C.states ×ˢ G with C.welfare a q.1 q.2 ≤ t, C.prob q.1 * C.chance q.2 * (C.welfare b q.1 q.2 - C.welfare a q.1 q.2) ≤ 0)
    (more : ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare b q.1 q.2 < ∑ q ∈ C.states ×ˢ G, C.prob q.1 * C.chance q.2 * C.welfare a q.1 q.2) :
    C.Superior a b ∧ (a ∈ C.feasible → ¬ C.Justified b) := by
  have h : C.Superior a b := (superior_iff (OneHarm.onLots_of_group out)).2 (ends_low_sup (fun _ _ => (mul_pos (C.prob_pos _) (C.chance_pos _)).le) H more)
  exact ⟨h, fun ha hb => hb.2 a ha h⟩

end InContract

section Example

example : Sup univ (fun _ : Fin 4 => (1 : ℝ)) (fun i => ![2, 5, 9, 20] i - ![0, 1, 2, 9] i) fun i => ![2, 5, 9, 20] i - 3 :=
  rising_payment_sup (fun _ _ => one_pos) (fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num) (fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_four]) (a := 0) (mem_univ _) (fun i _ => by fin_cases i <;> norm_num) (by norm_num)

example : Weak univ (fun _ : Fin 4 => (1 : ℝ)) (fun i => ![2, 5, 9, 20] i + 2) fun i => ![2, 5, 9, 20] i + ![0, 1, 2, 5] i :=
  rising_amount_weak (fun _ _ => zero_le_one) (fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_four])

example : ¬ Weak univ (fun _ : Fin 2 => (1 : ℝ)) (fun i => ![100, 110] i - ![64 / 3, 56 / 3] i) fun i => ![100, 110] i - 20 := fun h => by
  have := h _ (chooser_min 80)
  norm_num [Fin.sum_univ_two, min_def] at this

def tabL (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![4, 5, 9, 9, 9] else ![1, 7, 9, 9, 9]) b

example : Weak univ (fun _ : Fin 5 => (1 : ℝ)) ![4, 5, 9, 9, 9] ![1, 7, 9, 9, 9] :=
  (ends_low_iff (fun _ _ => zero_le_one) fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num).2 fun j _ => by
    rw [sum_filter]
    fin_cases j <;> norm_num [Fin.sum_univ_five]

example : (SmallTable.mk tabL).Prefers true false := by
  classical
  refine ends_low_prefers (G := univ) (fun _ x h => absurd (mem_univ x) h) (levels_enough fun q _ => ?_)
  rw [sum_filter, sum_product]
  show ∑ s : Fin 3, ∑ b : Fin 5, (if tabL true s b ≤ tabL true q.1 q.2 then (1 : ℝ) * 1 * (tabL false s b - tabL true s b) else 0) ≤ 0
  obtain ⟨s, b⟩ := q
  fin_cases b <;> norm_num [Fin.sum_univ_five, Fin.sum_univ_three, tabL]

end Example

end Lex.WhoEndsLow
