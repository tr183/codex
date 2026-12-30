import Lex.LevelBetween

namespace Lex.AwardsForRevocation

open Finset FiniteLots Contract LevelBetween

section Awards

variable {ι : Type*} [Fintype ι] {w g : ι → ℝ} {h p E lam n a a' : ℝ}

noncomputable def holder (g : ι → ℝ) (h E lam a : ℝ) (i : ι) : ℝ := if lam * a < g i then h + a else h + E

noncomputable def payer (g : ι → ℝ) (p lam n a : ℝ) (i : ι) : ℝ := if lam * a < g i then p + (g i - lam * a) / n else p

def wt (w : ι → ℝ) (n : ℝ) : ι ⊕ ι → ℝ := Sum.elim w fun i => n * w i

noncomputable def levels (g : ι → ℝ) (h p E lam n a : ℝ) : ι ⊕ ι → ℝ := Sum.elim (holder g h E lam a) (payer g p lam n a)

noncomputable def total (w g : ι → ℝ) (h p E lam n a : ℝ) : ℝ := ∑ i, wt w n i * levels g h p E lam n a i

omit [Fintype ι] in
private theorem holder_mono (hl : 0 < lam) (h1 : a ≤ a') (h2 : a ≤ E) (i : ι) : holder g h E lam a i ≤ holder g h E lam a' i := by
  unfold holder
  have := mul_le_mul_of_nonneg_left h1 hl.le
  split_ifs with h3 h4 h4 <;> linarith

omit [Fintype ι] in
private theorem payer_anti (hl : 0 < lam) (hn : 0 < n) (h1 : a ≤ a') (i : ι) : payer g p lam n a' i ≤ payer g p lam n a i := by
  unfold payer
  have := mul_le_mul_of_nonneg_left h1 hl.le
  split_ifs with h3 h4 h4
  · linarith [div_le_div_of_nonneg_right (show g i - lam * a' ≤ g i - lam * a by linarith) hn.le]
  · linarith
  · linarith [div_pos (sub_pos.2 h4) hn]
  · exact le_rfl

omit [Fintype ι] in
private theorem le_payer (hn : 0 < n) (i : ι) : p ≤ payer g p lam n a i := by
  unfold payer; split_ifs with h
  · linarith [div_pos (sub_pos.2 h) hn]
  · exact le_rfl

omit [Fintype ι] in
private theorem wt_pos (hw : ∀ i, 0 < w i) (hn : 0 < n) (i : ι ⊕ ι) : 0 < wt w n i := by
  cases i <;> simp only [wt, Sum.elim_inl, Sum.elim_inr]
  · exact hw _
  · exact mul_pos hn (hw _)

omit [Fintype ι] in

private theorem below_all (hn : 0 < n) (hE : a ≤ E) (below : ∀ i, holder g h E lam a i ≤ payer g p lam n a i) (i j : ι) :
    holder g h E lam a i ≤ payer g p lam n a j := by
  by_cases h1 : lam * a < g i
  · have hi : holder g h E lam a i = h + a := ite_eq_left h1
    refine le_trans ?_ (below j)
    rw [hi]; unfold holder; split_ifs <;> linarith
  · exact (below i).trans ((show payer g p lam n a i = p from ite_eq_right h1).le.trans (le_payer hn j))

theorem larger_better [Nonempty ι] (hw : ∀ i, 0 < w i) (hl : 0 < lam) (hn : 0 < n) (h1 : a < a') (h2 : a' ≤ E)
    (below : ∀ i, holder g h E lam a' i ≤ payer g p lam n a' i) (tot : total w g h p E lam n a ≤ total w g h p E lam n a')
    (some_case : ∃ i, lam * a < g i) : Sup univ (wt w n) (levels g h p E lam n a') (levels g h p E lam n a) := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ (holder g h E lam a') univ_nonempty
  obtain ⟨j, hj⟩ := some_case
  refine sup_of_level (K := holder g h E lam a' m) (fun i _ => (wt_pos hw hn i).le) (fun i _ => ?_) tot (mem_univ (Sum.inl j)) (wt_pos hw hn _) ?_
  · rcases i with i | i
    · exact Or.inl ⟨holder_mono hl h1.le (h1.le.trans h2) i, hm i (mem_univ i)⟩
    · exact Or.inr ⟨below_all hn h2 below m i, payer_anti hl hn h1.le i⟩
  · show holder g h E lam a j < holder g h E lam a' j
    unfold holder; rw [ite_eq_left hj]; split_ifs <;> linarith

theorem smaller_better [Nonempty ι] (hw : ∀ i, 0 < w i) (hl : 0 < lam) (hn : 0 < n) (h1 : a < a') (h2 : a ≤ E)
    (above : ∀ i, payer g p lam n a i ≤ holder g h E lam a i) (tot : total w g h p E lam n a' ≤ total w g h p E lam n a)
    (some_case : ∃ i, lam * a < g i) : Sup univ (wt w n) (levels g h p E lam n a) (levels g h p E lam n a') := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ (payer g p lam n a) univ_nonempty
  obtain ⟨j, hj⟩ := some_case
  have all : ∀ i, payer g p lam n a m ≤ holder g h E lam a i := fun i => by
    by_cases hi : lam * a < g i
    · by_cases hk : lam * a < g m
      · refine (above m).trans_eq ?_
        rw [show holder g h E lam a m = h + a from ite_eq_left hk, show holder g h E lam a i = h + a from ite_eq_left hi]
      · rw [show payer g p lam n a m = p from ite_eq_right hk]; exact (le_payer hn i).trans (above i)
    · refine (above m).trans ?_
      rw [show holder g h E lam a i = h + E from ite_eq_right hi]; unfold holder; split_ifs <;> linarith
  refine sup_of_level (K := payer g p lam n a m) (fun i _ => (wt_pos hw hn i).le) (fun i _ => ?_) tot (mem_univ (Sum.inr j)) (wt_pos hw hn _) ?_
  · rcases i with i | i
    · exact Or.inr ⟨all i, holder_mono hl h1.le h2 i⟩
    · exact Or.inl ⟨payer_anti hl hn h1.le i, hm i (mem_univ i)⟩
  · show payer g p lam n a' j < payer g p lam n a j
    unfold payer; rw [ite_eq_left hj]
    split_ifs
    · linarith [div_lt_div_of_pos_right (show g j - lam * a' < g j - lam * a by nlinarith) hn]
    · linarith [div_pos (sub_pos.2 hj) hn]

omit [Fintype ι] in
private theorem below_smaller (hl : 0 < lam) (hn : 0 < n) (h1 : a ≤ E) (below : ∀ i, h + E ≤ payer g p lam n E i) (i : ι) :
    holder g h E lam a i ≤ payer g p lam n a i := by
  refine le_trans ?_ ((below i).trans (payer_anti hl hn h1 i))
  unfold holder; split_ifs <;> linarith

private theorem total_above (hw : ∀ i, 0 < w i) (hl : 1 < lam) (hn : 0 < n) (h1 : E < a') :
    total w g h p E lam n a' ≤ total w g h p E lam n E ∧ ((∃ i, lam * E < g i) → total w g h p E lam n a' < total w g h p E lam n E) := by
  have e : ∀ a, total w g h p E lam n a = ∑ i, w i * (holder g h E lam a i + n * payer g p lam n a i) := fun a => by
    simp only [total, Fintype.sum_sum_type, wt, levels, Sum.elim_inl, Sum.elim_inr, mul_add, sum_add_distrib]
    congr 1; exact sum_congr rfl fun i _ => by ring
  have strict : ∀ i, lam * E < g i → holder g h E lam a' i + n * payer g p lam n a' i < holder g h E lam E i + n * payer g p lam n E i := fun i hi => by
    unfold holder payer
    rw [ite_eq_left hi, ite_eq_left hi]
    have e1 : n * (p + (g i - lam * E) / n) = n * p + (g i - lam * E) := by field_simp
    split_ifs
    · have e2 : n * (p + (g i - lam * a') / n) = n * p + (g i - lam * a') := by field_simp
      rw [e1, e2]; nlinarith
    · rw [e1]; linarith
  have weak : ∀ i, holder g h E lam a' i + n * payer g p lam n a' i ≤ holder g h E lam E i + n * payer g p lam n E i := fun i => by
    by_cases hi : lam * E < g i
    · exact (strict i hi).le
    · have hi' : ¬ lam * a' < g i := fun hh => hi (lt_trans (by nlinarith) hh)
      simp only [holder, payer, ite_eq_right hi, ite_eq_right hi', le_refl]
  rw [e, e]
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (weak i) (hw i).le, fun ⟨i, hi⟩ =>
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (weak i) (hw i).le) ⟨i, mem_univ i, mul_lt_mul_of_pos_left (strict i hi) (hw i)⟩⟩

omit [Fintype ι] in
private theorem same_of_none (h1 : a ≤ a') (hl : 0 < lam) (hno : ∀ i, ¬ lam * a < g i) : levels g h p E lam n a' = levels g h p E lam n a := by
  have hno' : ∀ i, ¬ lam * a' < g i := fun i hh => hno i (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hl.le) hh)
  funext i; rcases i with i | i <;> simp only [levels, Sum.elim_inl, Sum.elim_inr, holder, payer, ite_eq_right (hno _), ite_eq_right (hno' _)]

private theorem not_weak_of_cap {κ : Type*} [Fintype κ] {v x y : κ → ℝ} {k : ℝ} (hv : ∀ i, 0 < v i) (hx : ∀ i, k ≤ x i) {j : κ} (hj : y j < k) :
    ¬ Weak univ v y x := fun H => by
  refine absurd (weak_iff_caps.1 H k) (not_le.2 (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hv i).le) ⟨j, mem_univ j, mul_lt_mul_of_pos_left ?_ (hv j)⟩))
  · rw [min_eq_right (hx i)]; exact min_le_right _ _
  · rwa [min_eq_right (hx j), min_eq_left hj.le]

theorem expectation_left (hw : ∀ i, 0 < w i) (hl : 1 < lam) (hn : 0 < n) (below : ∀ i, h + E ≤ payer g p lam n E i) (a' : ℝ) :
    ¬ Sup univ (wt w n) (levels g h p E lam n a') (levels g h p E lam n E) := by
  intro hs
  have hh : ∀ i, holder g h E lam E i = h + E := fun i => by unfold holder; split_ifs <;> rfl
  by_cases hno : ∀ i, ¬ lam * min a' E < g i
  · have e1 := same_of_none (g := g) (h := h) (p := p) (E := E) (n := n) (min_le_left a' E) (by linarith) hno
    have e2 := same_of_none (g := g) (h := h) (p := p) (E := E) (n := n) (min_le_right a' E) (by linarith) hno
    rw [e1, e2] at hs
    exact not_sup_self hs
  · simp only [not_forall, not_not] at hno
    obtain ⟨i, hi⟩ := hno
    rcases lt_or_ge a' E with h1 | h1
    · rw [min_eq_left h1.le] at hi
      refine not_weak_of_cap (k := h + E) (wt_pos hw hn) (fun i => ?_) (j := Sum.inl i) ?_ hs.1
      · rcases i with i | i
        · exact (hh i).ge
        · exact below i
      · show holder g h E lam a' i < h + E
        rw [show holder g h E lam a' i = h + a' from ite_eq_left hi]; linarith
    · rw [min_eq_right h1] at hi
      rcases h1.eq_or_lt with rfl | h1
      · exact not_sup_self hs
      · exact absurd hs.1.mean (not_le.2 ((total_above hw hl hn h1).2 ⟨i, hi⟩))

theorem smaller_left_iff [Nonempty ι] (hw : ∀ i, 0 < w i) (hl : 1 < lam) (hn : 0 < n) (below : ∀ i, h + E ≤ payer g p lam n E i) (h1 : a < E)
    (some_case : ∃ i, lam * a < g i) :
    (∀ a', ¬ Sup univ (wt w n) (levels g h p E lam n a') (levels g h p E lam n a)) ↔
      ∀ a', a < a' → a' ≤ E → total w g h p E lam n a' < total w g h p E lam n a := by
  have hl0 : 0 < lam := by linarith
  constructor
  · intro H a' h2 h3
    by_contra hn'
    exact H a' (larger_better hw hl0 hn h2 h3 (below_smaller hl0 hn h3 below) (not_lt.1 hn') some_case)
  · intro H a' hs
    have hm : total w g h p E lam n a ≤ total w g h p E lam n a' := hs.1.mean
    rcases lt_trichotomy a' a with h2 | rfl | h2
    · obtain ⟨i, hi⟩ := some_case
      refine not_weak_of_cap (k := h + a) (wt_pos hw hn) (fun j => ?_) (j := Sum.inl i) ?_ hs.1
      · have hj : ∀ j, h + a ≤ holder g h E lam a j := fun j => by unfold holder; split_ifs <;> linarith
        rcases j with j | j
        · exact hj j
        · exact (hj j).trans (below_smaller hl0 hn h1.le below j)
      · show holder g h E lam a' i < h + a
        rw [show holder g h E lam a' i = h + a' from ite_eq_left (lt_trans (mul_lt_mul_of_pos_left h2 hl0) hi)]; linarith
    · exact not_sup_self hs
    · rcases le_or_gt a' E with h3 | h3
      · exact absurd hm (not_le.2 (H a' h2 h3))
      · exact absurd hm (not_le.2 ((total_above hw hl hn h3).1.trans_lt (H E h1 le_rfl)))

end Awards

namespace Example

noncomputable abbrev half : Fin 2 → ℝ := fun _ => 1 / 2

abbrev gains : Fin 2 → ℝ := ![4, 6]

noncomputable abbrev tab (a : ℝ) : Fin 2 ⊕ Fin 2 → ℝ := levels gains 0 20 2 (3 / 2) 1 a

theorem totals : total half gains 0 20 2 (3 / 2) 1 0 = 25 ∧ total half gains 0 20 2 (3 / 2) 1 (5 / 2) = 95 / 4 ∧ total half gains 0 20 2 (3 / 2) 1 3 = 93 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [total, wt, levels, holder, payer, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, gains, half, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)

theorem five_halves_rejects_three : Sup univ (wt half 1) (tab (5 / 2)) (tab 3) := by
  rw [sup_iff_caps]
  have e : ∀ a k, ∑ i, wt half 1 i * min (tab a i) k = 1 / 2 * (min (tab a (Sum.inl 0)) k + min (tab a (Sum.inl 1)) k + min (tab a (Sum.inr 0)) k + min (tab a (Sum.inr 1)) k) := fun a k => by
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, half]; ring
  have v : tab (5 / 2) (Sum.inl 0) = 5 / 2 ∧ tab (5 / 2) (Sum.inl 1) = 5 / 2 ∧ tab (5 / 2) (Sum.inr 0) = 81 / 4 ∧ tab (5 / 2) (Sum.inr 1) = 89 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [levels, holder, payer, Sum.elim_inl, Sum.elim_inr, gains, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have v' : tab 3 (Sum.inl 0) = 2 ∧ tab 3 (Sum.inl 1) = 3 ∧ tab 3 (Sum.inr 0) = 20 ∧ tab 3 (Sum.inr 1) = 43 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [levels, holder, payer, Sum.elim_inl, Sum.elim_inr, gains, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  simp only [e, v, v']
  refine ⟨fun k => ?_, 5 / 2, by norm_num⟩
  have h1 : min (20 : ℝ) k ≤ min (81 / 4) k := min_le_min_right k (by norm_num)
  have h2 : min (43 / 2 : ℝ) k ≤ min (89 / 4) k := min_le_min_right k (by norm_num)
  have h3 : min (2 : ℝ) k + min 3 k ≤ min (5 / 2) k + min (5 / 2) k := by
    rcases le_total (5 / 2) k with h | h
    · rw [min_eq_left h]; linarith [min_le_left 2 k, min_le_left 3 k]
    · rw [min_eq_right h]; linarith [min_le_right 2 k, min_le_right 3 k]
  linarith

end Example

end Lex.AwardsForRevocation
