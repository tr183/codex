import Lex.FiniteLots

namespace Lex.AllOrNothing

open Finset FiniteLots

variable {ι : Type*} {P : Finset ι} {w X : ι → ℝ} {L p : ℝ}

theorem sum_neg_loss : ∑ i ∈ P, w i * (-(L * X i)) = -(L * ∑ i ∈ P, w i * X i) := by
  rw [mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem ends_eq (h1 : ∑ i ∈ P, w i = 1) (a b : ℝ) : ∑ i ∈ P, w i * (X i * a + (1 - X i) * b) =
    (∑ i ∈ P, w i * X i) * a + (1 - ∑ i ∈ P, w i * X i) * b := by
  have e : ∀ i ∈ P, w i * (X i * a + (1 - X i) * b) = w i * X i * (a - b) + w i * b := fun i _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, ← sum_mul, h1]; ring

theorem part_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    z * φ (-L) + (1 - z) * φ 0 ≤ φ (-(L * z)) := by
  have h2 := hφ.2.2 (Set.mem_univ (-L)) (Set.mem_univ (0 : ℝ)) hz.1 (sub_nonneg.2 hz.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at h2
  rwa [show z * -L = -(L * z) by ring] at h2

theorem linked_iff (hw : ∀ i ∈ P, 0 ≤ w i) (h1 : ∑ i ∈ P, w i = 1) (hX : ∀ i ∈ P, 0 ≤ X i ∧ X i ≤ 1) (hL : 0 < L) :
    (∀ φ, Chooser φ → p * φ (-L) + (1 - p) * φ 0 ≤ ∑ i ∈ P, w i * φ (-(L * X i))) ↔ ∑ i ∈ P, w i * X i ≤ p := by
  constructor
  · intro h
    have h2 := h id chooser_id
    simp only [id] at h2
    rw [sum_neg_loss] at h2
    exact le_of_mul_le_mul_left (by linarith : L * ∑ i ∈ P, w i * X i ≤ L * p) hL
  · intro hm φ hφ
    have hstep := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (part_ge (L := L) hφ (hX i hi)) (hw i hi)
    rw [ends_eq h1] at hstep
    have hmono : φ (-L) ≤ φ 0 := hφ.1 (by linarith)
    have := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hmono)
    linarith

theorem linked_sup_iff (hw : ∀ i ∈ P, 0 ≤ w i) (h1 : ∑ i ∈ P, w i = 1) (hX : ∀ i ∈ P, 0 ≤ X i ∧ X i ≤ 1) (hL : 0 < L) :
    ((∀ φ, Chooser φ → p * φ (-L) + (1 - p) * φ 0 ≤ ∑ i ∈ P, w i * φ (-(L * X i))) ∧
      ∃ φ, Chooser φ ∧ p * φ (-L) + (1 - p) * φ 0 < ∑ i ∈ P, w i * φ (-(L * X i))) ↔
      ∑ i ∈ P, w i * X i ≤ p ∧ (∑ i ∈ P, w i * X i < p ∨ ∃ i ∈ P, 0 < w i ∧ 0 < X i ∧ X i < 1) := by
  rw [linked_iff hw h1 hX hL]
  refine and_congr_right fun hm => ⟨fun ⟨φ, hφ, hlt⟩ => ?_, ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨hp, hno⟩ := hno
    have hp : p = ∑ i ∈ P, w i * X i := le_antisymm hp hm
    refine absurd hlt (not_lt.2 (le_of_eq ?_))
    rw [hp, ← ends_eq h1]
    refine sum_congr rfl fun i hi => ?_
    rcases (hw i hi).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rcases (hX i hi).1.eq_or_lt with h2 | h2
      · rw [← h2]; simp
      · rw [le_antisymm (hX i hi).2 (hno i hi h h2)]; simp
  · rintro (h | ⟨i, hi, h2, h3, h4⟩)
    · refine ⟨id, chooser_id, ?_⟩
      simp only [id]
      rw [sum_neg_loss]
      have := mul_lt_mul_of_pos_left h hL
      linarith
    ·
      refine ⟨fun y => min y (-(L * X i)), chooser_min _, ?_⟩
      have hLX : 0 < L * X i := mul_pos hL h3
      have hLX1 : L * X i < L := by nlinarith
      have e1 : min (-L) (-(L * X i)) = -L := min_eq_left (by linarith)
      have e2 : min (0 : ℝ) (-(L * X i)) = -(L * X i) := min_eq_right (by linarith)
      have hstep : ∑ j ∈ P, w j * (X j * min (-L) (-(L * X i)) + (1 - X j) * min 0 (-(L * X i))) <
          ∑ j ∈ P, w j * min (-(L * X j)) (-(L * X i)) := by
        refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (part_ge (chooser_min _) (hX j hj)) (hw j hj)) ⟨i, hi, ?_⟩
        refine mul_lt_mul_of_pos_left ?_ h2
        rw [e1, e2, min_self]
        nlinarith [mul_pos h3 (sub_pos.2 hLX1)]
      rw [ends_eq h1] at hstep
      have hmono : min (-L) (-(L * X i)) ≤ min 0 (-(L * X i)) := min_le_min_right _ (by linarith)
      have := mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hmono)
      show p * min (-L) (-(L * X i)) + (1 - p) * min 0 (-(L * X i)) < ∑ j ∈ P, w j * min (-(L * X j)) (-(L * X i))
      linarith

theorem mean_above (hL : 0 < L) (h : p < ∑ i ∈ P, w i * X i) :
    ∑ i ∈ P, w i * id (-(L * X i)) < p * id (-L) + (1 - p) * id 0 := by
  simp only [id]
  rw [sum_neg_loss]
  have := mul_lt_mul_of_pos_left h hL
  linarith

example : (∀ φ, Chooser φ → 1 / 10 * φ (-5) + (1 - 1 / 10) * φ 0 ≤
      ∑ i : Fin 3, ![43 / 50, 1 / 10, 1 / 25] i * φ (-(5 * (![0, 1 / 2, 1] : Fin 3 → ℝ) i))) ∧
    (∃ φ, Chooser φ ∧ 1 / 10 * φ (-5) + (1 - 1 / 10) * φ 0 <
      ∑ i : Fin 3, ![17 / 20, 1 / 10, 1 / 20] i * φ (-(5 * (![0, 1 / 2, 1] : Fin 3 → ℝ) i))) ∧
    ¬ ∀ φ, Chooser φ → 1 / 10 * φ (-5) + (1 - 1 / 10) * φ 0 ≤
      ∑ i : Fin 3, ![21 / 25, 1 / 10, 3 / 50] i * φ (-(5 * (![0, 1 / 2, 1] : Fin 3 → ℝ) i)) := by
  have hX : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (![0, 1 / 2, 1] : Fin 3 → ℝ) i ∧ (![0, 1 / 2, 1] : Fin 3 → ℝ) i ≤ 1 :=
    fun i _ => by fin_cases i <;> norm_num
  refine ⟨(linked_iff (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]) hX (by norm_num)).2
    (by norm_num [Fin.sum_univ_three]), ((linked_sup_iff (fun i _ => by fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_three]) hX (by norm_num)).2 ⟨by norm_num [Fin.sum_univ_three], Or.inr ⟨1, mem_univ _, ?_⟩⟩).2,
    fun h => ?_⟩
  · norm_num
  · have := (linked_iff (fun i _ => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three]) hX (by norm_num)).1 h
    norm_num [Fin.sum_univ_three] at this

end Lex.AllOrNothing
