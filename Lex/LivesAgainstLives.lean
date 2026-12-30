import Lex.ForceFormula

namespace Lex.LivesAgainstLives

open Finset FiniteLots ForceFormula

variable {n g k m x y t z c D : ℝ}

def taken (n g k : ℝ) : ℝ := n * g + k

section Averaged

variable {β : Type*} {P : Finset β} {ω a d : β → ℝ}

theorem averaged_iff (hω : ∀ b ∈ P, 0 ≤ ω b) (hd : ∀ b ∈ P, 0 ≤ d b) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    Weak P ω (fun b => a b - c * taken n g k * d b) (fun b => a b - c * m * d b) ↔ taken n g k ≤ m := by
  constructor
  · intro h
    have h1 := h.mean
    have e : ∀ s : ℝ, ∑ b ∈ P, ω b * (a b - c * s * d b) = ∑ b ∈ P, ω b * a b - s * (c * ∑ b ∈ P, ω b * d b) := fun s => by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [e, e] at h1
    have h2 : 0 < ∑ b ∈ P, ω b * d b := sum_pos' (fun b hb => mul_nonneg (hω b hb) (hd b hb)) ⟨j, hj, mul_pos hωj hdj⟩
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hc h2)
  · exact fun h φ hφ => sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hφ.1 (sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (hd b hb)) _)) (hω b hb)

theorem averaged_sup_iff (hω : ∀ b ∈ P, 0 ≤ ω b) (hd : ∀ b ∈ P, 0 ≤ d b) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    Sup P ω (fun b => a b - c * taken n g k * d b) (fun b => a b - c * m * d b) ↔ taken n g k < m := by
  constructor
  · intro h
    refine lt_of_le_of_ne ((averaged_iff hω hd hc hj hωj hdj).1 h.1) fun h1 => ?_
    rw [h1] at h
    exact not_sup_self h
  · intro h
    refine sup_of_le hω (fun b hb => ?_) hj hωj ?_
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hc.le) (hd b hb)) _
    · exact sub_lt_sub_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hc) hdj) _

theorem bar_sup_iff (hω : ∀ b ∈ P, 0 ≤ ω b) (hd : ∀ b ∈ P, 0 ≤ d b) (hc : 0 < c) {j : β} (hj : j ∈ P) (hωj : 0 < ω j) (hdj : 0 < d j) :
    Sup P ω (fun b => a b - c * m * d b) (fun b => a b - c * taken n g k * d b) ↔ m < taken n g k := by
  constructor
  · intro h
    by_contra h1
    rcases (not_lt.1 h1).eq_or_lt with h2 | h2
    · rw [h2] at h
      exact not_sup_self h
    · exact h.not_symm ((averaged_sup_iff hω hd hc hj hωj hdj).2 h2)
  · intro h
    refine sup_of_le hω (fun b hb => ?_) hj hωj ?_
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hc.le) (hd b hb)) _
    · exact sub_lt_sub_left (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hc) hdj) _

theorem tie (h : taken n g k = m) (b : β) : a b - c * taken n g k * d b = a b - c * m * d b := by rw [h]

end Averaged

theorem level_iff (hD : 0 < D) : Weak univ (![taken n g k, m] : Fin 2 → ℝ) ![y - D, y] ![y, y - D] ↔ taken n g k ≤ m := by
  constructor
  · intro h
    have h1 := h.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact le_of_mul_le_mul_right (by linarith) hD
  · intro h φ hφ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 (hφ.1 (show y - D ≤ y by linarith)))
    linarith

theorem pretext_iff (ht : 0 < t) (hz : 0 < z) (hc : 0 < c) (hx : 0 < x) (h0 : 0 ≤ taken n g k) (h : taken n g k < m) :
    Weak univ ![t, z] ![y - c * taken n g k, y - c * x] ![y - c * m, y] ↔ x ≤ m ∧ z * x ≤ t * (m - taken n g k) := by
  have h1 := mul_lt_mul_of_pos_left h hc
  have h2 := mul_pos hc hx
  have h3 := mul_nonneg hc.le h0
  rw [trade_weak ht hz (show y - c * m < y - c * taken n g k by linarith) (show y - c * x < y by linarith), min_eq_left (show y - c * taken n g k ≤ y by linarith)]
  refine and_congr (by rw [sub_le_sub_iff_left, mul_le_mul_iff_of_pos_left hc]) ?_
  rw [← mul_le_mul_iff_of_pos_left hc (b := z * x)]
  constructor <;> intro h <;> linarith

theorem cases_counted : (taken 100 0 0 < 50 ∧ ∀ m : ℝ, taken 100 (1 / 2) 0 < m ↔ 50 < m) ∧ (1 : ℝ) + 4 = taken 10 (1 / 2) 0 ∧
    (taken 150 (99 / 100) 0 = 148 + 1 / 2 ∧ (1 / 100 : ℝ) * 50000 = 500) ∧ taken 150 (999 / 1000) 0 = 149 + 85 / 100 ∧ (1 / 1000 : ℝ) * 50000 = 50 := by
  unfold taken
  norm_num

end Lex.LivesAgainstLives
