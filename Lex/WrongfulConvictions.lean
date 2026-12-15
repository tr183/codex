import Mathlib

namespace Lex.WrongfulConvictions

def extraCost (π π₀ K c F : ℝ) : ℝ := π * (K + c * F) - π₀ * (c * F)

noncomputable def fine (G π π₀ K c : ℝ) : ℝ := (G - π * K) / (c * (π - π₀))

variable {G π π₀ K c : ℝ}

theorem deters_iff (hc : 0 < c) (h : π₀ < π) {F : ℝ} : G ≤ extraCost π π₀ K c F ↔ fine G π π₀ K c ≤ F := by
  unfold extraCost fine
  rw [div_le_iff₀ (mul_pos hc (sub_pos.2 h))]
  constructor <;> intro h <;> linarith

theorem fine_zero (hπ : 0 < π) (hc : 0 < c) : fine G π 0 K c = (G / π - K) / c := by
  unfold fine
  rw [sub_zero]
  field_simp

theorem fine_mono (hc : 0 < c) (hG : π * K < G) {π₁ : ℝ} (h01 : π₀ < π₁) (h1 : π₁ < π) :
    fine G π π₀ K c < fine G π π₁ K c := by
  unfold fine
  exact div_lt_div_of_pos_left (sub_pos.2 hG) (mul_pos hc (sub_pos.2 h1)) (mul_lt_mul_of_pos_left (by linarith) hc)

theorem no_fine_deters (hc : 0 ≤ c) (h : π ≤ π₀) (hG : π * K < G) {F : ℝ} (hF : 0 ≤ F) :
    extraCost π π₀ K c F < G := by
  unfold extraCost
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hc hF)]

theorem example_500 : fine 100 (1 / 5) (1 / 25) 100 1 = 500 ∧ fine 100 (1 / 5) 0 100 1 = 400 := by
  constructor <;> norm_num [fine]

end Lex.WrongfulConvictions
