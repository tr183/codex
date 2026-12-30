import Mathlib.Tactic

namespace Lex.CostsAndCover

variable {θ Δ c r p q k L : ℝ}

theorem partly_iff (hθ : 0 < θ) : 0 < θ * (Δ - r * c) - (1 - r) * c ↔ c * (r + (1 - r) / θ) < Δ := by
  have e : θ * (Δ - r * c) - (1 - r) * c = θ * (Δ - c * (r + (1 - r) / θ)) := by field_simp; ring
  rw [e, mul_pos_iff_of_pos_left hθ, sub_pos]

theorem none_too_dear (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hr : r ≤ 1) (hc : 0 ≤ c) (h : c * (r + (1 - r) / θ) < Δ) : c < Δ := by
  have : 1 - r ≤ (1 - r) / θ := by rw [le_div_iff₀ hθ]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ r + (1 - r) / θ by linarith) hc]

theorem left_out (hθ : 0 < θ) : (c < Δ ∧ ¬ 0 < θ * (Δ - r * c) - (1 - r) * c) ↔ c < Δ ∧ Δ ≤ c * (r + (1 - r) / θ) := by rw [partly_iff hθ, not_lt]

example : (1 / 10 : ℝ) * (10 - 1 / 2 * 2) - (1 - 1 / 2) * 2 = -(1 / 10) := by norm_num

theorem success_costs (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : p ≤ 1) (hc : 0 ≤ c) (h : 0 < p * (θ * (Δ - c)) - (1 - p) * c) : c < p * Δ := by
  have h1 : θ * ((1 - p) * c) ≤ (1 - p) * c := mul_le_of_le_one_left (mul_nonneg (by linarith) hc) hθ1
  have : 0 < θ * (p * Δ - c) := by nlinarith
  linarith [(mul_pos_iff_of_pos_left hθ).1 this]

example : (1 : ℝ) < 1 / 2 * 4 ∧ (1 / 2 : ℝ) * (1 / 10 * (4 - 1)) - (1 - 1 / 2) * 1 = -(7 / 20) := by norm_num

theorem failure_counted (hθ : 0 < θ) (hp : 0 < p) : 0 < p * (θ * (Δ - c / p) + (c / p - c)) - (1 - p) * c ↔ c < p * Δ := by
  have e : p * (θ * (Δ - c / p) + (c / p - c)) - (1 - p) * c = θ * (p * Δ - c) := by field_simp; ring
  rw [e, mul_pos_iff_of_pos_left hθ, sub_pos]

theorem concealer_gain (h : k + q * L ≠ 0) :
    (-(k + p * L) - q * (L - (k + p * L) / (k + q * L) * L)) - -(k + q * L) = k * (q - p) * L / (k + q * L) := by
  have e : (k + p * L) / (k + q * L) * (k + q * L) = k + p * L := div_mul_cancel₀ _ h
  rw [eq_div_iff h]; linear_combination q * L * e

theorem true_cover (hq : q ≠ 0) : -(k + p * L) - q * (L - p / q * L) = -(k + q * L) := by field_simp; ring

example : (-(10 + 1 / 10 * 100 : ℝ) - 1 / 5 * (100 - (10 + 1 / 10 * 100) / (10 + 1 / 5 * 100) * 100)) - -(10 + 1 / 5 * 100) = 10 / 3 ∧ (1 / 10 : ℝ) / (1 / 5) * 100 = 50 := by norm_num

end Lex.CostsAndCover
