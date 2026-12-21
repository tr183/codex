import Mathlib

open Real

namespace Lex.TENormal

theorem admit_iff_z (α z : ℝ) (hα : 0 < α) : α ≤ exp (-(z ^ 2) / 2) ↔ z ^ 2 ≤ 2 * log (1 / α) := by
  rw [← log_le_log_iff hα (exp_pos _), log_exp, log_div one_ne_zero hα.ne', log_one]
  constructor <;> intro h <;> linarith

theorem ninetyfive_inside_strict_end : (1.96 : ℝ) ^ 2 / 2 < log 8 := by
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h8]; norm_num; linarith

end Lex.TENormal
