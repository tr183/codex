import Mathlib

namespace Lex.LineageNotNegCorr

noncomputable def capA (p : ℝ) : ℝ := p * min (-2) (-1) + (1 - p) * min 0 (-1)

noncomputable def capB (p q : ℝ) : ℝ :=
  q * min (-2) (-1) + 2 * (p - q) * min (-1) (-1) + (1 - 2 * p + q) * min 0 (-1)

theorem means_eq (p q : ℝ) :
    p * (-2) + (1 - p) * 0 = q * (-2) + 2 * (p - q) * (-1) + (1 - 2 * p + q) * 0 := by ring

theorem cap_strict {p q : ℝ} (hq : q < p) : capA p < capB p q := by
  unfold capA capB
  norm_num
  linarith

theorem band_example : (1/2 : ℝ)^2 ≤ 3/8 ∧ (3/8 : ℝ) < 1/2 ∧ capA (1/2) < capB (1/2) (3/8) :=
  ⟨by norm_num, by norm_num, cap_strict (by norm_num)⟩

end Lex.LineageNotNegCorr
