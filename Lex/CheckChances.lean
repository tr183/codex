import Mathlib

namespace Lex.CheckChances

variable {p q c H : ℝ}

theorem worst_checked_gt (hc : 0 < c) : H < H + c := by linarith

theorem util_prefers_checked (hworth : c < p * (1 - q) * H) :
    (1 - p * q) * c + p * q * (H + c) < p * H := by
  nlinarith [hworth]

theorem min_prefers_unchecked (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hcH : c ≤ H) :
    (1 - p * q) * min (-c) (-H) + p * q * min (-(H + c)) (-H) < -H := by
  have h1 : min (-c) (-H) = -H := min_eq_right (by linarith)
  have h2 : min (-(H + c)) (-H) = -(H + c) := min_eq_left (by linarith)
  rw [h1, h2]
  have : 0 < p * q * c := by positivity
  nlinarith [this]

theorem min_unchecked (hH : 0 ≤ H) :
    (1 - p) * min 0 (-H) + p * min (-H) (-H) = -H := by
  rw [min_eq_right (by linarith), min_self]; ring

end Lex.CheckChances
