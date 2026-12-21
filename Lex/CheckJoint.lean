import Lex.CheckChances

namespace Lex.CheckChances

variable {p r c H : ℝ}

theorem util_prefers_checked_joint (hworth : c < (p - r) * H) :
    (1 - r) * c + r * (H + c) < p * H := by nlinarith [hworth]

theorem min_prefers_unchecked_joint (hr : 0 < r) (hc : 0 < c) (hcH : c ≤ H) :
    (1 - r) * min (-c) (-H) + r * min (-(H + c)) (-H) < -H := by
  rw [min_eq_right (by linarith), min_eq_left (by linarith)]
  nlinarith [mul_pos hr hc]

theorem checked_superior_of_disjoint {φ : ℝ → ℝ} (hφ : Monotone φ) (hc : ConcaveOn ℝ Set.univ φ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hworth : c ≤ p * H) :
    (1 - p) * φ 0 + p * φ (-H) ≤ φ (-c) := by
  have hJ := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-H)) (by linarith : (0 : ℝ) ≤ 1 - p) hp0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hJ
  have hm : φ (p * -H) ≤ φ (-c) := hφ (by linarith)
  linarith

theorem correlated (hr : 0 < r) (hc : 0 < c) (hcH : c ≤ H) :
    ((1 - r) * min (-c) (-H) + r * min (-(H + c)) (-H) < -H) ∧
    (c < (p - r) * H → (1 - r) * c + r * (H + c) < p * H) :=
  ⟨min_prefers_unchecked_joint hr hc hcH, util_prefers_checked_joint⟩

end Lex.CheckChances
