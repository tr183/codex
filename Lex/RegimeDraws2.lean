import Mathlib

namespace Lex.RegimeDraws2

section Second

variable {a₁ a₂ b₁ b₂ : ℝ}

theorem second_guarantee_B (hsec : b₁ < b₂) : min b₁ b₂ = b₁ := min_eq_left hsec.le

theorem second_guarantee_lt_iff (hA : b₁ < a₁) (hsec : b₁ < b₂) : min b₁ b₂ < min a₁ a₂ ↔ b₁ < a₂ := by
  rw [second_guarantee_B hsec, lt_min_iff]
  exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

theorem second_guarantee_gt_iff (hA : b₁ < a₁) (hsec : b₁ < b₂) : min a₁ a₂ < min b₁ b₂ ↔ a₂ < b₁ := by
  rw [second_guarantee_B hsec, min_lt_iff]
  constructor
  · rintro (h | h)
    · exact absurd (lt_trans h hA) (lt_irrefl _)
    · exact h
  · exact fun h => Or.inr h

theorem second_guarantee_eq_iff (hA : b₁ < a₁) (hsec : b₁ < b₂) : min a₁ a₂ = min b₁ b₂ ↔ a₂ = b₁ := by
  constructor
  · intro h
    rcases lt_trichotomy a₂ b₁ with h1 | h1 | h1
    · exact absurd h (ne_of_lt ((second_guarantee_gt_iff hA hsec).2 h1))
    · exact h1
    · exact absurd h.symm (ne_of_lt ((second_guarantee_lt_iff hA hsec).2 h1))
  · intro h
    rw [second_guarantee_B hsec, h]
    exact min_eq_right hA.le

end Second

def val (φ : ℝ → ℝ) (x y : ℝ) : ℝ := φ x + φ y

theorem ex_util_A : val id (3 / 2) 2 < val id 4 1 := by
  simp only [val, id]; norm_num

theorem ex_cautious_B : val (fun z => min z (3 / 2)) 4 1 < val (fun z => min z (3 / 2)) (3 / 2) 2 := by
  simp only [val]; norm_num

theorem ex_guarantee_B : min (4 : ℝ) 1 < min (3 / 2 : ℝ) 2 := by norm_num

theorem ex_draw_beats_B {φ : ℝ → ℝ} (hφ : Monotone φ) (hc : ConcaveOn ℝ Set.univ φ) :
    val φ (3 / 2) 2 ≤ val φ ((1 / 7) * 4 + (6 / 7) * (3 / 2)) ((1 / 7) * 1 + (6 / 7) * 2) := by
  have e1 : (1 / 7 : ℝ) * 4 + 6 / 7 * (3 / 2) = 13 / 7 := by norm_num
  have e2 : (1 / 7 : ℝ) * 1 + 6 / 7 * 2 = 13 / 7 := by norm_num
  rw [e1, e2]
  simp only [val]
  have h := hc.2 (Set.mem_univ (3 / 2 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (3 / 2) + 1 / 2 * 2 = 7 / 4 by norm_num] at h
  have hm : φ (7 / 4) ≤ φ (13 / 7) := hφ (by norm_num)
  linarith

end Lex.RegimeDraws2
