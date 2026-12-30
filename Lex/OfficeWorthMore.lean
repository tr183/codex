import Lex.Accountability

namespace Lex.OfficeWorthMore

open Accountability

variable {p μ X V ρ : ℝ}

theorem no_loss_iff (hp : 0 < p) (hX : 0 < X) (hV : X ≤ V) : loss p μ X V 0 = 0 ↔ (1 + μ) * X ≤ V := by
  have g : (1 : ℝ) * (X - 0) ≤ V := by linarith
  unfold loss resp
  rw [ite_eq_left g]
  split_ifs with h
  · exact iff_of_true (by ring) (by linarith)
  · refine iff_of_false ?_ fun h' => h (by linarith)
    rw [mul_zero, zero_add]; exact (mul_pos hp hX).ne'

theorem loss_zero_mid (hV : X ≤ V) (hV' : V < (1 + μ) * X) : loss p μ X V 0 = p * X := by
  have g : (1 : ℝ) * (X - 0) ≤ V := by linarith
  have b : ¬ (1 + μ) * (X - 0) ≤ V := by rw [sub_zero]; exact not_le.2 hV'
  simp only [loss, resp, ite_eq_left g, ite_eq_right b, mul_zero, zero_add]

theorem loss_ge_mid (hp1 : p ≤ 1) (hμ : 0 ≤ μ) (hV : X ≤ V) (h0 : 0 ≤ ρ) :
    min (p * X) (X - V / (1 + μ)) ≤ loss p μ X V ρ := by
  have h1 : 0 < 1 + μ := by linarith
  have g : (1 : ℝ) * (X - ρ) ≤ V := by linarith
  simp only [loss, resp, ite_eq_left g]
  split_ifs with h
  · refine min_le_of_right_le ?_
    have : X - ρ ≤ V / (1 + μ) := by rw [le_div_iff₀ h1]; linarith
    linarith
  · refine min_le_of_left_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) h0]

theorem zero_better_iff : p * X ≤ X - V / (1 + μ) ↔ V / (1 + μ) ≤ (1 - p) * X := by
  constructor <;> intro h <;> linarith

example : loss (1 / 10) 1 10 12 0 = 1 ∧ loss (1 / 10) 1 10 12 (10 - 12 / (1 + 1)) = 4 :=
  ⟨by rw [loss_zero_mid (by norm_num) (by norm_num)]; norm_num, by rw [loss_lenient (by norm_num) (by norm_num)]; norm_num⟩

end Lex.OfficeWorthMore
