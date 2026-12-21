import Lex.JointInsuranceLiability

namespace Lex.CareResponse

open Lex.JointInsuranceLiability

def harm (a L κ : ℝ) : ℝ := L * (a - κ * L)

theorem care_cost_eq_harm (a L κT κF : ℝ) :
    careCost L κT κF = (1 - (κT + κF) / 2) * (harm a L κF - harm a L κT) := by
  unfold careCost careLoss harm; ring

theorem harm_rise_eq (a L κT κF : ℝ) : harm a L κF - harm a L κT = (κT - κF) * L ^ 2 := by
  unfold harm; ring

theorem care_cost_le_harm {a L κT κF : ℝ} (hle : κF ≤ κT) (h0 : 0 ≤ κT + κF) :
    careCost L κT κF ≤ harm a L κF - harm a L κT := by
  rw [care_cost_eq_harm a, harm_rise_eq]
  have hΔ : 0 ≤ (κT - κF) * L ^ 2 := mul_nonneg (by linarith) (sq_nonneg L)
  nlinarith

theorem half_harm_le_care_cost {a L κT κF : ℝ} (hle : κF ≤ κT) (h1 : κT + κF ≤ 1) :
    (harm a L κF - harm a L κT) / 2 ≤ careCost L κT κF := by
  rw [care_cost_eq_harm a, harm_rise_eq]
  have hΔ : 0 ≤ (κT - κF) * L ^ 2 := mul_nonneg (by linarith) (sq_nonneg L)
  nlinarith

private theorem step {lam s b : ℝ} (hlam : lam ≤ 8 / 5) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 10)
    (hb1 : b ≤ 1) : lam * (1 + s) * (1 - b) ≤ 52 / 25 * (1 - b) := by
  have h1 : lam * (1 + s) ≤ 8 / 5 * (13 / 10) :=
    mul_le_mul hlam (by linarith) (by linarith) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - b by linarith)
  linarith

theorem wc_passes_low {D b s lam : ℝ} (hD : 0 < D) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 10)
    (hlam : lam ≤ 8 / 5) :
    Passes lam (saving D b (23 / 50) (89 / 100)) (injLoss D b (s * (1 - b) * D)) := by
  unfold Passes saving injLoss
  have e1 : lam * ((1 - b) * D + s * (1 - b) * D) = (lam * (1 + s) * (1 - b)) * D := by ring
  have e2 : D / (23 / 50) - b * D / (89 / 100) = (50 / 23 - 100 / 89 * b) * D := by ring
  rw [e1, e2]
  have h := step hlam hs0 hs hb1
  have h3 : lam * (1 + s) * (1 - b) < 50 / 23 - 100 / 89 * b := by linarith
  exact mul_lt_mul_of_pos_right h3 hD

theorem wc_passes_low_wc_share {D b s lam : ℝ} (hD : 0 < D) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 3 / 10) (hlam : lam ≤ 8 / 5) :
    Passes lam (saving D b (23 / 50) (4 / 5)) (injLoss D b (s * (1 - b) * D)) := by
  unfold Passes saving injLoss
  have e1 : lam * ((1 - b) * D + s * (1 - b) * D) = (lam * (1 + s) * (1 - b)) * D := by ring
  have e2 : D / (23 / 50) - b * D / (4 / 5) = (50 / 23 - 5 / 4 * b) * D := by ring
  rw [e1, e2]
  have h := step hlam hs0 hs hb1
  have h3 : lam * (1 + s) * (1 - b) < 50 / 23 - 5 / 4 * b := by linarith
  exact mul_lt_mul_of_pos_right h3 hD

theorem wc_not_fails_all {D b s : ℝ} (hD : 0 < D) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 10) :
    ¬ ∀ lam, Admitted lam →
      ¬ Passes lam (saving D b (23 / 50) (89 / 100)) (injLoss D b (s * (1 - b) * D)) := by
  intro h
  exact h (103 / 100) ⟨le_rfl, by norm_num⟩ (wc_passes_low hD hb0 hb1 hs0 hs (by norm_num))

theorem wc_holds_iff {D b s : ℝ} (hD : 0 < D) (hs0 : 0 ≤ s) :
    4 * injLoss D b (s * (1 - b) * D) < saving D b (23 / 50) (89 / 100) ↔
      (1869 / 2944 + 89 / 64 * s) / (1 + 89 / 64 * s) < b := by
  rw [central_holds_iff hD, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end Lex.CareResponse
