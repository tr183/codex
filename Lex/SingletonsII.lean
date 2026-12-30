import Lex.TaxAdmin

namespace Lex
namespace SingletonsII

section Mitior

theorem mitior_iff {α κ H n d : ℝ} (hd : 0 < d) : α * κ * H * d ≤ n * d ↔ α * κ * H ≤ n :=
  mul_le_mul_iff_of_pos_right hd

theorem mitior_no_anticipation {κ H n d : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) : 0 * κ * H * d ≤ n * d := by
  simp only [zero_mul]
  exact mul_nonneg hn hd

theorem mitior_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {c Sold Snew : ℝ} (h : Snew ≤ Sold) :
    φ (c - Sold) ≤ φ (c - Snew) :=
  hφ.1 (by linarith)

end Mitior

section Heirs

theorem survivors_only_underdeters {s C : ℝ} (hs : s < 1) (hC : 0 < C) : ∃ G, G ≤ C ∧ s * C < G :=
  ⟨C, le_rfl, by nlinarith⟩

end Heirs

section Abandon

theorem wide_no_new_desist {ψ g p S Sa : ℝ} (hψ : ψ ≤ 1) (hp : 0 ≤ p) (hSa : 0 ≤ Sa)
    (h : CriminalGeneral.tryValue ψ g p S 0 < 0) : CriminalGeneral.tryValue ψ g p S Sa < 0 := by
  unfold CriminalGeneral.tryValue at h ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hψ) (mul_nonneg hp hSa)]

theorem wide_threshold {ψ p S Sa : ℝ} (hψ0 : 0 < ψ) (hψ : ψ ≤ 1) (hp : 0 ≤ p) (hSa : 0 ≤ Sa) :
    (∀ g x, CriminalGeneral.tryValue ψ g p S x < 0 ↔ g < p * (ψ * S + (1 - ψ) * x) / ψ) ∧
      p * (ψ * S + (1 - ψ) * 0) / ψ ≤ p * (ψ * S + (1 - ψ) * Sa) / ψ := by
  refine ⟨fun g x => ?_, div_le_div_of_nonneg_right ?_ hψ0.le⟩
  · rw [lt_div_iff₀ hψ0]
    unfold CriminalGeneral.tryValue
    constructor <;> intro h <;> nlinarith
  · have := mul_nonneg hp (mul_nonneg (sub_nonneg.2 hψ) hSa)
    nlinarith

example : CriminalGeneral.tryValue (1 / 2) 3 (1 / 2) 8 4 < 0 :=
  wide_no_new_desist (by norm_num) (by norm_num) (by norm_num)
    (by unfold CriminalGeneral.tryValue; norm_num)

theorem wide_some_more_try {ψ p S Sa : ℝ} (hψ0 : 0 < ψ) (hψ : ψ < 1) (hp : 0 < p) (hSa : 0 < Sa) :
    ∃ g, CriminalGeneral.tryValue ψ g p S Sa ≤ 0 ∧ 0 < CriminalGeneral.tryValue ψ g p S 0 := by
  refine ⟨p * (ψ * S + (1 - ψ) * Sa) / ψ, ?_, ?_⟩
  · rw [CriminalGeneral.try_deterred_iff]
    rw [mul_div_cancel₀ _ hψ0.ne']
  · unfold CriminalGeneral.tryValue
    have e : ψ * (p * (ψ * S + (1 - ψ) * Sa) / ψ - p * S) = p * (1 - ψ) * Sa := by
      field_simp
      ring
    rw [e]
    have := mul_pos (mul_pos hp (sub_pos.2 hψ)) hSa
    nlinarith

end Abandon

section Confiscation

theorem least_total_ge_gain {p G : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hG : 0 ≤ G) : G ≤ G / p := by
  rw [le_div_iff₀ hp]
  nlinarith

theorem least_total_deters {p G : ℝ} (hp : 0 < p) : p * (G / p) = G := mul_div_cancel₀ G hp.ne'

theorem offender_total_only (g p conf fine : ℝ) : g - p * (conf + fine) = g - p * conf - p * fine := by ring

end Confiscation

section Liens

theorem lien_on_added_value {V0 dV ℓ : ℝ} (_hdV : 0 ≤ dV) : V0 ≤ V0 + dV - min ℓ dV := by
  have := min_le_right ℓ dV
  linarith

theorem lien_beyond_takes {V0 dV ℓ : ℝ} (h : dV < ℓ) : V0 + dV - ℓ < V0 := by linarith

theorem last_in_line_le {J D L : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D) (hL : 0 ≤ L) (hLJD : L ≤ J + D) (hpos : 0 < J + D) :
    max 0 (L - J) ≤ L * D / (J + D) := by
  rw [le_div_iff₀ hpos]
  rcases le_total L J with h | h
  · rw [max_eq_left (by linarith)]
    simp only [zero_mul]
    exact mul_nonneg hL hD
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_nonneg hJ (by linarith : 0 ≤ J + D - L)]

end Liens

section Hindsight

theorem review_gain_pos_iff (e r e' : ℝ) : 0 < e * r - (1 - e) * e' ↔ (1 - e) * e' < e * r := sub_pos

theorem process_review_nonneg {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) : 0 ≤ e * r - (1 - e) * 0 := by
  simp only [mul_zero, sub_zero]
  exact mul_nonneg he hr

theorem outcome_review_iff {e r e' : ℝ} (hre : 0 < r + e') :
    (1 - e) * e' < e * r ↔ e' / (r + e') < e := by
  rw [add_comm r e'] at hre ⊢
  exact Chooser.two_error_lt_iff hre

end Hindsight

alias protection_compensated := TaxAdmin.whistle_compensated_model
alias protection_uncompensated_split := TaxAdmin.whistle_uncompensated_split
alias false_report_bound := TaxAdmin.false_report_unprofitable_iff

end SingletonsII
end Lex
