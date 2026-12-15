import Lex.BequestFinite

namespace Lex.TaxGaps2

open BequestFinite

theorem heirE_diff (θ A k Ab kb β σ τ τ' : ℝ) :
    heirE θ A k Ab kb β σ τ' - heirE θ A k Ab kb β σ τ =
      β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) := by
  unfold heirE; ring

theorem heirE_diff_whole (θ A k Ab kb β τ τ' : ℝ) :
    heirE θ A k Ab kb β τ' τ' - heirE θ A k Ab kb β τ τ =
      β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) + (τ' - τ) * (Ab - A) := by
  unfold heirE; ring

theorem high_heir_prefers_lower {θ A k Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk : kb < k) (hk0 : 0 < k) (hτ : τ ≤ 0) (hlt : τ < τ') (hτ' : τ' ≤ 1) :
    heirE θ A k Ab kb β σ τ' < heirE θ A k Ab kb β σ τ := by
  have e := heirE_diff θ A k Ab kb β σ τ τ'
  have h1 : 0 ≤ 1 - θ * (τ + τ') := by nlinarith
  have h2 : (kb - k) * (1 - θ * (τ + τ')) - θ * k < 0 := by nlinarith [mul_pos hθ hk0]
  have h3 : β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hβ (by linarith)) h2
  linarith

theorem low_heir_prefers_higher {θ A k Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hk : k < kb)
    (hpeak : θ * k ≤ (kb - k) * (1 - 2 * θ * τ)) (hlt : τ' < τ) :
    heirE θ A k Ab kb β σ τ' < heirE θ A k Ab kb β σ τ := by
  have e := heirE_diff θ A k Ab kb β σ τ τ'
  have h1 : (kb - k) * (1 - 2 * θ * τ) < (kb - k) * (1 - θ * (τ + τ')) :=
    mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  have h3 : β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (by linarith)) (by linarith)
  linarith

theorem undominated_low_rates {θ A₀ A₁ k₀ k₁ Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk₁ : kb < k₁) (hk₁0 : 0 < k₁) (hk₀ : k₀ < kb) (hτ : τ ≤ 0)
    (hpeak : θ * k₀ ≤ (kb - k₀) * (1 - 2 * θ * τ)) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    heirE θ A₁ k₁ Ab kb β σ τ' < heirE θ A₁ k₁ Ab kb β σ τ ∨
      heirE θ A₀ k₀ Ab kb β σ τ' < heirE θ A₀ k₀ Ab kb β σ τ := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (low_heir_prefers_higher hθ hβ hk₀ hpeak h)
  · exact Or.inl (high_heir_prefers_lower hθ hθ1 hβ hk₁ hk₁0 hτ h hτ')

theorem undominated_low_rates_whole {θ A₀ A₁ k₀ k₁ Ab kb β τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk₁ : kb < k₁) (hk₁0 : 0 < k₁) (hA₁ : Ab ≤ A₁) (hk₀ : k₀ < kb) (hA₀ : A₀ ≤ Ab) (hτ : τ ≤ 0)
    (hpeak : θ * k₀ ≤ (kb - k₀) * (1 - 2 * θ * τ)) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    heirE θ A₁ k₁ Ab kb β τ' τ' < heirE θ A₁ k₁ Ab kb β τ τ ∨
      heirE θ A₀ k₀ Ab kb β τ' τ' < heirE θ A₀ k₀ Ab kb β τ τ := by
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have e := heirE_diff_whole θ A₀ k₀ Ab kb β τ τ'
    have e' := heirE_diff θ A₀ k₀ Ab kb β τ τ τ'
    have hl := low_heir_prefers_higher (A := A₀) (Ab := Ab) (σ := τ) hθ hβ hk₀ hpeak h
    have : (τ' - τ) * (Ab - A₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · left
    have e := heirE_diff_whole θ A₁ k₁ Ab kb β τ τ'
    have e' := heirE_diff θ A₁ k₁ Ab kb β τ τ τ'
    have hl := high_heir_prefers_lower (A := A₁) (Ab := Ab) (σ := τ) hθ hθ1 hβ hk₁ hk₁0 hτ h hτ'
    have : (τ' - τ) * (Ab - A₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

theorem two_families_example {A₀ A₁ Ab σ τ' : ℝ} (hτ' : τ' ≤ 1) :
    (τ' ≠ -10 → heirE (1 / 2) A₁ 2 Ab 1 1 σ τ' < heirE (1 / 2) A₁ 2 Ab 1 1 σ (-10) ∨
      heirE (1 / 2) A₀ 0 Ab 1 1 σ τ' < heirE (1 / 2) A₀ 0 Ab 1 1 σ (-10)) ∧
    (τ' ≠ -1 → heirE (1 / 2) A₁ 2 Ab 1 1 σ τ' < heirE (1 / 2) A₁ 2 Ab 1 1 σ (-1) ∨
      heirE (1 / 2) A₀ 0 Ab 1 1 σ τ' < heirE (1 / 2) A₀ 0 Ab 1 1 σ (-1)) :=
  ⟨fun hne => undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ' hne,
    fun hne => undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ' hne⟩

end Lex.TaxGaps2
