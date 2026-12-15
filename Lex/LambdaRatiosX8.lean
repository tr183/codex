import Lex.LambdaRatios
import Lex.TaxSchedules

namespace Lex.LambdaRatiosX8

open Lex.TaxSchedules Lex.BequestFinite Lex.LambdaRatios

theorem alike_in_v (θ A k β σ τ : ℝ) :
    heirE θ A k A k β σ τ = A + β * k + k * X8.heirs (β * (θ * τ)) ∧
      giverE θ A k A k β σ τ = β * A + β ^ 2 * k / 2 + k * X8.giver (β * (θ * τ)) := by
  rw [heir_alike, giver_alike]; unfold X8.heirs X8.giver; constructor <;> ring

theorem theta_one (β τ : ℝ) : β * (1 * τ) = β * τ := by ring

theorem passes_scale {lam k g L : ℝ} (hk : 0 < k) : Passes lam (k * g) (k * L) ↔ Passes lam g L := by
  unfold Passes
  constructor <;> intro h <;> nlinarith

theorem vs_best {θ A k β σ lam τ τs : ℝ} (hk : 0 < k) (hτs : β * (θ * τs) = -1) (hv1 : -1 < β * (θ * τ))
    (hv2 : β * (θ * τ) < 1) :
    Passes lam (heirE θ A k A k β σ τs - heirE θ A k A k β σ τ)
        (giverE θ A k A k β σ τ - giverE θ A k A k β σ τs) ↔ lam * (1 - β * (θ * τ)) < 2 := by
  obtain ⟨h1, g1⟩ := alike_in_v θ A k β σ τs
  obtain ⟨h2, g2⟩ := alike_in_v θ A k β σ τ
  rw [h1, h2, g1, g2, hτs]
  have e1 : A + β * k + k * X8.heirs (-1) - (A + β * k + k * X8.heirs (β * (θ * τ))) =
      k * (X8.heirs (-1) - X8.heirs (β * (θ * τ))) := by ring
  have e2 : β * A + β ^ 2 * k / 2 + k * X8.giver (β * (θ * τ)) - (β * A + β ^ 2 * k / 2 + k * X8.giver (-1)) =
      k * (X8.giver (β * (θ * τ)) - X8.giver (-1)) := by ring
  rw [e1, e2, passes_scale hk]
  exact (X8.band_vs_best (lam := lam)).1 ⟨hv1, hv2⟩

theorem ts_band_inside {lam : ℝ} (hlam : 1 ≤ lam) : 1 - 2 * lam ≤ -lam ∧ -1 / lam ≤ 1 - 2 / lam := by
  have hl : 0 < lam := by linarith
  refine ⟨by linarith, ?_⟩
  have : 1 / lam ≤ 1 := by rw [div_le_one hl]; exact hlam
  have e : 1 - 2 / lam - -1 / lam = 1 - 1 / lam := by ring
  linarith

theorem ts_band_inside_strict {lam : ℝ} (hlam : 1 < lam) : 1 - 2 * lam < -lam ∧ -1 / lam < 1 - 2 / lam := by
  have hl : 0 < lam := by linarith
  refine ⟨by linarith, ?_⟩
  have : 1 / lam < 1 := by rw [div_lt_one hl]; exact hlam
  have e : 1 - 2 / lam - -1 / lam = 1 - 1 / lam := by ring
  linarith

theorem bands_at_one : (1 - 2 * (1 : ℝ) = -1 ∧ 1 - 2 / (1 : ℝ) = -1) ∧ (-(1 : ℝ) = -1 ∧ -1 / (1 : ℝ) = -1) := by
  norm_num

theorem zero_in_b391_iff {lam : ℝ} (hlam : 1 ≤ lam) : (1 - 2 * lam ≤ 0 ∧ 0 ≤ 1 - 2 / lam) ↔ 2 ≤ lam := by
  have hl : 0 < lam := by linarith
  rw [sub_nonneg, div_le_one hl]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨by linarith, h⟩

theorem zero_rate_rejected {θ A k β σ lam τ' : ℝ} (hk : 0 < k) (hlam : 1 ≤ lam)
    (hτ' : lam * (β * (θ * τ')) = -1) :
    heirE θ A k A k β σ 0 < heirE θ A k A k β σ τ' ∧
      (lam - 1) * max (giverE θ A k A k β σ 0 - giverE θ A k A k β σ τ') 0 <
        (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ 0 + giverE θ A k A k β σ 0) :=
  above_band hk hlam (by simp) hτ'

end Lex.LambdaRatiosX8
