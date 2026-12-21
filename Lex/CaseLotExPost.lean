import Lex.Basic

namespace Lex.CaseLot

open Finset in

theorem lot_expost_ties_of_ge_both {ι : Type*} [Fintype ι] (μ w₁ w₂ : ι → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (φ : ℝ → ℝ)
    (h1 : ∑ i, μ i * φ (w₁ i) ≤ ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i)))
    (h2 : ∑ i, μ i * φ (w₂ i) ≤ ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i))) :
    ∑ i, μ i * φ (w₁ i) = ∑ i, μ i * φ (w₂ i) ∧
      ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i)) = ∑ i, μ i * φ (w₁ i) := by
  have hmix : ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i))
      = x * ∑ i, μ i * φ (w₁ i) + (1 - x) * ∑ i, μ i * φ (w₂ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmix] at h1 h2 ⊢
  constructor <;> nlinarith

theorem lot_expost_not_superior_both {ι : Type*} [Fintype ι] (μ w₁ w₂ : ι → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    ¬ ((∀ φ, Chooser φ → ∑ i, μ i * φ (w₁ i) ≤ ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i))) ∧
       (∀ φ, Chooser φ → ∑ i, μ i * φ (w₂ i) ≤ ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i))) ∧
       (∃ φ, Chooser φ ∧ ∑ i, μ i * φ (w₁ i) < ∑ i, μ i * (x * φ (w₁ i) + (1 - x) * φ (w₂ i)))) := by
  rintro ⟨h1, h2, φ, hφ, hlt⟩
  have := (lot_expost_ties_of_ge_both μ w₁ w₂ hx0 hx1 φ (h1 φ hφ) (h2 φ hφ)).2
  linarith

end Lex.CaseLot
