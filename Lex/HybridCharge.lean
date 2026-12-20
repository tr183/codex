import Lex.CostBenefit

open Finset

namespace Lex.HybridCharge

open Lex.CostBenefit Contract

theorem hybrid_sub_price {b₀ β c₀ γ a θ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) :
    wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) - wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) =
      if a < θ then a * (2 * β * θ - a * (β + γ)) / (2 * γ ^ 2)
      else if θ < -a then a * (-2 * β * θ - a * (β + γ)) / (2 * γ ^ 2)
      else θ ^ 2 * (β - γ) / (2 * γ ^ 2) := by
  unfold qHybrid
  split_ifs with h1 h2
  · unfold wz qPrice qStar; field_simp; ring
  · unfold wz qPrice qStar; field_simp; ring
  · unfold wz qPrice qStar; field_simp; ring

theorem hybrid_sub_price_abs {b₀ β c₀ γ a θ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) (ha : 0 ≤ a) :
    wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) - wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) =
      if a < |θ| then a * (2 * β * |θ| - a * (β + γ)) / (2 * γ ^ 2)
      else θ ^ 2 * (β - γ) / (2 * γ ^ 2) := by
  rw [hybrid_sub_price hγ hβγ]
  by_cases h1 : a < θ
  · have : |θ| = θ := abs_of_pos (by linarith)
    simp [h1, this]
  · by_cases h2 : θ < -a
    · have : |θ| = -θ := abs_of_neg (by linarith)
      have h3 : a < |θ| := by rw [this]; linarith
      rw [if_neg h1, if_pos h2, if_pos h3, this]
      ring
    · have h3 : ¬ a < |θ| := not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [if_neg h1, if_neg h2, if_neg h3]

theorem price_le_hybrid_of_steep {b₀ β c₀ γ a : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) (ha : 0 ≤ a) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) ≤ wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) := by
  have hd := hybrid_sub_price_abs (b₀ := b₀) (β := β) (c₀ := c₀) (γ := γ) (a := a) (θ := θ) hγ.ne' (by linarith) ha
  have hg2 : 0 < 2 * γ ^ 2 := by positivity
  rw [← sub_nonneg, hd]
  split_ifs with h
  · exact div_nonneg (mul_nonneg ha (by nlinarith)) hg2.le
  · exact div_nonneg (mul_nonneg (sq_nonneg θ) (by linarith)) hg2.le

theorem price_lt_hybrid_of_steep {b₀ β c₀ γ a θ : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) (ha : 0 < a)
    (h : (γ < β ∧ θ ≠ 0) ∨ a < |θ|) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) < wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) := by
  have hd := hybrid_sub_price_abs (b₀ := b₀) (β := β) (c₀ := c₀) (γ := γ) (a := a) (θ := θ) hγ.ne' (by linarith) ha.le
  have hg2 : 0 < 2 * γ ^ 2 := by positivity
  rw [← sub_pos, hd]
  split_ifs with h'
  · exact div_pos (mul_pos ha (by nlinarith)) hg2
  · rcases h with ⟨h1, h2⟩ | h
    · exact div_pos (mul_pos (by positivity) (by linarith)) hg2
    · exact absurd h h'

theorem price_lt_hybrid_far {b₀ β c₀ γ a θ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (ha : 0 < a) (hout : a < |θ|)
    (hfar : a * (β + γ) < 2 * β * |θ|) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) < wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) := by
  have hd := hybrid_sub_price_abs (b₀ := b₀) (β := β) (c₀ := c₀) (γ := γ) (a := a) (θ := θ) hγ.ne' (by linarith) ha.le
  rw [← sub_pos, hd, if_pos hout]
  exact div_pos (mul_pos ha (by linarith)) (by positivity)

theorem hybrid_le_price_of_flat {b₀ β c₀ γ a θ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) (ha : 0 ≤ a)
    (hnear : 2 * β * |θ| ≤ a * (β + γ)) :
    wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) ≤ wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) := by
  have hd := hybrid_sub_price_abs (b₀ := b₀) (β := β) (c₀ := c₀) (γ := γ) (a := a) (θ := θ) hγ.ne' (by linarith) ha
  have hg2 : 0 < 2 * γ ^ 2 := by positivity
  rw [← sub_nonpos, hd]
  split_ifs with h
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha (by linarith)) hg2.le
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) (by linarith)) hg2.le

theorem hybrid_lt_price_in_band {b₀ β c₀ γ a θ : ℝ} (hγ : 0 < γ) (hβγ : β < γ) (hβ : 0 ≤ β) (hin : |θ| ≤ a)
    (hθ : θ ≠ 0) :
    wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) < wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) := by
  have ha : 0 ≤ a := le_trans (abs_nonneg θ) hin
  have hd := hybrid_sub_price_abs (b₀ := b₀) (β := β) (c₀ := c₀) (γ := γ) (a := a) (θ := θ) hγ.ne' (by linarith) ha
  rw [← sub_neg, hd, if_neg (not_lt.2 hin)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

theorem crossing {b₀ β c₀ γ a θ θ' : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ) (ha : 0 < a)
    (hin : |θ| ≤ a) (hθ : θ ≠ 0) (hfar : a * (β + γ) < 2 * β * |θ'|) :
    wz b₀ β c₀ γ θ (qHybrid b₀ β c₀ γ a θ) < wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) ∧
      wz b₀ β c₀ γ θ' (qPrice b₀ β c₀ γ θ') < wz b₀ β c₀ γ θ' (qHybrid b₀ β c₀ γ a θ') := by
  refine ⟨hybrid_lt_price_in_band hγ hβγ hβ hin hθ, price_lt_hybrid_far hγ hβ ha ?_ hfar⟩
  by_contra h
  push Not at h
  have : 2 * β * |θ'| ≤ 2 * β * a := by nlinarith
  nlinarith

variable {W : World} {C : Contract W}

theorem price_not_justified_vs_hybrid {G : Finset W.Being} {lP lH : C.Law} {κ θ : C.State → ℝ}
    {b₀ β c₀ γ a : ℝ} (hS : SharesGain C G lP lH)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lH s b)
    (hP : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hH : ∀ s, total C G lH s = κ s + wz b₀ β c₀ γ (θ s) (qHybrid b₀ β c₀ γ a (θ s)))
    (hgt : ∃ s, wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) < wz b₀ β c₀ γ (θ s) (qHybrid b₀ β c₀ γ a (θ s))) :
    ¬ C.Justified lP := by
  refine hS.not_justified hout ?_
  obtain ⟨s, hs⟩ := hgt
  exact ⟨s, by rw [hP, hH]; linarith⟩

theorem hybrid_not_justified_vs_price {G : Finset W.Being} {lP lH : C.Law} {κ θ : C.State → ℝ}
    {b₀ β c₀ γ a : ℝ} (hS : SharesGain C G lH lP)
    (hout : ∀ s b, b ∉ G → C.welfare lH s b ≤ C.welfare lP s b)
    (hP : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hH : ∀ s, total C G lH s = κ s + wz b₀ β c₀ γ (θ s) (qHybrid b₀ β c₀ γ a (θ s)))
    (hgt : ∃ s, wz b₀ β c₀ γ (θ s) (qHybrid b₀ β c₀ γ a (θ s)) < wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s))) :
    ¬ C.Justified lH := by
  refine hS.not_justified hout ?_
  obtain ⟨s, hs⟩ := hgt
  exact ⟨s, by rw [hP, hH]; linarith⟩

end Lex.HybridCharge
