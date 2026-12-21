import Lex.LambdaRatios

namespace Lex.LambdaRatios

theorem chargeBelow_split (β h tp : ℝ) :
    (β - tp) ^ 2 / 2 - (β - h) ^ 2 / 2 = (h - tp) * (β - tp) - (h - tp) ^ 2 / 2 ∧
    (h * (β - h) - tp * (β - tp)) + (h * (β - tp) - h * (β - h)) = (h - tp) * (β - tp) := by
  refine ⟨by ring, by ring⟩

theorem chargeBelow_ratio {β h tp : ℝ} (hlt : tp < h) (hβ : h ≤ β) :
    ((h - tp) * (β - tp)) / ((h - tp) * (β - tp) - (h - tp) ^ 2 / 2) = 1 + (h - tp) / (2 * β - tp - h) := by
  have hd : 0 < h - tp := by linarith
  have h2 : 0 < 2 * β - tp - h := by linarith
  have hL : (h - tp) * (β - tp) - (h - tp) ^ 2 / 2 = (h - tp) * (2 * β - tp - h) / 2 := by ring
  have hLpos : 0 < (h - tp) * (2 * β - tp - h) / 2 := by have := mul_pos hd h2; linarith
  rw [hL, show (1 : ℝ) + (h - tp) / (2 * β - tp - h) = (2 * β - tp - h + (h - tp)) / (2 * β - tp - h) by
    rw [add_div, div_self h2.ne'], div_eq_div_iff hLpos.ne' h2.ne']
  ring

theorem chargeBelow_ratio_le_two {β h tp : ℝ} (hlt : tp < h) (hβ : h ≤ β) :
    1 + (h - tp) / (2 * β - tp - h) ≤ 2 := by
  have h2 : 0 < 2 * β - tp - h := by linarith
  have : (h - tp) / (2 * β - tp - h) ≤ 1 := by
    rw [div_le_one h2]; linarith
  linarith

theorem chargeBelow_never_holds {β h tp : ℝ} (hlt : tp < h) (hβ : h ≤ β) :
    ¬ (∀ lam, Admitted lam →
      Passes lam ((h - tp) * (β - tp)) ((h - tp) * (β - tp) - (h - tp) ^ 2 / 2)) := by
  have hd : 0 < h - tp := by linarith
  have hL : 0 < (h - tp) * (β - tp) - (h - tp) ^ 2 / 2 := by nlinarith
  rw [holds_iff hL, chargeBelow_ratio hlt hβ]
  have := chargeBelow_ratio_le_two hlt hβ
  linarith

end Lex.LambdaRatios
