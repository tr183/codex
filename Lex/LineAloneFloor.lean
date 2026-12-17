import Lex.OrdinalSuffering

namespace Lex.LineAloneFloor

open Lex.OrdinalSuffering

theorem welfare_values :
    (2 - σflat 2 = 1 ∧ 4 - σflat 4 = 4 ∧ 1 - σflat 1 = 0 ∧ 8 - σflat 8 = 8) ∧
      (2 - σlin 2 = 1 ∧ 4 - σlin 4 = 4 ∧ 1 - σlin 1 = -1 ∧ 8 - σlin 8 = 8) := by
  unfold σflat σlin
  norm_num

theorem floor_separates (σ : ℝ → ℝ) (hσ : σ = σflat ∨ σ = σlin) :
    min (2 - σ 2) (4 - σ 4) = 1 ∧ min (1 - σ 1) (8 - σ 8) < 1 ∧
      max (min (2 - σ 2) (4 - σ 4)) (min (1 - σ 1) (8 - σ 8)) = 1 := by
  rcases hσ with rfl | rfl
  · unfold σflat; norm_num
  · unfold σlin; norm_num

end Lex.LineAloneFloor
