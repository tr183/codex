import Lex.DrawBandOrder

namespace Lex.DrawBandOrder

open DrawRanges MinCascade Set

theorem lots_protective_alone (Suff Free Rights : ℝ → Prop) {s g h M L : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hs : 0 ≤ s) (hsh : s < h)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ Icc 0 (s / (g + h)), ∀ b ∈ Icc 0 (s / (g + h)), P a → P b)
    (hL1 : min g (min (s - h) M) < L) (hL2 : L ≤ min 0 M) :
    undom [Suff, Free, Rights, FloorR (min g (min (s - h) M)) (min 0 M) L] (Icc 0 (s / (g + h))) = {0} :=
  floor_zero_alone Suff Free Rights (Icc 0 (s / (g + h)))
    (fun t ht => ⟨ht.1, ht.2.trans (div_le_one_of_le₀ (by linarith) (by linarith))⟩)
    ⟨le_rfl, div_nonneg hs (by linarith)⟩ hc hL1 hL2

end Lex.DrawBandOrder
