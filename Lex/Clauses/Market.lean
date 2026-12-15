import Lex.ChoicesSettled

namespace Lex
namespace Clauses

section M89

open VeilRanked

def M89_3 (V H q : ℝ) : Prop := V / H ≤ q

theorem M89_3_iff {w q H V : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    M89_3 V H q ↔ ∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w V :=
  (ChoicesSettled.threshold_iff hq0 hq1 hH).symm

def M89_3_half (V H : ℝ) : Prop := V / H < 1 / 2

theorem M89_3_half_iff {w H V : ℝ} (hV : 0 < V) (hH : 0 < H) :
    M89_3_half V H ↔ ∃ q, 0 < q ∧ q < 1 / 2 ∧ ∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w V := by
  constructor
  · intro h
    have h2 : 2 * V < H := by rw [M89_3_half, div_lt_iff₀ hH] at h; linarith
    obtain ⟨q, h0, h1, h3, -⟩ := ChoicesSettled.half_too_strict (w := w) hV h2
    exact ⟨q, h0, h1, h3⟩
  · rintro ⟨q, h0, h1, h3⟩
    have := (ChoicesSettled.threshold_iff h0.le (by linarith) hH).1 h3
    unfold M89_3_half; linarith

end M89

end Clauses
end Lex
