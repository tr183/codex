import Lex.DueProcess

namespace Lex.RangesThreshold

open Finset Lex.DueProcess

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] (T : Trial C E)

theorem cautious_convicts_all [Fintype E] (hV : T.wV - T.harm < T.wA - T.pen) :
    Chooser (fun x => min x (T.wA - T.pen)) ∧ T.cost₁ (fun x => min x (T.wA - T.pen)) = 0 ∧
      0 < T.cost₂ (fun x => min x (T.wA - T.pen)) ∧
      ∀ e, 0 < T.pG e → e ∈ T.thr (fun x => min x (T.wA - T.pen)) := by
  have hpen := T.pen_pos
  have hharm := T.harm_pos
  have h1 : T.cost₁ (fun x => min x (T.wA - T.pen)) = 0 := by
    simp only [Trial.cost₁]
    rw [min_eq_right (by linarith), min_self, sub_self, mul_zero]
  have h2 : 0 < T.cost₂ (fun x => min x (T.wA - T.pen)) := by
    simp only [Trial.cost₂, h1, sub_zero]
    rw [min_eq_left hV.le]
    have : T.wV - T.harm < min T.wV (T.wA - T.pen) := lt_min (by linarith) hV
    exact mul_pos (C.chance_pos _) (by linarith)
  refine ⟨chooser_min _, h1, h2, fun e he => ?_⟩
  refine mem_filter.2 ⟨mem_univ e, ?_⟩
  simp only [Trial.net, h1, zero_mul, sub_zero]
  exact mul_pos h2 he

theorem boundary_ceiling (hs : T.wA ≤ T.wV) (he : T.wA - T.pen = T.wV - T.harm) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    T.cost₁ φ * C.chance T.victim ≤ C.chance T.accused * (T.cost₁ φ + T.cost₂ φ) := by
  have hsum : T.cost₁ φ + T.cost₂ φ = C.chance T.victim * (φ T.wV - φ (T.wV - T.harm)) := by
    simp only [Trial.cost₂]; ring
  rw [hsum]
  simp only [Trial.cost₁]
  rw [he]
  have hm : φ T.wA ≤ φ T.wV := hφ hs
  have hχ : 0 ≤ C.chance T.accused * C.chance T.victim :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hm hχ]

theorem boundary_tOf_le (hs : T.wA ≤ T.wV) (he : T.wA - T.pen = T.wV - T.harm) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hpos : 0 < T.cost₁ φ + T.cost₂ φ) :
    T.tOf φ ≤ C.chance T.accused / C.chance T.victim := by
  rw [Trial.tOf, div_le_div_iff₀ hpos (C.chance_pos _)]
  exact boundary_ceiling T hs he hφ.1

end Lex.RangesThreshold
