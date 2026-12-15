import Mathlib

namespace Lex.CounterIntl

def bad (s b : Fin 2) : Bool := decide (s = b)

def moves (s b : Fin 2) : Bool := bad s b

noncomputable def prob (_ : Fin 2) : ℝ := 1 / 2

theorem selection_equal_prior (A B : ℝ) :
    (∑ s : Fin 2, prob s * (if bad s 0 then 1 else 0)) = 1 / 2 ∧
      (∑ s : Fin 2, prob s * (if bad s 1 then 1 else 0)) = 1 / 2 ∧
      (∑ s : Fin 2, prob s * (if bad s 0 then A else B)) =
        ∑ s : Fin 2, prob s * (if bad s 1 then A else B) := by
  simp only [Fin.sum_univ_two, bad, prob]
  refine ⟨by norm_num, by norm_num, ?_⟩
  simp
  ring

theorem selection_movers_bad :
    (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if moves s b then 1 else 0)) = 1 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if moves s b && bad s b then 1 else 0)) = 1 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if !moves s b && bad s b then 1 else 0)) = 0 ∧
      (∑ s : Fin 2, ∑ b : Fin 2, prob s * (if !moves s b then 1 else 0)) = 1 := by
  simp only [Fin.sum_univ_two, moves, bad, prob]
  norm_num

noncomputable def totalT (a e t : ℝ) : ℝ := (a - t) ^ 2 / 2 + t ^ 2 / 2 + t * (a - 2 * t) - e * (a - t)

theorem totalT_eq (a e t : ℝ) : totalT a e t = totalT a e 0 - t ^ 2 + e * t := by
  unfold totalT; ring

theorem tariff_raises_total {a e : ℝ} (he : 0 < e) (hea : e < a) :
    totalT a e 0 < totalT a e (e / 2) ∧ totalT a e (e / 2) - totalT a e 0 = e ^ 2 / 4 ∧
      0 < a - 2 * (e / 2) := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [totalT_eq a e (e / 2)]; nlinarith
  · rw [totalT_eq a e (e / 2)]; ring

noncomputable def totalC (a e c : ℝ) : ℝ := (a - c) ^ 2 / 2 + c * (a - c) - e * (a - c)

theorem charge_beats_tariff {a e : ℝ} (he : 0 < e) (t : ℝ) : totalT a e t < totalC a e e := by
  rw [totalT_eq]
  unfold totalT totalC
  nlinarith [sq_nonneg (t - e / 2), sq_nonneg e]

end Lex.CounterIntl
