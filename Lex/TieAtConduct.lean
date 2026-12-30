import Lex.FiniteLots

namespace Lex.TieAtConduct

open Finset FiniteLots Contract

variable {ι : Type*} [Fintype ι] {w q : ι → ℝ} {v c H : ℝ}

theorem same_values (one : ∑ i, w i = 1) (tie : c = (∑ i, w i * q i) * H) (h : ∀ i j, q i = q j) (i : ι) : v - q i * H = v - c := by
  have : ∑ j, w j * q j = q i := by rw [sum_congr rfl fun j _ => by rw [h j i], ← sum_mul, one, one_mul]
  rw [tie, this]

theorem control_superior_iff (hw : ∀ i, 0 < w i) (one : ∑ i, w i = 1) (hH : 0 < H) (tie : c = (∑ i, w i * q i) * H) :
    Sup univ w (fun _ => v - c) (fun i => v - q i * H) ↔ ∃ i j, q i ≠ q j := by
  constructor
  · intro hs
    by_contra hn
    push Not at hn
    rw [show (fun i => v - q i * H) = fun _ : ι => v - c from funext (same_values one tie hn)] at hs
    exact not_sup_self hs
  · intro h
    have mean : ∑ i, w i * (v - q i * H) = v - c := by
      have e : ∀ i, w i * (v - q i * H) = w i * v - w i * q i * H := fun i => by ring
      rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← sum_mul, ← sum_mul, one, one_mul, tie]
    refine sup_iff_caps.2 ⟨fun k => ?_, v - c, ?_⟩
    · rw [← sum_mul, one, one_mul]
      refine le_min ?_ ?_
      · rw [← mean]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i).le
      · calc _ ≤ ∑ i, w i * k := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i).le
          _ = k := by rw [← sum_mul, one, one_mul]
    · rw [← sum_mul, one, one_mul, min_self]
      have ex : ∃ i, v - c < v - q i * H := by
        by_contra hn
        push Not at hn
        have eq : ∀ i, v - q i * H = v - c := fun i => by
          have h1 : ∑ j, w j * (v - c - (v - q j * H)) = 0 := by
            simp only [mul_sub (w _) (v - c), sum_sub_distrib, mean, ← sum_mul, one, one_mul, sub_self]
          have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j).le (sub_nonneg.2 (hn j))).1 h1 i (mem_univ i)
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd h3 (hw i).ne'
          · linarith
        obtain ⟨i, j, hij⟩ := h
        exact hij (mul_right_cancel₀ hH.ne' (by linarith [eq i, eq j]))
      obtain ⟨i, hi⟩ := ex
      calc _ < ∑ i, w i * (v - q i * H) := sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw j).le)
            ⟨i, mem_univ i, mul_lt_mul_of_pos_left (by rw [min_eq_right hi.le]; exact hi) (hw i)⟩
        _ = v - c := mean

example : Sup univ (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 10 - 2) (fun i => 10 - ![1 / 2, 0] i * 8) :=
  (control_superior_iff (fun _ => by norm_num) (by norm_num) (by norm_num) (by norm_num [Fin.sum_univ_two])).2 ⟨0, 1, by norm_num⟩

end Lex.TieAtConduct
