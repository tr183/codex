import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Intervals

namespace Lex.LeastRents

open Finset

variable {h : ℝ → ℝ} {β C V : ℕ → ℝ} {N i j k : ℕ}

def step (h : ℝ → ℝ) (β C : ℕ → ℝ) (k : ℕ) : ℝ := h (β (k + 1) - C (k + 1)) - h (β k - C (k + 1))

def rent (h : ℝ → ℝ) (β C : ℕ → ℝ) (N j : ℕ) : ℝ := ∑ k ∈ Ico j N, step h β C k

theorem step_nonneg (hh : Monotone h) (hβ : Monotone β) (k : ℕ) : 0 ≤ step h β C k :=
  sub_nonneg.2 (hh (sub_le_sub_right (hβ k.le_succ) _))

theorem rent_nonneg (hh : Monotone h) (hβ : Monotone β) (j : ℕ) : 0 ≤ rent h β C N j := sum_nonneg fun k _ => step_nonneg hh hβ k

theorem rent_last : rent h β C N N = 0 := by simp [rent]

theorem rent_sub (hij : i ≤ j) (hj : j ≤ N) : rent h β C N i - rent h β C N j = ∑ k ∈ Ico i j, step h β C k := by
  unfold rent
  rw [← sum_Ico_consecutive _ hij hj, add_sub_cancel_right]

theorem rise (hc : ConvexOn ℝ Set.univ h) {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) : h (b - y) - h (a - y) ≤ h (b - x) - h (a - x) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl

  obtain ⟨D, hD⟩ : ∃ D, D = b - a + (y - x) := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  have p1 : 0 ≤ (y - x) / D := div_nonneg (by linarith) hD0.le
  have p2 : 0 ≤ (b - a) / D := div_nonneg (by linarith) hD0.le
  have e3 : (y - x) / D + (b - a) / D = 1 := by rw [← add_div, div_eq_one_iff_eq hD0.ne', hD]; ring
  have h1 := hc.2 (Set.mem_univ (a - y)) (Set.mem_univ (b - x)) p1 p2 e3
  have h2 := hc.2 (Set.mem_univ (a - y)) (Set.mem_univ (b - x)) p2 p1 (by rw [add_comm]; exact e3)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (y - x) / D * (a - y) + (b - a) / D * (b - x) = b - y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0.ne', hD]; ring
  have e2 : (b - a) / D * (a - y) + (y - x) / D * (b - x) = a - x := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0.ne', hD]; ring
  rw [e1] at h1
  rw [e2] at h2
  have e4 : (y - x) / D * h (a - y) + (b - a) / D * h (b - x) + ((b - a) / D * h (a - y) + (y - x) / D * h (b - x)) = h (a - y) + h (b - x) := by
    linear_combination (h (a - y) + h (b - x)) * e3
  linarith

theorem all_constraints (hc : ConvexOn ℝ Set.univ h) (hh : Monotone h) (hβ : Monotone β) (hC : Monotone C) (hi : i ≤ N) (hj : j ≤ N) :
    0 ≤ rent h β C N i ∧ rent h β C N j + h (β j - C j) - h (β i - C j) ≤ rent h β C N i := by
  refine ⟨rent_nonneg hh hβ i, ?_⟩
  have tel : ∀ {m n : ℕ}, m ≤ n → ∑ k ∈ Ico m n, (h (β (k + 1) - C j) - h (β k - C j)) = h (β n - C j) - h (β m - C j) := fun hmn => sum_Ico_sub (fun k => h (β k - C j)) hmn
  rcases le_total i j with hij | hij
  · have h1 := rent_sub (h := h) (β := β) (C := C) hij hj
    have h2 : ∑ k ∈ Ico i j, (h (β (k + 1) - C j) - h (β k - C j)) ≤ ∑ k ∈ Ico i j, step h β C k :=
      sum_le_sum fun k hk => rise hc (hβ k.le_succ) (hC (Nat.succ_le_of_lt (mem_Ico.1 hk).2))
    rw [tel hij] at h2
    linarith
  · have h1 := rent_sub (h := h) (β := β) (C := C) hij hi
    have h2 : ∑ k ∈ Ico j i, step h β C k ≤ ∑ k ∈ Ico j i, (h (β (k + 1) - C j) - h (β k - C j)) :=
      sum_le_sum fun k hk => rise hc (hβ k.le_succ) (hC ((mem_Ico.1 hk).1.trans k.le_succ))
    rw [tel hij] at h2
    linarith

theorem least (hV : 0 ≤ V N) (hd : ∀ k < N, V (k + 1) + h (β (k + 1) - C (k + 1)) - h (β k - C (k + 1)) ≤ V k) (hj : j ≤ N) : rent h β C N j ≤ V j := by
  induction hj using Nat.decreasingInduction with
  | self => rw [rent_last]; exact hV
  | of_succ k hk ih =>
    have h1 := rent_sub (h := h) (β := β) (C := C) (N := N) k.le_succ hk
    rw [Nat.succ_eq_add_one, Nat.Ico_succ_singleton, sum_singleton] at h1
    have h2 := hd k hk
    unfold step at h1
    linarith

end Lex.LeastRents
