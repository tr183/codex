import Lex.Basic

namespace Lex.ClearingSurplus
open Finset
variable {I J K : Type*} [Fintype I] [Fintype J]

theorem matched_le (v : I → ℝ) (c : J → ℝ) (p : ℝ) (M : Finset K) (i : K → I) (j : K → J)
    (hi : Set.InjOn i M) (hj : Set.InjOn j M) :
    ∑ k ∈ M, (v (i k) - c (j k)) ≤ ∑ a, max (v a - p) 0 + ∑ b, max (p - c b) 0 := by
  classical
  have h1 : ∑ k ∈ M, max (v (i k) - p) 0 ≤ ∑ a, max (v a - p) 0 := by
    have h : ∑ a ∈ M.image i, max (v a - p) 0 = ∑ k ∈ M, max (v (i k) - p) 0 :=
      sum_image (by intro x hx y hy h; exact hi hx hy h)
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  have h2 : ∑ k ∈ M, max (p - c (j k)) 0 ≤ ∑ b, max (p - c b) 0 := by
    have h : ∑ b ∈ M.image j, max (p - c b) 0 = ∑ k ∈ M, max (p - c (j k)) 0 :=
      sum_image (by intro x hx y hy h; exact hj hx hy h)
    rw [← h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  have h3 : ∑ k ∈ M, (v (i k) - c (j k)) ≤ ∑ k ∈ M, (max (v (i k) - p) 0 + max (p - c (j k)) 0) :=
    sum_le_sum fun k _ => by linarith [le_max_left (v (i k) - p) 0, le_max_left (p - c (j k)) 0]
  rw [sum_add_distrib] at h3
  linarith

theorem clearing_eq (v : I → ℝ) (c : J → ℝ) (p : ℝ) (M : Finset K) (i : K → I) (j : K → J)
    (hi : Set.InjOn i M) (hj : Set.InjOn j M) (hv : ∀ k ∈ M, p ≤ v (i k)) (hc : ∀ k ∈ M, c (j k) ≤ p)
    (hv' : ∀ a, (∀ k ∈ M, i k ≠ a) → v a ≤ p) (hc' : ∀ b, (∀ k ∈ M, j k ≠ b) → p ≤ c b) :
    ∑ k ∈ M, (v (i k) - c (j k)) = ∑ a, max (v a - p) 0 + ∑ b, max (p - c b) 0 := by
  classical
  have h1 : ∑ a, max (v a - p) 0 = ∑ k ∈ M, (v (i k) - p) := by
    rw [← sum_subset (subset_univ (M.image i))
      (fun a _ ha => max_eq_right (sub_nonpos.2 (hv' a fun k hk h => ha (mem_image.2 ⟨k, hk, h⟩)))),
      sum_image (by intro x hx y hy h; exact hi hx hy h)]
    exact sum_congr rfl fun k hk => max_eq_left (sub_nonneg.2 (hv k hk))
  have h2 : ∑ b, max (p - c b) 0 = ∑ k ∈ M, (p - c (j k)) := by
    rw [← sum_subset (subset_univ (M.image j))
      (fun b _ hb => max_eq_right (sub_nonpos.2 (hc' b fun k hk h => hb (mem_image.2 ⟨k, hk, h⟩)))),
      sum_image (by intro x hx y hy h; exact hj hx hy h)]
    exact sum_congr rfl fun k hk => max_eq_left (sub_nonneg.2 (hc k hk))
  rw [h1, h2, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

section Best

variable {v : I → ℝ} {c : J → ℝ} {p : ℝ} {M : Finset K} {i : K → I} {j : K → J}

theorem clearing_best (hi : Set.InjOn i M) (hj : Set.InjOn j M) (hv : ∀ k ∈ M, p ≤ v (i k)) (hc : ∀ k ∈ M, c (j k) ≤ p)
    (hv' : ∀ a, (∀ k ∈ M, i k ≠ a) → v a ≤ p) (hc' : ∀ b, (∀ k ∈ M, j k ≠ b) → p ≤ c b) {K' : Type*} {M' : Finset K'}
    {i' : K' → I} {j' : K' → J} (hi' : Set.InjOn i' M') (hj' : Set.InjOn j' M') :
    ∑ k ∈ M', (v (i' k) - c (j' k)) ≤ ∑ k ∈ M, (v (i k) - c (j k)) := by
  rw [clearing_eq v c p M i j hi hj hv hc hv' hc']
  exact matched_le v c p M' i' j' hi' hj'

theorem clearing_best_lot (hi : Set.InjOn i M) (hj : Set.InjOn j M) (hv : ∀ k ∈ M, p ≤ v (i k))
    (hc : ∀ k ∈ M, c (j k) ≤ p) (hv' : ∀ a, (∀ k ∈ M, i k ≠ a) → v a ≤ p) (hc' : ∀ b, (∀ k ∈ M, j k ≠ b) → p ≤ c b)
    {R K' : Type*} {S : Finset R} {q : R → ℝ} (hq : ∀ r ∈ S, 0 ≤ q r) (h1 : ∑ r ∈ S, q r = 1) {M' : R → Finset K'}
    {i' : R → K' → I} {j' : R → K' → J} (hi' : ∀ r ∈ S, Set.InjOn (i' r) (M' r))
    (hj' : ∀ r ∈ S, Set.InjOn (j' r) (M' r)) :
    ∑ r ∈ S, q r * ∑ k ∈ M' r, (v (i' r k) - c (j' r k)) ≤ ∑ k ∈ M, (v (i k) - c (j k)) := by
  calc ∑ r ∈ S, q r * ∑ k ∈ M' r, (v (i' r k) - c (j' r k)) ≤ ∑ r ∈ S, q r * ∑ k ∈ M, (v (i k) - c (j k)) :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (clearing_best hi hj hv hc hv' hc' (hi' r hr) (hj' r hr)) (hq r hr)
    _ = ∑ k ∈ M, (v (i k) - c (j k)) := by rw [← Finset.sum_mul, h1, one_mul]

end Best

end Lex.ClearingSurplus
