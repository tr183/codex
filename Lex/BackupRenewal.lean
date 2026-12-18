import Mathlib

namespace Lex.BackupRenewal

open Finset BigOperators

structure CountLaw (n : ℕ) where
  p : ℕ → ℚ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i ∈ range (n + 1), p i = 1

def CountLaw.mean {n : ℕ} (L : CountLaw n) : ℚ := ∑ i ∈ range (n + 1), (i : ℚ) * L.p i

def CountLaw.atMost {n : ℕ} (L : CountLaw n) (k : ℕ) : ℚ :=
  ∑ i ∈ (range (n + 1)).filter (fun i => i ≤ k), L.p i

theorem le_count_bound {n : ℕ} (k : ℕ) (L : CountLaw n) :
    L.atMost k * ((n : ℚ) - k) ≤ (n : ℚ) - L.mean := by
  classical
  unfold CountLaw.atMost CountLaw.mean
  have hsplit : ∀ f : ℕ → ℚ, ∑ i ∈ range (n + 1), f i =
      ∑ i ∈ (range (n + 1)).filter (fun i => i ≤ k), f i +
      ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i ≤ k), f i :=
    fun f => (sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ i ∈ (range (n + 1)).filter (fun i => i ≤ k), (i : ℚ) * L.p i ≤
      ∑ i ∈ (range (n + 1)).filter (fun i => i ≤ k), (k : ℚ) * L.p i := by
    apply sum_le_sum; intro i hi
    have : i ≤ k := (mem_filter.1 hi).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (L.nonneg i)
  have h2 : ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i ≤ k), (i : ℚ) * L.p i ≤
      ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i ≤ k), (n : ℚ) * L.p i := by
    apply sum_le_sum; intro i hi
    have : i < n + 1 := mem_range.1 (mem_filter.1 hi).1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.1 this) (L.nonneg i)
  have ht := L.total
  rw [hsplit] at ht
  rw [hsplit (fun i => (i : ℚ) * L.p i)]
  rw [← mul_sum] at h1 h2
  nlinarith [h1, h2, ht]

theorem le_count_attained {n k : ℕ} (hk : k < n) (m : ℚ) (hm1 : (k : ℚ) ≤ m) (hm2 : m ≤ n) :
    let q : ℚ := ((n : ℚ) - m) / ((n : ℚ) - k)
    0 ≤ q ∧ q ≤ 1 ∧ q * k + (1 - q) * n = m := by
  intro q
  have hpos : (0 : ℚ) < (n : ℚ) - k := by
    have : (k : ℚ) < n := by exact_mod_cast hk
    linarith
  refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
  have : q * ((n : ℚ) - k) = (n : ℚ) - m := div_mul_cancel₀ _ hpos.ne'
  linarith

theorem lift_marginal {n k : ℕ} (hn : 0 < n) (q m : ℚ) (h : q * k + (1 - q) * n = m) :
    q * ((k : ℚ) / n) + (1 - q) = m / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

theorem adverse_weighted :
    (1/3 : ℚ) * ((22 - 22/4) / (22 - 3)) + (2/3) * ((23 - 23/4) / (23 - 3)) = 657 / 760 := by norm_num

theorem renewal_needs_four (N : ℕ) :
    (7/2 : ℚ) ≤ 2 + 2 * (43/120) + N / 4 ↔ 4 ≤ N := by
  constructor
  · intro h
    by_contra hN
    have : (N : ℚ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.mp hN)
    linarith
  · intro h
    have : (4 : ℚ) ≤ N := by exact_mod_cast h
    linarith

theorem affine_floor_mean {n : ℕ} (L : CountLaw n) (f : ℕ → ℚ) (a b : ℚ)
    (hf : ∀ i ∈ range (n + 1), a - b * i ≤ f i) :
    a - b * L.mean ≤ ∑ i ∈ range (n + 1), L.p i * f i := by
  unfold CountLaw.mean
  have : ∑ i ∈ range (n + 1), L.p i * (a - b * i) ≤ ∑ i ∈ range (n + 1), L.p i * f i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (L.nonneg i)
  have e : ∑ i ∈ range (n + 1), L.p i * (a - b * i) =
      a * ∑ i ∈ range (n + 1), L.p i - b * ∑ i ∈ range (n + 1), (i : ℚ) * L.p i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, L.total] at this
  linarith

def U : ℚ := 107 / 120
def required : ℚ := 43 / 120

def line (N : ℚ) : ℚ := U - 8 / 85 * N

theorem line_at_mean : line (17 / 3) = required := by unfold line U required; norm_num

def witness_value (j T : ℚ) : ℚ :=
  (1/3) * ((1 - 22 / (4 * j)) * U + 22 / (4 * j) * T) +
  (2/3) * ((1 - 23 / (4 * j)) * U + 23 / (4 * j) * T)

theorem witness_iff (j T : ℚ) (hj : 0 < j) : required ≤ witness_value j T ↔ line j ≤ T := by
  unfold witness_value line U required
  have hj' : j ≠ 0 := hj.ne'
  constructor
  · intro h
    have : 0 ≤ (17 / (3 * j)) * (T - (107/120 - 8/85 * j)) := by
      have e : (1/3 : ℚ) * ((1 - 22 / (4 * j)) * (107/120) + 22 / (4 * j) * T) +
          (2/3) * ((1 - 23 / (4 * j)) * (107/120) + 23 / (4 * j) * T) - 43/120 =
          (17 / (3 * j)) * (T - (107/120 - 8/85 * j)) := by field_simp; ring
      linarith
    have hpos : 0 < 17 / (3 * j) := by positivity
    nlinarith
  · intro h
    have e : (1/3 : ℚ) * ((1 - 22 / (4 * j)) * (107/120) + 22 / (4 * j) * T) +
        (2/3) * ((1 - 23 / (4 * j)) * (107/120) + 23 / (4 * j) * T) - 43/120 =
        (17 / (3 * j)) * (T - (107/120 - 8/85 * j)) := by field_simp; ring
    have hpos : 0 < 17 / (3 * j) := by positivity
    nlinarith

theorem witness_mass_le_one (j : ℚ) (hj : 6 ≤ j) : (23 : ℚ) / (4 * j) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

def orig (N : ℚ) : ℚ := min (6/5) (max 0 (47/20 - 5/8 - N/4))

theorem extra_6 : line 6 - orig 6 = 26 / 255 := by unfold line orig U; norm_num
theorem extra_7 : line 7 - orig 7 = 95 / 408 := by unfold line orig U; norm_num
theorem extra_8 : line 8 - orig 8 = 283 / 2040 := by unfold line orig U; norm_num
theorem extra_9 : line 9 - orig 9 = 91 / 2040 := by unfold line orig U; norm_num

theorem orig_above_line_low (N : ℕ) (h : N ≤ 5) : line N ≤ orig N := by
  interval_cases N <;> (unfold line orig U; norm_num)
theorem orig_above_line_high (N : ℕ) (h : 10 ≤ N) : line N ≤ orig N := by
  have : (10 : ℚ) ≤ N := by exact_mod_cast h
  unfold line orig U
  have h0 : (0 : ℚ) ≤ max 0 (47/20 - 5/8 - (N : ℚ)/4) := le_max_left _ _
  have : (107/120 : ℚ) - 8/85 * N ≤ 0 := by linarith
  exact le_trans this (le_min (by norm_num) h0)

theorem U_above_line (N : ℚ) (h : 0 ≤ N) : line N ≤ U := by unfold line; linarith

theorem recovered_iff (N : ℕ) : (47/20 : ℚ) ≤ 5/8 + N/4 ↔ 7 ≤ N := by
  constructor
  · intro h; by_contra hN
    have : (N : ℚ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.1 (not_le.mp hN)
    linarith
  · intro h; have : (7 : ℚ) ≤ N := by exact_mod_cast h
    linarith

theorem fiscal_private :
    ((1903/32 : ℚ) + 3/4) * (21/16) + 2 * (43/120 + 17/12) + (2 - 21/16) * (72/115) * (1/2) = 4875401 / 58880 := by
  norm_num
theorem fiscal_public : (1903/32 : ℚ) * (21/16) + 2 * (11/8) = 41371 / 512 := by norm_num
theorem fiscal_ranks :
    (521/8 + 43/120 : ℚ) < 263/4 ∧ (41371/512 : ℚ) < 4875401/58880 ∧
    (4875401/58880 : ℚ) - 41371/512 = 14717/7360 := by norm_num

theorem prevention_incompatible (d : ℚ) (h1 : (3/8) * d - 1/16 ≥ 1/80) (h2 : d ≤ -1/80) : False := by
  linarith

theorem fixed_payment_impossible (Y : ℚ) (h1 : 4 * (3/4 : ℚ) - 1 ≤ Y) (h2 : Y ≤ 4 * (1/4 : ℚ)) : False := by
  linarith

end Lex.BackupRenewal
