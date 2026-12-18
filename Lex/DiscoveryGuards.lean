import Mathlib

namespace DiscoveryGuards

noncomputable def scope (p : ℝ) : ℝ := (p - 1 / 4) * (3 * p ^ 2 - 1) ^ 2

theorem scope_interval {p : ℝ} (h : p ≤ 1 / 4) : scope p ≤ 0 := by
  unfold scope
  have h1 : p - 1 / 4 ≤ 0 := by linarith
  have h2 : 0 ≤ (3 * p ^ 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

theorem isolated_point {p : ℝ} (h0 : 0 ≤ p) (h : 3 * p ^ 2 = 1) :
    scope p ≤ 0 ∧ 1 / 2 < p ∧ p ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold scope
    have : 3 * p ^ 2 - 1 = 0 := by linarith
    rw [this]; simp
  · by_contra hc
    have hc' : p ≤ 1 / 2 := le_of_not_gt hc
    nlinarith
  · by_contra hc
    have hc' : 1 < p := lt_of_not_ge hc
    nlinarith

theorem isolated_point_exists : ∃ p : ℝ, 0 ≤ p ∧ 3 * p ^ 2 = 1 := by
  refine ⟨Real.sqrt (1 / 3), Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem neighbors_excluded {p : ℝ} (h1 : 1 / 4 < p) (h2 : 3 * p ^ 2 ≠ 1) : 0 < scope p := by
  unfold scope
  have ha : 0 < p - 1 / 4 := by linarith
  have hb : 0 < (3 * p ^ 2 - 1) ^ 2 := by
    have : 3 * p ^ 2 - 1 ≠ 0 := fun h => h2 (by linarith)
    positivity
  exact mul_pos ha hb

theorem claimant_burden_worse {p : ℝ} (h : 1 / 2 < p) : -p < -(1 - p) := by linarith

theorem required_claim_fails :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ scope p ≤ 0 ∧ -p < -(1 - p) := by
  obtain ⟨p, h0, h⟩ := isolated_point_exists
  obtain ⟨hs, hgt, hle⟩ := isolated_point h0 h
  exact ⟨p, h0, hle, hs, claimant_burden_worse hgt⟩

theorem mean_in_bounds {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b) :
    a ≤ ∑ i ∈ s, w i * x i ∧ ∑ i ∈ s, w i * x i ≤ b := by
  constructor
  · calc a = ∑ i ∈ s, w i * a := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i ∈ s, w i * x i := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).1 (hw i hi)
  · calc ∑ i ∈ s, w i * x i ≤ ∑ i ∈ s, w i * b :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).2 (hw i hi)
      _ = b := by rw [← Finset.sum_mul, hs, one_mul]

theorem share_bound {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ t * 1 + (1 - t) * 0 ∧ t * 1 + (1 - t) * 0 ≤ 1 := by
  constructor <;> linarith

theorem tie_keeps_silence {q S r : ℝ} (h : r = q * S) : q * S ≤ r ∧ r ≤ q * S := by
  constructor <;> linarith

theorem tie_worked : (5 : ℝ) ≤ 1 / 2 * 10 ∧ (9 : ℝ) ≤ 10 ∧ (5 : ℝ) < 9 ∧ (1 / 2 * 10 : ℝ) ≤ 5 := by
  norm_num

theorem no_least_strict (e : ℝ) : ¬ ∃ r : ℝ, r < e ∧ ∀ r' : ℝ, r' < e → r' ≤ r := by
  rintro ⟨r, hr, hmax⟩
  have := hmax ((r + e) / 2) (by linarith)
  linarith

theorem one_point_null (f g : ℝ → ℝ) (h : ∀ x, x ≠ 0 → f x = g x) :
    MeasureTheory.volume {x : ℝ | f x < g x} = 0 := by
  apply MeasureTheory.measure_mono_null (t := ({0} : Set ℝ))
  · intro x hx
    by_contra hne
    have : f x = g x := h x hne
    simp only [Set.mem_ofPred_eq] at hx
    linarith
  · exact Real.volume_singleton

theorem counts : (317 : ℤ) + 484 - 316 = 485 ∧ (407 : ℤ) + 74 - 65 = 416 ∧ (397 : ℤ) + 4 + 1752 = 2153 := by
  norm_num

def majority (q : ℚ) : ℚ := 3 * q ^ 2 - 2 * q ^ 3

theorem panel_gain : majority (3 / 4) = 27 / 32 ∧ majority (3 / 4) - 3 / 4 = 3 / 32 ∧
    2 * (1 / 100 : ℚ) < 3 / 32 := by
  unfold majority; norm_num

end DiscoveryGuards
