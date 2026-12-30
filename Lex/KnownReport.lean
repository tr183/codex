import Mathlib

namespace Lex.KnownReport

open Finset

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {w : ι → σ → ℝ} {U J : ι → ℝ}

def receipt (w : ι → σ → ℝ) (U J : ι → ℝ) (r : σ → Bool) : ℝ := ∑ s, ∑ i, w i s * (if r s then J i else U i)

def endLoss (w : ι → σ → ℝ) (U J : ι → ℝ) (s : σ) : ℝ := ∑ i, w i s * max (J i - U i) 0

def goLoss (w : ι → σ → ℝ) (U J : ι → ℝ) (s : σ) : ℝ := ∑ i, w i s * max (U i - J i) 0

def full (w : ι → σ → ℝ) (U J : ι → ℝ) : ℝ := ∑ s, ∑ i, w i s * min (U i) (J i)

theorem receipt_eq (r : σ → Bool) :
    receipt w U J r = full w U J + ∑ s, if r s then endLoss w U J s else goLoss w U J s := by
  unfold receipt full
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  cases hr : r s
  · simp only [Bool.false_eq_true, ite_false, goLoss]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (U i) (J i) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · simp only [ite_true, endLoss]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (U i) (J i) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem least_receipt : IsLeast (Set.range (receipt w U J))
    (full w U J + ∑ s, min (endLoss w U J s) (goLoss w U J s)) := by
  classical
  constructor
  · refine ⟨fun s => decide (endLoss w U J s ≤ goLoss w U J s), ?_⟩
    rw [receipt_eq]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    by_cases h : endLoss w U J s ≤ goLoss w U J s
    · simp [h]
    · simp [h, min_eq_right (not_le.1 h).le]
  · rintro _ ⟨r, rfl⟩
    rw [receipt_eq]
    gcongr with s
    cases r s
    · simp
    · simp

theorem report_as_good_iff (hw : ∀ i s, 0 ≤ w i s) :
    full w U J + ∑ s, min (endLoss w U J s) (goLoss w U J s) = full w U J ↔
      ∀ s i j, 0 < w i s → 0 < w j s → ¬ (J i < U i ∧ U j < J j) := by
  have hE : ∀ s, 0 ≤ endLoss w U J s := fun s => sum_nonneg fun i _ => mul_nonneg (hw i s) (le_max_right _ _)
  have hG : ∀ s, 0 ≤ goLoss w U J s := fun s => sum_nonneg fun i _ => mul_nonneg (hw i s) (le_max_right _ _)
  rw [add_eq_left, sum_eq_zero_iff_of_nonneg fun s _ => le_min (hE s) (hG s)]
  constructor
  · rintro h s i j hi hj ⟨h1, h2⟩
    have e1 : 0 < goLoss w U J s := lt_of_lt_of_le (mul_pos hi (lt_max_of_lt_left (sub_pos.2 h1)))
      (single_le_sum (f := fun i => w i s * max (U i - J i) 0)
        (fun i _ => mul_nonneg (hw i s) (le_max_right _ _)) (mem_univ i))
    have e2 : 0 < endLoss w U J s := lt_of_lt_of_le (mul_pos hj (lt_max_of_lt_left (sub_pos.2 h2)))
      (single_le_sum (f := fun i => w i s * max (J i - U i) 0)
        (fun i _ => mul_nonneg (hw i s) (le_max_right _ _)) (mem_univ j))
    exact absurd (h s (mem_univ s)) (lt_min e2 e1).ne'
  · intro h s _
    by_cases hx : ∃ i, 0 < w i s ∧ J i < U i
    · obtain ⟨i, hi, hiJ⟩ := hx
      have : endLoss w U J s = 0 := sum_eq_zero fun j _ => by
        rcases (hw j s).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun hj => h s i j hi h0 ⟨hiJ, hj⟩)), mul_zero]
      rw [this]; exact min_eq_left (hG s)
    · have : goLoss w U J s = 0 := sum_eq_zero fun j _ => by
        rcases (hw j s).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · rw [max_eq_right (sub_nonpos.2 (not_lt.1 fun hj => hx ⟨j, h0, hj⟩)), mul_zero]
      rw [this]; exact min_eq_right (hE s)

theorem mixed_receipt {r : σ → ℝ} (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    full w U J + ∑ s, min (endLoss w U J s) (goLoss w U J s) ≤ ∑ s, ∑ i, w i s * (r s * J i + (1 - r s) * U i) := by
  have e : ∑ s, ∑ i, w i s * (r s * J i + (1 - r s) * U i) =
      full w U J + ∑ s, (r s * endLoss w U J s + (1 - r s) * goLoss w U J s) := by
    unfold full endLoss goLoss
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (U i) (J i) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [e]
  refine add_le_add le_rfl (sum_le_sum fun s _ => ?_)
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (endLoss w U J s) (goLoss w U J s)) (hr s).1
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (endLoss w U J s) (goLoss w U J s)) (sub_nonneg.2 (hr s).2)
  linarith

theorem report_serves_iff (hw : ∀ i s, 0 ≤ w i s) :
    (∃ r, receipt w U J r ≤ full w U J) ↔ ∀ s i j, 0 < w i s → 0 < w j s → ¬ (J i < U i ∧ U j < J j) := by
  rw [← report_as_good_iff hw]
  have hl := least_receipt (w := w) (U := U) (J := J)
  constructor
  · rintro ⟨r, hr⟩
    refine le_antisymm ((hl.2 ⟨r, rfl⟩).trans hr) (le_add_of_nonneg_right (sum_nonneg fun s _ => le_min ?_ ?_)) <;>
      exact sum_nonneg fun i _ => mul_nonneg (hw i s) (le_max_right _ _)
  · intro h
    obtain ⟨r, hr⟩ := hl.1
    exact ⟨r, (hr.trans h).le⟩

theorem half_law_noise {e : ℝ} (_h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    IsLeast (Set.range (receipt (ι := Fin 2) (σ := Fin 2) ![![(1 - e) / 2, e / 2], ![e / 2, (1 - e) / 2]] (fun _ => 4 / 15)
      ![47 / 40, 0])) (2 / 15 + min (47 * e / 80) (2 / 15)) := by
  have h := least_receipt (ι := Fin 2) (σ := Fin 2) (w := ![![(1 - e) / 2, e / 2], ![e / 2, (1 - e) / 2]])
    (U := fun _ => 4 / 15) (J := ![47 / 40, 0])
  have m1 : max ((47 : ℝ) / 40 - 4 / 15) 0 = 109 / 120 := by norm_num
  have m2 : max ((0 : ℝ) - 4 / 15) 0 = 0 := by norm_num
  have m3 : max ((4 : ℝ) / 15 - 47 / 40) 0 = 0 := by norm_num
  have m4 : max ((4 : ℝ) / 15 - 0) 0 = 4 / 15 := by norm_num
  have n1 : min ((4 : ℝ) / 15) (47 / 40) = 4 / 15 := by norm_num
  have n2 : min ((4 : ℝ) / 15) 0 = 0 := by norm_num
  have e1 : min ((1 - e) / 2 * (109 / 120)) (e / 2 * (4 / 15)) = e / 2 * (4 / 15) := min_eq_right (by linarith)
  have key : 2 / 15 + min (47 * e / 80) (2 / 15) = (1 - e) / 2 * (4 / 15) + e / 2 * (4 / 15) +
      (e / 2 * (4 / 15) + min (e / 2 * (109 / 120)) ((1 - e) / 2 * (4 / 15))) := by
    rcases le_total (47 * e / 80) (2 / 15) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  rw [key]
  convert h using 1
  simp only [full, endLoss, goLoss, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, m1, m2, m3, m4, n1, n2,
    mul_zero, add_zero, zero_add, e1]

example : (2 : ℝ) / 15 + min (47 * (1 / 10) / 80) (2 / 15) = 461 / 2400 ∧
    (2 : ℝ) / 15 + min (47 * (32 / 141) / 80) (2 / 15) = 4 / 15 := by constructor <;> norm_num

example : ∃ r, receipt (ι := Fin 3) (σ := Bool) ![fun _ => 1 / 6, fun _ => 1 / 6, fun s => if s then 1 / 3 else 0] (fun _ => 1)
    ![2, 3, 2] r ≤ full (ι := Fin 3) (σ := Bool) ![fun _ => 1 / 6, fun _ => 1 / 6, fun s => if s then 1 / 3 else 0] (fun _ => 1)
      ![2, 3, 2] := by
  refine (report_serves_iff fun i s => ?_).2 fun s i j _ _ h => ?_
  · fin_cases i <;> cases s <;> norm_num
  · fin_cases i <;> norm_num at h

end Lex.KnownReport
