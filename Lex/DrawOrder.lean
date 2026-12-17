import Lex.DrawRanges

open Finset

namespace Lex.DrawOrder

open DrawRanges

variable {n : ℕ} (w A B : Fin n → ℝ)

theorem drawVal_one (φ : ℝ → ℝ) : drawVal w A B φ 1 = ∑ i, w i * φ (A i) := by
  simp [drawVal]

theorem drawVal_zero (φ : ℝ → ℝ) : drawVal w A B φ 0 = ∑ i, w i * φ (B i) := by
  simp [drawVal]

theorem mix_le_drawVal (hw : ∀ i, 0 ≤ w i) {φ : ℝ → ℝ} (hφ : Chooser φ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * drawVal w A B φ 1 + (1 - t) * drawVal w A B φ 0 ≤ drawVal w A B φ t := by
  rw [drawVal_one, drawVal_zero, mul_sum, mul_sum, ← sum_add_distrib]
  unfold drawVal
  refine sum_le_sum fun i _ => ?_
  have h := hφ.2.2 (Set.mem_univ (A i)) (Set.mem_univ (B i)) ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at h
  nlinarith [hw i]

theorem beats_mix_of_beats (hw : ∀ i, 0 ≤ w i) (h : Beats (drawVal w A B) 1 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Beats (drawVal w A B) t 0 := by
  obtain ⟨hle, φ0, hφ0, hlt⟩ := h
  refine ⟨fun φ hφ => ?_, φ0, hφ0, ?_⟩
  · have h1 := mix_le_drawVal w A B hw hφ ht0.le ht1
    have h2 := hle φ hφ
    nlinarith
  · have h1 := mix_le_drawVal w A B hw hφ0 ht0.le ht1
    nlinarith

theorem beats_end_of_le (hw : ∀ i, 0 ≤ w i) (hle : ∀ i, B i ≤ A i) (hlt : ∃ i, 0 < w i ∧ B i < A i) {t : ℝ}
    (ht1 : t < 1) : Beats (drawVal w A B) 1 t := by
  have hpos : ∀ i, t * A i + (1 - t) * B i ≤ A i := fun i => by nlinarith [hle i]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [drawVal_one]
    unfold drawVal
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (hpos i)) (hw i)
  · rw [drawVal_one]
    unfold drawVal
    obtain ⟨j, hj, hjl⟩ := hlt
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hpos i) (hw i)) ⟨j, mem_univ j, ?_⟩
    have : t * A j + (1 - t) * B j < A j := by nlinarith
    simp only [id]
    exact mul_lt_mul_of_pos_left this hj

theorem total_sub (t : ℝ) : drawVal w A B id t - drawVal w A B id 0 = t * (drawVal w A B id 1 - drawVal w A B id 0) := by
  rw [drawVal_one, drawVal_zero]
  unfold drawVal
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [id]
  ring

theorem total_gt_iff {t : ℝ} (ht : 0 < t) :
    drawVal w A B id 0 < drawVal w A B id t ↔ drawVal w A B id 0 < drawVal w A B id 1 := by
  have h := total_sub w A B t
  constructor
  · intro h1
    by_contra h2
    have h3 := not_lt.mp h2
    nlinarith
  · intro h1
    nlinarith

theorem Withdrawal.standing_unbeaten {σA σD a d : ℝ} (hA : 0 < σA) (hD : 0 < σD) (ha : 0 < a) (hd : 0 < d)
    (htot : σA * a < σD * d) : ∀ u ∈ Set.Icc (0 : ℝ) 1, ¬ Beats (Withdrawal.V σA σD a d) u 0 :=
  ((Withdrawal.permitted_iff hA hD ha hd htot (t := 0) ⟨le_refl _, zero_le_one⟩).2 (by positivity)).2

theorem Withdrawal.draw_total_lt {σA σD a d : ℝ} (htot : σA * a < σD * d) {t : ℝ} (ht : 0 < t) :
    Withdrawal.V σA σD a d id t < Withdrawal.V σA σD a d id 0 := by
  simp only [Withdrawal.V, drawVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id]
  nlinarith

end Lex.DrawOrder
