import Lex.Bottlenecks

open Finset

namespace Lex.QuorumOperators

def Passes (Q f : ℕ) : Prop := Q ≤ f

def Blocks (N Q f : ℕ) : Prop := N + 1 ≤ Q + f

def Captured (N Q f : ℕ) : Prop := Passes Q f ∨ Blocks N Q f

theorem passes_iff (Q f : ℕ) : Passes Q f ↔ Q ≤ f := Iff.rfl

theorem blocks_iff {N Q f : ℕ} (hQ : Q ≤ N) : Blocks N Q f ↔ N - Q + 1 ≤ f := by
  unfold Blocks; omega

theorem captured_one (f : ℕ) : Captured 1 1 f ↔ 1 ≤ f := by
  unfold Captured Passes Blocks; omega

theorem captured_three_two (f : ℕ) : Captured 3 2 f ↔ 2 ≤ f := by
  unfold Captured Passes Blocks; omega

theorem one_bad_of_three (f : ℕ) (hf : f ≤ 1) : ¬ Captured 3 2 f := by
  rw [captured_three_two]; omega

def capture (p : ℝ) : ℝ := 3 * p ^ 2 * (1 - p) + p ^ 3

theorem capture_three (p : ℝ) :
    ∑ k ∈ Finset.Icc 2 3, (Nat.choose 3 k : ℝ) * p ^ k * (1 - p) ^ (3 - k) = capture p := by
  have : Finset.Icc 2 3 = {2, 3} := by decide
  rw [this, Finset.sum_pair (by norm_num)]
  simp [capture, Nat.choose]

theorem gap_eq (p : ℝ) : p - capture p = p * (1 - p) * (1 - 2 * p) := by
  unfold capture; ring

theorem capture_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ capture p ∧ capture p ≤ 1 := by
  unfold capture
  have h1' : 0 ≤ 1 - p := by linarith
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (mul_nonneg h0 h0) h1', mul_nonneg h1' (mul_nonneg h1' (add_nonneg h0 h0)),
    mul_nonneg (mul_nonneg h1' h1') h1']

theorem capture_lt_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : capture p < p ↔ p < 1 / 2 := by
  have hpos : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have hg := gap_eq p
  constructor
  · intro h
    by_contra hc
    have : p * (1 - p) * (1 - 2 * p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [not_lt.1 hc])
    linarith
  · intro h
    have : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos hpos (by linarith)
    linarith

theorem lt_capture_of_half {p : ℝ} (h0 : 1 / 2 < p) (h1 : p < 1) : p < capture p := by
  have hpos : 0 < p * (1 - p) := mul_pos (by linarith) (by linarith)
  have : p * (1 - p) * (1 - 2 * p) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
  linarith [gap_eq p]

section Veil

variable {W : World} {C : Contract W}

open Concentration (lv)

theorem quorum_superior (E₁ E₃ : Concentration.Exposure C) {l₁ l₃ : C.Law} {v H c p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₃ : E₃.Gives l₃ (v - c) (v - H)) (hp₁ : E₁.p = p)
    (hp₃ : E₃.p = capture p) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hw : (1 - capture p) * c < p * (1 - p) * (1 - 2 * p) * H) : C.Superior l₃ l₁ := by
  refine Bottlenecks.leaky_control_superior E₁ E₃ h₁ h₃ hc0 hcH ?_
  rw [hp₁, hp₃, gap_eq]
  linarith

theorem quorum_superior_free (E₁ E₃ : Concentration.Exposure C) {l₁ l₃ : C.Law} {v H p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₃ : E₃.Gives l₃ (v - 0) (v - H)) (hp₁ : E₁.p = p)
    (hp₃ : E₃.p = capture p) (h0 : 0 < p) (hh : p < 1 / 2) (hH : 0 < H) : C.Superior l₃ l₁ := by
  refine quorum_superior E₁ E₃ h₁ h₃ hp₁ hp₃ le_rfl hH.le ?_
  have : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
  simp only [mul_zero]
  exact mul_pos this hH

theorem not_quorum_superior_of_half (E₁ E₃ : Concentration.Exposure C) {l₁ l₃ : C.Law} {v H c p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₃ : E₃.Gives l₃ (v - c) (v - H)) (hp₁ : E₁.p = p)
    (hp₃ : E₃.p = capture p) (hh : 1 / 2 < p) (h1 : p < 1) (hc0 : 0 ≤ c) (hH : 0 < H) :
    ¬ C.Superior l₃ l₁ := by
  refine Bottlenecks.not_superior_of_lv_lt E₃ E₁ h₃ h₁ chooser_id ?_
  have hlt := lt_capture_of_half hh h1
  have hm := capture_mem (p := p) (by linarith) h1.le
  simp only [lv, id, hp₁, hp₃]
  nlinarith [mul_lt_mul_of_pos_right hlt hH, mul_nonneg (sub_nonneg.2 hm.2) hc0]

theorem quorum_regressive_not_superior (E₁ E₃ : Concentration.Exposure C) {l₁ l₃ : C.Law} {v H c p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₃ : E₃.Gives l₃ (v - c) (v - c - H))
    (hp₃ : E₃.p = capture p) (h0 : 0 < p) (h1 : p ≤ 1) (hH : 0 ≤ H) (hc : 0 < c) : ¬ C.Superior l₃ l₁ := by
  refine Bottlenecks.regressive_maximin_objects E₁ E₃ h₁ h₃ hH hc ?_
  rw [hp₃]
  unfold capture
  have h1' : 0 ≤ 1 - p := by linarith
  have : 0 < p ^ 3 := by positivity
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg p)) h1']

theorem quorum_regressive_util_iff {p v H c : ℝ} :
    Concentration.lv id p v (v - H) < Concentration.lv id (capture p) (v - c) (v - c - H) ↔
      c < p * (1 - p) * (1 - 2 * p) * H := by
  rw [Bottlenecks.regressive_util_iff, gap_eq]

end Veil

def seat (p : ℝ) (bad : Bool) : ℝ := if bad then p else 1 - p

open Classical in

theorem capture_independent (p : ℝ) :
    ∑ a : Bool, ∑ b : Bool, ∑ d : Bool,
      seat p a * seat p b * seat p d * (if Captured 3 2 (a.toNat + b.toNat + d.toNat) then 1 else 0) =
      capture p := by
  simp only [captured_three_two, Fintype.sum_bool, seat, capture, Bool.toNat_true, Bool.toNat_false, if_true,
    if_false]
  norm_num
  ring

theorem worked_tenth : capture (1 / 10) = 7 / 250 := by unfold capture; norm_num

end Lex.QuorumOperators
