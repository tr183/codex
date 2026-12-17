import Lex.ChooserFacts

open Finset

namespace Lex
namespace WorstCorner

variable {φ : ℝ → ℝ}

theorem incr_anti (hφ : Chooser φ) {t t' d : ℝ} (htt : t ≤ t') (hd : 0 ≤ d) :
    φ (t' + d) - φ t' ≤ φ (t + d) - φ t := by
  have := Chooser.two_point_spread hφ (a := t) (b := t + d) (c := t') (d := t' + d) (by linarith) htt (by linarith)
  linarith

noncomputable def corner (x y l h : ℝ) : ℝ := if x ≤ y then h else l

theorem gain_ge_corner (hφ : Chooser φ) {x y l h z : ℝ} (hl : l ≤ z) (hh : z ≤ h) :
    φ (y + corner x y l h) - φ (x + corner x y l h) ≤ φ (y + z) - φ (x + z) := by
  unfold corner
  split_ifs with hxy
  · have := incr_anti hφ (t := x + z) (t' := x + h) (d := y - x) (by linarith) (by linarith)
    have e1 : x + h + (y - x) = y + h := by ring
    have e2 : x + z + (y - x) = y + z := by ring
    rw [e1, e2] at this
    exact this
  · have hyx : y < x := lt_of_not_ge hxy
    have := incr_anti hφ (t := y + l) (t' := y + z) (d := x - y) (by linarith) (by linarith)
    have e1 : y + z + (x - y) = x + z := by ring
    have e2 : y + l + (x - y) = x + l := by ring
    rw [e1, e2] at this
    linarith

variable {ι : Type*}

theorem worst_corner (hφ : Chooser φ) (I : Finset ι) {w x y l h z : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hl : ∀ i ∈ I, l i ≤ z i) (hh : ∀ i ∈ I, z i ≤ h i) :
    ∑ i ∈ I, w i * (φ (y i + corner (x i) (y i) (l i) (h i)) - φ (x i + corner (x i) (y i) (l i) (h i))) ≤
      ∑ i ∈ I, w i * (φ (y i + z i) - φ (x i + z i)) :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (gain_ge_corner hφ (hl i hi) (hh i hi)) (hw i hi)

theorem prefers_box_iff_corner (I : Finset ι) {w x y l h : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hlh : ∀ i ∈ I, l i ≤ h i) :
    (∀ z : ι → ℝ, (∀ i ∈ I, l i ≤ z i ∧ z i ≤ h i) → ∀ φ, Chooser φ →
        ∑ i ∈ I, w i * φ (x i + z i) ≤ ∑ i ∈ I, w i * φ (y i + z i)) ↔
      ∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (x i + corner (x i) (y i) (l i) (h i)) ≤
        ∑ i ∈ I, w i * φ (y i + corner (x i) (y i) (l i) (h i)) := by
  constructor
  · intro H φ hφ
    refine H (fun i => corner (x i) (y i) (l i) (h i)) (fun i hi => ?_) φ hφ
    unfold corner
    split_ifs
    · exact ⟨hlh i hi, le_rfl⟩
    · exact ⟨le_rfl, hlh i hi⟩
  · intro H z hz φ hφ
    have h1 := worst_corner hφ I (w := w) (x := x) (y := y) (l := l) (h := h) (z := z) hw
      (fun i hi => (hz i hi).1) (fun i hi => (hz i hi).2)
    have h2 := H φ hφ
    simp only [mul_sub, sum_sub_distrib] at h1
    linarith

theorem radius_three {r : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ 3) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    φ (2 + r) + φ (10 - r) ≤ φ (5 + r) + φ (8 - r) := by

  have h := Chooser.two_point_spread hφ (a := 2 + r) (b := 5 + r) (c := 8 - r) (d := 11 - r)
    (by linarith) (by linarith) (by linarith)
  have hm : φ (10 - r) ≤ φ (11 - r) := hφ.1 (by linarith)
  linarith

theorem radius_seven_halves :
    min (2 + 7 / 2 : ℝ) (11 / 2) + min (10 - 7 / 2) (11 / 2) =
      min (5 + 7 / 2 : ℝ) (11 / 2) + min (8 - 7 / 2) (11 / 2) + 1 := by
  norm_num

theorem common_shift (c : ℝ) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    φ (2 + c) + φ (10 + c) ≤ φ (5 + c) + φ (8 + c) := by
  have h := Chooser.two_point_spread hφ (a := 2 + c) (b := 5 + c) (c := 8 + c) (d := 11 + c)
    (by linarith) (by linarith) (by linarith)
  have hm : φ (10 + c) ≤ φ (11 + c) := hφ.1 (by linarith)
  linarith

end WorstCorner
end Lex
