import Lex.StatusLifts

namespace Lex.StatusLifts

variable {J : Type*} [Fintype J]

theorem kH_zero {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ : J → ℝ) (a : ℝ) (i : J) :
    kH β κ a (fun _ => 0) i = β i * (∑ j, κ j) / ∑ j, β j := by
  have hB : (∑ i, β i) ≠ 0 := hβ.ne'
  unfold kH rhoH
  simp only [mul_zero, Finset.sum_const_zero, zero_add, sub_zero]
  field_simp
  ring

theorem VH_common {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a t : ℝ) (i : J) :
    VH β κ ν a (fun _ => t) i =
      VH β κ ν a (fun _ => 0) i + t * (ν i * (β i * (∑ j, κ j) / ∑ j, β j) - κ i) := by
  have h := VH_shift hβ κ ν a t (fun _ => 0) i
  simp only [zero_add] at h
  rw [← kH_zero hβ κ a i]
  linarith

theorem below_line_iff {β : J → ℝ} (hβ : 0 < ∑ i, β i) (κ ν : J → ℝ) (a t θ : ℝ) :
    (∃ i, VH β κ ν a (fun _ => t) i < θ) ↔
      ∃ i, VH β κ ν a (fun _ => 0) i + t * (ν i * (β i * (∑ j, κ j) / ∑ j, β j) - κ i) < θ := by
  exact exists_congr fun i => by rw [VH_common hβ κ ν a t i]

end Lex.StatusLifts
