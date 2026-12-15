import Lex.ReferencePoint

open Finset

set_option linter.unusedSectionVars false

namespace Lex.Inst.Horizon

open Lex.ReferencePoint

theorem short_perm (α ℓ : ℝ) (t : ℕ) : short α ℓ (fun _ => 0) t = (1 - α) ^ t * ℓ := by
  induction t with
  | zero => simp [short]
  | succ n ih =>
    show (1 - α) * short α ℓ (fun _ => 0) n + 0 = (1 - α) ^ (n + 1) * ℓ
    rw [ih]
    ring

theorem windowShort_eq {α : ℝ} (hα : 0 < α) (ℓ : ℝ) (H : ℕ) :
    ∑ t ∈ range H, short α ℓ (fun _ => 0) t = ℓ * (1 - (1 - α) ^ H) / α := by
  have h := adapt_sum α ℓ (fun _ => 0) H
  rw [short_perm, Finset.sum_const_zero, add_zero] at h
  rw [eq_div_iff hα.ne']
  linarith

noncomputable def kappaEffH (κ μ r : ℝ) (H : ℕ) : ℝ := 1 + (κ - 1) * μ * (1 - r ^ H) / H

theorem felt_window_eq {α : ℝ} (hα : 0 < α) (κ ℓ : ℝ) {H : ℕ} (hH : 0 < H) :
    H * ℓ + (κ - 1) * ∑ t ∈ range H, short α ℓ (fun _ => 0) t = kappaEffH κ (1 / α) (1 - α) H * (H * ℓ) := by
  rw [windowShort_eq hα]
  unfold kappaEffH
  have hα0 : α ≠ 0 := hα.ne'
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  field_simp

theorem kappaEffH_le_kappaEff {κ μ r : ℝ} (hκ : 1 ≤ κ) (hμ : 0 ≤ μ) (hr : 0 ≤ r) {H : ℕ} (hH : 0 < H) :
    kappaEffH κ μ r H ≤ kappaEff κ μ H := by
  unfold kappaEffH kappaEff
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h1 : 0 ≤ (κ - 1) * μ := mul_nonneg (by linarith) hμ
  have h2 : (κ - 1) * μ * (1 - r ^ H) ≤ (κ - 1) * μ := by
    nlinarith [pow_nonneg hr H]
  linarith [div_le_div_of_nonneg_right h2 hH'.le]

theorem kappaEffH_example : kappaEffH (5 / 2) 3 (2 / 3) 10 = 1 + 9 / 20 * (1 - (2 / 3) ^ 10) := by
  unfold kappaEffH
  norm_num

noncomputable def kappaEffDur (κ r : ℝ) (S : ℕ → ℝ) : ℝ := 1 + (κ - 1) * (∑' t, S t * r ^ t) / ∑' t, S t

noncomputable def fixedDur (H : ℕ) : ℕ → ℝ := fun t => if t < H then 1 else 0

theorem kappaEffDur_fixed {α : ℝ} (hα : 0 < α) (κ : ℝ) (H : ℕ) :
    kappaEffDur κ (1 - α) (fixedDur H) = kappaEffH κ (1 / α) (1 - α) H := by
  unfold kappaEffDur kappaEffH
  have h1 : ∑' t, fixedDur H t * (1 - α) ^ t = ∑ t ∈ range H, (1 - α) ^ t := by
    rw [tsum_eq_sum (s := range H)]
    · exact Finset.sum_congr rfl fun t ht => by simp [fixedDur, Finset.mem_range.1 ht]
    · intro t ht
      simp [fixedDur, Finset.mem_range.not.1 ht]
  have h2 : ∑' t, fixedDur H t = H := by
    rw [tsum_eq_sum (s := range H)]
    · have : ∀ t ∈ range H, fixedDur H t = 1 := fun t ht => by simp [fixedDur, Finset.mem_range.1 ht]
      rw [Finset.sum_congr rfl this]
      simp
    · intro t ht
      simp [fixedDur, Finset.mem_range.not.1 ht]
  have h3 : ∑ t ∈ range H, (1 - α) ^ t = 1 * (1 - (1 - α) ^ H) / α := by
    rw [← windowShort_eq hα 1 H]
    exact Finset.sum_congr rfl fun t _ => by rw [short_perm]; ring
  rw [h1, h2, h3]
  ring

theorem kappaEffDur_geom {κ r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    kappaEffDur κ r (fun t => ρ ^ t) = 1 + (κ - 1) * (1 - ρ) / (1 - ρ * r) := by
  unfold kappaEffDur
  have hρr1 : ρ * r < 1 := by nlinarith
  have e1 : ∑' t : ℕ, ρ ^ t * r ^ t = (1 - ρ * r)⁻¹ := by
    simp_rw [← mul_pow]
    exact tsum_geometric_of_lt_one (mul_nonneg hρ0 hr0) hρr1
  rw [e1, tsum_geometric_of_lt_one hρ0 hρ1]
  have h1 : (1 - ρ) ≠ 0 := by linarith
  have h2 : (1 - ρ * r) ≠ 0 := by linarith
  field_simp

theorem kappaEffDur_geom_eq {κ r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    kappaEffDur κ r (fun t => ρ ^ t) =
      1 + (κ - 1) * (1 / (1 - r)) / (1 / (1 - ρ) + 1 / (1 - r) - 1) := by
  rw [kappaEffDur_geom hr0 hr1 hρ0 hρ1]
  have h1 : (1 - ρ) ≠ 0 := by linarith
  have h2 : (1 - r) ≠ 0 := by linarith
  have h3 : (1 - ρ * r) ≠ 0 := by nlinarith
  have e : 1 / (1 - ρ) + 1 / (1 - r) - 1 = (1 - ρ * r) / ((1 - ρ) * (1 - r)) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem kappaEffDur_geom_le {κ r ρ : ℝ} (hκ : 1 ≤ κ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    kappaEffDur κ r (fun t => ρ ^ t) ≤ kappaEff κ (1 / (1 - r)) (1 / (1 - ρ)) := by
  rw [kappaEffDur_geom hr0 hr1 hρ0 hρ1]
  unfold kappaEff
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 - r := by linarith
  have h3 : 0 < 1 - ρ * r := by nlinarith
  have e : (κ - 1) * (1 / (1 - r)) / (1 / (1 - ρ)) = (κ - 1) * (1 - ρ) / (1 - r) := by
    field_simp
  rw [e]
  have : (κ - 1) * (1 - ρ) / (1 - ρ * r) ≤ (κ - 1) * (1 - ρ) / (1 - r) :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) h1.le) h2 (by nlinarith)
  linarith

end Lex.Inst.Horizon
