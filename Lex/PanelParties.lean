import Lex.PanelsJoint

namespace Lex.PanelParties

open Finset Lex.Panels Lex.PanelsJoint

def loses (a₀ : ℕ) (a : ℕ) (s : Bool) : ℚ := if a = a₀ ∧ s = true then -1 else 0

theorem loses_le (a₀ a : ℕ) : loses a₀ a true ≤ loses a₀ a false := by unfold loses; split_ifs <;> simp_all

theorem valA_loses (μ : Triple → ℚ) {a₀ : ℕ} (ha : a₀ ∈ PA) : valA μ (loses a₀) = -aClash μ a₀ := by
  rw [valA_eq, Finset.sum_eq_single a₀ (fun a _ h => by simp [loses, h]) (fun h => absurd ha h)]
  simp [loses]

theorem valB_loses (μ : Triple → ℚ) {b₀ : ℕ} (hb : b₀ ∈ PB) : valB μ (loses b₀) = -bClash μ b₀ := by
  rw [valB_eq, Finset.sum_eq_single b₀ (fun b _ h => by simp [loses, h]) (fun h => absurd hb h)]
  simp [loses]

theorem first_iff (μ : Triple → ℚ) (hA : ∀ a ∈ PA, aMass μ a = aMass muCal a) :
    (∀ v : ℕ → Bool → ℚ, (∀ a, v a true ≤ v a false) → valA μ v ≤ valA muCal v) ↔ ∀ a ∈ PA, aClash muCal a ≤ aClash μ a := by
  refine ⟨fun h a ha => ?_, fun h v hv => valA_le μ muCal v hA h hv⟩
  have := h (loses a) (loses_le a)
  rw [valA_loses _ ha, valA_loses _ ha] at this
  linarith

theorem second_iff (μ : Triple → ℚ) (hB : ∀ b ∈ PB, bMass μ b = bMass muCal b) :
    (∀ v : ℕ → Bool → ℚ, (∀ b, v b true ≤ v b false) → valB μ v ≤ valB muCal v) ↔ ∀ b ∈ PB, bClash muCal b ≤ bClash μ b := by
  refine ⟨fun h b hb => ?_, fun h v hv => valB_le μ muCal v hB h hv⟩
  have := h (loses b) (loses_le b)
  rw [valB_loses _ hb, valB_loses _ hb] at this
  linarith

def wSwap (t : Triple) : ℕ :=
  if t = (7, 28, 224) ∨ t = (35, 88, 896) then wCal t - 1 else if t = (35, 28, 224) ∨ t = (7, 88, 896) then wCal t + 1 else wCal t

def muSwap (t : Triple) : ℚ := (wSwap t : ℚ) / 600

theorem wSwap_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wSwap (a, b, z) = 30 := by decide +kernel
theorem wSwap_B : ∀ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, wSwap (a, b, z) = 30 := by decide +kernel
theorem wSwap_Z : ∀ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, wSwap (a, b, z) = 30 := by decide +kernel
theorem wCal_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wCal (a, b, z) = 30 := by decide +kernel
theorem swap_seven : (∑ b ∈ PB, ∑ z ∈ PZ, if Clash (7, b, z) then wSwap (7, b, z) else 0) + 1 = ∑ b ∈ PB, ∑ z ∈ PZ, if Clash (7, b, z) then wCal (7, b, z) else 0 := by
  decide +kernel

theorem swap_helps_first : (∀ t, 0 ≤ muSwap t) ∧ (∀ a ∈ PA, aMass muSwap a = 1 / 20) ∧ (∀ b ∈ PB, bMass muSwap b = 1 / 20) ∧ (∀ z ∈ PZ, zMass muSwap z = 1 / 20) ∧
    (∀ a, loses 7 a true ≤ loses 7 a false) ∧ valA muSwap (loses 7) = valA muCal (loses 7) + 1 / 600 := by
  have h7 : 7 ∈ PA := by decide
  refine ⟨fun t => by unfold muSwap; positivity, fun a ha => ?_, fun b hb => ?_, fun z hz => ?_, loses_le 7, ?_⟩
  · show ∑ b ∈ PB, ∑ z ∈ PZ, (wSwap (a, b, z) : ℚ) / 600 = _
    simp_rw [← sum_div]
    have := wSwap_A a ha
    exact_mod_cast (by rw [show (∑ b ∈ PB, ∑ z ∈ PZ, (wSwap (a, b, z) : ℚ)) = ((∑ b ∈ PB, ∑ z ∈ PZ, wSwap (a, b, z) : ℕ) : ℚ) by push_cast; rfl, this]; norm_num : (∑ b ∈ PB, ∑ z ∈ PZ, (wSwap (a, b, z) : ℚ)) / 600 = 1 / 20)
  · show ∑ a ∈ PA, ∑ z ∈ PZ, (wSwap (a, b, z) : ℚ) / 600 = _
    simp_rw [← sum_div]
    rw [show (∑ a ∈ PA, ∑ z ∈ PZ, (wSwap (a, b, z) : ℚ)) = ((∑ a ∈ PA, ∑ z ∈ PZ, wSwap (a, b, z) : ℕ) : ℚ) by push_cast; rfl, wSwap_B b hb]; norm_num
  · show ∑ a ∈ PA, ∑ b ∈ PB, (wSwap (a, b, z) : ℚ) / 600 = _
    simp_rw [← sum_div]
    rw [show (∑ a ∈ PA, ∑ b ∈ PB, (wSwap (a, b, z) : ℚ)) = ((∑ a ∈ PA, ∑ b ∈ PB, wSwap (a, b, z) : ℕ) : ℚ) by push_cast; rfl, wSwap_Z z hz]; norm_num
  · rw [valA_loses _ h7, valA_loses _ h7]
    have e : ∀ w : Triple → ℕ, aClash (fun t => (w t : ℚ) / 600) 7 = ((∑ b ∈ PB, ∑ z ∈ PZ, (if Clash (7, b, z) then w (7, b, z) else 0) : ℕ) : ℚ) / 600 := fun w =>
      cast2 PB PZ (fun b z => Clash (7, b, z)) (fun b z => w (7, b, z)) 600
    have e1 : aClash muSwap 7 = _ := e wSwap
    have e2 : aClash muCal 7 = _ := e wCal
    rw [e1, e2, ← swap_seven]; push_cast; ring

end Lex.PanelParties
