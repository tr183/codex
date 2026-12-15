import Lex.Tax

namespace Lex.CounterTax

theorem levy_same_choice {X : Type*} {π : X → ℝ} {x₀ : X} (h0 : ∀ x, π x ≤ π x₀) (L : ℝ) :
    ∀ x, π x - L * (fun _ : X => (1 : ℝ)) x ≤ π x₀ - L * (fun _ : X => (1 : ℝ)) x₀ :=
  Tax.inelastic_same_choice (B := fun _ => (1 : ℝ)) (fun _ _ => rfl) h0 L

theorem levy_reaches_first_best (β h R x Rev : ℝ) {n : ℝ} (hn : 0 < n) :
    Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev := by
  unfold Tax.revenue
  field_simp
  ring

theorem levy_beats_responsive {β h R x Rev tp τ t n : ℝ} (hx : 0 < x) (hn : 0 < n) (hdist : tp ≠ h ∨ t ≠ 0) :
    Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev ∧
      Tax.surplus β h R x tp τ t < Tax.surplus β h R x h 1 0 :=
  ⟨levy_reaches_first_best β h R x Rev hn, (Tax.priority β h R x hx tp τ t).2.1 hdist⟩

theorem levy_where_distortion_needed {β h R x Rev tp τ t n : ℝ} (hx : 0 < x) (hn : 0 < n) (hR : 0 ≤ R)
    (hτ : τ ≤ 1) (hRev : h * (β - h) + R < Rev) (hraise : Rev ≤ Tax.revenue β R x tp τ t) :
    Tax.surplus β h R x tp τ t < Tax.surplus β h R x h 1 0 ∧
      Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev ∧
      0 < (Rev - (h * (β - h) + R)) / n :=
  ⟨Tax.distortion_needed hx hR hτ hRev hraise, levy_reaches_first_best β h R x Rev hn,
    div_pos (by linarith) hn⟩

noncomputable def burdenAB (rA rB : ℝ) : ℝ := rA ^ 2 / (2 * 1) + rB ^ 2 / (2 * 2)

theorem less_responsive_raises_less {R : ℝ} (hR : 0 < R) :
    burdenAB (R / 3) (2 * R / 3) = R ^ 2 / 6 ∧
      (∀ rA rB, rA + rB = R → R ^ 2 / 6 ≤ burdenAB rA rB) ∧
      (∀ rA rB, rA + rB = R → rB ≤ rA → R ^ 2 / 6 < burdenAB rA rB) ∧
      R / 3 < 2 * R / 3 := by
  refine ⟨by unfold burdenAB; ring, fun rA rB h => ?_, fun rA rB h hle => ?_, by linarith⟩
  · have hB : rB = R - rA := by linarith
    subst hB
    unfold burdenAB
    nlinarith [sq_nonneg (rA - R / 3)]
  · have hB : rB = R - rA := by linarith
    subst hB
    have hA : R / 2 ≤ rA := by linarith
    unfold burdenAB
    nlinarith [sq_nonneg (rA - R / 3), mul_pos hR hR]

def siteRent : Bool → ℝ := fun u => if u then 10 else 0

theorem realized_below_one {τ : ℝ} (hτ : τ < 1) : siteRent false - τ * siteRent false < siteRent true - τ * siteRent true := by
  simp only [siteRent]
  norm_num
  linarith

theorem realized_full_rate_waste :
    (∀ u, siteRent u - 1 * siteRent u ≤ siteRent false - 1 * siteRent false) ∧
      siteRent false < siteRent true ∧ siteRent true ≠ siteRent false := by
  refine ⟨fun u => by cases u <;> simp [siteRent], by simp [siteRent], by simp [siteRent]⟩

theorem assessed_full_rate_keeps :
    ∀ u, siteRent u - 1 * (fun _ : Bool => siteRent true) u ≤
      siteRent true - 1 * (fun _ : Bool => siteRent true) true :=
  Tax.inelastic_same_choice (B := fun _ : Bool => siteRent true) (fun _ _ => rfl)
    (fun u => by cases u <;> simp [siteRent]) 1

end Lex.CounterTax
