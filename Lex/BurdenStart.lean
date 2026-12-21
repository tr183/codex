import Lex.ChooserFacts

namespace Lex.BurdensFunds.BKStart

noncomputable def onD (PV g kD : ℝ) (φ : ℝ → ℝ) : ℝ :=
  1 / 2 * φ 0 + PV / 2 * φ (-g) + (1 - PV) / 2 * φ (-g - kD)

noncomputable def onC (PV g kC : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 - PV) / 2 * φ 0 + PV / 2 * φ (-kC) + 1 / 2 * φ (-g)

theorem onD_le_onC {PV g kD kC : ℝ} (hV0 : 0 < PV) (hkD : 0 < kD) (hk : kD < kC)
    (hband : kC * PV < kD * (1 - PV)) (hg : kC - kD ≤ g) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    onD PV g kD φ ≤ onC PV g kC φ := by
  have hs := Chooser.secant_le' hφ (x₁ := -g - kD) (y₁ := -g) (x₂ := -kC) (y₂ := 0) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hA : 0 ≤ φ (-g) - φ (-g - kD) := sub_nonneg.2 (hφ.1 (by linarith))
  have hB : 0 ≤ φ 0 - φ (-kC) := sub_nonneg.2 (hφ.1 (by linarith))

  have e1 : (φ 0 - φ (-kC)) * (-g - (-g - kD)) = (φ 0 - φ (-kC)) * kD := by ring
  have e2 : (φ (-g) - φ (-g - kD)) * (0 - -kC) = (φ (-g) - φ (-g - kD)) * kC := by ring
  rw [e1, e2] at hs
  have key : PV * (φ 0 - φ (-kC)) ≤ (1 - PV) * (φ (-g) - φ (-g - kD)) := by
    have h1 : PV * ((φ 0 - φ (-kC)) * kD) ≤ PV * ((φ (-g) - φ (-g - kD)) * kC) :=
      mul_le_mul_of_nonneg_left hs hV0.le
    have h2 : (φ (-g) - φ (-g - kD)) * (kC * PV) ≤ (φ (-g) - φ (-g - kD)) * (kD * (1 - PV)) :=
      mul_le_mul_of_nonneg_left hband.le hA
    have h3 : (PV * (φ 0 - φ (-kC))) * kD ≤ ((1 - PV) * (φ (-g) - φ (-g - kD))) * kD := by nlinarith
    exact le_of_mul_le_mul_right h3 hkD
  unfold onD onC
  nlinarith

theorem exists_prefers_onD_iff {PV g kD kC : ℝ} (hV0 : 0 < PV) (_hV1 : PV < 1) (hkD : 0 < kD) (hk : kD < kC)
    (hband : kC * PV < kD * (1 - PV)) (_hg : g < kC) :
    (∃ φ, Chooser φ ∧ onC PV g kC φ < onD PV g kD φ) ↔ g < kC - kD := by
  constructor
  · rintro ⟨φ, hφ, hlt⟩
    by_contra h
    exact absurd (onD_le_onC hV0 hkD hk hband (not_lt.1 h) hφ) (not_le.2 hlt)
  · intro h

    set c := min 0 (-g - kD) with hc
    refine ⟨fun x => min x c, chooser_min c, ?_⟩
    have c0 : c ≤ 0 := min_le_left _ _
    have c1 : c ≤ -g - kD := min_le_right _ _
    have hkc : -kC < c := lt_min (by linarith) (by linarith)
    unfold onD onC
    simp only
    rw [min_eq_right c0, min_eq_right (by linarith : c ≤ -g), min_eq_right c1, min_eq_left hkc.le]
    nlinarith

end Lex.BurdensFunds.BKStart
