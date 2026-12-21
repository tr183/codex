import Mathlib

namespace Lex.BIDerivedPart

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

def takeV (n D : ℝ) (φ : ℝ → ℝ) : ℝ := φ (-D) + n * φ 0

def banV (n S : ℝ) (φ : ℝ → ℝ) : ℝ := φ 0 + n * φ (-S)

theorem taking_dominates {n D S : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) (hDS : D ≤ S) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banV n S φ ≤ takeV n D φ := by
  unfold banV takeV
  have h1 : φ (-S) ≤ φ (-D) := hφ.1 (by linarith)
  have h2 : φ (-S) ≤ φ 0 := hφ.1 (by linarith)

  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (by linarith : (0 : ℝ) ≤ φ 0 - φ (-S))]

theorem taking_util_strict {n D S : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) (hDS : D < S) :
    banV n S id < takeV n D id := by
  simp only [banV, takeV, id]
  have hS : 0 ≤ S := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hn hS]

theorem taking_superior {n D S : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) (hDS : D < S) :
    (∀ φ, Chooser φ → banV n S φ ≤ takeV n D φ) ∧ ∃ φ, Chooser φ ∧ banV n S φ < takeV n D φ :=
  ⟨fun _ hφ => taking_dominates hn hD hDS.le hφ, id, chooser_id, taking_util_strict hn hD hDS⟩

end Lex.BIDerivedPart
