import Lex.EvidenceBreakpoint
import Lex.Application
import Lex.General.Thresholds

open Set

namespace Lex.BarInterval

open Lex ModelCertify Admission EvidenceBreakpoint

variable {Θ : Type*}

theorem strictSome_adm_iff {L : Θ → ℝ} {M α : ℝ} {a b : Θ → (ℝ → ℝ) → ℝ} :
    StrictSome (Adm L M α) a b ↔ ∃ θ ∈ Against b a, α * M ≤ L θ := by
  constructor
  · rintro ⟨θ, hθ, φ, hφ, hlt⟩
    exact ⟨θ, ⟨φ, hφ, hlt⟩, hθ⟩
  · rintro ⟨θ, ⟨φ, hφ, hlt⟩, hθ⟩
    exact ⟨θ, hθ, φ, hφ, hlt⟩

theorem beats_adm_iff_interval {L : Θ → ℝ} {M α : ℝ} (hM : 0 < M) {a b : Θ → (ℝ → ℝ) → ℝ} :
    Beats (Adm L M α) a b ↔
      (∀ θ ∈ Against a b, L θ / M < α) ∧ ∃ θ ∈ Against b a, α ≤ L θ / M := by
  unfold Beats
  rw [weakOn_adm_iff, strictSome_adm_iff]
  constructor
  · rintro ⟨hw, θ, hθ, hle⟩
    exact ⟨fun θ' hθ' => (div_lt_iff₀ hM).2 (hw θ' hθ'), θ, hθ, (le_div_iff₀ hM).2 hle⟩
  · rintro ⟨hw, θ, hθ, hle⟩
    exact ⟨fun θ' hθ' => (div_lt_iff₀ hM).1 (hw θ' hθ'), θ, hθ, (le_div_iff₀ hM).1 hle⟩

theorem beats_on_range_iff_ends {L : Θ → ℝ} {M : ℝ} (hM : 0 ≤ M) {a b : Θ → (ℝ → ℝ) → ℝ} {α₁ α₂ : ℝ}
    (h12 : α₁ ≤ α₂) :
    (∀ α ∈ Icc α₁ α₂, Beats (Adm L M α) a b) ↔
      WeakOn (Adm L M α₁) a b ∧ StrictSome (Adm L M α₂) a b := by
  constructor
  · intro h
    exact ⟨(h α₁ ⟨le_rfl, h12⟩).1, (h α₂ ⟨h12, le_rfl⟩).2⟩
  · rintro ⟨hw, θ, hθ, hs⟩ α hα
    exact ⟨fun θ' hθ' => hw θ' (adm_anti hM hα.1 hθ'), θ, adm_anti hM hα.2 hθ, hs⟩

noncomputable def lik : Fin 3 → ℝ := ![1, 1 / 10, 1 / 20]

noncomputable def adv : Fin 3 → ℝ := ![0, 1, -1]

noncomputable def lawA : Fin 3 → (ℝ → ℝ) → ℝ := fun θ φ => φ (adv θ)

def lawB : Fin 3 → (ℝ → ℝ) → ℝ := fun _ φ => φ 0

theorem example_interval (α : ℝ) : Beats (Adm lik 1 α) lawA lawB ↔ 1 / 20 < α ∧ α ≤ 1 / 10 := by
  rw [beats_adm_iff_interval one_pos]
  constructor
  · rintro ⟨h1, θ, ⟨φ, hφ, hlt⟩, hθ⟩
    refine ⟨?_, ?_⟩
    · have := h1 2 ⟨id, chooser_id, by simp [lawA, lawB, adv]⟩
      simpa [lik] using this
    · fin_cases θ
      · simp [lawA, lawB, adv] at hlt
      · simpa [lik] using hθ
      · have := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)
        simp [lawA, lawB, adv] at hlt
        linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun θ hθ => ?_, 1, ⟨id, chooser_id, by simp [lawA, lawB, adv]⟩, by simpa [lik] using h2⟩
    obtain ⟨φ, hφ, hlt⟩ := hθ
    fin_cases θ
    · simp [lawA, lawB, adv] at hlt
    · have := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
      simp [lawA, lawB, adv] at hlt
      linarith
    · simpa [lik] using h1

theorem example_ends_fail : ¬ Beats (Adm lik 1 (1 / 32)) lawA lawB ∧ ¬ Beats (Adm lik 1 (1 / 8)) lawA lawB := by
  rw [example_interval, example_interval]
  norm_num

noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

def lawOne : Fin 2 → ℝ := fun _ => 1

noncomputable def lawSpread : Fin 2 → ℝ := ![0, 2]

theorem shortfall_example :
    Application.shortfall 0 half lawOne = Application.shortfall 0 half lawSpread ∧
    Application.shortfall 2 half lawOne = Application.shortfall 2 half lawSpread ∧
    Application.shortfall 1 half lawOne < Application.shortfall 1 half lawSpread ∧
    Application.EV (fun x => min x 1) half lawSpread < Application.EV (fun x => min x 1) half lawOne := by
  simp only [Application.shortfall, Application.EV, Fin.sum_univ_two, half, lawOne, lawSpread,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [max_def, min_def]

theorem projected_ends_fail :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (2 * (1 / 10)) + φ (2 - 2 * (1 / 10)) ≤ φ (1 / 2) + φ (3 / 2)) ∧
    min (2 * (1 / 10) : ℝ) (1 / 2) + min (2 - 2 * (1 / 10)) (1 / 2) < min (1 / 2 : ℝ) (1 / 2) + min (3 / 2) (1 / 2) ∧
    (∀ φ : ℝ → ℝ, Chooser φ → φ (2 * (9 / 10)) + φ (2 - 2 * (9 / 10)) ≤ φ (1 / 2) + φ (3 / 2)) ∧
    min (2 * (9 / 10) : ℝ) (1 / 2) + min (2 - 2 * (9 / 10)) (1 / 2) < min (1 / 2 : ℝ) (1 / 2) + min (3 / 2) (1 / 2) ∧
    (∀ φ : ℝ → ℝ, Chooser φ → φ (1 / 2) + φ (3 / 2) ≤ φ (2 * (1 / 2)) + φ (2 - 2 * (1 / 2))) ∧
    min (1 / 2 : ℝ) 1 + min (3 / 2) 1 < min (2 * (1 / 2) : ℝ) 1 + min (2 - 2 * (1 / 2)) 1 := by
  refine ⟨fun φ hφ => Lex.General.Thresholds.pair_le hφ ?_ ?_, ?_,
    fun φ hφ => Lex.General.Thresholds.pair_le hφ ?_ ?_, ?_,
    fun φ hφ => Lex.General.Thresholds.pair_le hφ ?_ ?_, ?_⟩ <;>
  norm_num [min_def]

end Lex.BarInterval
