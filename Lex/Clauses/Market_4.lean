import Lex.Concentration
import Lex.Utilities
import Lex.Antitrust
import Lex.Intermediaries

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section M11

open Concentration

def M11_1 (p D Ds κ : ℝ) : Prop := κ ≤ p * (D - Ds)

theorem M11_1_iff {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ) :
    M11_1 p D Ds κ ↔ ∀ φ, Chooser φ → lv φ p G (G - D) ≤ lv φ p (G - κ) (G - κ - Ds) := by
  refine ⟨fun h φ hφ => split_every_chooser hp0 hp1 hDs hDsD hκ0 h hφ, fun h => ?_⟩
  have := h id chooser_id
  simp only [lv, id] at this
  unfold M11_1
  nlinarith

def M11_2 (D Ds κ : ℝ) : Prop := D - Ds ≤ κ

def M11_2_fix (D Ds κ : ℝ) : Prop := D - Ds ≤ κ

theorem M11_2_fix_iff {p G D Ds κ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hκ0 : 0 ≤ κ) :
    M11_2_fix D Ds κ ↔ ∀ φ, Chooser φ → lv φ p (G - κ) (G - κ - Ds) ≤ lv φ p G (G - D) := by
  refine ⟨fun h φ hφ => split_dominated hφ.1 hp0.le hp1 hκ0 h, fun h => ?_⟩
  by_contra hn
  unfold M11_2_fix at hn
  push Not at hn
  have hc := h _ (chooser_min (G - κ - Ds))
  simp only [lv] at hc
  rw [min_eq_right (by linarith : G - κ - Ds ≤ G - κ), min_self, min_eq_right (by linarith : G - κ - Ds ≤ G),
    min_eq_left (by linarith : G - D ≤ G - κ - Ds)] at hc
  nlinarith

theorem M11_2_iff {p G D Ds κ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hκ0 : 0 ≤ κ) :
    M11_2 D Ds κ ↔ ∀ φ, Chooser φ → lv φ p (G - κ) (G - κ - Ds) ≤ lv φ p G (G - D) :=
  M11_2_fix_iff hp0 hp1 hDs hκ0

theorem M11_2_gap (D Ds κ : ℝ) : M11_2 D Ds κ ↔ M11_2_fix D Ds κ :=
  Iff.rfl

end M11

section M112

def M112_1 (eN sub : ℝ) : Prop := sub ≤ eN

theorem M112_1_iff (k eN sub : ℝ) : M112_1 eN sub ↔ ∀ v : ℝ, k ≤ v + sub → k ≤ v + eN := by
  refine ⟨fun h v hv => by unfold M112_1 at h; linarith, fun h => ?_⟩
  by_contra hn
  unfold M112_1 at hn
  push Not at hn
  obtain ⟨v, h1, h2⟩ := Utilities.oversubsidy_waste (k := k) hn
  exact absurd (h v h1) (not_le.2 h2)

end M112

section M80

def M80_1 (p c e : ℝ) : Prop := (∀ θ : ℝ, p ≤ θ ↔ c ≤ θ + e) → 0 < e → p < c

theorem M80_1_iff (p c e : ℝ) : M80_1 p c e ↔ True :=
  iff_true_intro fun h he => Antitrust.efficient_side_below_cost h he

end M80

section M119

def M119_1_fix (e₀ e₁ vOn vOut h : ℝ) : Prop := h < (e₀ - e₁) * Intermediaries.removalLoss vOn vOut

theorem M119_1_fix_iff (e₀ e₁ vOn vOut h : ℝ) :
    M119_1_fix e₀ e₁ vOn vOut h ↔
      Courts.mathewsLoss e₁ (Intermediaries.removalLoss vOn vOut) h <
        Courts.mathewsLoss e₀ (Intermediaries.removalLoss vOn vOut) 0 :=
  (Intermediaries.appeal_owed_iff e₀ e₁ vOn vOut h).symm

def M119_1 (e₀ e₁ vOn vOut h : ℝ) : Prop := M119_1_fix e₀ e₁ vOn vOut h

theorem M119_1_iff (e₀ e₁ vOn vOut h : ℝ) :
    M119_1 e₀ e₁ vOn vOut h ↔
      Courts.mathewsLoss e₁ (Intermediaries.removalLoss vOn vOut) h <
        Courts.mathewsLoss e₀ (Intermediaries.removalLoss vOn vOut) 0 := M119_1_fix_iff e₀ e₁ vOn vOut h

theorem M119_1_gap (e₀ e₁ vOn vOut h : ℝ) :
    ¬ Courts.mathewsLoss e₁ (Intermediaries.removalLoss vOn vOut) h <
        Courts.mathewsLoss e₀ (Intermediaries.removalLoss vOn vOut) 0 ↔
      (e₀ - e₁) * Intermediaries.removalLoss vOn vOut ≤ h := by
  rw [← M119_1_fix_iff]
  exact not_lt

end M119

end Market
end Clauses
end Lex
