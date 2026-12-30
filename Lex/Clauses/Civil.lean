import Lex.PropertyII
import Lex.BandsFractions
import Lex.RankFree

open Finset Set

namespace Lex
namespace Clauses

def V18_1 (n k kr R : ℝ) : Prop := R < n * (k - kr)

theorem V18_1_iff (n k kr R : ℝ) :
    V18_1 n k kr R ↔ (0 ≤ n * (k - kr) - R ∧ n * (k - kr) - R ≠ 0) := by
  rw [PropertyII.registry_pays_iff, V18_1]
  constructor
  · intro h; exact ⟨h.le, by linarith⟩
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (fun h => h2 (by linarith))

section V24

open BandsFractions

def V24_3 (P t : ℝ) : Prop := t = P / 2

def V24_3_fix (x y t : ℝ) : Prop := t = (x - y) / 2

def V24_3_derived (x y t : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConcaveOn ℝ univ φ → ∀ t', pairVal φ x y t' ≤ pairVal φ x y t

theorem V24_3_fix_iff (x y t : ℝ) : V24_3_fix x y t ↔ V24_3_derived x y t := by
  constructor
  · intro h φ hφ t'; rw [h]; exact equal_split_best hφ x y t'
  · intro h
    have hc : ConcaveOn ℝ univ (-(fun u : ℝ => u ^ 2)) := (Even.convexOn_pow (n := 2) even_two).neg
    have := h _ hc ((x - y) / 2)
    simp only [pairVal, Pi.neg_apply] at this
    have hsq : (t - (x - y) / 2) ^ 2 ≤ 0 := by nlinarith
    have : t - (x - y) / 2 = 0 := by nlinarith [sq_nonneg (t - (x - y) / 2)]
    unfold V24_3_fix; linarith

theorem V24_3_gap (wO wP : ℝ) :
    (∀ P t, V24_3 P t ↔ V24_3_derived (wO + P) wP t) ↔ wO = wP := by
  constructor
  · intro h
    have := (V24_3_fix_iff (wO + 0) wP (0 / 2)).2 ((h 0 (0 / 2)).1 rfl)
    unfold V24_3_fix at this; linarith
  · rintro rfl P t
    rw [← V24_3_fix_iff, V24_3, V24_3_fix]
    constructor <;> intro h <;> linarith

end V24

section V120

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

open HybridRisk

def V120_4_fix (ρ Δ D r : ℝ) : Prop := ρ * D ≤ ρ * Δ + r

theorem V120_4_fix_iff (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ} {m ρ Δ D r : ℝ}
    (hC : ∀ a, ex C wC a = m) (hL : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    V120_4_fix ρ Δ D r ↔ PrefersH C cap wL wC :=
  (RankFree.refusal_alike_iff hcap b₀ hC hL).symm

def V120_4 (ρ Δ D r : ℝ) : Prop := V120_4_fix ρ Δ D r

theorem V120_4_iff (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ} {m ρ Δ D r : ℝ}
    (hC : ∀ a, ex C wC a = m) (hL : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    V120_4 ρ Δ D r ↔ PrefersH C cap wL wC := V120_4_fix_iff hcap b₀ hC hL

theorem V120_4_gap (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ} {m ρ Δ D r : ℝ}
    (hC : ∀ a, ex C wC a = m) (hL : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    ¬ PrefersH C cap wL wC ↔ ρ * Δ + r < ρ * D := by
  rw [← V120_4_fix_iff hcap b₀ hC hL]
  exact not_le

end V120

end Clauses
end Lex
