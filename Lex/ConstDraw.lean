import Lex.Basic

namespace Lex
namespace ConstDraw

open Finset

noncomputable def count {n : ℕ} (x : Fin n → ℝ) (z : ℝ) : ℕ := (univ.filter fun i => x i ≤ z).card

structure EPSForm (n : ℕ) (G : ℕ → ℝ) : Prop where
  zero : G 0 = 0
  top : G n = 1
  mono : Monotone G

noncomputable def cdf {n : ℕ} (G : ℕ → ℝ) (x : Fin n → ℝ) (z : ℝ) : ℝ := G (count x z)

theorem no_mass_between {n : ℕ} (G : ℕ → ℝ) (x : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hnone : ∀ i, ¬ (a < x i ∧ x i ≤ b)) : cdf G x b - cdf G x a = 0 := by
  unfold cdf count
  have : (univ.filter fun i => x i ≤ b) = (univ.filter fun i => x i ≤ a) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hb; by_contra ha; push_neg at ha; exact hnone i ⟨ha, hb⟩
    · intro ha; linarith
  rw [this, sub_self]

theorem nobody_peak_no_chance {n : ℕ} (G : ℕ → ℝ) (x : Fin n → ℝ) {a b m : ℝ} (ham : a < m) (hmb : m ≤ b)
    (hnone : ∀ i, ¬ (a < x i ∧ x i ≤ b)) : cdf G x b - cdf G x a = 0 ∧ a < m ∧ m ≤ b :=
  ⟨no_mass_between G x (ham.le.trans hmb) hnone, ham, hmb⟩

theorem reversal_half {G : ℕ → ℝ} (hsym : ∀ k ≤ 2, G k + G (2 - k) = 1) : G 1 = 1 / 2 := by
  have := hsym 1 (by norm_num)
  norm_num at this
  linarith

theorem endpoint_cdf {G : ℕ → ℝ} (hG : EPSForm 2 G) (hsym : ∀ k ≤ 2, G k + G (2 - k) = 1) {x : Fin 2 → ℝ}
    (hx : x 0 < x 1) (z : ℝ) :
    cdf G x z = if z < x 0 then 0 else if z < x 1 then 1 / 2 else 1 := by
  have h1 := reversal_half hsym
  unfold cdf count
  by_cases h0 : z < x 0
  · have : (univ.filter fun i : Fin 2 => x i ≤ z) = ∅ := by
      ext i; fin_cases i <;> simp <;> linarith
    rw [this, if_pos h0, card_empty, hG.zero]
  · rw [if_neg h0]
    push_neg at h0
    by_cases h1' : z < x 1
    · have : (univ.filter fun i : Fin 2 => x i ≤ z) = {0} := by
        ext i; fin_cases i <;> simp [h0] <;> linarith
      rw [this, if_pos h1', card_singleton, h1]
    · push_neg at h1'
      have : (univ.filter fun i : Fin 2 => x i ≤ z) = univ := by
        ext i; fin_cases i <;> simp [h0, h1']
      rw [this, if_neg (not_lt.2 h1'), card_univ, Fintype.card_fin, hG.top]

theorem endpoint_sp {U : ℝ → ℝ} {x₀ x₁ y : ℝ} (hpeak : ∀ z, U z ≤ U x₀) :
    (1 / 2) * U y + (1 / 2) * U x₁ ≤ (1 / 2) * U x₀ + (1 / 2) * U x₁ := by
  linarith [hpeak y]

noncomputable def med3 (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

theorem phantom_interior {x₀ x₁ m : ℝ} (h0 : x₀ < m) (h1 : m < x₁) : med3 x₀ x₁ m = m ∧ m ≠ x₀ ∧ m ≠ x₁ := by
  refine ⟨?_, h0.ne', h1.ne⟩
  unfold med3
  rw [min_eq_left (by linarith : x₀ ≤ x₁), max_eq_right (by linarith : x₀ ≤ x₁), min_eq_right h1.le,
    max_eq_right h0.le]

end ConstDraw
end Lex
