import Lex.Accountability

namespace Lex.PartialResponse

open Accountability

noncomputable def loss (p μ X V a b ρ : ℝ) : ℝ := (1 - p) * resp 1 X (a * V) ρ + p * resp (1 + μ) X (b * V) ρ

variable {p μ X V a b ρ : ℝ}

theorem best {m t r₀ r₁ : ℝ} (hm : 0 < m) (htX : t ≤ X) :
    m * t + (if t ≤ ρ then r₁ else r₀) * V ≤
      m * resp m X ((r₁ - r₀) * V) ρ + (if resp m X ((r₁ - r₀) * V) ρ ≤ ρ then r₁ else r₀) * V := by
  have h := resp_best (V := (r₁ - r₀) * V) (ρ := ρ) hm htX
  have e : ∀ q : Prop, ∀ _ : Decidable q, (if q then r₁ else r₀) * V = (if q then (r₁ - r₀) * V else 0) + r₀ * V := fun q _ => by
    split_ifs <;> ring
  rw [e, e]
  linarith

theorem loss_eq (hμ : 0 ≤ μ) (τ : ℝ) :
    loss p μ X V a b (X - τ) = X - ((1 - p) * (if τ ≤ a * V then τ else 0) + p * (if τ ≤ b * V / (1 + μ) then τ else 0)) := by
  have h1 : 0 < 1 + μ := by linarith
  unfold loss resp
  rw [one_mul, sub_sub_cancel]
  have : (1 + μ) * τ ≤ b * V ↔ τ ≤ b * V / (1 + μ) := by rw [le_div_iff₀ h1, mul_comm]
  simp only [this]
  split_ifs <;> ring

theorem loss_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ : 0 ≤ μ) (hg : 0 ≤ a * V) (hl : 0 ≤ b * V) :
    X - max (min (a * V) (b * V / (1 + μ))) (max ((1 - p) * (a * V)) (p * (b * V / (1 + μ)))) ≤ loss p μ X V a b ρ := by
  have h1 : 0 < 1 + μ := by linarith
  have hl' : 0 ≤ b * V / (1 + μ) := div_nonneg hl h1.le
  have e := loss_eq (p := p) (X := X) (V := V) (a := a) (b := b) hμ (X - ρ)
  rw [sub_sub_cancel] at e
  rw [e]
  generalize b * V / (1 + μ) = l at hl' ⊢
  generalize a * V = g at hg ⊢
  have m1 := le_max_left (min g l) (max ((1 - p) * g) (p * l))
  have m2 := (le_max_left ((1 - p) * g) (p * l)).trans (le_max_right (min g l) _)
  have m3 := (le_max_right ((1 - p) * g) (p * l)).trans (le_max_right (min g l) _)
  have m0 : 0 ≤ (1 - p) * g := mul_nonneg (by linarith) hg
  split_ifs with h2 h3 h3
  · have := le_min h2 h3
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hp1)]
  · nlinarith [mul_le_mul_of_nonneg_left h3 hp0]
  · linarith

theorem one_of_two (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ : 0 ≤ μ) (hg : 0 ≤ a * V) (hl : 0 ≤ b * V) :
    min (loss p μ X V a b (X - a * V)) (loss p μ X V a b (X - b * V / (1 + μ))) =
      X - max (min (a * V) (b * V / (1 + μ))) (max ((1 - p) * (a * V)) (p * (b * V / (1 + μ)))) := by
  refine le_antisymm ?_ (le_min (loss_ge hp0 hp1 hμ hg hl) (loss_ge hp0 hp1 hμ hg hl))
  have hl' : 0 ≤ b * V / (1 + μ) := div_nonneg hl (by linarith)
  rw [loss_eq hμ, loss_eq hμ]
  generalize b * V / (1 + μ) = l at hl' ⊢
  generalize a * V = g at hg ⊢
  rw [ite_eq_left le_rfl, ite_eq_left le_rfl, le_sub_comm]
  have n1 := mul_nonneg hp0 hg
  have n2 := mul_nonneg hp0 hl'
  have n3 := mul_nonneg (sub_nonneg.2 hp1) hg
  have n4 := mul_nonneg (sub_nonneg.2 hp1) hl'
  rcases le_total g l with h | h
  · rw [min_eq_left h, ite_eq_left h]
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [min_le_left (X - ((1 - p) * g + p * g)) (X - ((1 - p) * (if l ≤ g then l else 0) + p * l))]
    · linarith [min_le_left (X - ((1 - p) * g + p * g)) (X - ((1 - p) * (if l ≤ g then l else 0) + p * l))]
    · have h5 := min_le_right (X - ((1 - p) * g + p * g)) (X - ((1 - p) * (if l ≤ g then l else 0) + p * l))
      have h6 : 0 ≤ (1 - p) * (if l ≤ g then l else 0) := mul_nonneg (by linarith) (by split_ifs <;> linarith)
      linarith
  · rw [min_eq_right h, ite_eq_left h]
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [min_le_right (X - ((1 - p) * g + p * (if g ≤ l then g else 0))) (X - ((1 - p) * l + p * l))]
    · have h5 := min_le_left (X - ((1 - p) * g + p * (if g ≤ l then g else 0))) (X - ((1 - p) * l + p * l))
      have h6 : 0 ≤ p * (if g ≤ l then g else 0) := mul_nonneg hp0 (by split_ifs <;> linarith)
      linarith
    · linarith [min_le_right (X - ((1 - p) * g + p * (if g ≤ l then g else 0))) (X - ((1 - p) * l + p * l))]

theorem same_response {Δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ : 0 < μ) (hV : 0 < V) (hΔ : 0 < Δ) :
    loss p μ X V Δ Δ (X - Δ * V) = X - (1 - p) * (Δ * V) ∧ loss p μ X V Δ Δ (X - Δ * V / (1 + μ)) = X - Δ * V / (1 + μ) ∧
      (∀ ρ, min (X - (1 - p) * (Δ * V)) (X - Δ * V / (1 + μ)) ≤ loss p μ X V Δ Δ ρ) ∧
        (X - Δ * V / (1 + μ) ≤ X - (1 - p) * (Δ * V) ↔ μ ≤ p * (1 + μ)) := by
  have h := mul_pos hΔ hV
  have e1 : loss p μ X V Δ Δ (X - Δ * V) = X - (1 - p) * (Δ * V) := loss_strict hμ h
  have e2 : loss p μ X V Δ Δ (X - Δ * V / (1 + μ)) = X - Δ * V / (1 + μ) := loss_lenient hμ.le h.le
  refine ⟨e1, e2, fun ρ => ?_, lenient_iff hμ.le h⟩
  rw [← e1, ← e2, one_of_two hp0 hp1 hμ.le h.le h.le]
  exact loss_ge hp0 hp1 hμ.le h.le h.le

theorem whole_worth {Δ : ℝ} (hμ : 0 ≤ μ) (hV : 0 < V) (hΔ : Δ < 1) :
    loss p μ X V Δ Δ (X - V) = X ∧
      loss p μ X V Δ Δ (X - V / (1 + μ)) = X - (1 - p) * (if V / (1 + μ) ≤ Δ * V then V / (1 + μ) else 0) := by
  have h1 : 0 < 1 + μ := by linarith
  have h2 : Δ * V < V := by nlinarith
  have h3 : Δ * V / (1 + μ) < V / (1 + μ) := div_lt_div_of_pos_right h2 h1
  have h4 : V / (1 + μ) ≤ V := div_le_self hV.le (by linarith)
  constructor
  · rw [loss_eq hμ, ite_eq_right (not_le.2 h2), ite_eq_right (not_le.2 (h3.trans_le h4))]; ring
  · rw [loss_eq hμ, ite_eq_right (not_le.2 h3)]; ring

theorem example_half : loss (1 / 4) 1 10 4 (1 / 2) (1 / 2) (10 - 2) = 17 / 2 ∧ loss (1 / 4) 1 10 4 (1 / 2) (1 / 2) (10 - 1) = 9 ∧ loss (1 / 4) 1 10 4 (1 / 2) (1 / 2) (10 - 4) = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [loss_eq (by norm_num)] <;> norm_num

end Lex.PartialResponse
