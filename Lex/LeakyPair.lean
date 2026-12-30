import Lex.OneGainsOneLoses

namespace Lex.LeakyPair

open Contract

variable {g₁ g₂ w q₁ q₂ δ ρ ρ₁ ρ₂ : ℝ}

def worth (φ : ℝ → ℝ) (g w q : ℝ) : ℝ := (1 - q) * φ g + q * φ w

theorem leaky_iff (h1 : w < g₁) (h2 : w < g₂) (hq₂ : q₂ ≤ 1) :
    (∀ φ, Chooser φ → worth φ g₂ w q₂ ≤ worth φ g₁ w q₁) ↔ q₁ ≤ q₂ ∧ (1 - q₂) * (g₂ - w) ≤ (1 - q₁) * (g₁ - w) := by
  unfold worth
  constructor
  · intro h
    refine ⟨?_, by have := h id chooser_id; simp only [id] at this; linarith⟩
    have h3 := h _ (chooser_min (min g₁ g₂))
    rw [min_eq_right (min_le_right g₁ g₂), min_eq_right (min_le_left g₁ g₂), min_eq_left (le_min h1.le h2.le)] at h3
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) (sub_pos.2 (lt_min h1 h2))]
  · rintro ⟨hq, hm⟩ φ hφ
    have hA : 0 ≤ φ g₁ - φ w := sub_nonneg.2 (hφ.1 h1.le)
    have key : (1 - q₂) * (φ g₂ - φ w) ≤ (1 - q₁) * (φ g₁ - φ w) := by
      rcases le_total g₂ g₁ with h3 | h3
      · have : φ g₂ - φ w ≤ φ g₁ - φ w := sub_le_sub_right (hφ.1 h3) _
        exact (mul_le_mul_of_nonneg_left this (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) hA)
      · have h4 := OneGainsOneLoses.steeper_below hφ (a := w) (u := g₁ - w) (b := w) (c := g₂) (by linarith) le_rfl h2 (by linarith)
        rw [show w + (g₁ - w) = g₁ by ring, div_le_div_iff₀ (by linarith) (by linarith)] at h4
        refine le_of_mul_le_mul_right ?_ (sub_pos.2 h1)
        calc (1 - q₂) * (φ g₂ - φ w) * (g₁ - w) = (1 - q₂) * ((φ g₂ - φ w) * (g₁ - w)) := by ring
          _ ≤ (1 - q₂) * ((φ g₁ - φ w) * (g₂ - w)) := mul_le_mul_of_nonneg_left h4 (by linarith)
          _ = (1 - q₂) * (g₂ - w) * (φ g₁ - φ w) := by ring
          _ ≤ (1 - q₁) * (g₁ - w) * (φ g₁ - φ w) := mul_le_mul_of_nonneg_right hm hA
          _ = _ := by ring
    linarith

theorem split (h1 : w < g₁) (h2 : w < g₂) (hq : q₁ < q₂) (hm : (1 - q₁) * (g₁ - w) < (1 - q₂) * (g₂ - w)) :
    (∃ φ, Chooser φ ∧ worth φ g₂ w q₂ < worth φ g₁ w q₁) ∧ worth id g₁ w q₁ < worth id g₂ w q₂ := by
  refine ⟨⟨_, chooser_min (min g₁ g₂), ?_⟩, by simp only [worth, id]; linarith⟩
  unfold worth
  beta_reduce
  rw [min_eq_right (min_le_right g₁ g₂), min_eq_right (min_le_left g₁ g₂), min_eq_left (le_min h1.le h2.le)]
  nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 (lt_min h1 h2))]

noncomputable def share (δ ρ : ℝ) : ℝ := ρ / (ρ + δ - ρ * δ)

theorem denom_pos (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) : 0 < ρ + δ - ρ * δ := by nlinarith

theorem one_sub_share (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) : 1 - share δ ρ = δ * (1 - ρ) / (ρ + δ - ρ * δ) := by
  have := (denom_pos hδ hδ1 hρ).ne'
  unfold share; field_simp; ring

theorem share_le_one (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : share δ ρ ≤ 1 := by
  have := one_sub_share hδ hδ1 hρ
  have := div_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hρ1)) (denom_pos hδ hδ1 hρ).le
  linarith

theorem share_le_iff (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : 0 ≤ ρ₁) (h2 : 0 ≤ ρ₂) : share δ ρ₁ ≤ share δ ρ₂ ↔ ρ₁ ≤ ρ₂ := by
  unfold share
  rw [div_le_div_iff₀ (denom_pos hδ hδ1 h1) (denom_pos hδ hδ1 h2)]
  constructor
  · intro h; by_contra hc; nlinarith [mul_pos hδ (sub_pos.2 (not_le.1 hc))]
  · intro h; nlinarith [mul_nonneg hδ.le (sub_nonneg.2 h)]

theorem hasSum_exposed (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    HasSum (fun n : ℕ => (1 - δ) ^ n) δ⁻¹ ∧ HasSum (fun n : ℕ => (1 - δ) ^ n * (1 - (1 - ρ) ^ (n + 1))) (δ⁻¹ * share δ ρ) := by
  have h1 : HasSum (fun n : ℕ => (1 - δ) ^ n) δ⁻¹ := by
    have := hasSum_geometric_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this
  refine ⟨h1, ?_⟩
  have hr : (1 - δ) * (1 - ρ) < 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hδ1) hρ]
  have h2 := (hasSum_geometric_of_lt_one (mul_nonneg (sub_nonneg.2 hδ1) (sub_nonneg.2 hρ1)) hr).mul_left (1 - ρ)
  have h3 := h1.sub h2
  have hd := (denom_pos hδ hδ1 hρ).ne'
  convert h3 using 1
  · funext n; rw [mul_pow]; ring
  · rw [show 1 - (1 - δ) * (1 - ρ) = ρ + δ - ρ * δ by ring]
    unfold share
    obtain ⟨D, hD⟩ : ∃ D, D = ρ + δ - ρ * δ := ⟨_, rfl⟩
    rw [← hD] at hd ⊢
    field_simp
    rw [hD]; ring

noncomputable def overAll (φ : ℝ → ℝ) (g w δ ρ : ℝ) : ℝ := ∑' n : ℕ, (1 - δ) ^ n * worth φ g w (1 - (1 - ρ) ^ (n + 1))

theorem overAll_eq (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (φ : ℝ → ℝ) (g w : ℝ) : overAll φ g w δ ρ = δ⁻¹ * worth φ g w (share δ ρ) := by
  obtain ⟨h1, h2⟩ := hasSum_exposed hδ hδ1 hρ hρ1
  refine HasSum.tsum_eq ?_
  convert (h1.mul_right (φ g)).add (h2.mul_right (φ w - φ g)) using 1
  · funext n; unfold worth; ring
  · unfold worth; ring

theorem over_generations_iff (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : w < g₁) (h2 : w < g₂) (ha : 0 ≤ ρ₁) (ha1 : ρ₁ ≤ 1) (hb : 0 ≤ ρ₂) (hb1 : ρ₂ ≤ 1) :
    (∀ φ, Chooser φ → overAll φ g₂ w δ ρ₂ ≤ overAll φ g₁ w δ ρ₁) ↔
      ρ₁ ≤ ρ₂ ∧ δ * (1 - ρ₂) * (g₂ - w) * (ρ₁ + δ - ρ₁ * δ) ≤ δ * (1 - ρ₁) * (g₁ - w) * (ρ₂ + δ - ρ₂ * δ) := by
  have e : (∀ φ, Chooser φ → overAll φ g₂ w δ ρ₂ ≤ overAll φ g₁ w δ ρ₁) ↔ ∀ φ, Chooser φ → worth φ g₂ w (share δ ρ₂) ≤ worth φ g₁ w (share δ ρ₁) :=
    forall₂_congr fun φ _ => by rw [overAll_eq hδ hδ1 hb hb1, overAll_eq hδ hδ1 ha ha1]; exact mul_le_mul_iff_right₀ (inv_pos.2 hδ)
  rw [e, leaky_iff h1 h2 (share_le_one hδ hδ1 hb hb1), share_le_iff hδ hδ1 ha hb, one_sub_share hδ hδ1 ha, one_sub_share hδ hδ1 hb, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (denom_pos hδ hδ1 hb) (denom_pos hδ hδ1 ha)]

theorem no_slip_iff (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : w < g₁) (h2 : w < g₂) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ φ, Chooser φ → overAll φ g₂ w δ ρ ≤ overAll φ g₁ w δ 0) ↔ δ * (1 - ρ) * (g₂ - w) ≤ (g₁ - w) * (ρ + δ - ρ * δ) := by
  rw [over_generations_iff hδ hδ1 h1 h2 le_rfl zero_le_one hρ hρ1, and_iff_right hρ, show 0 + δ - 0 * δ = δ by ring, show δ * (1 - 0) * (g₁ - w) * (ρ + δ - ρ * δ) = (g₁ - w) * (ρ + δ - ρ * δ) * δ by ring]
  exact mul_le_mul_iff_left₀ hδ

theorem slips_harder (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : w < g₁) (ha : 0 ≤ ρ₁) (ha1 : ρ₁ ≤ 1) (h : ∀ φ, Chooser φ → overAll φ g₂ w δ ρ₂ ≤ overAll φ g₁ w δ ρ₁) :
    ∀ φ, Chooser φ → overAll φ g₂ w δ ρ₂ ≤ overAll φ g₁ w δ 0 := fun φ hφ =>
  (h φ hφ).trans <| ((no_slip_iff hδ hδ1 h1 h1 ha ha1).2 (by nlinarith [sub_pos.2 h1, mul_nonneg ha (sub_pos.2 h1).le]) φ hφ)

theorem prohibition_iff {u V H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hV : V < H) (hV0 : 0 ≤ V) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ φ, Chooser φ → overAll φ u (u - H) δ ρ ≤ overAll φ (u - V) (u - H) δ 0) ↔ V ≤ share δ ρ * H := by
  rw [no_slip_iff hδ hδ1 (by linarith) (by linarith) hρ hρ1]
  unfold share
  rw [div_mul_eq_mul_div, le_div_iff₀ (denom_pos hδ hδ1 hρ)]
  constructor <;> intro h <;> nlinarith

example : share (1 / 40) (1 / 40) = 40 / 79 := by norm_num [share]

end Lex.LeakyPair
