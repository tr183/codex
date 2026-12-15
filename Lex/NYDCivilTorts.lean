import Lex.RankFree

open Finset

namespace Lex
namespace NYDCivilTorts

open Classical

section Intent

variable (w e H β π m : ℝ)

def harmsI : Prop := π * H < m

def harmsC : Prop := π * H + (1 - β) * H < m

noncomputable def outI : ℝ × ℝ := if harmsI H π m then (w - H + β * H, e - π * H) else (w, e)

noncomputable def outC : ℝ × ℝ := if harmsC H β π m then (w, e - π * H - (1 - β) * H) else (w, e)

variable {w e H β π m}

theorem claim_deters_pareto (hH : 0 ≤ H) (hβ : β ≤ 1) (hπ : 0 ≤ π) (hI : harmsI H π m)
    (hC : ¬ harmsC H β π m) :
    (outI w e H β π m).1 ≤ (outC w e H β π m).1 ∧ (outI w e H β π m).2 ≤ (outC w e H β π m).2 := by
  unfold outI outC harmsI harmsC at *
  rw [if_pos hI, if_neg hC]
  have h1 : 0 ≤ (1 - β) * H := mul_nonneg (by linarith) hH
  have h2 : 0 ≤ π * H := mul_nonneg hπ hH
  constructor <;> dsimp only <;> nlinarith

theorem claim_state_prefers (hH : 0 ≤ H) (hβ : β ≤ 1) (hπ : 0 ≤ π) (hmeans : w ≤ e - π * H) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    φ (outI w e H β π m).1 + φ (outI w e H β π m).2 ≤ φ (outC w e H β π m).1 + φ (outC w e H β π m).2 := by
  have hr : 0 ≤ (1 - β) * H := mul_nonneg (by linarith) hH
  have hp : 0 ≤ π * H := mul_nonneg hπ hH
  unfold outI outC
  by_cases hC : harmsC H β π m
  · have hI : harmsI H π m := by unfold harmsC at hC; unfold harmsI; linarith
    rw [if_pos hI, if_pos hC]
    dsimp only
    refine RankFree.two_le hφ ?_ (by linarith)
    refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  · rw [if_neg hC]
    by_cases hI : harmsI H π m
    · rw [if_pos hI]
      dsimp only
      exact add_le_add (hφ.1 (by linarith)) (hφ.1 (by linarith))
    · rw [if_neg hI]

theorem claim_prefers {σ : Type*} (S : Finset σ) (q : σ → ℝ) (hq : ∀ s ∈ S, 0 ≤ q s) (mm : σ → ℝ) (hH : 0 ≤ H)
    (hβ : β ≤ 1) (hπ : 0 ≤ π) (hmeans : w ≤ e - π * H) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ s ∈ S, q s * (φ (outI w e H β π (mm s)).1 + φ (outI w e H β π (mm s)).2) ≤
      ∑ s ∈ S, q s * (φ (outC w e H β π (mm s)).1 + φ (outC w e H β π (mm s)).2) :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (claim_state_prefers hH hβ hπ hmeans hφ) (hq s hs)

end Intent

section DevRisk

variable (k a c h : ℝ)

def qty (P : ℝ) : ℝ := k * (a - P)

noncomputable def wel (P : ℝ) : ℝ := a * qty k a P - qty k a P ^ 2 / (2 * k) - (c + h) * qty k a P

variable {k}

theorem dwl (hk : 0 < k) (P : ℝ) : wel k a c h (c + h) - wel k a c h P = k / 2 * (P - c - h) ^ 2 := by
  unfold wel qty
  field_simp
  ring

noncomputable def totSL (k a c h ℓ : ℝ) : ℝ := wel k a c h (c + h * (1 + ℓ)) - h * ℓ * qty k a (c + h * (1 + ℓ))

noncomputable def totD (k a c h hh : ℝ) : ℝ := wel k a c h (c + hh)

theorem sl_minus_d (hk : 0 < k) (ℓ hh : ℝ) :
    totSL k a c h ℓ - totD k a c h hh =
      k / 2 * ((h - hh) ^ 2 - (h * ℓ) ^ 2) - h * ℓ * (k * (a - c - h * (1 + ℓ))) := by
  have h1 := dwl a c h hk (c + h * (1 + ℓ))
  have h2 := dwl a c h hk (c + hh)
  unfold totSL totD qty
  nlinarith [h1, h2]

theorem sl_ge_iff (hk : 0 < k) (ℓ hh : ℝ) :
    totD k a c h hh ≤ totSL k a c h ℓ ↔
      h * ℓ * (k * (a - c - h * (1 + ℓ))) ≤ k / 2 * ((h - hh) ^ 2 - (h * ℓ) ^ 2) := by
  have := sl_minus_d a c h hk ℓ hh
  constructor <;> intro H <;> linarith

theorem d_wins_of_known (hk : 0 < k) {ℓ : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) (hq : 0 < a - c - h * (1 + ℓ)) :
    totSL k a c h ℓ < totD k a c h h := by
  have := sl_minus_d a c h hk ℓ h
  have h1 : 0 < h * ℓ * (k * (a - c - h * (1 + ℓ))) := by positivity
  have h2 : 0 ≤ k / 2 * (h * ℓ) ^ 2 := by positivity
  nlinarith

end DevRisk

section Proxy

variable {σ : Type*} (S : Finset σ) (p : σ → ℝ)

noncomputable def val (φ : ℝ → ℝ) (x : σ → ℝ) : ℝ := ∑ s ∈ S, p s * φ (- x s)

def VSup1 (sN sT : σ → ℝ) : Prop :=
  (∀ φ, Chooser φ → val S p φ sT ≤ val S p φ sN) ∧ ∃ φ, Chooser φ ∧ val S p φ sT < val S p φ sN

def BestInterest (sN sT : σ → ℝ) : Prop := ∃ φ, Chooser φ ∧ val S p φ sN < val S p φ sT

variable {S p}

theorem proxy_never_excuses {sN sT : σ → ℝ} (h : VSup1 S p sN sT) : ¬ BestInterest S p sN sT := by
  rintro ⟨φ, hφ, hlt⟩
  exact absurd (h.1 φ hφ) (not_le.2 hlt)

theorem passes_of_split {sN sT : σ → ℝ} (h : BestInterest S p sN sT) : ¬ VSup1 S p sN sT :=
  fun hv => proxy_never_excuses hv h

theorem painless_vsup (hp : ∀ s ∈ S, 0 < p s) {sN sT : σ → ℝ} (hN : ∀ s, sN s = 0) (hT : ∀ s ∈ S, 0 ≤ sT s)
    (h0 : ∃ s ∈ S, 0 < sT s) : VSup1 S p sN sT := by
  refine ⟨fun φ hφ => Finset.sum_le_sum fun s hs => ?_, id, chooser_id, ?_⟩
  · refine mul_le_mul_of_nonneg_left (hφ.1 ?_) (hp s hs).le
    rw [hN s]; linarith [hT s hs]
  · unfold val
    obtain ⟨s₀, hs₀, hpos⟩ := h0
    refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s₀, hs₀, ?_⟩
    · simp only [id, hN s, neg_zero, mul_zero]
      nlinarith [hp s hs, hT s hs]
    · simp only [id, hN s₀, neg_zero, mul_zero]
      nlinarith [hp s₀ hs₀]

end Proxy

section Spendthrift

theorem care_lowers {φ : ℝ → ℝ} (hφ : Monotone φ) {h p₀ p₁ : ℝ} (hh : 0 ≤ h) (hp : p₁ ≤ p₀) :
    (1 - p₀) * φ 0 + p₀ * φ (-h) ≤ (1 - p₁) * φ 0 + p₁ * φ (-h) := by
  have : φ (-h) ≤ φ 0 := hφ (by linarith)
  nlinarith

theorem care_lowers_strict {h p₀ p₁ : ℝ} (hh : 0 < h) (hp : p₁ < p₀) :
    (1 - p₀) * 0 + p₀ * (-h) < (1 - p₁) * 0 + p₁ * (-h) := by
  nlinarith

theorem tax_every_iff {b t x lam : ℝ} (hx : 0 < x) (hlam : 1 ≤ lam) :
    (∀ φ, Chooser φ → φ b + φ (t - lam * x) ≤ φ (b - x) + φ t) ↔ t - lam * x ≤ b - x := by
  rw [RankFree.two_iff]
  have hlx : 0 ≤ lam * x := by positivity
  constructor
  · rintro ⟨hmin, -⟩
    by_contra hn
    have hn := not_le.1 hn
    have h1 : b - x < min b (t - lam * x) := lt_min (by linarith) hn
    have h2 : min (b - x) t ≤ b - x := min_le_left _ _
    linarith
  · intro h
    refine ⟨(min_le_right _ _).trans (le_min h (by linarith)), ?_⟩
    nlinarith

theorem tax_util {b t x lam : ℝ} (hx : 0 ≤ x) (hlam : 1 ≤ lam) : b + (t - lam * x) ≤ (b - x) + t := by
  nlinarith

end Spendthrift

end NYDCivilTorts
end Lex
