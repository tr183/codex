import Lex.LambdaRatiosIII
import Lex.TaxBases

open Finset

namespace Lex
namespace Clauses

section X8

open LambdaRatiosIII

noncomputable def X8rho (β θ lam : ℝ) : ℝ := (lam - 1) / (β * θ)

noncomputable def X8vlo (β θ lam : ℝ) : ℝ :=
  (X8rho β θ lam * β ^ 2 + lam * (X8rho β θ lam * β - 1)) / (2 * X8rho β θ lam * β + 1 + 2 * lam * X8rho β θ lam)

noncomputable def X8vhi (β θ lam : ℝ) : ℝ :=
  (X8rho β θ lam * β - 1 + lam * X8rho β θ lam * β ^ 2) / (2 * X8rho β θ lam + lam * (2 * X8rho β θ lam * β + 1))

def X8_2a (β θ lam τ : ℝ) : Prop := X8vlo β θ lam ≤ β * θ * τ ∧ β * θ * τ ≤ X8vhi β θ lam

theorem X8rho_nonneg {β θ lam : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) : 0 ≤ X8rho β θ lam :=
  div_nonneg (by linarith) (mul_pos hβ hθ).le

theorem X8_band_ordered {β ρ lam : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hlam : 1 ≤ lam) :
    (ρ * β ^ 2 + lam * (ρ * β - 1)) / (2 * ρ * β + 1 + 2 * lam * ρ) ≤
      (ρ * β - 1 + lam * ρ * β ^ 2) / (2 * ρ + lam * (2 * ρ * β + 1)) := by
  have h1 : 0 < 2 * ρ * β + 1 + 2 * lam * ρ := by positivity
  have h2 : 0 < 2 * ρ + lam * (2 * ρ * β + 1) := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have key : 0 ≤ (lam - 1) * (lam + 1) * (β * ρ + 1) := by
    have := mul_nonneg (sub_nonneg.2 hlam) (by linarith : (0 : ℝ) ≤ lam + 1)
    exact mul_nonneg this (by positivity)
  nlinarith [key]

theorem X8_bandF_iff {β θ lam v : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) :
    BandF β (X8rho β θ lam) lam v ↔ X8vlo β θ lam ≤ v ∧ v ≤ X8vhi β θ lam :=
  bandF_iff (X8rho_nonneg hβ hθ hlam) hβ.le (by linarith)

theorem X8_mul_div {β θ v : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : β * θ * (v / (β * θ)) = v := by
  field_simp

theorem X8_2a_iff {A k β θ lam τ : ℝ} (hk : 0 < k) (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) :
    X8_2a β θ lam τ ↔ ∀ τ', ¬ BeatsF A k β (X8rho β θ lam) lam (β * θ * τ) (β * θ * τ') := by
  have hρ := X8rho_nonneg hβ hθ hlam
  constructor
  · intro h τ'
    exact bandF_exact hk (by linarith) hρ hβ.le ((X8_bandF_iff hβ hθ hlam).2 h) _
  · intro h
    by_contra hn
    rw [X8_2a, ← X8_bandF_iff hβ hθ hlam] at hn
    unfold BandF at hn
    rcases not_and_or.1 hn with h1 | h1
    · obtain ⟨v', hv'⟩ := belowF_beaten (A := A) hk (by linarith) hρ hβ.le (lt_of_not_ge h1)
      exact h (v' / (β * θ)) (by rw [X8_mul_div hβ hθ]; exact hv')
    · obtain ⟨v', hv'⟩ := aboveF_beaten (A := A) hk (by linarith) hρ hβ.le (lt_of_not_ge h1)
      exact h (v' / (β * θ)) (by rw [X8_mul_div hβ hθ]; exact hv')

def X8_2a_sub (β θ lam : ℝ) : Prop := (lam - 1) * (1 + lam * β) < θ

theorem X8_2a_sub_iff {β θ lam : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) :
    X8_2a_sub β θ lam ↔ ∀ τ, X8_2a β θ lam τ → τ < 0 := by
  have hbt : 0 < β * θ := mul_pos hβ hθ
  have hs := bandF_subsidy_iff hβ hθ hlam (ρ := X8rho β θ lam) rfl
  constructor
  · intro h τ hτ
    have h1 : X8vhi β θ lam < 0 := hs.2 h
    have : β * θ * τ < 0 := lt_of_le_of_lt hτ.2 h1
    by_contra hc; push Not at hc
    exact absurd this (not_lt.2 (mul_nonneg hbt.le hc))
  · intro h
    by_contra hc
    have h1 : 0 ≤ X8vhi β θ lam := not_lt.1 fun h' => hc (hs.1 h')
    have hin : X8_2a β θ lam (X8vhi β θ lam / (β * θ)) := by
      rw [X8_2a, X8_mul_div hβ hθ]
      exact ⟨X8_band_ordered hβ.le (X8rho_nonneg hβ hθ hlam) hlam, le_rfl⟩
    have := h _ hin
    exact absurd this (not_lt.2 (div_nonneg h1 hbt.le))

def X8_2a_tax (β θ lam : ℝ) : Prop := lam * θ < (lam - 1) * (β + lam)

theorem X8_2a_tax_iff {β θ lam : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) :
    X8_2a_tax β θ lam ↔ ∀ τ, X8_2a β θ lam τ → 0 < τ := by
  have hbt : 0 < β * θ := mul_pos hβ hθ
  have hs := bandF_tax_iff hβ hθ hlam (ρ := X8rho β θ lam) rfl
  constructor
  · intro h τ hτ
    have h1 : 0 < X8vlo β θ lam := hs.2 h
    have : 0 < β * θ * τ := lt_of_lt_of_le h1 hτ.1
    by_contra hc; push Not at hc
    exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hbt.le hc))
  · intro h
    by_contra hc
    have h1 : X8vlo β θ lam ≤ 0 := not_lt.1 fun h' => hc (hs.1 h')
    have hin : X8_2a β θ lam (X8vlo β θ lam / (β * θ)) := by
      rw [X8_2a, X8_mul_div hβ hθ]
      exact ⟨le_rfl, X8_band_ordered hβ.le (X8rho_nonneg hβ hθ hlam) hlam⟩
    have := h _ hin
    exact absurd this (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h1 hbt.le))

def X8_2a_zero (β θ lam : ℝ) : Prop := ¬ X8_2a_sub β θ lam ∧ ¬ X8_2a_tax β θ lam

theorem X8_2a_zero_iff {β θ lam : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hlam : 1 ≤ lam) :
    X8_2a_zero β θ lam ↔ X8_2a β θ lam 0 := by
  have hz := zero_in_bandF_iff (lam := lam) hβ hθ
  have hb := X8_bandF_iff (v := 0) hβ hθ hlam
  rw [X8_2a, mul_zero, ← hb]
  unfold X8rho at *
  rw [hz, X8_2a_zero, X8_2a_sub, X8_2a_tax]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨not_lt.1 h2, not_lt.1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨not_lt.2 h2, not_lt.2 h1⟩

def X8_2a_pt (β τ : ℝ) : Prop := τ = -1 / β

def X8_2a_pt_fix (β θ τ : ℝ) : Prop := τ = -1 / (θ * β)

theorem X8_2a_pt_fix_iff {β θ τ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : X8_2a_pt_fix β θ τ ↔ X8_2a β θ 1 τ := by
  have hρ : X8rho β θ 1 = 0 := by simp [X8rho]
  have hbt : 0 < β * θ := mul_pos hβ hθ
  rw [X8_2a, X8vlo, X8vhi, hρ, X8_2a_pt_fix]
  norm_num
  constructor
  · intro h; rw [h]; field_simp; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have : β * θ * τ = -1 := le_antisymm h2 h1
    field_simp
    linarith

theorem X8_2a_pt_gap {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    (∀ τ, X8_2a_pt β τ ↔ X8_2a β θ 1 τ) ↔ θ = 1 := by
  constructor
  · intro h
    have h1 := (h (-1 / β)).1 rfl
    have h2 := (X8_2a_pt_fix_iff hβ hθ).2 h1
    unfold X8_2a_pt_fix at h2
    field_simp at h2
    nlinarith
  · rintro rfl τ
    rw [← X8_2a_pt_fix_iff hβ hθ, X8_2a_pt, X8_2a_pt_fix, one_mul]

end X8

section X8_6

def X8_6a (τ : ℝ) (G : ℕ) (t : ℝ) : Prop := t = 1 - (1 - τ) ^ (1 / (G : ℝ))

theorem X8_6a_iff {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) (t : ℝ) :
    X8_6a τ G t ↔ (1 - t) ^ G = 1 - τ ∧ 0 ≤ t ∧ t < 1 := by
  constructor
  · intro h
    have : t = Lineages.annualRate τ G := h
    rw [this]
    exact Lineages.annualRate_equiv hτ0 hτ1 hG
  · rintro ⟨h1, h2, h3⟩
    have hx : 0 ≤ 1 - t := by linarith
    have := Real.pow_rpow_inv_natCast hx hG.ne'
    rw [h1] at this
    unfold X8_6a
    rw [one_div, this]
    ring

end X8_6

section X14

def X14_4 (μ t c v : ℝ) : Prop := ¬ v < c / (μ * t)

noncomputable instance (μ t c v : ℝ) : Decidable (X14_4 μ t c v) := by unfold X14_4; infer_instance

theorem X14_4_iff {μ t c v : ℝ} (hμt : 0 < μ * t) : X14_4 μ t c v ↔ 0 ≤ μ * t * v - c := by
  rw [X14_4, not_lt]
  exact (TaxBases.threshold_form hμt).symm

theorem X14_4_optimal {ι : Type*} {μ t c : ℝ} (hμt : 0 < μ * t) (v : ι → ℝ) (S U : Finset ι) (hS : S ⊆ U) :
    ∑ i ∈ S, (μ * t * v i - c) ≤ ∑ i ∈ U.filter (fun i => X14_4 μ t c (v i)), (μ * t * v i - c) := by
  have e : U.filter (fun i => X14_4 μ t c (v i)) = U.filter (fun i => 0 ≤ μ * t * v i - c) :=
    Finset.filter_congr fun i _ => X14_4_iff hμt
  rw [e]
  exact TaxBases.threshold_optimal S U hS (fun i => μ * t * v i - c)

end X14

end Clauses
end Lex
