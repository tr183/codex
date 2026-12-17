import Lex.IPII
import Lex.CivilExactConditions
import Lex.CostlyTransfers
import Lex.CorporationsIII

open Finset

namespace Lex
namespace CleanLifts

section Band

theorem empty_band_cases {v₁ v₂ c₁ c₂ : ℝ} (hempty : ¬ ∃ ρ, 0 ≤ ρ ∧ IPII.BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ)) :
    v₂ < c₂ ∨ (c₂ ≤ v₂ ∧ v₁ + (v₂ - c₂) < c₁) := by
  rw [CivilExactConditions.band_nonneg_iff] at hempty
  by_cases h2 : c₂ ≤ v₂
  · right
    refine ⟨h2, ?_⟩
    by_contra h
    exact hempty ⟨by linarith, h2⟩
  · left
    linarith

theorem licence_idle_ex_ante {v₁ v₂ c₁ c₂ ρ : ℝ} (hcase : v₁ + (v₂ - c₂) < c₁) (hρ : ρ ≤ v₂ - c₂) : v₁ + ρ < c₁ := by
  linarith

theorem licence_gain_ex_post {v₂ c₂ ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ v₂ - c₂) : c₂ ≤ v₂ - ρ ∧ 0 ≤ v₂ - c₂ :=
  ⟨by linarith, by linarith⟩

end Band

section Fee

theorem fee_collect_iff (w : IP.Work) (δ g a : ℝ) :
    (w.withException δ g).surplus (w.withException δ g).least ≤ (IP.licensed w δ g δ).surplus w.least - a ↔
      a ≤ (IP.licensed w δ g δ).surplus w.least - (w.withException δ g).surplus (w.withException δ g).least := by
  constructor <;> intro h <;> linarith

theorem waive_of_costly (w : IP.Work) (δ g a : ℝ)
    (ha : (IP.licensed w δ g δ).surplus w.least - (w.withException δ g).surplus (w.withException δ g).least < a) :
    (IP.licensed w δ g δ).surplus w.least - a < (w.withException δ g).surplus (w.withException δ g).least := by
  linarith

end Fee

section Votes

variable {κ : Type*}

theorem netInterest_total_ge (P : Finset κ) (Δ : κ → ℝ) (d : κ → Prop) [DecidablePred d] :
    ∑ p ∈ P.filter d, Δ p ≤ ∑ p ∈ P.filter (fun p => 0 < Δ p), Δ p := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hd : d p <;> by_cases hΔ : 0 < Δ p <;> simp only [hd, hΔ, ite_true, ite_false] <;> linarith

theorem netInterest_total_gt (P : Finset κ) (Δ : κ → ℝ) (d : κ → Prop) [DecidablePred d] {p₀ : κ} (hp₀ : p₀ ∈ P)
    (herr : (d p₀ ∧ Δ p₀ < 0) ∨ (¬ d p₀ ∧ 0 < Δ p₀)) :
    ∑ p ∈ P.filter d, Δ p < ∑ p ∈ P.filter (fun p => 0 < Δ p), Δ p := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, hp₀, ?_⟩
  · by_cases hd : d p <;> by_cases hΔ : 0 < Δ p <;> simp only [hd, hΔ, ite_true, ite_false] <;> linarith
  · rcases herr with ⟨hd, hneg⟩ | ⟨hd, hpos⟩
    · have : ¬ 0 < Δ p₀ := by linarith
      simp only [hd, this, ite_true, ite_false]
      linarith
    · simp only [hd, hpos, ite_true, ite_false]

theorem netInterest_adopts_iff {J : Finset κ} (hJ : J.Nonempty) {x θ : κ → ℝ} (hx : ∀ i ∈ J, 0 < x i)
    (hθ : ∀ i ∈ J, 0 < θ i) {q Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ :=
  Corporations.disinterested_adopts_iff hJ hx hθ hq0 hq1

end Votes

section Union

theorem limited_induces_iff {q R k : ℝ} (hq0 : 0 ≤ q) (hR : 0 ≤ R) :
    ((k ≤ (1 - q) * R ∧ k ≤ R) ∨ (¬ k ≤ (1 - q) * R ∧ k ≤ (1 - q) * R)) ↔ k ≤ (1 - q) * R := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact h
    · exact absurd h2 h1
  · intro h
    exact Or.inl ⟨h, by nlinarith⟩

theorem full_overinvests {q R k : ℝ} (hover : (1 - q) * R < k) : (1 - q) * R - k < 0 := by linarith

theorem limited_total_ge {κ : Type*} (P : Finset κ) (worth : κ → ℝ) (d : κ → Prop) [DecidablePred d] :
    ∑ p ∈ P.filter d, worth p ≤ ∑ p ∈ P.filter (fun p => 0 < worth p), worth p :=
  netInterest_total_ge P worth d

end Union

section Destination

theorem destination_unit_neutral {pA pB τ : ℝ} : pA + τ ≤ pB + τ ↔ pA ≤ pB := add_le_add_iff_right τ

theorem origin_unit_reverses {pA pB τA τB : ℝ} (hgap : pB - pA < τA - τB) : pB + τB < pA + τA := by linarith

end Destination

end CleanLifts
end Lex
