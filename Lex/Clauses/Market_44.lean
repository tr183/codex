import Lex.Resources
import Lex.CostBenefit
import Lex.Space

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

def M141_1 (pk P v c : ℝ) : Prop := ∀ k, Resources.capReturn pk P c k 0 = Resources.capValue pk v c k

theorem M141_1_iff {pk P v c : ℝ} (hpk : 0 < pk) : M141_1 pk P v c ↔ P = v := by
  constructor
  · intro h
    have := h 0
    unfold Resources.capReturn Resources.capValue at this
    have : pk * (P - v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hpk.ne'
    · linarith
  · rintro rfl k
    exact Resources.scarcity_aligns pk P c k

def M141_2 (pk Pbar v ρ : ℝ) : Prop := ρ ≤ pk * (v - Pbar)

theorem M141_2_iff (pk Pbar v c ρ : ℝ) :
    M141_2 pk Pbar v ρ ↔ ∀ k, Resources.capValue pk v c k < 0 → Resources.capReturn pk Pbar c k ρ ≤ 0 := by
  constructor
  · intro h k hk
    unfold M141_2 at h
    unfold Resources.capValue at hk
    unfold Resources.capReturn
    nlinarith
  · intro h
    by_contra hc
    obtain ⟨k, hk1, hk2⟩ := Resources.capacity_overpay (c := c) (not_le.1 hc)
    exact absurd (h k hk1) (not_le.2 hk2)

def M142_1 (p lmp₁ lmp₂ e₁ e₂ : ℝ) : Prop :=
  e₁ < e₂ → lmp₁ - e₁ < lmp₂ - e₂ → p - e₂ < p - e₁ ∧ 0 < (lmp₂ - e₂) - (lmp₁ - e₁)

theorem M142_1_iff (p lmp₁ lmp₂ e₁ e₂ : ℝ) : M142_1 p lmp₁ lmp₂ e₁ e₂ ↔ True :=
  iff_true_intro fun he hs => Resources.zonal_misplaces he hs

def M143_2 {J : Type*} (s : Finset J) (b : J → ℝ) (F : ℝ) : Prop :=
  ∀ j ∈ s, 0 ≤ b j - b j / (∑ k ∈ s, b k) * F

theorem M143_2_iff {J : Type*} {s : Finset J} {b : J → ℝ} {F : ℝ} (hb : ∀ j ∈ s, 0 ≤ b j)
    (hB : 0 < ∑ j ∈ s, b j) : M143_2 s b F ↔ F ≤ ∑ j ∈ s, b j :=
  Resources.beneficiary_pays hb hB

def M144_1 (c Δ A h : ℝ) : Prop := CostBenefit.Deters c Δ 1 A h

theorem M144_1_iff {c Δ A h : ℝ} (hA : h ≤ A) : M144_1 c Δ A h ↔ c ≤ Δ * h :=
  Resources.fullLiability_deters_iff hA

def M144_1c (Δ A h : ℝ) : Prop := ∃ c, c ≤ Δ * h ∧ ¬ CostBenefit.Deters c Δ 1 A h

theorem M144_1c_iff {Δ A h : ℝ} (hΔ : 0 < Δ) (hA : A < h) : M144_1c Δ A h ↔ True :=
  iff_true_intro (Resources.liabilityCap_underdeters hΔ hA)

def M145_1 (a p q0 : ℝ) : Prop := ∀ x, Resources.blockW a p q0 x ≤ Resources.blockW a p q0 (a - p)

theorem M145_1_iff {a p q0 : ℝ} (hp : 0 ≤ p) (hq : q0 ≤ a - p) : M145_1 a p q0 ↔ True :=
  iff_true_intro fun x => Resources.freeBlock_best hp hq x

def M145_1m (a m p : ℝ) : Prop :=
  CostBenefit.userW a m (a - m) - CostBenefit.userW a m (a - p) = (p - m) ^ 2 / 2

theorem M145_1m_iff (a m p : ℝ) : M145_1m a m p ↔ True :=
  iff_true_intro (CostBenefit.misprice_loss a m p)

def M146_1 (P p₀ : ℝ) : Prop := (P - p₀) * P - (P ^ 2 / 2 - p₀ ^ 2 / 2) = (P - p₀) ^ 2 / 2

theorem M146_1_iff (P p₀ : ℝ) : M146_1 P p₀ ↔ True :=
  iff_true_intro (Resources.support_net_loss P p₀)

def M146_1a (ret r σ : ℝ) : Prop := (ret + σ) - (r + σ) = ret - r

theorem M146_1a_iff (ret r σ : ℝ) : M146_1a ret r σ ↔ True :=
  iff_true_intro (Resources.areaPayment_to_landowner ret r σ)

def M147_1 (v₁ v₂ : ℝ) : Prop := Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Space.vickrey v₁ v₁ v₂ = 0

theorem M147_1_iff {v₁ v₂ : ℝ} (h : v₁ < v₂) : M147_1 v₁ v₂ ↔ True :=
  iff_true_intro (Resources.openAuction_nonuse h)

def M147_2 (v c ρ : ℝ) : Prop := v - c - ρ < 0 ∧ 0 < v - c

theorem M147_2_iff {v c ρ : ℝ} (hv : c < v) (hvρ : v < c + ρ) : M147_2 v c ρ ↔ True :=
  iff_true_intro (Resources.royalty_strands hv hvρ)

end Market
end Clauses
end Lex
