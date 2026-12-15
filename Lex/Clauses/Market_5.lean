import Lex.Antitrust
import Lex.Administration
import Lex.MarketFailures
import Lex.CostBenefit
import Lex.NydMxiMarkets

namespace Lex
namespace Clauses
namespace Market

def M81_1 (π E : ℝ → ℝ) (qs : ℝ) : Prop :=
  ConcaveOn ℝ Set.univ π → DifferentiableAt ℝ π qs → DifferentiableAt ℝ E qs → (∀ q, π q + E q ≤ π qs + E qs) →
    ∀ q, π q + deriv E qs * q ≤ π qs + deriv E qs * qs

theorem M81_1_iff (π E : ℝ → ℝ) (qs : ℝ) : M81_1 π E qs ↔ True :=
  iff_true_intro fun hc hπ hE hs => Antitrust.aid_pigou hc hπ hE hs

def M83_2 (sH sL h : ℝ) : Prop := sL - max sH 0 < h

theorem M83_2_iff (sH sL h : ℝ) : M83_2 sH sL h ↔ sL - h < max sH 0 :=
  Administration.licensing_better_iff_harm.symm

def M12_1 (π H : ℝ → ℝ) (qs : ℝ) : Prop :=
  ConcaveOn ℝ Set.univ π → DifferentiableAt ℝ π qs → DifferentiableAt ℝ H qs → (∀ q, π q - H q ≤ π qs - H qs) →
    ∀ q, π q - deriv H qs * q ≤ π qs - deriv H qs * qs

theorem M12_1_iff (π H : ℝ → ℝ) (qs : ℝ) : M12_1 π H qs ↔ True :=
  iff_true_intro fun hc hπ hH hs => MarketFailures.pigou_charge hc hπ hH hs

def M12_1mp (P' qs h : ℝ) : Prop := P' < 0 → 0 < qs → h + P' * qs < h

theorem M12_1mp_iff (P' qs h : ℝ) : M12_1mp P' qs h ↔ True :=
  iff_true_intro fun hP hq => NydMxiMarkets.tStar_lt_harm hP hq

open CostBenefit in

def M13_2 (β γ : ℝ) : Prop := β ≤ γ

open CostBenefit in

theorem M13_2_iff {b₀ β c₀ γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) :
    M13_2 β γ ↔ ∀ θ, wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) ≤ wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) := by
  refine ⟨fun h θ => prices_ge hγ hβ h θ, fun h => ?_⟩
  have e := price_sub_quota (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith : β + γ ≠ 0) 1
  have h1 := h 1
  have hpos : (0 : ℝ) < 2 * γ ^ 2 := by positivity
  have : 0 ≤ (1 : ℝ) ^ 2 * (γ - β) / (2 * γ ^ 2) := by linarith
  rw [div_nonneg_iff] at this
  unfold M13_2
  rcases this with ⟨h2, _⟩ | ⟨_, h3⟩
  · nlinarith
  · linarith

end Market
end Clauses
end Lex
