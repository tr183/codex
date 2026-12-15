import Lex.Clauses.Qual.FeaturesMarket
import Lex.Concentration
import Lex.Utilities
import Lex.MarketGapsIII
import Lex.Antitrust
import Lex.MarketFailures

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M10

variable {W : World} {C : Contract W}

def M10_3 (lM lN : C.Law) : Prop := C.Justified lM ∧ C.Justified lN

theorem M10_3_iff (E : Concentration.Exposure C) {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ}
    (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁)) (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hMf : lM ∈ C.feasible)
    (hNf : lN ∈ C.feasible) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁) (hΔ : 0 ≤ B₁ - r - Bₘ) (hp : 0 < E.p)
    (only : ∀ l ∈ C.feasible, l = lM ∨ l = lN) (hlo : E.p * (D₁ - Dₘ) < B₁ - r - Bₘ)
    (hhi : B₁ - r - Bₘ < D₁ - Dₘ) : M10_3 lM lN ↔ True :=
  iff_true_intro ((E.natural_monopoly hM hN hMf hNf hDm hDD hΔ hp).2.2 only hlo hhi)

def M10_4 (Δ H Dₘ : ℝ) : Prop := ∀ k k' : ℝ, k ≤ k' → (1 - k) * H - Dₘ ≤ Δ → (1 - k') * H - Dₘ ≤ Δ

theorem M10_4_iff {Δ H Dₘ : ℝ} (hH : 0 ≤ H) : M10_4 Δ H Dₘ ↔ True :=
  iff_true_intro fun k k' hk h => by nlinarith

end M10

section M107

variable {W : World} {C : Contract W}

def M107_1 (lDisc : C.Law) : Prop := Void lDisc

theorem M107_1_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lDisc lCommit : C.Law} {x Δ H k : ℝ}
    (hS : SharesGain C G lDisc lCommit) (hD : Surplus C G k0 lDisc x) (hCs : Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hk : k < Δ * H) : M107_1 lDisc ↔ True :=
  iff_true_intro (MarketGapsIII.discretion_not_justified_of_sharesGain hS hD hCs hout hk)

def M107_1r (ρ σ Δ T k : ℝ) : Prop := k ≤ (1 - ρ) * σ * Δ * T

theorem M107_1r_iff (ρ σ Δ T k : ℝ) : M107_1r ρ σ Δ T k ↔ Utilities.Invests ((1 - ρ) * σ) Δ T k :=
  (MarketGapsIII.invests_with_reset_iff).symm

def M107_4 (lRor : C.Law) (e Wst : ℝ) : Prop := e < Wst → Void lRor

theorem M107_4_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRor lCap : C.Law} {x Wst e : ℝ}
    (hS : SharesGain C G lRor lCap) (hR : Surplus C G k0 lRor (x - Wst)) (hCp : Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) : M107_4 lRor e Wst ↔ True :=
  iff_true_intro fun he => Utilities.ror_not_justified_of_sharesGain hS hR hCp hout he

end M107

section Utilities

variable {W : World} {C : Contract W}

def M110_2 (lT lU : C.Law) : Prop := C.Superior lU lT ∧ Void lT

theorem M110_2_iff {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lU : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hU : ∀ s, ∀ b ∈ G, C.welfare lU s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lU s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lU ∈ C.feasible) : M110_2 lT lU ↔ True :=
  iff_true_intro (Antitrust.traitPrice_not_justified τ ρ hT hU hbud hout hb₀ hdiff hf)

def M111_1 (lX : C.Law) : Prop := Void lX

theorem M111_1_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law} {x Dx lam S e : ℝ}
    (hS : SharesGain C G lX lD) (hXs : Surplus C G k0 lX (x - Dx)) (hDs : Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : M111_1 lX ↔ True :=
  iff_true_intro (Utilities.crossSubsidy_not_justified_of_sharesGain hS hXs hDs hout he)

def M111_3 (cI cE : ℝ) : Prop := ∃ p, p ≤ cI ∧ 0 < p - cE

theorem M111_3_iff (cI cE : ℝ) : M111_3 cI cE ↔ cE < cI := Utilities.direct_entry_iff

def M112_2 (u : ℝ → ℝ) (p σ x xc : ℝ) : Prop := u x - (p - σ) * x ≤ u xc - p * xc + σ * x

theorem M112_2_iff {u : ℝ → ℝ} {Y : Set ℝ} {p σ x xc : ℝ} (hx : x ∈ Y)
    (hc : ∀ y ∈ Y, u y - p * y + σ * x ≤ u xc - p * xc + σ * x) : M112_2 u p σ x xc ↔ True :=
  iff_true_intro (Utilities.cash_weakly_better hx hc)

end Utilities

section M11

variable {W : World} {C : Contract W}

def M11_3 (lX lY : C.Law) : Prop := C.Justified lX ∧ C.Justified lY

theorem M11_3_iff (E : Concentration.Exposure C) {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX)
    (hY : E.Gives lY gY wY) (hXf : lX ∈ C.feasible) (hYf : lY ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lX ∨ l = lY) (hp : 0 < E.p) (hYY : wY ≤ gY) (hw : wX < wY)
    (hu : Concentration.lv id E.p gY wY < Concentration.lv id E.p gX wX) : M11_3 lX lY ↔ True :=
  iff_true_intro (E.justified_both hX hY hXf hYf only hp hYY hw hu)

end M11

end Market
end Qual
end Clauses
end Lex
