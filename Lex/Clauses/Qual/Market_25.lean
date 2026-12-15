import Lex.Clauses.Qual.FeaturesMarket
import Lex.Resources
import Lex.Subsidiarity
import Lex.MarketFailures
import Lex.Transitions

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section Grid

def M142_2 (lmp₁ lmp₂ K : ℝ) : Prop := lmp₂ * K - lmp₁ * K = (lmp₂ - lmp₁) * K

theorem M142_2_iff (lmp₁ lmp₂ K : ℝ) : M142_2 lmp₁ lmp₂ K ↔ True :=
  iff_true_intro (Resources.congestion_rent lmp₁ lmp₂ K)

variable {J : Type*} [Fintype J] [DecidableEq J]

def M143_1 (σ : ℝ) (p : J → ℝ) : Prop :=
  ∀ i, Subsidiarity.spill σ p i < Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) i

theorem M143_1_iff {σ : ℝ} (hσ : σ ≠ 0) (hJ : 2 ≤ Fintype.card J) {p : J → ℝ}
    (hp : Subsidiarity.LocalEquilibrium σ p) : M143_1 σ p ↔ True :=
  iff_true_intro (Subsidiarity.spill_internalized hσ hJ hp)

end Grid

section M146

variable {W : World} {C : Contract W}

def M146_2p (σ : ℝ) : Prop := ∃ E k : ℝ, E - k < 0 ∧ 0 ≤ E - k + σ

theorem M146_2p_iff {σ : ℝ} (hσ : 0 < σ) : M146_2p σ ↔ True :=
  iff_true_intro (Resources.premiumSubsidy_margin hσ)

def M146_2n (lF lN : C.Law) : Prop := C.Superior lN lF

theorem M146_2n_iff [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L)
    (hP : P.Nonempty) (hL : L.Nonempty) {lF lN : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lF s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lF s b = x) (hn : ∀ s b, b ∈ P ∪ L → C.welfare lN s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lF s b = C.welfare lN s b) : M146_2n lF lN ↔ True :=
  iff_true_intro (Resources.needBased_superior hdisj hP hL hR hch hp hl hn hout)

def M146_3 (π H : ℝ → ℝ) (qs : ℝ) : Prop := ∀ q, π q - deriv H qs * q ≤ π qs - deriv H qs * qs

theorem M146_3_iff {π H : ℝ → ℝ} {qs : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hπ : DifferentiableAt ℝ π qs)
    (hH : DifferentiableAt ℝ H qs) (hs : ∀ q, π q - H q ≤ π qs - H qs) : M146_3 π H qs ↔ True :=
  iff_true_intro (MarketFailures.pigou_charge hc hπ hH hs)

def M146_4 (φ : ℝ → ℝ) (v p L r y t : ℝ) : Prop :=
  φ (max (Transitions.privX v p L r) y) + (p * φ (t - Transitions.paid v p L r y) + (1 - p) * φ t) ≤
    φ (max (Transitions.socX v p L) y + p * Transitions.paid v p L r y) + φ (t - p * Transitions.paid v p L r y)

theorem M146_4_iff {φ : ℝ → ℝ} (hφ : Chooser φ) {v p L r y t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    M146_4 φ v p L r y t ↔ True :=
  iff_true_intro (Transitions.kaplow_role_lottery hφ hp0 hp1)

end M146

section M147

variable {W : World} {C : Contract W}

def M147_3 (lp lt : C.Law) : Prop := C.Superior lt lp

theorem M147_3_iff [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being}
    (hdisj : Disjoint P L) (hP : P.Nonempty) (hL : L.Nonempty) {lp lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lp s b = x) (ht : ∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) : M147_3 lp lt ↔ True :=
  iff_true_intro (Resources.publicLandRent_in_trust hdisj hP hL hR hch hp hl ht hout)

end M147

end Market
end Qual
end Clauses
end Lex
