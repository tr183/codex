import Lex.Clauses.Qual.FeaturesCivil
import Lex.ContractsII
import Lex.Contracts
import Lex.Torts
import Lex.CivilExactConditions
import Lex.SingletonsII
import Lex.CommercialFinance
import Lex.Transport

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V168

def V168_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem V168_1_iff (C : Contract W) : V168_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hT hxy hch hg hgh hx hlT => hT.not_justified hxy hch hg hgh hx hlT

theorem V168_1_informed {g h : ℝ} : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g := Contracts.informed_agree

def V168_2 : Prop :=
  ∀ a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ, a₁ ≤ b₁ → b₂ ≤ a₂ → (k₁ = a₁ ∨ k₁ = b₁) → (k₂ = b₂ ∨ k₂ = a₂) →
    Torts.bearerCost a₁ q₁ L₁ η + Torts.bearerCost b₂ q₂ L₂ η ≤
      Torts.bearerCost k₁ q₁ L₁ η + Torts.bearerCost k₂ q₂ L₂ η

theorem V168_2_iff : V168_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 hk₁ hk₂ => Torts.by_control h1 h2 hk₁ hk₂

end V168

section V169

def V169_1 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (lC lF : C.Law), ContractsII.CapRations C b lC lF → lF ∈ C.feasible → ¬ C.Justified lC

theorem V169_1_iff (C : Contract W) : V169_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hf => h.not_justified hf

def V169_4 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y →
    W.actor x → (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem V169_4_iff (C : Contract W) : V169_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hch hx hloss hlV => h.not_justified hxy hch hx hloss hlV

end V169

section V170

def V170_1 : Prop := V168_2

theorem V170_1_iff : V170_1 ↔ True := V168_2_iff

def V170_2 (k k' q L η η' : ℝ) : Prop := Torts.bearerCost k q L η ≤ Torts.bearerCost k' q L η'

theorem V170_2_of {k k' q L η η' : ℝ} (hk : k ≤ k') (hη : η ≤ η') (hqL : 0 ≤ q * L) : V170_2 k k' q L η η' :=
  Torts.bearerCost_le hk hη hqL

def V170_3 (V0 dV ℓ : ℝ) : Prop := V0 ≤ V0 + dV - min ℓ dV

theorem V170_3_iff {V0 dV ℓ : ℝ} (hdV : 0 ≤ dV) : V170_3 V0 dV ℓ ↔ True :=
  iff_true_intro (SingletonsII.lien_on_added_value hdV)

theorem V170_3_beyond {V0 dV ℓ : ℝ} (h : dV < ℓ) : V0 + dV - ℓ < V0 := SingletonsII.lien_beyond_takes h

def V170_3r (C : Contract W) : Prop :=
  ∀ (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lN d κ → lN ∈ C.feasible →
    ¬ C.Justified lS

theorem V170_3r_iff (C : Contract W) : V170_3r C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => CommercialFinance.secretLien_not_justified h hf

end V170

section V171

def V171_2 (C : Contract W) : Prop :=
  ∀ (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ), Contract.Cut C D lN lF t → ∀ b₀ ∈ D, ∀ s₀,
    C.welfare lN s₀ b₀ < t b₀ → C.Superior lF lN

theorem V171_2_iff (C : Contract W) : V171_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h _ hb₀ _ hs₀ => h.superior hb₀ hs₀

def V171_2c (Δ L K c : ℝ) : Prop := c ≤ Δ * min L K

theorem V171_2c_iff {Δ L K c : ℝ} (hΔ : 0 ≤ Δ) : V171_2c Δ L K c ↔ c ≤ Δ * L ∧ c ≤ Δ * K :=
  CivilExactConditions.cap_keeps_care_iff hΔ

def V171_3 (ε e φ F r : ℝ) : Prop := -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0

theorem V171_3_iff {ε e φ F r : ℝ} : V171_3 ε e φ F r ↔ ε * e ≤ φ * F + (ε + φ) * r :=
  ContractsII.finality_cheaper_iff

end V171

section V172

def V172_2 : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h A : ℝ) (xA xs : X), A < h → Lex.Minimizes (Corporations.cappedCost c q h A) xA →
    Corporations.EfficientCare c q h xs → q xs ≤ q xA

theorem V172_2_iff : V172_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hA hxA hs => Transport.cap_underdeters hA hxA hs

def V172_2d : Prop :=
  ∀ (u : ℝ → ℝ), ConcaveOn ℝ Set.univ u → ∀ w L q A : ℝ, 0 ≤ q → q ≤ 1 →
    Insurance.eu u w L q A (q * A) ≤ Insurance.eu u w L q L (q * L)

theorem V172_2d_iff : V172_2d ↔ True :=
  iff_true_intro fun _ hu _ _ _ _ hq0 hq1 => Transport.declare_preferred hu hq0 hq1

def V173_1 (C : Contract W) : Prop :=
  ∀ {X : Type} (c q : X → ℝ) (h : ℝ) (xA xs : X), Corporations.EfficientCare c q h xs →
    ¬ Corporations.EfficientCare c q h xA → ∀ (lC lU : C.Law) (G : Finset W.Being) (base : W.Being → ℝ),
    Corporations.Reciprocal C G lC base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lU base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lU s b = C.welfare lC s b) → G.Nonempty → C.states.Nonempty → lU ∈ C.feasible →
    ¬ C.Justified lC

theorem V173_1_iff (C : Contract W) : V173_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hs hne _ _ _ _ hR hI hout ⟨_, hb0⟩ hst hf =>
    (Transport.passengerCap_not_justified hs hne hR hI hout hb0 hst hf).2

def V174_1 {X : Type*} (c d : X → ℝ) (L : ℝ) (x : X) : Prop := Lex.Minimizes (fun y => c y + d y * L) x

theorem V174_1_iff {X : Type*} {c d : X → ℝ} {L : ℝ} {x : X} :
    V174_1 c d L x ↔ Corporations.EfficientCare c d L x := Transport.delayCompensation_efficient

def V174_2 {X : Type*} (c d : X → ℝ) (K : ℝ) (x : X) : Prop := Lex.Minimizes (fun y => c y + d y * K) x

theorem V174_2_iff {X : Type*} {c d : X → ℝ} {K d0 : ℝ} (hd : ∀ y, d y = d0) {x : X} :
    V174_2 c d K x ↔ Lex.Minimizes c x := Transport.uncontrollable_no_deterrence hd

end V172

end Civil
end Qual
end Clauses
end Lex
