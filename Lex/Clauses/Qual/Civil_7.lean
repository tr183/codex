import Lex.Clauses.Qual.FeaturesCivil
import Lex.Family

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V154

def V154_2 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem V154_2_iff (C : Contract W) : V154_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hl' => h.not_justified hl'

end V154

section V155

def V155_1 (C : Contract W) : Prop := V154_2 C

theorem V155_1_iff (C : Contract W) : V155_1 C ↔ True := V154_2_iff C

def V155_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (l l' : C.Law) (m : C.State → ℝ) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) →
    (∀ s, ∀ b ∈ G, C.welfare l' s b = m s) → (∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s) →
    (∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) → (∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) →
    C.Superior l' l

theorem V155_2_iff (C : Contract W) : V155_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hch heq hmean hout hstrict => Family.equal_shares_superior hch heq hmean hout hstrict

end V155

section V156

def V156 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lA lB : C.Law), Family.IncapableUnion C k t lA lB → W.actor k → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem V156_iff (C : Contract W) : V156 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hlB => h.not_justified hk hlB

end V156

section V157

def V157_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (x y : W.Being) (lM lU : C.Law), Family.DivorceRules C x y lM lU → x ≠ y → Contract.SharesGain C {x, y} lM lU →
    ¬ C.Justified lM

theorem V157_1_iff (C : Contract W) [DecidableEq W.Being] : V157_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hS => h.not_justified_of_sharesGain hxy hS

theorem V157_1_line (u₁ u₂ o₁ o₂ : ℝ) :
    (u₁ < o₁ - (u₂ - o₂) ↔ u₁ + u₂ < o₁ + o₂) ∧ o₂ + (u₂ - o₂) = u₂ := Family.unilateral_compensated u₁ u₂ o₁ o₂

def V157_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → ¬ C.Justified lS

theorem V157_3_iff (C : Contract W) : V157_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hxy hx habuse hlD => h.not_justified hxy hx habuse hlD

end V157

end Civil
end Qual
end Clauses
end Lex
