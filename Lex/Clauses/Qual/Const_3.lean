import Lex.Clauses.Qual.FeaturesConst
import Lex.EqualityII
import Lex.PersonalRights

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A10

variable {W : World}

def C10_1 (C : Contract W) : Prop :=
  ∀ (lA lO : C.Law) (b₀ : W.Being) (s₀ : C.State), lO ∈ C.feasible →
    (∀ s b, b ≠ b₀ → C.welfare lA s b ≤ C.welfare lO s b) → (∀ s, C.welfare lA s b₀ ≤ C.welfare lO s b₀) →
    C.welfare lA s₀ b₀ < C.welfare lO s₀ b₀ → ¬ C.Justified lA

theorem C10_1_iff (C : Contract W) : C10_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hO hr hb hlt => EqualityII.assignedRecord_not_justified hO hr hb hlt⟩

def C10_2_cat (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lO lK : C.Law) (h k : W.Being) (u P π : ℝ), h ≠ k → C.chance h = C.chance k → 0 ≤ P → 0 < π →
    (∀ s, C.welfare lO s h = u + 2 * P ∧ C.welfare lO s k = u) →
    (∀ s, C.welfare lK s h = u + P ∧ C.welfare lK s k = u + P + π) →
    (∀ s b, b ≠ h → b ≠ k → C.welfare lO s b ≤ C.welfare lK s b) → C.Superior lK lO

theorem C10_2_cat_iff (C : Contract W) [Nonempty C.State] : C10_2_cat C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ hne hch hP hπ hO hK hr => EqualityII.categories_superior hne hch hP hπ hO hK hr⟩

def C10_2_proxy (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι κ : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lK : C.Law) (I : Finset ι) (θ : ι → ℝ) (x0 : ℝ)
    (g : ι → κ) (D : κ → Bool), Contract.SharesGain C G lP lK →
    Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))) →
    Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))) →
    (∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) →
    (∃ i₀ ∈ I, (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) → ¬ C.Justified lP

theorem C10_2_proxy_iff (C : Contract W) [Nonempty C.State] : C10_2_proxy C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ hS hP hK hout ⟨_, hi₀, herr⟩ =>
    EqualityII.proxyCategory_not_justified_of_sharesGain _ _ hS hP hK hout hi₀ herr⟩

def C10_3 (C : Contract W) : Prop :=
  ∀ (lS lI : C.Law) (b₀ : W.Being) (s₀ : C.State), lI ∈ C.feasible → (∀ s b, C.welfare lS s b ≤ C.welfare lI s b) →
    C.welfare lS s₀ b₀ < C.welfare lI s₀ b₀ → ¬ C.Justified lS

theorem C10_3_iff (C : Contract W) : C10_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hI hle hlt => EqualityII.separation_not_justified hI hle hlt⟩

end A10

section A11

variable {W : World}

def C11_1 (lam gain cost : ℝ) : Prop := lam * cost < gain

theorem C11_1_iff (lam gain cost : ℝ) : C11_1 lam gain cost ↔ (lam - 1) * cost < gain - cost := by
  unfold C11_1
  constructor <;> intro h <;> linarith

def C11_1_kind (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lK lR : C.Law) (I : Finset ι) (gain cost : ι → ℝ) (x0 : ℝ)
    (kindOf : ι → Kind) (D : Kind → Bool), Contract.SharesGain C G lK lR →
    Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))) →
    Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))) →
    (∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) →
    (∃ i₀ ∈ I, (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) →
    ¬ C.Justified lK

theorem C11_1_kind_iff (C : Contract W) [Nonempty C.State] : C11_1_kind C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ hS hK hR hout ⟨_, hi₀, herr⟩ =>
    EqualityII.kindAccommodation_not_justified_of_sharesGain _ _ hS hK hR hout hi₀ herr⟩

def C11_2 (v w a : ℝ) : Prop := v - w - a < v - w ∧ v - w - a + a = v - w

theorem C11_2_iff {v w a : ℝ} (ha : 0 < a) : C11_2 v w a ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨EqualityII.mandate_deters_hiring ha, EqualityII.fund_neutral v w a⟩⟩

def C11_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lK lC : C.Law) (b₀ : W.Being) (u a : ℝ), lC ∈ C.feasible →
    (∀ s, C.welfare lK s b₀ = C.welfare lC s b₀ - a + u) → (∀ s b, b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) →
    u < a → ¬ C.Justified lK

theorem C11_3_iff (C : Contract W) [Nonempty C.State] : C11_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hC hK hr hua => EqualityII.inKind_not_justified hC hK hr hua⟩

def C11_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lU lR : C.Law) (I : Finset ι) (gain cost : ι → ℝ) (x0 : ℝ),
    Contract.SharesGain C G lU lR →
    Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)) →
    Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))) →
    (∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) → (∃ i₀ ∈ I, gain i₀ < cost i₀) → ¬ C.Justified lU

theorem C11_4_iff (C : Contract W) [Nonempty C.State] : C11_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ hS hU hR hout ⟨_, hi₀, hc⟩ =>
    EqualityII.unconditionalDuty_not_justified_of_sharesGain hS hU hR hout hi₀ hc⟩

end A11

section A12

variable {W : World}

def C12_5 (C : Contract W) : Prop :=
  (∀ l, ¬ C.Superior l l) ∧ (∀ l₁ l₂ l₃ : C.Law, C.Superior l₁ l₂ → C.Superior l₂ l₃ → C.Superior l₁ l₃) ∧
    (∀ l l' : C.Law, C.ParetoBetter l l' → C.Superior l l') ∧
    (C.feasible.Finite → C.feasible.Nonempty → ∃ l, C.Justified l)

theorem C12_5_iff (C : Contract W) : C12_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ => PersonalRights.veil_escapes_sen C⟩

end A12

end Const
end Qual
end Clauses
end Lex
