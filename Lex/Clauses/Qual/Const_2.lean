import Lex.Clauses.Qual.FeaturesConst
import Lex.EqualRights
import Lex.EqualityII
import Lex.Insurance
import Lex.Employment

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A8

variable {W : World}

def C8_2 (C : Contract W) : Prop :=
  ∀ l, C.Justified l → EqualRights.PremiseAmong C (Contract.Alike C l) → Contract.EqualRightsAmong C (Contract.Alike C l) l

theorem C8_2_iff (C : Contract W) : C8_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ hj hp => EqualRights.equalRightsAmong hj hp⟩

def C8_7_ins (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (ρ : Kind → ℝ),
    (∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (W.kind b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b) →
    (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) → (∃ b₀ ∈ G, q < ρ (W.kind b₀)) →
    lB ∈ C.feasible → C.Superior lB lT ∧ ¬ C.Justified lT

theorem C8_7_ins_iff (C : Contract W) [Nonempty C.State] : C8_7_ins C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ hT hB hbud hout ⟨_, hb₀, hd⟩ hf =>
    Insurance.kindRating_not_justified _ hT hB hbud hout hb₀ hd hf⟩

def C8_7_emp (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b →
    (∀ s, C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬ C.Justified lX

theorem C8_7_emp_iff (C : Contract W) : C8_7_emp C ↔ True :=
  ⟨fun _ => trivial, fun _ D _ _ _ hF ho hb hg => Employment.disapproval_not_justified D hF ho hb hg⟩

end A8

section A9

variable {W : World}

def C9_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lN lM : C.Law) (x0 Sbad Sgood K : ℝ), Contract.SharesGain C G lN lM →
    Contract.Surplus C G k0 lN (x0 + Sbad) → Contract.Surplus C G k0 lM (x0 + Sgood - K) →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) → K < Sgood - Sbad → ¬ C.Justified lN

theorem C9_1_iff (C : Contract W) [Nonempty C.State] : C9_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hS hN hM hout hK =>
    EqualityII.stuck_not_justified_of_sharesGain hS hN hM hout hK⟩

def C9_1_rev (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (α : Type) (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α) (ρ : α → ℝ),
    (∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b) →
    (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) → (∃ b₀ ∈ G, q < ρ (τ b₀)) →
    lB ∈ C.feasible → C.Superior lB lT ∧ ¬ C.Justified lT

theorem C9_1_rev_iff (C : Contract W) [Nonempty C.State] : C9_1_rev C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hT hB hbud hout ⟨_, hb₀, hd⟩ hf =>
    EqualityII.ownCost_not_justified _ _ hT hB hbud hout hb₀ hd hf⟩

def C9_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι κ : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lG lI : C.Law) (I : Finset ι) (θ : ι → ℝ) (c x0 : ℝ)
    (g : ι → κ) (D : κ → Bool), Contract.SharesGain C G lG lI →
    Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))) →
    Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))) →
    (∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) →
    (∃ i₀ ∈ I, (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) → ¬ C.Justified lG

theorem C9_2_iff (C : Contract W) [Nonempty C.State] : C9_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hS hG hI hout ⟨_, hi₀, herr⟩ =>
    EqualityII.groupTarget_not_justified_of_sharesGain _ _ hS hG hI hout hi₀ herr⟩

def C9_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law) (x0 Sp Sgood K : ℝ), Contract.SharesGain C G lP lM →
    Contract.Surplus C G k0 lP (x0 + Sp) → Contract.Surplus C G k0 lM (x0 + Sgood - K) →
    (∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) → Sp < Sgood - K → ¬ C.Justified lP

theorem C9_3_iff (C : Contract W) [Nonempty C.State] : C9_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hS hP hM hout hlt =>
    EqualityII.permanentPreference_not_justified_of_sharesGain hS hP hM hout hlt⟩

def C9_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lZ lA : C.Law) (I : Finset ι) (θ : ι → ℝ) (c x0 : ℝ)
    (d d' : ι → Bool), Contract.SharesGain C G lZ lA →
    Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d) →
    Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d') →
    (∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b) →
    Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d' → ¬ C.Justified lZ

theorem C9_4_iff (C : Contract W) [Nonempty C.State] : C9_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ hS hZ hA hout hlt =>
    EqualityII.proxy_not_justified_of_sharesGain hS hZ hA hout hlt⟩

end A9

end Const
end Qual
end Clauses
end Lex
