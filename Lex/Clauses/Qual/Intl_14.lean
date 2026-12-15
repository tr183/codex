import Lex.ConflictOfLaws

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Contract

def I75_3 : Prop :=
  (∀ (ι : Type) (D : Set ι) (a : ι → ℝ) (d d₀ j : ι), (∀ i ∈ D, a i ≤ a d) → j ∈ D → a d₀ < a j → a d₀ < a d) ∧
    ∀ (ι : Type) (D : Set ι) (a : ι → ℝ) (A : ℝ), (∀ i ∈ D, a i = A) → ∀ d ∈ D, a d = A

theorem I75_3_iff : I75_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ _ hmax hj hgt => ConflictOfLaws.forum_shopping hmax hj hgt,
    fun _ _ _ _ h _ hd => ConflictOfLaws.uniform_rules_neutral h hd⟩

section I81

variable {W : World}

def I81_1 (C : Contract W) : Prop :=
  ∀ (t : C.Task) (j : C.Level), C.able j t → ∀ k v : W.Being, k ∈ C.affected t → v ∈ C.affected t →
    k ∈ C.scope j ∧ v ∈ C.scope j

theorem I81_1_iff (C : Contract W) : I81_1 C ↔ True :=
  iff_true_intro fun _ _ ha _ _ hk hv => ConflictOfLaws.effects_level ha hk hv

def I81_6r (C : Contract W) : Prop :=
  ∀ (lift : C.Law → W.Being → W.Liberty → C.Law) (l lX : C.Law) (b : W.Being) (x : W.Liberty),
    (∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) → lift l b x ∈ C.feasible →
    Criminal.SelfRegarding C lift l b x → Criminal.OfUse C lift l b x →
    (∀ s c, C.welfare lX s c ≤ C.welfare l s c) → ¬ C.Justified lX

theorem I81_6r_iff (C : Contract W) : I81_6r C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hsov hf hsr hu hle => ConflictOfLaws.double_criminality hsov hf hsr hu hle

def I81_6c (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.Harms C k t lU lC → W.actor k → lC ∈ C.feasible → ¬ C.Justified lU

theorem I81_6c_iff (C : Contract W) : I81_6c C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => ConflictOfLaws.extradition_to_captured_rejected h hk hf

end I81

def I81_6p : Prop :=
  ∀ g f r : ℝ, 0 < g → 0 < r → 0 * f < g ∧ (g ≤ r * f ↔ g / r ≤ f)

theorem I81_6p_iff : I81_6p ↔ True :=
  iff_true_intro fun _ _ _ hg hr => ConflictOfLaws.aut_dedere_aut_judicare hg hr

section I78

variable {W : World}

def I78_2 (C : Contract W) : Prop :=
  ∀ (lX lD : C.Law), lD ∈ C.feasible → (∀ s b, C.welfare lX s b = C.welfare lD s b) → ¬ C.Justified lD →
    ¬ C.Justified lX

theorem I78_2_iff (C : Contract W) : I78_2 C ↔ True :=
  iff_true_intro fun _ _ hD heq hn => ConflictOfLaws.through_another hD heq hn

end I78

end Intl
end Qual
end Clauses
end Lex
