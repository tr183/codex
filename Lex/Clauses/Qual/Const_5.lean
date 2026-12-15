import Lex.Clauses.Qual.FeaturesConst
import Lex.Lineages
import Lex.Bottlenecks
import Lex.AIGovernance
import Lex.PersonalRights

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A14

variable {W : World}

def C14_1 (C : Contract W) : Prop :=
  ∀ (lO lK : C.Law) (o b : W.Being), Contract.HarmInBadHands C lO lK o b → lK ∈ C.feasible → ¬ C.Justified lO

theorem C14_1_iff (C : Contract W) : C14_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hK => Lineages.ownership_rejected h hK⟩

def C14_3 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop :=
  (∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') →
    ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → I.lift l b x ∈ C.feasible →
      Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b → l ∉ Contract.Cascade C I t

theorem C14_3_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C14_3 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ hex _ _ _ hx hf hp => Lineages.not_mem_cascade I t hex hx hf hp⟩

def C14_4 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := C14_3 C I t

theorem C14_4_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C14_4 C I t ↔ True := C14_3_iff C I t

open Classical in

def C14_5 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lx ly : C.Law) (g H : ℝ), W.actor x → W.actor y →
    (∀ s b, C.welfare lx s b = if C.bad s x then g - H else g) →
    (∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) → ¬ C.Superior lx ly

theorem C14_5_iff (C : Contract W) (hE : C.EqualBadChance) : C14_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ hx hy hlx hly => Bottlenecks.kind_rules_not_superior hE hx hy hlx hly⟩

def C14_6 (C : Contract W) (compt : C.State → W.Being → Prop) : Prop :=
  ∀ (l l' : C.Law) (b t : W.Being), W.actor b → t ≠ b → (∀ s, C.bad s b → C.welfare l' s t < C.welfare l s t) →
    ¬ Lineages.ProtectsNoOne C compt l l' b

theorem C14_6_iff (C : Contract W) (compt : C.State → W.Being → Prop) : C14_6 C compt ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hb htb hh => AIGovernance.control_not_protectsNoOne hb htb hh⟩

end A14

section A15

variable {W : World}

open Classical in

def C15_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G D V : Finset W.Being) (lC lP : C.Law) (w0 : ℝ) (base : C.State → ℝ) (c : W.Being → ℝ), lP ∈ C.feasible →
    (∀ b ∈ G, C.chance b = w0) → D ⊆ G → G.Nonempty →
    (∀ s, ∀ b ∈ G, C.welfare lC s b = base s - (if b ∈ D then c b else 0)) →
    (∀ s, ∀ b ∈ G, C.welfare lP s b = base s - (∑ v ∈ V, c v) / G.card) →
    ∑ v ∈ V, c v ≤ ∑ d ∈ D, c d → (∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b) →
    (∃ d ∈ D, (∑ v ∈ V, c v) / G.card < c d) → ¬ C.Justified lC

theorem C15_1_iff (C : Contract W) [Nonempty C.State] : C15_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ hPf hch hD hG hC hP hcheap hout hstrict =>
    PersonalRights.conscription_not_justified hPf hch hD hG hC hP hcheap hout hstrict⟩

end A15

end Const
end Qual
end Clauses
end Lex
