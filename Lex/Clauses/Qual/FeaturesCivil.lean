import Lex.SharesGain

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

def Dominates (C : Contract W) (l l' : C.Law) (u : W.Being) : Prop :=
  (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s u < C.welfare l' s u

theorem Dominates.not_justified {l l' : C.Law} {u : W.Being} (h : Dominates C l l' u) (hl' : l' ∈ C.feasible) :
    ¬ C.Justified l := by
  obtain ⟨hle, s, hs⟩ := h
  exact Contract.not_justified_of_better hl' hle ⟨s, u, hs⟩

def SurplusGap (C : Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (l l' : C.Law) (x y : ℝ) : Prop :=
  Contract.Surplus C G k0 l x ∧ Contract.Surplus C G k0 l' y ∧ ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b

theorem SurplusGap.not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law}
    {x y : ℝ} (h : SurplusGap C G k0 l l' x y) (hS : Contract.SharesGain C G l l') (hxy : x < y) :
    ¬ C.Justified l :=
  hS.not_justified_of_surplus h.1 h.2.1 h.2.2 hxy

def DisapprovalOnly (D : Disapproval C) (l l' : C.Law) (b : W.Being) : Prop :=
  D.Only l l' b ∧ (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b

end Civil
end Qual
end Clauses
end Lex
