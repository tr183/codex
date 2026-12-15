import Lex.CoreAPG

open Finset Filter

namespace Lex
namespace Contract

open Classical

variable {W : World} {C : Contract W}

theorem order_eq_orderL_tRules (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop)
    (hdom : ∀ l ∈ C.feasible, l ∉ PaternalismRules C I.toLiberties bySurrender irreversible →
      ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ C.Superior l' l) :
    Order C I t bySurrender irreversible = OrderL C I t (TRules C permits) := by
  rw [← orderL_single, orderL_tRules, ← orderL_nil]
  exact orderL_append_of_dominated I t [] _ hdom

theorem order_eq_cascade (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (hdom : ∀ l ∈ C.feasible, l ∉ PaternalismRules C I.toLiberties bySurrender irreversible →
      ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ C.Superior l' l) :
    Order C I t bySurrender irreversible = Cascade C I t := by
  rw [order_eq_orderL_tRules I t bySurrender irreversible (fun _ => False) hdom, orderL_tRules]

theorem order_eq_cascade_or_rules_bind (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    Order C I t bySurrender irreversible = Cascade C I t ∨
      ∃ l ∈ C.feasible, l ∉ PaternalismRules C I.toLiberties bySurrender irreversible ∧
        ∀ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible → ¬ C.Superior l' l := by
  by_cases h : ∀ l ∈ C.feasible, l ∉ PaternalismRules C I.toLiberties bySurrender irreversible →
      ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ C.Superior l' l
  · exact Or.inl (order_eq_cascade I t bySurrender irreversible h)
  · right
    push Not at h
    obtain ⟨l, hl, hn, hno⟩ := h
    exact ⟨l, hl, hn, fun l' hl' hR => hno l' hl' hR⟩

theorem no_informative_trait (hE : C.EqualBadChance) (T : Set W.Being) {b b' : W.Being} (hb : W.actor b)
    (hb' : W.actor b') (_hT : b ∈ T) (_hT' : b' ∉ T) :
    ∑ s ∈ C.states.filter (C.bad · b), C.prob s = ∑ s ∈ C.states.filter (C.bad · b'), C.prob s :=
  hE b b' hb hb'

end Contract
end Lex
