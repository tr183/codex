import Lex.BareLibertyTest
import Lex.Speech

namespace Lex.BareOnlyDisapproval

open Finset Contract

variable {W : World} {C : Contract W}

theorem counted_loss (D : Disapproval C) (l l' : C.Law) (s : C.State) (a : W.Being) :
    C.welfare l s a - C.welfare l' s a = (D.felt l s a - D.felt l' s a) - (D.disapproval l' s a - D.disapproval l s a) := by
  rw [D.welfare_eq, D.welfare_eq]; ring

theorem only_iff (D : Disapproval C) {l l' : C.Law} {b : W.Being} : D.Only l l' b ↔ ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c := by
  refine ⟨D.welfare_le_of_only, fun h s c hc => ?_⟩
  have := counted_loss D l l' s c
  linarith [h s c hc]

noncomputable def realCost (D : Disapproval C) (l l' : C.Law) (s : C.State) (a : W.Being) : ℝ :=
  max ((D.felt l s a - D.felt l' s a) - (D.disapproval l' s a - D.disapproval l s a)) 0

theorem counted_mean (D : Disapproval C) (l l' : C.Law) (a : W.Being) :
    C.expWelfare l a ≤ C.expWelfare l' a + ∑ s ∈ C.states, C.prob s * realCost D l l' s a :=
  BareLibertyTest.cost_of_disapproval D (r := fun s => realCost D l l' s a) fun s => by
    have := le_max_left ((D.felt l s a - D.felt l' s a) - (D.disapproval l' s a - D.disapproval l s a)) 0
    show _ ≤ _ + realCost D l l' s a
    unfold realCost; linarith

theorem realCost_eq_zero (D : Disapproval C) {l l' : C.Law} {b a : W.Being} (h : D.Only l l' b) (ha : a ≠ b) (s : C.State) : realCost D l l' s a = 0 := by
  unfold realCost; exact max_eq_right (by linarith [h s a ha])

theorem direct_harm (D : Disapproval C) (l l' : C.Law) (t : W.Being) : Speech.DirectHarmOnly C l l' t {a | ∃ s, 0 < realCost D l l' s a} := by
  intro φ hφ a ha hn
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
  have h0 : realCost D l l' s a ≤ 0 := not_lt.1 fun h => hn ⟨s, h⟩
  have h1 := le_max_left ((D.felt l s a - D.felt l' s a) - (D.disapproval l' s a - D.disapproval l s a)) 0
  have h2 := counted_loss D l l' s a
  unfold realCost at h0
  linarith

end Lex.BareOnlyDisapproval

#print axioms Lex.BareOnlyDisapproval.counted_loss
#print axioms Lex.BareOnlyDisapproval.only_iff
#print axioms Lex.BareOnlyDisapproval.counted_mean
#print axioms Lex.BareOnlyDisapproval.realCost_eq_zero
#print axioms Lex.BareOnlyDisapproval.direct_harm
