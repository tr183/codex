/-
Lex.Bounded.Contracts: the results of `Lex.Contracts` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Contracts` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) with the remaining hypotheses stated explicitly in each declaration; some results add a target-reach hypothesis (`hreach`). The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Contracts
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Contracts.Bounded
open Contract (PairNoBetter prefers_of_pair value_id_lt_of_total superior_of_pair not_superior_of_lt act_ne_of_lt
  exists_selfish exists_good exists_bad Compensable Transfers NoSurrenderEnforced justifiedWithin_of_justified
  not_freestJustified_of_freer freestJustified_of_free)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in
/-- **The pair can share a gain under the one transfers premise.** If lump-sum transfers between `bu` and `se` can be
added to every feasible law (`Contract.BoundedTransfers C {bu, se}`), then for every feasible `lE` and every `lX` some law
`lC` gives each of the two its welfare under `lX` plus half of what `lE` adds to their total, and every other being its
welfare under `lE` (`Compensable`), provided both half-gain targets are `WithinReach` in every state (`hreach`). -/
theorem compensable_of_transfers {bu se : W.Being} (h : BoundedTransfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible)
    (hreach : ∀ s,
      Contract.WithinReach C s bu (C.welfare lX s bu + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2) ∧
      Contract.WithinReach C s se (C.welfare lX s se + (C.welfare lE s bu + C.welfare lE s se -
        (C.welfare lX s bu + C.welfare lX s se)) / 2)) : ∃ lC, Compensable C bu se lX lE lC :=
  h.compensable hne hlE hreach

end Lex.Contracts.Bounded

namespace Lex.Contracts.Bounded
open Contract (PairNoBetter prefers_of_pair value_id_lt_of_total superior_of_pair not_superior_of_lt act_ne_of_lt
  exists_selfish exists_good exists_bad Compensable Transfers NoSurrenderEnforced justifiedWithin_of_justified
  not_freestJustified_of_freer freestJustified_of_free)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in
/-- **(b) Under the one transfers premise, every justified remedy breaches exactly as expectation damages do (every
chooser).** As `justified_remedy_efficient`, with the compensation supplied by lump-sum transfers between buyer and
seller (`Contract.BoundedTransfers C {bu, se}`) and expectation damages feasible. -/
theorem justified_remedy_efficient_of_transfers {lX lE : C.Law} {bu se : W.Being} {v pX pE D : ℝ}
    {cost : C.State → ℝ} {t : Bool} {q : C.State → Bool} (hj : C.Justified lX) (hX : Plays C bu se v pX cost lX D t q)
    (hE : ExpectationPlays C bu se v pE cost lE) (hlE : lE ∈ C.feasible) (htr : BoundedTransfers C {bu, se})
    (hbs : bu ≠ se) (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) :
    ∀ s, C.welfare lX s bu + C.welfare lX s se = C.welfare lE s bu + C.welfare lE s se := by
  by_contra h
  push Not at h
  obtain ⟨s, hs⟩ := h
  have hle := pair_le_expectation hX hE
  have hpair : ∀ l s, Contract.total C {bu, se} l s = C.welfare l s bu + C.welfare l s se := fun l s => by
    rw [Contract.total, Finset.sum_pair hbs]
  refine Contract.BoundedTransfers.not_justified_of_redistribution htr hlE (fun s b hb => hrest s b ?_ ?_)
    (fun s => ?_) ⟨s, ?_⟩ hj
  · exact fun e => hb (by simp [e])
  · exact fun e => hb (by simp [e])
  · rw [hpair, hpair]; exact hle s
  · rw [hpair, hpair]; exact lt_of_le_of_ne (hle s) hs

end Lex.Contracts.Bounded

