/-
Lex.Bounded.Insurance: the results of `Lex.Insurance` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Insurance` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Insurance
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.Insurance.Bounded
open Contract (mass gsum expect prefers_of_gsum superior_of_gsum not_justified_of_superior superior_of_expect'
  prefers_of_expect expect_le_of_floor not_justified_of_better not_superior_of_floor not_superior_of_lt two_contract
  total Transfers superior_of_paretoBetter not_superior_of_util gsum_eq gsum_le_of_sure Pool Fair mandate_stands
  exAnteFreedomStrict_of_floor selfMandate_fails selfMandate_breaks_rule)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(f) The veil rejects wagers that cause harm, given transfers within reach (every chooser).** Where a wager on another's loss
leads its holder to cause the loss, the group's total falls (the victim's loss and the cost of causing it; the payout
is a transfer): premise `Contract.Waste`. Where premiums and payouts can move value within the group, the law that
enforces such wagers is not justified. -/
theorem wager_not_justified {G : Finset W.Being} {lW lI : C.Law} (h : Contract.Waste C G lW lI)
    (hT : BoundedTransfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified_bt hT hf

end Lex.Insurance.Bounded

namespace Lex.Insurance.Bounded
open Contract (mass gsum expect prefers_of_gsum superior_of_gsum not_justified_of_superior superior_of_expect'
  prefers_of_expect expect_le_of_floor not_justified_of_better not_superior_of_floor not_superior_of_lt two_contract
  total Transfers superior_of_paretoBetter not_superior_of_util gsum_eq gsum_le_of_sure Pool Fair mandate_stands
  exAnteFreedomStrict_of_floor selfMandate_fails selfMandate_breaks_rule)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(g) The veil rejects the law without a requirement, given transfers within reach (every chooser).** Under `lK` (a requirement
that keeps the owners on the safe course) the group of owners and policyholders gets a sure total `τ`; under `lN` the
owners gamble and the group's mean total is lower (the excess risk loses mean). Where premiums and the terms of cover
can move value within the group (`Contract.not_justified_of_sure`), `lN` is not justified. -/
theorem noRequirement_not_justified {G : Finset W.Being} {lN lK : C.Law} {τ : ℝ} (hT : BoundedTransfers C G)
    (hf : lK ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lK s b)
    (hsure : ∀ s, total C G lK s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.sureShare C G lN τ b)) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_sure hT hf hout hsure hmean hreach

end Lex.Insurance.Bounded

