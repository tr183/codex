/-
Lex.Bounded.Insolvency: the results of `Lex.Insolvency` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Insolvency` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Insolvency
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Insolvency.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior mass expect_eq_lot lot cut_le cut_lt_min
  value_eq_states subset_upto prefers_of_expect superior_of_expect' act_ne_of_lt exists_bad exists_good Transfers
  Redistributable WithTransfers not_justified_of_redistribution total NoSurrenderEnforced PaternalismRules
  expect_le_of_floor not_superior_of_le not_superior_of_lt prob_nonneg' state_le_of_equalize_ge prefers_of_equalize_ge
  superior_of_equalize_ge Cut Waste not_justified_of_sure Choice)

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {file stay : C.Action} {p d κ : ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(b) Deviations from the entitlements are rejected (every chooser, given transfers within reach).** Let `G` be the debtor's
owners and creditors. Under the deviating law `lD` the bankruptcy order of claims differs from the order outside
bankruptcy; the difference is a transfer within `G`, and the strategic filings it invites (`selfish_shops`) cost
`G` something in some state; nobody outside `G` gains. That is `Waste C G lD lA` against absolute priority `lA`. Where
the price and terms of credit can share a gain among `G` (the one transfers premise), `lD` is not justified. The
carve-outs the veil adds (involuntary creditors first, section 6; the exempt floor, section 7) are entitlements in
and out of bankruptcy alike, so they are no deviation. -/
theorem deviation_not_justified {G : Finset W.Being} {lD lA : C.Law} (h : Lex.Contract.Waste C G lD lA) (hT : BoundedTransfers C G)
    (hf : lA ∈ C.feasible) : ¬ C.Justified lD :=
  h.not_justified_bt hT hf

end Lex.Insolvency.Bounded

namespace Lex.Insolvency.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior mass expect_eq_lot lot cut_le cut_lt_min
  value_eq_states subset_upto prefers_of_expect superior_of_expect' act_ne_of_lt exists_bad exists_good Transfers
  Redistributable WithTransfers not_justified_of_redistribution total NoSurrenderEnforced PaternalismRules
  expect_le_of_floor not_superior_of_le not_superior_of_lt prob_nonneg' state_le_of_equalize_ge prefers_of_equalize_ge
  superior_of_equalize_ge Cut Waste not_justified_of_sure Choice)

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {ex lapse : C.Action} {p V D : ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(c) Judicial valuation is rejected where a market test is feasible (every chooser, given transfers within reach).** Let `G` be
the claimants. Under `lM` (options or an auction) the estate realizes `max V L` and shares it by absolute priority;
under `lV` (a court values the firm) it realizes no more, strictly less in a state where the valuation errs across
`L` (`misvalued_loss`) or the valuation dispute costs something, and nobody outside `G` gains: `Waste C G lV lM`. -/
theorem valuation_not_justified {G : Finset W.Being} {lV lM : C.Law} (h : Lex.Contract.Waste C G lV lM) (hT : BoundedTransfers C G)
    (hf : lM ∈ C.feasible) : ¬ C.Justified lV :=
  h.not_justified_bt hT hf

end Lex.Insolvency.Bounded

namespace Lex.Insolvency.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior mass expect_eq_lot lot cut_le cut_lt_min
  value_eq_states subset_upto prefers_of_expect superior_of_expect' act_ne_of_lt exists_bad exists_good Transfers
  Redistributable WithTransfers not_justified_of_redistribution total NoSurrenderEnforced PaternalismRules
  expect_le_of_floor not_superior_of_le not_superior_of_lt prob_nonneg' state_le_of_equalize_ge prefers_of_equalize_ge
  superior_of_equalize_ge Cut Waste not_justified_of_sure Choice)

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {k : W.Being} {gamble safe : C.Action}
  {Vs D θ Vh : ℝ}

open Lex.Contract (BoundedTransfers)

/-- **(d) The law without a duty to file is rejected (every chooser, given transfers within reach).** Let `G` be the owners and
creditors of a firm that is insolvent in the states considered. Under the duty to file (`lF`) control passes to the
creditors, who keep the safe value: `G`'s total is `Vs` in every state (`trustee_safe`). Without it (`lN`) the owners
gamble (`selfish_gambles`), and `G`'s total has a mean below `Vs`; nobody outside `G` gains. Where transfers within `G`
are possible (the price and terms of credit), `lN` is not justified: `lF` with each member's mean under `lN` plus an
equal share of the gain, paid for sure, is better for every member by every chooser's lights. -/
theorem noDuty_not_justified {G : Finset W.Being} {lN lF : C.Law} (hT : BoundedTransfers C G) (hf : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) (hsure : ∀ s, total C G lF s = Vs)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * Vs)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.sureShare C G lN Vs b)) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_sure hT hf hout hsure hmean hreach

end Lex.Insolvency.Bounded

