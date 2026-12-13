/-
Lex.Bounded.ContractsII: the results of `Lex.ContractsII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.ContractsII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.ContractsII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.ContractsII.Bounded
open Contract (PairNoBetter prefers_of_pair superior_of_pair sum_pair_le eventually_mem_pair total mass Transfers
  Redistributable not_justified_of_superior superior_of_paretoBetter exists_bad expect_le_of_floor superior_of_expect'
  expect_eq_lot cut_lt_min superior_asymm superior_irrefl not_justified_of_better sum_pair_lt_rest superior_of_pair_rest
  not_justified_of_insurable JointCost stands_of_harm exAnteFreedomStrict_of_harm)
open Lineages (ban_fails ban_not_in_order)
open Torts (bearerCost bearerCost_le bearerCost_lt by_control)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Posner and Rosenfield behind the veil: the loss on the superior risk bearer (every chooser weakly, the cautious
chooser strictly, given transfers within reach).** Where the contract is silent about an unforeseen event: under `lY` the loss falls
on `y`, whose welfare then varies with the state; under `lX` it falls on `x`, who prevents it or pools it over many
contracts, so the group's total is a sure `τ`, at least the mean total under `lY` (prevention or pooling costs `x` no
more than the expected loss: `bearerCost_le`). Where the price can move value within the group, `lY` is not justified.
A force majeure clause the parties agree on overrides the default (`Contracts.informed_agree`). -/
theorem superiorRiskBearer {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being} (hT : BoundedTransfers C G)
    (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, total C G lX s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lY s ≤ mass C * τ)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.sureShare C G lY τ b)) : ¬ C.Justified lY :=
  Contract.BoundedTransfers.not_justified_of_insurable hT hf hout hsure hmean hy hrisk hreach

end Lex.ContractsII.Bounded

