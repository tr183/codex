/-
Lex.Bounded.Treaties: the results of `Lex.Treaties` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Treaties` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Treaties
import Lex.BoundedTransfers
import Lex.Bounded.ContractsII

open Finset Filter


namespace Lex.Treaties.Bounded
open Contract (expect_mono Harms nets_of_finite mean_split)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(e) Change of circumstances (every chooser weakly, the cautious chooser strictly, given transfers within reach).** Where a
treaty is silent about an unforeseen change: under `lY` its loss falls on the party `y`, whose welfare then varies with
the state; under `lX` on the party that prevents it or pools it, so that the parties' total is a sure `τ`, at least the
mean under `lY`. With transfers among the parties (`Contract.BoundedTransfers`), `lY` is not justified
(`ContractsII.Bounded.superiorRiskBearer`). A clause the parties agreed on overrides the default. -/
theorem change_of_circumstances {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being}
    (hT : Contract.BoundedTransfers C G) (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, Contract.total C G lX s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lY s ≤ Contract.mass C * τ) (hy : y ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.sureShare C G lY τ b)) : ¬ C.Justified lY :=
  ContractsII.Bounded.superiorRiskBearer hT hf hout hsure hmean hy hrisk hreach

end Lex.Treaties.Bounded

