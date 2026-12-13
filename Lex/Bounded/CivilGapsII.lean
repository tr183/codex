/-
Lex.Bounded.CivilGapsII: the results of `Lex.CivilGapsII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CivilGapsII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CivilGapsII
import Lex.BoundedTransfers

open Finset


namespace Lex.CivilGapsII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **In the contract, given transfers within reach, the rule that loses more is not justified (every chooser)** (Article V4(5)).
The holder and the taker share a total `κ s` less the rule's loss; nobody else is worse off under the other rule.
With `liability_lt_of_large` or `property_lt_of_err_gt` this decides the choice wherever the court's error and the
cost of bargaining can be compared; which is larger is empirical. -/
theorem lossier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} {lX lY : C.Law} {κ : C.State → ℝ}
    {LX LY : ℝ} (hT : Contract.BoundedTransfers C G) (hlY : lY ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ s, Contract.total C G lX s = κ s + -LX) (hY : ∀ s, Contract.total C G lY s = κ s + -LY)
    (hlt : LY < LX) : ¬ C.Justified lX :=
  Contract.BoundedTransfers.not_justified_of_total hT hlY hout hX hY (by linarith)

end Lex.CivilGapsII.Bounded

