/-
Lex.Bounded.Transitions: the results of `Lex.Transitions` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Transitions` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Transitions
import Lex.BoundedTransfers

open Finset


namespace Lex.Transitions.Bounded
open Contract

open Lex.Contract (BoundedTransfers)

/-- **Permanent grandfathering is rejected (every chooser, given transfers within reach).** If the group's total under permanent
grandfathering is `κ s` less its cost, and under the transitional schedule `κ s` less the (strictly smaller) efficient
cost, with no one outside the group worse off, the permanent exemption is not justified
(`Contract.costlier_not_justified_bt`). -/
theorem permanent_grandfathering_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} (hT : BoundedTransfers C G) {lP lE : C.Law} (hlE : lE ∈ C.feasible) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, total C G lE s = κ s - gfCost P (effSet P h c) h c) {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    ¬ C.Justified lP :=
  Contract.costlier_not_justified_bt hT hlE hout hP hE (permanent_lt ht hlt)

end Lex.Transitions.Bounded

