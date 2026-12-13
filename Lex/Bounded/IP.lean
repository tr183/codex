/-
Lex.Bounded.IP: the results of `Lex.IP` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.IP` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.IP
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.IP.Bounded
open Contract (Shareable exists_selfish superiorP_of_le not_superior_of_lt)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **BoundedTransfers give `Shareable`.** If within the group `G` every feasible law can be combined with any
budget-balanced scheme of lump-sum transfers (the core's one transfers premise, `Contract.BoundedTransfers`), then gains can
be shared out (`Shareable`), where there is a state. So every result below that assumes `Shareable C G` holds under
`Contract.BoundedTransfers C G`. -/
theorem shareable_of_transfers {G : Finset W.Being} [Nonempty C.State] (h : Contract.BoundedTransfers C G) :
    Shareable C G :=
  h.shareable

end Lex.IP.Bounded

