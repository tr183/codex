/-
Lex.Bounded.Property: the results of `Lex.Property` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Property` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Property
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.Property.Bounded
open Contract (total WithTransfers Redistributable not_justified_of_redistribution not_justified_of_surplus
  exists_selfish value_eq_states sum_chooser_le subset_upto state_le_of_equalize prefers_of_equalize
  superior_of_equalize copies_human chance_eq_of_human)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-! `redistributable_of_transfers` has no bounded twin: premise R (a lump-sum transfer to every target) is exactly the unbounded premise, which has no model beside the core for a group of two or more; the bounded premise gives only the targets within reach. -/

end Lex.Property.Bounded

