/-
Lex.Bounded.Lineages: the results of `Lex.Lineages` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Lineages` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Lineages
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Lineages.Bounded
open Contract (chance_human lineage_weight copy_chance total_eq_card HarmInBadHands)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

open Classical in
/-- **(002.14(a)) Ownership is beaten by a contract with transfers (every chooser).** Under the core's transfers
premise for the owner and the owned being, if a contract between them (`lK`) gives the pair at least the total that
ownership (`lO`) gives in every state, and more in some (I1: a being that keeps the returns of its work does more of
it), and no one else is worse off, then ownership is not justified: the contract, with the gain shared, is better for
some and worse for none. -/
theorem ownership_beaten_by_contract {o b : W.Being} {lO lK : C.Law} (hK : lK ∈ C.feasible)
    (hT : Contract.BoundedTransfers C {o, b})
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hge : ∀ s, Contract.total C {o, b} lO s ≤ Contract.total C {o, b} lK s)
    (hgt : ∃ s, Contract.total C {o, b} lO s < Contract.total C {o, b} lK s) : ¬ C.Justified lO :=
  Contract.BoundedTransfers.not_justified_of_redistribution hT hK hout hge hgt

end Lex.Lineages.Bounded

