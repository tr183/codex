/-
Lex.Bounded.Transport: the results of `Lex.Transport` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Transport` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Transport
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Transport.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le not_superior_of_floor
  not_superior_of_lt Transfers)

variable {X : Type*}

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.89) Between shipper and carrier the cheaper liability rule is chosen, given transfers within reach (every chooser).**
Shipper `x` and carrier `y` get together a common amount less a joint cost (care, losses left, the cost of declaring,
the cost of contracting around the rule: ContractsII's `JointCost`). Where the declared-value regime `lD` costs the
pair no more in any state and less in some than unlimited liability `lU`, and the freight can move value between them,
unlimited liability is not justified. Without transfers the utilitarian alone rejects it
(`Contract.JointCost.not_superior`). Consistent with transfers: `ContractsII.Models.hadley_model`; transfers needed:
`ContractsII.Models.hadley_no_transfers`. -/
theorem unlimitedCargo_not_justified [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lU lD κ c c') (hxy : x ≠ y) (hT : BoundedTransfers C {x, y}) (hf : lD ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lU :=
  h.not_justified_bt hxy hT hf hle hlt

end Lex.Transport.Bounded

namespace Lex.Transport.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le not_superior_of_floor
  not_superior_of_lt Transfers)

variable {X : Type*}

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.89) The nautical-fault and fire exemptions are rejected, given transfers within reach (every chooser).** Under the
exemption (`lE`) the carrier bears none of the losses from errors in navigation or management of the ship, which it
alone can avoid: its care is that of a carrier without liability (`cap_underdeters` with cap `0`), and the pair's
joint cost (care plus losses left, plus the cargo insurance the shipper buys instead) is no lower in any state and
higher in some than under carrier liability (`lL`). Given transfers through the freight, the exemption is not
justified. -/
theorem nauticalFault_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lE lL κ c c') (hxy : x ≠ y) (hT : BoundedTransfers C {x, y}) (hf : lL ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lE :=
  h.not_justified_bt hxy hT hf hle hlt

end Lex.Transport.Bounded

