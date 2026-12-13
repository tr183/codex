/-
Lex.Bounded.PropertyII: the results of `Lex.PropertyII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.PropertyII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.PropertyII
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.PropertyII.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(a) The rule that puts the loss on the dearer avoider is not justified, given transfers within reach (every chooser).** The
owner `o` and buyer `bu` share a total `κ s` less the cost of the loss rule. Under `lD` the loss falls on the party
whose avoidance costs `b`, under `lC` on the party whose avoidance costs `a < b`, with `a < L`. With transfers between
them (the price adjusts), `lD` is not justified. Entrusted goods: the owner chose whom to trust, so `a` is the owner's
and the good-faith buyer wins. Stolen goods: the owner cannot cheaply prevent theft, while the buyer can check where
the goods came from, so `a` is the buyer's and the owner wins. -/
theorem dearerAvoider_not_justified [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being} (hT : BoundedTransfers C {o, bu}) {lD lC : C.Law}
    (hC : lC ∈ C.feasible) {κ : C.State → ℝ} {a b L : ℝ} (hab : a < b) (haL : a < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, total C {o, bu} lD s = κ s - borne b L) (hCt : ∀ s, total C {o, bu} lC s = κ s - borne a L) :
    ¬ C.Justified lD :=
  Contract.costlier_not_justified_bt hT hC hout hD hCt (cheaper_avoider_lt hab haL)

end Lex.PropertyII.Bounded

namespace Lex.PropertyII.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(a), (c) Rent control is not justified, given transfers within reach (every chooser).** Under the ceiling `lc` the landlords
and tenants `G` share their total under the market law `lm` less the deadweight loss `dw > 0` (fewer homes, homes
held by those who value them less). With transfers among them (housing allowances paid through the tax-and-transfer
system, `Contract.BoundedTransfers`), the market law with the transfers that give the tenants what the ceiling gave them is
better for some being and worse for none. The redistributive aim is met by transfers, not by a price ceiling
(Lex.DoubleDistortion, B53). -/
theorem rentControl_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : BoundedTransfers C G) {lc lm : C.Law}
    (hm : lm ∈ C.feasible) {κ : C.State → ℝ} {dw : ℝ} (hdw : 0 < dw)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, total C G lc s = κ s - dw)
    (hmk : ∀ s, total C G lm s = κ s) : ¬ C.Justified lc :=
  Contract.costlier_not_justified_bt hT hm hout hc (y := 0) (fun s => by rw [hmk s]; ring) hdw

end Lex.PropertyII.Bounded

