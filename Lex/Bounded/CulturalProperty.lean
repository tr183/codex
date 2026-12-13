/-
Lex.Bounded.CulturalProperty: the results of `Lex.CulturalProperty` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CulturalProperty` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CulturalProperty
import Lex.BoundedTransfers
import Lex.Bounded.PropertyII

open Finset Filter Topology


namespace Lex.CulturalProperty.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A stolen or looted work stays its owner's against a good-faith buyer, given transfers within reach (every chooser).** The
owner `o` could have prevented the theft only at a cost `a` (guards, insurance against theft are dearer than the loss
for most works); the buyer `bu` can check the work's provenance (a register of stolen works, the seller's records) at
a cost `k < a`, and checking is worth it (`k < L`). With transfers between owner and buyer (the price adjusts), the
rule `lKeep` that lets the buyer keep the work, which puts the loss on the owner, is not justified; the rule
`lReturn`, which returns the work and leaves the buyer to sue its seller, beats it. A restatement of
`PropertyII.Bounded.dearerAvoider_not_justified` for cultural property. -/
theorem stolenWork_owner_wins [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    (hT : BoundedTransfers C {o, bu}) {lKeep lReturn : C.Law} (hR : lReturn ∈ C.feasible) {κ : C.State → ℝ}
    {k a L : ℝ} (hka : k < a) (hkL : k < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, total C {o, bu} lReturn s = κ s - PropertyII.borne k L) :
    ¬ C.Justified lKeep :=
  PropertyII.Bounded.dearerAvoider_not_justified hT hR hka hkL hout hK hRt

end Lex.CulturalProperty.Bounded

namespace Lex.CulturalProperty.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A ban whose public value is below the owner's loss is not justified, given transfers within reach (every chooser).** The
owner and the polity's members `G` share a total `κ s` plus the arrangement's surplus: `vd + g` under the ban `lB`,
`optionSurplus vf vd g` under the purchase option `lO`. With transfers among them (the polity pays the price from
general revenue) and nobody outside `G` worse off, a ban with `vd + g < vf` is not justified. -/
theorem costlyBan_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : BoundedTransfers C G) {lB lO : C.Law}
    (hO : lO ∈ C.feasible) {κ : C.State → ℝ} {vf vd g : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, total C G lB s = κ s + (vd + g)) (hOt : ∀ s, total C G lO s = κ s + optionSurplus vf vd g)
    (hlt : vd + g < vf) : ¬ C.Justified lB :=
  Contract.costlier_not_justified_bt hT hO hout (x := -(vd + g)) (y := -optionSurplus vf vd g)
    (fun s => by rw [hB s]; ring) (fun s => by rw [hOt s]; ring) (by have := option_gt_ban hlt; linarith)

end Lex.CulturalProperty.Bounded

