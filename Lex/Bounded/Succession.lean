/-
Lex.Bounded.Succession: the results of `Lex.Succession` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Succession` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Succession
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.Succession.Bounded
open Contract

variable {ι α : Type*} [DecidableEq α]

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.72(a)) A minority default is not justified, given transfers within reach (every chooser).** The laws `lDef x` differ
only in the intestate default `x`. The beings `G` (the decedents and their heirs) have in every state the common total
`κ s` less the cost of the default (`defaultCost`), and nobody outside `G` is worse off under the default `d`. If fewer
decedents want `d'` than want `d`, then under the core's transfers premise the default `d'` is not justified:
intestate succession follows what most decedents would choose. -/
theorem minority_default_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : BoundedTransfers C G)
    {D : Finset ι} {wish : ι → α} {k : ℝ} (hk : 0 < k) {lDef : α → C.Law} {d d' : α} (hd : lDef d ∈ C.feasible)
    {κ : C.State → ℝ} (htot : ∀ x s, total C G (lDef x) s = κ s - defaultCost D wish k x)
    (hout : ∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hfew : followers D wish d' < followers D wish d) : ¬ C.Justified (lDef d') :=
  Contract.costlier_not_justified_bt hT hd hout (htot d') (htot d) ((defaultCost_lt_iff hk).2 hfew)

end Lex.Succession.Bounded

namespace Lex.Succession.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.72(b)) No forced share for adults who can support themselves, given transfers within reach (every chooser).** Under
`ForcedShare` and the core's transfers premise for `G`, the forced share is not justified: whatever equalizing it does,
the tax-and-transfer system does without the distortion. Without transfers the choosers split
(`Models.forcedShare_needs_transfers`). -/
theorem ForcedShare.not_justified [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law} {κ : C.State → ℝ} {d : ℝ}
    (h : ForcedShare C G lN lF κ d) (hT : BoundedTransfers C G) (hN : lN ∈ C.feasible) : ¬ C.Justified lF :=
  Contract.costlier_not_justified_bt hT hN h.outside (x := d) (y := 0) h.forced_total
    (fun s => by rw [h.free_total]; ring) h.cost_pos

end Lex.Succession.Bounded

