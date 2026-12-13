/-
Lex.Bounded.ExportRenewal: the results of `Lex.ExportRenewal` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.ExportRenewal` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.ExportRenewal
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.ExportRenewal.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Only the best charge is justified, given transfers within reach** (every chooser; X33(2)(a)). Where a law charging exports
`g` and a feasible law charging `(a h + b f)/(a + b)` differ, for the group concerned, only in the world surplus of the
linear market abroad, and no one outside the group is worse off under the second, the first is not justified unless
`g` is the best charge. -/
theorem charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lg lB : C.Law} {κ : C.State → ℝ}
    {A b c a h f g : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hT : Contract.BoundedTransfers C G)
    (hlB : lB ∈ C.feasible) (hout : ∀ s x, x ∉ G → C.welfare lg s x ≤ C.welfare lB s x)
    (hg : ∀ s, total C G lg s = κ s + lWorld A b c a h g f)
    (hB : ∀ s, total C G lB s = κ s + lWorld A b c a h (exportCharge a b h f) f)
    (hne : g ≠ exportCharge a b h f) : ¬ C.Justified lg :=
  BoundedTransfers.not_justified_of_total hT hlB hout hg hB (export_charge_unique hb hc ha hne)

end Lex.ExportRenewal.Bounded

