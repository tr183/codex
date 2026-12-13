/-
Lex.Bounded.Tax: the results of `Lex.Tax` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Tax` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Tax
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.Tax.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(a) The same from the one transfers premise (every chooser).** If every feasible law can be combined with any
budget-balanced scheme of lump-sum transfers within `G` (`Contract.BoundedTransfers`, which gives TU), a law that taxes effort
or charges environmental use at another rate than the marginal harm is not justified when the priority mix is
feasible. -/
theorem distorting_mix_not_justified_of_transfers [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G)
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l :=
  by
  have hlt := (priority β h R x hx tp τ t).2.1 hdist
  refine Contract.BoundedTransfers.not_justified_of_redistribution hTr hl' hout (fun s => ?_) ?_
  · linarith [hacc s]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, by linarith [hacc s]⟩

end Lex.Tax.Bounded

