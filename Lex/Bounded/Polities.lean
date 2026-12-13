/-
Lex.Bounded.Polities: the results of `Lex.Polities` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Polities` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Polities
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Polities.Bounded
open Contract

open Classical

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A change of borders is judged by the total it gives the beings it affects** (every chooser; premise: transfers
within the affected group `G`, the core's one transfers premise). If the feasible law `l'` leaves every being outside
`G` no worse off than `l` and gives `G` at least `l`'s total in every state, more in some, then `l` is not justified:
`l'` with the gain shared out is better for some and worse for none. Read `l` as a secession and `l'` as the union,
or the other way round; a merger or an accession likewise. -/
theorem border_change_rejected {G : Finset W.Being} (hT : BoundedTransfers C G) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l :=
  Contract.BoundedTransfers.not_justified_of_redistribution hT hl' hout hge hgt

end Lex.Polities.Bounded

namespace Lex.Polities.Bounded
open Contract

open Classical

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Secession by the part alone is rejected where the remainder loses more** (every chooser; premise: transfers
within the part and the remainder). If every member of the seceding part `S` expects strictly more under secession
`lX` than under the union `lU`, a vote of `S` alone passes the secession (positive standing-weighted margin); yet
where the total of `S ∪ R` is lower under secession in every state, the secession is not justified. -/
theorem secession_by_part_rejected [Nonempty C.State] {S R : Finset W.Being} (hS : S.Nonempty)
    (hT : BoundedTransfers C (S ∪ R)) {lU lX : C.Law} (hU : lU ∈ C.feasible)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hloss : ∀ s, total C (S ∪ R) lX s < total C (S ∪ R) lU s) :
    0 < margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨Lex.Contract.margin_pos_of_all hS hgain, border_change_rejected hT hU hout (fun s => (hloss s).le)
    ⟨Classical.arbitrary _, hloss _⟩⟩

end Lex.Polities.Bounded

namespace Lex.Polities.Bounded
open Contract

open Classical

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The remainder's veto is rejected where secession raises the total** (every chooser; premise: transfers). If
every member of the remainder `R` expects strictly more under the union, a vote of `R` alone keeps the union; yet
where the total of `S ∪ R` is higher under secession in every state, the union is not justified. -/
theorem veto_by_remainder_rejected [Nonempty C.State] {S R : Finset W.Being} (hR : R.Nonempty)
    (hT : BoundedTransfers C (S ∪ R)) {lU lX : C.Law} (hX : lX ∈ C.feasible)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hgain : ∀ s, total C (S ∪ R) lU s < total C (S ∪ R) lX s) :
    0 < margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨Lex.Contract.margin_pos_of_all hR hkeep, border_change_rejected hT hX hout (fun s => (hgain s).le)
    ⟨Classical.arbitrary _, hgain _⟩⟩

end Lex.Polities.Bounded

