/-
Lex.Bounded.TaxFinance: the results of `Lex.TaxFinance` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.TaxFinance` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.TaxFinance
import Lex.BoundedTransfers
import Lex.Bounded.MarketFailures

open Finset


namespace Lex.TaxFinance.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **No law that pays beings to restructure economically identical positions is justified (every chooser, given
transfers).** Let `l` treat two economically identical positions differently, so that beings in the group spend the
real cost `k > 0` restructuring, and let the feasible law `l'` tax them by one base and otherwise agree (the group's
total welfare under each is its surplus plus the same remainder; beings outside the group no worse off). If lump-sum
transfers within the group are feasible, `l` is not justified. -/
theorem Justified.no_costly_structuring [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G)
    {l l' : C.Law} {S k : ℝ} (hk : 0 < k) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (S - k) = total C G l' s - S) : ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

end Lex.TaxFinance.Bounded

