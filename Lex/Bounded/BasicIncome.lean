/-
Lex.Bounded.BasicIncome: the results of `Lex.BasicIncome` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.BasicIncome` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.BasicIncome
import Lex.BoundedTransfers
import Lex.Bounded.MarketFailures

open Finset Filter


namespace Lex.BasicIncome.Bounded
open Contract
open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(c) Rents first replace distorting taxes; the dividend is the rent beyond the spending (every chooser, given
transfers).** Let the law `lD` pay the dividend `D'` and the law `l0` the dividend `D < D'`, with spending `R` and rents
`X` the same, and differ only in that (so the group's totals differ by the burdens). If the larger dividend needs a
distorting tax, `lD` is not justified: with transfers the excess burden saved can be shared so that nobody loses. -/
theorem dividend_before_needs_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G)
    {lD l0 : C.Law} {X R D D' : ℝ} (hl0 : l0 ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, total C G lD s + divBurden X R D' = total C G l0 s + divBurden X R D)
    (hD : D < D') (hpos : 0 < R - X + D') : ¬ C.Justified lD :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (S := -divBurden X R D') (S' := -divBurden X R D)
    (by linarith [divBurden_lt (X := X) (R := R) hD hpos]) hl0 hout (fun s => by linarith [hacc s])

end Lex.BasicIncome.Bounded

