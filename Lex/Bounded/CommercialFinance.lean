/-
Lex.Bounded.CommercialFinance: the results of `Lex.CommercialFinance` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CommercialFinance` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CommercialFinance
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.CommercialFinance.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le Transfers total Waste Cut Choice
  Saving Costlier)
open Insolvency (Race breakEven breakEven_spec breakEven_lt)

variable {W : World} {C : Contract W} {l l' lS lN : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {κ : C.State → ℝ} {G : Finset W.Being}

open Lex.Contract (BoundedTransfers)

/-- **Secret liens are rejected where later lenders cannot verify (every chooser, given transfers within reach).** Where they
cannot see the lien, it moves value to its holder (`secret_lien_transfer`) and lenders who cannot tell ration or
overprice credit for every debtor: the group of debtor and creditors gets less in total (premise `Costlier`). Given
transfers, the law is not justified; without them the utilitarian still rejects it (`Costlier.not_superior`). -/
theorem hiddenLien_not_justified (h : Lex.Contract.Costlier C G lS lN κ) (hT : BoundedTransfers C G) (hf : lN ∈ C.feasible) :
    ¬ C.Justified lS :=
  h.not_justified_bt hT hf

end Lex.CommercialFinance.Bounded

namespace Lex.CommercialFinance.Bounded
open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le Transfers total Waste Cut Choice
  Saving Costlier)
open Insolvency (Race breakEven breakEven_spec breakEven_lt)

variable {W : World} {C : Contract W} {l lR lS lA lD : C.Law} {s : C.State} {b d : W.Being} {a a' : C.Action}
  {p g : ℝ} {G : Finset W.Being} {m : C.State → ℝ} {w0 : ℝ} {κ : C.State → ℝ}

open Lex.Contract (BoundedTransfers)

/-- **A non-pro-rata exchange is a deviation from priority, rejected given transfers within reach** (every chooser): where it
costs the group of debtor and creditors (the costs of the race, value lost to a priming deal), it is waste
(Lex.Insolvency's `deviation_not_justified`, through `Contract.Costlier.waste`). -/
theorem uptier_not_justified (h : Lex.Contract.Costlier C G lD lA κ) (hT : BoundedTransfers C G) (hf : lA ∈ C.feasible) :
    ¬ C.Justified lD :=
  h.not_justified_bt hT hf

end Lex.CommercialFinance.Bounded

