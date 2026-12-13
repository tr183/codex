/-
Lex.Bounded.Utilities: the results of `Lex.Utilities` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Utilities` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Utilities
import Lex.BoundedTransfers

open Finset


namespace Lex.Utilities.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Rate-of-return regulation is not justified where a cap with quality standards costs less than its waste (every
chooser, given transfers within reach).** Under rate of return the market's surplus is `x - Wst` (the cost of the capital bias and
of the cuts not made, `aj_inefficient`, `ror_never_invests`); under a price cap with quality standards it is `x - e`
(the cost of the standards and of monitoring). If `e < Wst`, rate of return is not justified. Conversely, where the
cap's costs exceed the waste, the cap is not justified (the same theorem with the roles exchanged). -/
theorem ror_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRor lCap : C.Law}
    {x Wst e : ℝ} (hT : Contract.BoundedTransfers C G) (hC : lCap ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) (he : e < Wst) : ¬ C.Justified lRor :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hC hR hCp hout (by linarith)

end Lex.Utilities.Bounded

namespace Lex.Utilities.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Access at cost is not justified where it admits a less efficient entrant (every chooser, given transfers within reach).**
With the retail price regulated (its margin covering the fixed cost), access at cost admits an entrant with
`cI < cE ≤ cI + m` (`costAccess_admits_inefficient`), wasting `(cE - cI) qE` (`entry_cost_change`); the ECPR admits only
efficient entrants (`ecpr_admits_iff`) at an administrative cost `e`. If `e < (cE - cI) qE`, access at cost is not
justified. -/
theorem costAccess_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lCost lEcpr : C.Law}
    {x cE cI qE e : ℝ} (hT : Contract.BoundedTransfers C G) (hE : lEcpr ∈ C.feasible)
    (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE)) (hEc : Contract.Surplus C G k0 lEcpr (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b) (he : e < (cE - cI) * qE) :
    ¬ C.Justified lCost :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hE hC hEc hout (by linarith)

end Lex.Utilities.Bounded

namespace Lex.Utilities.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A uniform mark-up is not justified where Ramsey mark-ups are feasible (every chooser, given transfers within reach).** If the
uniform mark-up's deadweight loss `Du` exceeds the Ramsey loss `Dr` (`ramsey_strict`) by more than the administrative
cost `e` of the differentiated tariff, the uniform tariff is not justified. The same holds for financing from general
revenue at the excess burden `λ F` where `Dr + e < λ F`. -/
theorem uniform_markup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {x Du Dr e : ℝ} (hT : Contract.BoundedTransfers C G) (hR : lR ∈ C.feasible)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (he : Dr + e < Du) : ¬ C.Justified lU :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hR hUs hRs hout (by linarith)

end Lex.Utilities.Bounded

namespace Lex.Utilities.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A cross-subsidy is not justified where a direct subsidy costs less (every chooser, given transfers within reach).** Under a
cross-subsidy the market loses `Dx` (the mark-up's deadweight loss on the subsidizing service, and either the efficient
entry an entry ban forgoes or the inefficient entry it invites, `cream_skim`); under a direct subsidy it loses
`λ S + e` (the excess burden of raising the subsidy `S` and the cost of the auction that allocates it). If
`λ S + e < Dx`, the cross-subsidy is not justified. -/
theorem crossSubsidy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {x Dx lam S e : ℝ} (hT : Contract.BoundedTransfers C G) (hD : lD ∈ C.feasible)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : ¬ C.Justified lX :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hD hXs hDs hout (by linarith)

end Lex.Utilities.Bounded

