/-
Lex.Bounded.Family: the results of `Lex.Family` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Family` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Family
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Family.Bounded
open Contract (prefers_of_progressive superior_of_progressive transfer_superior not_justified_of_pairTotal
  not_superior_of_pairTotal noDisapproval protectsExAnte_of_zero not_protectsExAnte_of_spared
  not_mem_cascadeSuffering not_mem_cascade Harmless GuardianCheck)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.66(a)) Mutual consent is rejected where the spouses can share the gain (every chooser).** Under the one
transfers premise for the pair (the terms of exit and insurance can move welfare between them), unilateral divorce
with compensation is the veil's choice. -/
theorem DivorceRules.not_justified [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (h : DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hT : Contract.BoundedTransfers C {x, y}) (hlU : lU ∈ C.feasible) : ¬ C.Justified lM :=
  Contract.not_justified_of_pairTotal_bt hxy hT hlU h.rest h.total_le (h.holdout.imp fun _ hs => hs.2)

end Lex.Family.Bounded

namespace Lex.Family.Bounded
open Contract (prefers_of_progressive superior_of_progressive transfer_superior not_justified_of_pairTotal
  not_superior_of_pairTotal noDisapproval protectsExAnte_of_zero not_protectsExAnte_of_spared
  not_mem_cascadeSuffering not_mem_cascade Harmless GuardianCheck)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.66(b)) Compensation for the specific investment is required (every chooser, with transfers).** `lN` lets a
spouse leave without compensating the other's specific investment, `lC` requires compensation. Under `lC` the
investment is made (`cohen`), so the spouses' total is higher by its net return `gain s ≥ 0`, strictly in some state;
nobody else is worse off. With transfers between the spouses, `lN` is not justified. Without them the utilitarian
alone rejects it (`not_superior_of_pairTotal`). -/
theorem compensation_required [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.BoundedTransfers C {x, y}) (hlC : lC ∈ C.feasible)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) : ¬ C.Justified lN :=
  Contract.not_justified_of_pairTotal_bt hxy hT hlC hrest (fun s => by rw [htot]; linarith [hgain s])
    (hpos.imp fun s hs => by rw [htot]; linarith)

end Lex.Family.Bounded

namespace Lex.Family.Bounded
open Contract (prefers_of_progressive superior_of_progressive transfer_superior not_justified_of_pairTotal
  not_superior_of_pairTotal noDisapproval protectsExAnte_of_zero not_protectsExAnte_of_spared
  not_mem_cascadeSuffering not_mem_cascade Harmless GuardianCheck)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(004.67(a), (b)) The duty of support falls on the decider (every chooser, with transfers).** `lO` puts the duty
for a created being on another (`y`: the public, or a genetic donor whose choice did not cause the creation), `lD` on
the decider `x`. The created being's needs are met under both; under `lD` the decider takes care where care is
efficient (`care_choice`), so the pair's total is higher by the saving `gain s ≥ 0`, strictly in some state; nobody else
is worse off. With transfers between the two, `lO` is not justified. Neither genetics nor substrate enters: the duty
follows the decision (parentage by intention). Without transfers the utilitarian alone rejects `lO`
(`not_superior_of_pairTotal`). Whether to create at all changes who exists; that margin is `Lex.Population`'s. -/
theorem decider_duty [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.BoundedTransfers C {x, y}) (hlD : lD ∈ C.feasible)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) : ¬ C.Justified lO :=
  compensation_required hxy hT hlD htot hgain hpos hrest

end Lex.Family.Bounded

