/-
Lex.Bounded.Obligations: the results of `Lex.Obligations` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Obligations` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Obligations
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Obligations.Bounded
open Contract (not_justified_of_superior superior_of_paretoBetter not_justified_of_better exists_bad superior_irrefl
  superior_asymm Transfers JointCost paretoBetter_of_pair)
open Torts (bearerCost bearerCost_le)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The rule that puts a risk on the costlier avoider is not justified, given transfers within reach (every chooser).** Two
parties `x`, `y` (principal and third party; or agent and third party) get together a common amount less a joint
cost: `cE` under the rule `lE` that puts the risk on the costlier avoider, `cB < cE` under the rule `lB` that puts it
on the cheaper (`Contract.JointCost`); every other being is no worse off under `lB`; the terms between them can
move value (`BoundedTransfers C {x, y}`). Then `lE` is not justified (`JointCost.not_justified_bt`). Readings: (a) apparent
authority binds the principal that is the cheaper avoider; (b) the agent beyond its authority is liable to the third
party (`agent_avoids_free`); (d) the controller of an AI instrument is bound by its acts. -/
theorem cheaper_bearer_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law} {κ : C.State → ℝ}
    {cE cB : ℝ} (h : JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB)) (hxy : x ≠ y)
    (hT : BoundedTransfers C {x, y}) (hf : lB ∈ C.feasible) (hlt : cB < cE) (s₀ : C.State) : ¬ C.Justified lE :=
  h.not_justified_bt hxy hT hf (fun _ => hlt.le) ⟨s₀, hlt⟩

end Lex.Obligations.Bounded

namespace Lex.Obligations.Bounded
open Contract (not_justified_of_superior superior_of_paretoBetter not_justified_of_better exists_bad superior_irrefl
  superior_asymm Transfers JointCost paretoBetter_of_pair)
open Torts (bearerCost bearerCost_le)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(b) The contract under the veil rejects a claim for unrequested benefits where the parties could contract
(every chooser, given transfers within reach).** If the claim law `lC` and the law without it `lN` differ for the conferrer `x` and
the recipient `y` only by their joint surplus (`JointCost` with common amount `0` and costs the negated surpluses),
and some conferral is worth less to the recipient than it costs while the award covers the cost, `lC` is not
justified. -/
theorem unrequested_not_justified [DecidableEq W.Being] {x y : W.Being} {lC lN : C.Law} {v c m : ℝ}
    (h : JointCost C x y lC lN (fun _ => 0) (fun _ => - claimSurplus v c m) (fun _ => - contractSurplus v c))
    (hxy : x ≠ y) (hT : BoundedTransfers C {x, y}) (hf : lN ∈ C.feasible) (hvc : v < c) (hcm : c ≤ m) (s₀ : C.State) :
    ¬ C.Justified lC :=
  h.not_justified_bt hxy hT hf (fun _ => neg_le_neg (claim_le_contract v c m))
    ⟨s₀, neg_lt_neg (claim_forces_loss hvc hcm)⟩

end Lex.Obligations.Bounded

