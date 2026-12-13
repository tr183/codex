/-
Lex.Bounded.CorporationsIII: the results of `Lex.CorporationsIII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.CorporationsIII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.CorporationsIII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Liability for honest losses is rejected (every chooser, given transfers within reach).** The items are the entity's
decisions; `v s i` is the value of decision `i`. Under the business judgment rule the manager takes a decision exactly
when it has positive value (`bjr_aligned`): that law allocates efficiently. Under liability for honest losses the
manager rejects some decision of positive value (`liability_overcautious`); where that happens somewhere and nothing
else changes for beings outside the group, the liability law is not justified. -/
theorem outcomeLiability_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_justified_bt hX hE hout ⟨s, i, hi, Or.inr ⟨h1, h2⟩⟩ hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Deference to a conflicted decision is rejected (every chooser, given transfers within reach).** Where conflicted managers'
decisions get the same deference as disinterested ones, some transaction of negative value goes ahead
(`conflicted_approves_loss`); the law that reviews conflicted transactions for fairness, and defers otherwise,
allocates efficiently. -/
theorem deferConflicted_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_justified_bt hX hE hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩ hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go ok : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Deferring always to the board is rejected (every chooser, given transfers within reach).** The items are the entity's
claims; `v s i` is the value of pursuing claim `i` (deterrence and recovery, less the costs), and `ok s i` is the
demand rule's verdict (the board decides if a majority of it is disinterested, the court screens otherwise), which
sorts. Where a board of defendants drops a claim of positive value that the demand rule pursues
(`selfish_board_drops`), the law of unconditional deference is not justified. -/
theorem boardAlways_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go ok : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Letting any holder sue unscreened is rejected (every chooser, given transfers within reach).** Where a holder brings a
claim the demand rule would stop and whose value is negative (a suit without merit that extracts a settlement,
`Litigation.nuisance_pays_iff`, or one that costs the entity more than it returns), the law without the demand rule
is not justified. -/
theorem anyHolder_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inl h⟩ hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A ban on freeze-outs is rejected (every chooser, given transfers within reach).** The items are freeze-outs; `ok s i` is the
fair-price test (approved by the informed disinterested holders, or found fair by a court), which sorts
(`fairPrice_only_efficient`, `fairPrice_allows_efficient`). Where some freeze-out passes and adds value, the ban is
not justified. -/
theorem freezeoutBan_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified_bt hX hE hout herr hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **A cap on pay is rejected where it blocks valuable incentives (every chooser, given transfers within reach).** The items are
incentive contracts; `v s i` is the value of the effort the contract induces less its cost, and `ok s i` is the
owners' approval (`owners_approve_iff`), which sorts. Where the cap stops a contract the owners approve and of
positive value (`cap_blocks_effort`), the cap is not justified. -/
theorem payCap_not_justified {go : C.State → ι → Prop} (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified_bt hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

end Lex.CorporationsIII.Bounded

namespace Lex.CorporationsIII.Bounded
open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

variable {W : World} {C : Contract W}

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

open Lex.Contract (BoundedTransfers)

/-- **Reincorporation decided by the managers alone is rejected (every chooser, given transfers within reach).** The items are
reincorporations; `v s i` is the change in the entity's value. Managers who decide alone move to a law that lowers
value wherever their private gain exceeds their share of the loss (`manager_picks_bottom`); a vote of the
disinterested owners moves exactly when value rises (`Corporations.disinterested_adopts_iff`). Where the managers' rule lets a
value-lowering move through, it is not justified. -/
theorem managerReincorporation_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.BoundedTransfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  deferConflicted_not_justified hX hE hout herr hT hf

end Lex.CorporationsIII.Bounded

