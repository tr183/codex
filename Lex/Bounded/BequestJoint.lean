/-
Lex.Bounded.BequestJoint: the results of `Lex.BequestJoint` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.BequestJoint` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.BequestJoint
import Lex.BoundedTransfers

open Finset


namespace Lex.BequestJoint.Bounded
open BenchmarkGapsII (bq famTot tauStar)

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

open Lex.Contract (BoundedTransfers)

/-- **(X8(2), (3)) Given transfers, every rate on the responsive part but `−1/β` is rejected (every chooser)**, in the
altruistic economy with unequal estates, a non-responsive part and the revenue paid out. The laws `inhL τ` tax the
responsive part at `τ` and the non-responsive part at `σ τ` (any rule: `σ τ = 1` for separate rates, `σ τ = τ` for one
rate on the whole estate); the group `G` of givers and heirs has, beside `κ s`, the families' welfare; the law at
`−1/β` is feasible and the laws differ for no one outside `G`. Some family has a responsive part. -/
theorem rate_not_justified [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law}
    {κ : C.State → ℝ} (hT : Contract.BoundedTransfers C G) (hf : inhL (-1 / β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    {τ : ℝ} (hτ : τ ≠ -1 / β) : ¬ C.Justified (inhL τ) :=
  Contract.BoundedTransfers.not_justified_of_total hT hf (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt hk hk1 hβ (σ τ) (σ (-1 / β)) hτ)

end Lex.BequestJoint.Bounded

