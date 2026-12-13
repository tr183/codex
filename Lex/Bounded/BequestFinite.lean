/-
Lex.Bounded.BequestFinite: the results of `Lex.BequestFinite` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.BequestFinite` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.BequestFinite
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.BequestFinite.Bounded
open BenchmarkGapsII (bq famTot tauStar)
open BequestJoint (heirW giverW tauU)

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

open Lex.Contract (BoundedTransfers)

/-- **(X8(2), (3)) Given transfers, with `N ≥ 2` strategic families, every rate but `tauN β N` is rejected (every
chooser).** As Lex.BequestJoint's `rate_not_justified`, with each giver counting its heir's share of its own tax: the
law `inhL τ` gives the group `G` of givers and heirs, beside `κ s`, the equilibrium welfare; the law at `tauN β N` is
feasible and the laws differ for no one outside `G`. -/
theorem rate_not_justified_strat [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) (hN : 1 < (Fintype.card ι : ℝ)) {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} (hT : Contract.BoundedTransfers C G)
    (hf : inhL (tauN β (Fintype.card ι)) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hτ : τ ≠ tauN β (Fintype.card ι)) : ¬ C.Justified (inhL τ) :=
  Contract.BoundedTransfers.not_justified_of_total hT hf (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt_strat hk hk1 hβ hN (σ τ) (σ _) hτ)

end Lex.BequestFinite.Bounded

