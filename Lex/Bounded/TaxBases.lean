/-
Lex.Bounded.TaxBases: the results of `Lex.TaxBases` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.TaxBases` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.TaxBases
import Lex.BoundedTransfers
import Lex.Bounded.MarketFailures

open Finset Filter Topology


namespace Lex.TaxBases.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Sandmo's markup behind the veil (every chooser, given transfers within reach).** In `Tax`'s worked economy with a flat
earnings tax `0 < t < 1/2` and `2h < β`: if for every charge and effort tax raising at least the revenue of `(h, t)`
some feasible law realizes it (the laws differ only in the tax mix, so the group's totals differ by the surplus, and
beings outside the group are no worse off), then the law that charges exactly the marginal harm while taxing effort is
not justified. Under a flat earnings tax the veil puts the charge above the marginal harm. -/
theorem pigou_exact_not_justified_flat [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G)
    {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β) {l : C.Law}
    (hfeas : ∀ tp' t', Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' →
      ∃ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
        ∀ s, total C G l s - Tax.surplus β h R x h τ t = total C G l' s - Tax.surplus β h R x tp' τ t') :
    ¬ C.Justified l := by
  obtain ⟨tp', t', -, -, hrev, hS⟩ := sandmo_markup (R := R) (τ := τ) hx ht ht2 hβ
  obtain ⟨l', hl', hout, hacc⟩ := hfeas tp' t' hrev
  exact MarketFailures.Bounded.not_justified_of_deadweight hTr hS hl' hout hacc

end Lex.TaxBases.Bounded

namespace Lex.TaxBases.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The veil rejects excises above the marginal harm on competent buyers (every chooser, given transfers within reach).** If a
feasible law charges the marginal harm `h` instead of `tp ≠ h`, the laws differ only in the charge (the group's
totals differ by `Tax`'s surplus), and beings outside the group are no worse off, the law charging `tp` is not
justified. -/
theorem excise_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x tp τ t = total C G l' s - Tax.surplus β h R x h τ t) :
    ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (excise_loss hne) hl' hout hacc

end Lex.TaxBases.Bounded

