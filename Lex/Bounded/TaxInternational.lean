/-
Lex.Bounded.TaxInternational: the results of `Lex.TaxInternational` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.TaxInternational` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.TaxInternational
import Lex.BoundedTransfers
import Lex.Bounded.MarketFailures

open Finset Filter


namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The one veil rejects a wedge on the mobile normal return (every chooser, given transfers within reach).** Let the laws `l`
and `l'` differ only in how the normal return to mobile capital is taxed, so that the group's total welfare is the
world output of `§2` plus the same remainder: under `l` investors face a wedge `d ≠ 0` between two sources (source
taxes at different rates, a deduction, a limited credit, or deferral through an entity abroad), under `l'` none
(residence taxation with a full credit, or no tax on the normal return). If transfers across the group are
feasible and beings outside it are no worse off, `l` is not justified when `l'` is feasible. -/
theorem wedge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {a₁ a₂ K d : ℝ} (hd : d ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K d) = total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) :
    ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (location_loss_pos hd) hl' hout hacc

end Lex.TaxInternational.Bounded

namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The one veil rejects the national rule (every chooser, given transfers within reach).** A law under which owners invest at
the national allocation `a₁ - (1 - s) a₂` (the deduction system) is not justified against the law at the world's
allocation `a₁ - a₂` (the credit), wherever the foreign tax `s a₂` is not zero: the foreign tax is welfare of beings
abroad, who sit behind the same veil (Chapter 7, Article I1). -/
theorem national_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {a₁ a₂ s K : ℝ} (hs : s * a₂ ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, total C G l st - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      total C G l' st - worldY a₁ a₂ K (a₁ - a₂)) :
    ¬ C.Justified l := by
  have hlt : worldY a₁ a₂ K (a₁ - (1 - s) * a₂) < worldY a₁ a₂ K (a₁ - a₂) := by
    have := national_rule_loss a₁ a₂ s K
    have : 0 < (s * a₂) ^ 2 := by positivity
    linarith
  exact MarketFailures.Bounded.not_justified_of_deadweight hTr hlt hl' hout hacc

end Lex.TaxInternational.Bounded

namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The one veil rejects an unreached base (every chooser, given transfers within reach).** Let `l` leave a share `1 - θ` of
the tax `t R` unreached (rents taxed only by the owners' residence; a residence tax without information from the
sources), the shortfall raised by distorting taxes at the marginal excess burden `μ > 0`, and let `l'` reach the
whole base (source taxation of the rent; automatic exchange of information) at the cost `c`. If
`c < μ (1 - θ) t R`, `l` is not justified when `l'` is feasible. -/
theorem reach_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {μ θ t R c : ℝ} (hc : c < μ * ((1 - θ) * (t * R))) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-(μ * ((1 - θ) * (t * R)))) = total C G l' s - (-c)) :
    ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

end Lex.TaxInternational.Bounded

namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The costlier pricing rule is rejected (every chooser, given transfers within reach; Lex.Simplicity's trade-off).** Among
rules for dividing a group's profit (arm's length, formula apportionment, destination-based cash flow, or none),
let `l` cost `cA` in total (administration, compliance, residual shifting priced at `μ`, the formula's wedge) and
`l'` cost `cR < cA`. Then `l` is not justified when `l'` is feasible. Which rule is cheapest is a question of fact. -/
theorem costlier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {cA cR : ℝ} (hc : cR < cA) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-cA) = total C G l' s - (-cR)) : ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

end Lex.TaxInternational.Bounded

namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The one veil rejects deferral through entities abroad (every chooser, given transfers within reach).** A law under which
income the residence taxes at `τ > 0` accumulates `n ≥ 1` periods untaxed in an entity abroad (at the normal return
`r > 0`) leaves the wedge `τ - τ/(1 + r)^n` between investing through the entity and directly; against current
inclusion (a CFC rule) or an interest charge on deferral, which leave none, it is not justified. -/
theorem deferral_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {a₁ a₂ K τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  wedge_not_justified hTr (deferral_wedge_pos hτ hr hn).ne' hl' hout hacc

end Lex.TaxInternational.Bounded

namespace Lex.TaxInternational.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The one veil rejects an exit charge other than the net fiscal loss (every chooser, given transfers within reach).** Let `l`
charge a leaver `x` and `l'` charge `F`, the net loss its leaving causes all others, the laws differing only in the
charge. Where the leaver's gain `g` lies so that the charges lead to different choices with
`exitW g F x < exitW g F F` (by `exit_charge_unique` such a `g` exists for every `x ≠ F`), `l` is not justified when
`l'` is feasible. Too high a charge is a restriction on leaving that protects no one (Lex.Polities'
`leave_fails_weighing`); too low a charge makes leaving a tax shelter. -/
theorem exit_charge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : BoundedTransfers C G) {l l' : C.Law}
    {g F x : ℝ} (hlt : exitW g F x < exitW g F F) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - exitW g F x = total C G l' s - exitW g F F) : ¬ C.Justified l :=
  MarketFailures.Bounded.not_justified_of_deadweight hTr hlt hl' hout hacc

end Lex.TaxInternational.Bounded

