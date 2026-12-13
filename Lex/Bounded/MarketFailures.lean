/-
Lex.Bounded.MarketFailures: the results of `Lex.MarketFailures` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.MarketFailures` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.MarketFailures
import Lex.BoundedTransfers

open Finset Filter Topology


namespace Lex.MarketFailures.Bounded
open Contract (superior_irrefl total Compensates TU paretoBetter_of_compensates exists_selfish not_superior_of_lt
  superior_of_groupState Regulation value_by_being sum_prob_add)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A pure deadweight loss is rejected (every chooser, given transfers within reach).** Let the law `l` and a feasible law `l'`
differ only in how revenue is raised, so that the group's total welfare under each is a clean economy's total surplus
(`S` under `l`, `S'` under `l'`) plus the same remainder, and leave the beings outside the group no worse off. If
lump-sum transfers within the group are feasible (`Contract.BoundedTransfers`) and `S < S'`, then `l` is not justified: the
gain can be shared so that every being is at least as well off and some better off. Every chooser. -/
theorem not_justified_of_deadweight [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.BoundedTransfers C G)
    {l l' : C.Law} {S S' : ℝ} (hlt : S < S') (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S') : ¬ C.Justified l := by
  refine Contract.BoundedTransfers.not_justified_of_redistribution hTr hl' hout (fun s => ?_) ?_
  · linarith [hacc s]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, by linarith [hacc s]⟩

end Lex.MarketFailures.Bounded

namespace Lex.MarketFailures.Bounded
open Contract (superior_irrefl total Compensates TU paretoBetter_of_compensates exists_selfish not_superior_of_lt
  superior_of_groupState Regulation value_by_being sum_prob_add)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **The veil rejects a price wedge (every chooser, given transfers within reach).** Under the hypotheses of `wedge_loss`: if the
law `l` leaves the choice at the wedge and a feasible law `l'` at the true price, the laws differ only in that (the
group's totals differ by the surplus `f · - q₀ ·` at the two choices), and beings outside the group are no worse off,
then `l` is not justified. It covers a tax on an intermediate input (`input_tax_loss`: VAT's credit chain, robots and
computation as inputs), a deduction at a rate other than the external benefit (`deduction_wrong_rate`), a reduced or
raised rate on one good where tastes are separable, and an excise above the harm on competent buyers. -/
theorem not_justified_of_wedge [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.BoundedTransfers C G) {f : ℝ → ℝ}
    {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo)) : ¬ C.Justified l :=
  not_justified_of_deadweight hTr (wedge_loss hx hd hxo hq) hl' hout hacc

end Lex.MarketFailures.Bounded

namespace Lex.MarketFailures.Bounded
open Finset
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A rule against a harmful conduct is required (every chooser, given transfers within reach).** In a market (the beings of
`G`: the sellers' owners, their buyers, the rivals) where a conduct the law leaves free lowers the market's surplus
by `D` (a deadweight loss, a foreclosed efficiency, a wasted cost), and a rule that forbids it there costs `e` to
administer and obey, the law without the rule is not justified whenever `e < D`: the law with the rule, its gain
shared out by transfers (Const. Art. 129), is better for some being and worse for none
(`Contract.BoundedTransfers.not_justified_of_surplus`). -/
theorem rule_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {x D e : ℝ} (hT : Contract.BoundedTransfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : ¬ C.Justified lFree :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hR hF hRu hout (by linarith)

end Lex.MarketFailures.Bounded

namespace Lex.MarketFailures.Bounded
open Finset
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A ban that reaches a harmless case is not justified (every chooser, given transfers within reach).** Where the conduct does
no harm (the single monopoly profit, no recoupment, buyers who can coordinate, an unconcentrated market), a ban that
reaches it still costs `e > 0` (enforcement, and the efficient conduct it chills), while a rule scoped to the harmful
cases costs nothing there. The ban that reaches the harmless case is not justified. -/
theorem ban_not_justified_of_harmless [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e : ℝ} (hT : Contract.BoundedTransfers C G) (hS : lScoped ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lBan (x - e)) (hSc : Contract.Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : ¬ C.Justified lBan :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hS hB hSc hout (by linarith)

end Lex.MarketFailures.Bounded

