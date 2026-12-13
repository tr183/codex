/-
Lex.Bounded.Associations: the results of `Lex.Associations` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Associations` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Associations
import Lex.BoundedTransfers

open Finset


namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Forced admission of a costly entrant is rejected (every chooser, given transfers within reach).** Under `lA` the association
must admit an entrant who values membership at `v` and adds congestion `c` to each of its `n` members; under `lE` it may
refuse. Where `v < c n` the law forcing admission has the lower surplus and is not justified. -/
theorem forcedAdmission_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lE : C.Law}
    {v c n x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlE : lE ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + entrySurplus v c n)) (hE : Contract.Surplus C G k0 lE x0)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lE s b) (hw : v < c * n) : ¬ C.Justified lA :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlE hA hE hout (by linarith [forced_entry_waste hw])

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **No duty to admit, at a sole gate, is rejected (every chooser, given transfers within reach).** Under `lN` an association may
refuse at will; under `lD` it must admit at a fee covering the entrant's cost, unless it shows a real interest
outweighing the refused being's loss. Where the refused being's loss `min V e` (its value of membership, capped by the
cost of the next-best association) exceeds the members' real interest `g`, `lN` is not justified. With a bottleneck
(`V ≤ e`) the condition is `g < V` (`bottleneck_admit_iff`). -/
theorem noDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hlt : g < min V e) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlD hN hD hout (by linarith [admitDuty_iff.2 hlt])

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A duty to admit is rejected where substitutes are close (every chooser, given transfers within reach).** In the setting of
`noDuty_not_justified`, where the members' real interest in choosing their company exceeds the refused being's loss
(`min V e < g`: a close substitute, a small association whose good is the members' relationships), the duty to admit is
not justified. -/
theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlN : lN ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hlt : min V e < g) : ¬ C.Justified lD :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlN hD hN hout (by linarith)

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Unreviewable association decisions are rejected where review is worth it (every chooser, given transfers within reach).**
Under `lD` courts defer entirely to the association's decisions; under `lR` they are reviewable. Where
`h < q r min L e`, `lD` is not justified. -/
theorem noReview_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlR : lR ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hlt : h < q * r * min L e) :
    ¬ C.Justified lD :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlR hD hR hout (by linarith [(Courts.review_worth_iff q r L e h).2 hlt])

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Review is rejected where exit is cheap (every chooser, given transfers within reach).** In the setting of
`noReview_not_justified`, where review costs more than it prevents (`q r min L e < h`), the law of review is not
justified: deference to associations one can leave cheaply. -/
theorem review_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlD : lD ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hlt : q * r * min L e < h) :
    ¬ C.Justified lR := by
  refine Contract.BoundedTransfers.not_justified_of_surplus hT hlD hR hD hout ?_
  have hx : Courts.withReview q r L e h = Courts.noReview q L e - q * r * min L e + h := by
    unfold Courts.withReview Courts.noReview
    ring
  linarith

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Expulsion without a hearing is rejected where the hearing is worth it (every chooser, given transfers within reach).** Under
`lS` an association may expel summarily (wrong expulsions at rate `e₀`); under `lH` only after notice of specific
charges and a hearing (rate `e₁`, cost `h`). Where `h < (e₀ - e₁) V`, `lS` is not justified. -/
theorem summaryExpulsion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlH : lH ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - e₀ * V)) (hH : Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) (hlt : h < (e₀ - e₁) * V) : ¬ C.Justified lS :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlH hS hH hout (by linarith [(expelHearing_iff e₀ e₁ V h).2 hlt])

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Non-uniform amendments without the consent of those burdened are rejected (every chooser, given transfers within reach).**
Under `lQ` a quota of units may adopt an amendment burdening some units more than their allocated interest (total
change `x0 + Δ`, with `Δ < 0`); under `lC` such an amendment needs the consent of the units it burdens (which they give
only when compensated, so it passes only when it raises the total; here it fails and the total stays `x0`). `lQ` is not
justified. -/
theorem nonuniform_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lQ lC : C.Law}
    {Δ x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hΔ : Δ < 0) : ¬ C.Justified lQ :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlC hQ hC hout (by linarith)

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Unfair terms from an exclusive representative are rejected (every chooser, given transfers within reach).** Under `lX` the
representative chosen by the majority may agree terms that move value from a minority of the unit to the majority
(by kind, by membership in the union, by an arbitrary seniority rule) at a net loss `d > 0`; under `lD` it owes every
worker of the unit fair representation. `lX` is not justified. -/
theorem unfairTerms_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {d x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlD : lD ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 - d)) (hD : Contract.Surplus C G k0 lD x0)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (hd : 0 < d) : ¬ C.Justified lX :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlD hX hD hout (by linarith)

end Lex.Associations.Bounded

namespace Lex.Associations.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A veto over rival competitions held by a federation with a stake is rejected (every chooser, given
transfers).** Under `lV` the federation authorizes rival competitions at its discretion and, having a stake `b > 0`,
refuses one that raises the sport's value by `E > 0` (`fed_refuses_value`); under `lC` authorization follows criteria
set in advance (transparent, objective, non-discriminatory, proportionate), applied subject to review by a body without
the stake, at cost `k < E`. `lV` is not justified. -/
theorem vetoByStake_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lV lC : C.Law}
    {E k x0 : ℝ} (hT : Contract.BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hk : k < E) : ¬ C.Justified lV :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlC hV hC hout (by linarith)

end Lex.Associations.Bounded

