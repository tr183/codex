/-
Lex.Bounded.Immigration: the results of `Lex.Immigration` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Immigration` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Immigration
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.Immigration.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Points, quotas and free entry are not justified where a charge at the external cost is feasible and excludes no
mover worth admitting** (008.60; every chooser, given transfers within reach; `Contract.BoundedTransfers.not_justified_of_surplus`). Under
`lQ` the entrants are `S` (chosen by points, by lot, or all applicants), and the total welfare of the beings concerned
(`G`: the applicants and the receiving members) is a constant plus `admitSurplus S v e`; under `lC` a charge at the
external cost admits the movers that gain more than it, and the total is the same constant plus `chargeSurplus N v e`.
If `lQ` excludes some mover whose gain exceeds its external cost, `lQ` is not justified: `lC`, with the gain shared
out, is better for some being and worse for none. -/
theorem quota_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} (hT : Contract.BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (admitSurplus S v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hS : S ⊆ N) {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : ¬ C.Justified lQ :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlC hQ hC hout (admit_lt_charge_of_excluded hS hi hiS hv)

end Lex.Immigration.Bounded

namespace Lex.Immigration.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Free entry without a charge is not justified where some mover's entry costs the others more than it gains**
(008.60; every chooser, given transfers within reach): the same theorem with `S = N` and an admitted mover with `v i < e i`. The
remedy is the charge, not a ban: the charge excludes exactly the movers a restriction would (I4(3)). -/
theorem free_entry_not_justified [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} (hT : Contract.BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lF (admitSurplus N v e))
    (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) {i : ι} (hi : i ∈ N) (hv : v i < e i) :
    ¬ C.Justified lF :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlC hF hC hout (admit_lt_charge_of_admitted subset_rfl hi hv)

end Lex.Immigration.Bounded

