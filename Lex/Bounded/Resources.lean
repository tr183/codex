/-
Lex.Bounded.Resources: the results of `Lex.Resources` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.Resources` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.Resources
import Lex.BoundedTransfers

open Finset


namespace Lex.Resources.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A transfer rule without the harm charge is not justified (every chooser, given transfers within reach).** In a basin (the
group `G`: holders, buyers, downstream users) where the transfers made under a rule `lX` (free transfer, or the
no-injury bar) give the total `κ s + gX`, and the charge rule `lH` gives `κ s + gH` with `gX < gH` (`freeTrade_strict`,
`noInjury_strict`, summed over the transfers proposed), `lX` is not justified. -/
theorem transferRule_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lX lH : C.Law}
    {gX gH : ℝ} (hT : BoundedTransfers C G) (hH : lH ∈ C.feasible) (hX : ∀ s, total C G lX s = κ s + gX)
    (hHt : ∀ s, total C G lH s = κ s + gH) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hg : gX < gH) : ¬ C.Justified lX :=
  BoundedTransfers.not_justified_of_surplus hT hH hX hHt hout hg

end Lex.Resources.Bounded

namespace Lex.Resources.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Free water is not justified where cash is feasible (every chooser, given transfers within reach).** In a group of `N` users
(and the taxpayers who fund supply), free water loses `p²/2` per user against cash of the same cost with water at its
cost `p` (`cash_beats_free`, `CostBenefit.misprice_loss` with `m = p`). If `p ≠ 0` (water is scarce or costly) and nobody outside
the group gains from free water, free water is not justified. The affordability aim is met by cash or by an
inframarginal free block (`freeBlock_best`), never by a zero price at the margin. -/
theorem freeWater_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lF lC : C.Law}
    {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) (hT : BoundedTransfers C G) (hC : lC ∈ C.feasible)
    (hF : ∀ s, total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) : ¬ C.Justified lF := by
  refine BoundedTransfers.not_justified_of_surplus hT hC hF hCt hout ?_
  have := CostBenefit.misprice_loss_pos (m := 0) hp
  simp only [sub_zero] at this
  have := mul_pos hN this
  linarith

end Lex.Resources.Bounded

namespace Lex.Resources.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **A capped market without a correct capacity payment is not justified where scarcity pricing is feasible (every
chooser, given transfers within reach).** Under the cap the units of social value `Vm > 0` that do not pay are not built
(`missing_money`); under scarcity pricing (or the cap with the payment of `capacity_payment_restores`) they are,
at the administrative cost `e` of the scarcity price or the mechanism. Where `e < Vm`, the capped market is not
justified. -/
theorem missingMoney_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lCap lS : C.Law}
    {Vm e : ℝ} (hT : BoundedTransfers C G) (hS : lS ∈ C.feasible) (hCap : ∀ s, total C G lCap s = κ s + -Vm)
    (hSt : ∀ s, total C G lS s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lCap s b ≤ C.welfare lS s b)
    (he : e < Vm) : ¬ C.Justified lCap :=
  BoundedTransfers.not_justified_of_surplus hT hS hCap hSt hout (by linarith)

end Lex.Resources.Bounded

namespace Lex.Resources.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **One zonal price is not justified where nodal prices are feasible (every chooser, given transfers within reach).** Where the
siting and dispatch losses of the zonal market, `Lz` (`zonal_misplaces`, summed with the redispatch inefficiency),
exceed the administrative cost `e` of nodal prices (with hedges such as financial transmission rights), the zonal
market is not justified. The congestion rents of the nodal market are part of the group's total and are shared by
the transfers premise. -/
theorem zonal_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lZ lN : C.Law} {Lz e : ℝ}
    (hT : BoundedTransfers C G) (hN : lN ∈ C.feasible) (hZ : ∀ s, total C G lZ s = κ s + -Lz)
    (hNt : ∀ s, total C G lN s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b)
    (he : e < Lz) : ¬ C.Justified lZ :=
  BoundedTransfers.not_justified_of_surplus hT hN hZ hNt hout (by linarith)

end Lex.Resources.Bounded

namespace Lex.Resources.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **Price supports are not justified where direct transfers are feasible (every chooser, given transfers within reach).** In the
group of `N` farmers and the taxpayers and consumers who fund them, a support price `P ≠ p₀` loses
`N (P - p₀)²/2` (`support_net_loss`); a direct transfer giving the farmers the same income loses nothing. The
support is not justified: the redistribution it achieves is made by transfers (B53; `DoubleDistortion`). -/
theorem priceSupport_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lS lD : C.Law}
    {N P p₀ : ℝ} (hN : 0 < N) (hP : P ≠ p₀) (hT : BoundedTransfers C G) (hD : lD ∈ C.feasible)
    (hS : ∀ s, total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) (hDt : ∀ s, total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) : ¬ C.Justified lS := by
  refine BoundedTransfers.not_justified_of_surplus hT hD hS hDt hout ?_
  have := mul_pos hN (CostBenefit.misprice_loss_pos hP)
  linarith

end Lex.Resources.Bounded

