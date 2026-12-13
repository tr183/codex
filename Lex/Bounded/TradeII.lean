/-
Lex.Bounded.TradeII: the results of `Lex.TradeII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.TradeII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.TradeII
import Lex.BoundedTransfers

open Finset Filter


namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.18) The large polity's optimal tariff is rejected (every chooser, given transfers within reach).** Whatever the tariff
`t ≠ 0` (the optimal `a/3` included), where the beings of both polities (`G`) get the world surplus of the market under
the tariff and under free trade, free trade with the gain shared out beats the tariff. -/
theorem largeTariff_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + worldSurplus a 0) (ht : t ≠ 0) : ¬ C.Justified lT :=
  Contract.BoundedTransfers.not_justified_of_total hT hlF hout hlT hlF' (by rw [world_loss]; linarith [sq_pos_of_ne_zero ht])

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.18) The Nash tariffs are rejected: tariffs are bound reciprocally (every chooser, given transfers within reach).** Where
two polities' beings get `κ s` plus both polities' payoffs at the tariffs `t ≠ 0`, the law binding both at zero beats
it. -/
theorem nashTariffs_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.BoundedTransfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (payoff a t t + payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (payoff a 0 0 + payoff a 0 0)) (ht : t ≠ 0) : ¬ C.Justified lN :=
  Contract.BoundedTransfers.not_justified_of_total hT hlB hout hlN hlB' (by rw [payoff_sym, payoff_sym]; linarith [sq_pos_of_ne_zero ht])

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.18) Discrimination between suppliers is rejected: MFN (every chooser, given transfers within reach).** Where the
supplying cost of the same imports is `supplyCost (p - t₁) (p - t₂)` under discriminatory tariffs and the uniform
tariff at their mean buys them at its own cost, the discriminatory law is not justified when `t₁ ≠ t₂`. -/
theorem discrimination_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law} {κ : C.State → ℝ}
    {p t₁ t₂ : ℝ} (hT : Contract.BoundedTransfers C G) (hlM : lM ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s = κ s + -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (ht : t₁ ≠ t₂) : ¬ C.Justified lD :=
  Contract.BoundedTransfers.not_justified_of_total hT hlM hout hlD hlM' (by
    have := (discrimination_extra p t₁ t₂).2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ht)])

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.19) An anti-dumping or countervailing duty on non-predatory imports is rejected (every chooser, given
transfers).** The duty `t ≠ 0` lowers the importing polity's surplus by `t²` (`International.tariff_loss`); the
exporters lose too (they are left out of `G` here and are no better off under the duty). Against predatory dumping
the remedy is the anti-predation rule of `Lex.Antitrust` (B86), not a duty. -/
theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lD :=
  Contract.BoundedTransfers.not_justified_of_total hT hlF hout hlD hlF' (by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht])

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.19) A safeguard is rejected for compensation (every chooser, given transfers within reach)** (Sykes 1991): the
insurance it gives the import-competing producers is given at less cost by a transfer (`safeguard_by_transfer`). -/
theorem safeguard_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lS :=
  duty_not_justified hT hlC hout hlS hlC' ht

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(008.25(c)) Manipulation is rejected with tariffs (every chooser, given transfers within reach).** -/
theorem manipulation_not_justified [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law} {κ : C.State → ℝ}
    {a b t : ℝ} (hT : Contract.BoundedTransfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (worldSurplus a t + exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (worldSurplus a 0 + exportWorld b 0)) (ht : t ≠ 0) :
    ¬ C.Justified lM :=
  Contract.BoundedTransfers.not_justified_of_total hT hlF hout hlM hlF' (by rw [manipulation_loss]; linarith [sq_pos_of_ne_zero ht])

end Lex.TradeII.Bounded

namespace Lex.TradeII.Bounded
variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(007.38) An import charge other than the harm charge is rejected (every chooser, given transfers within reach).** -/
theorem border_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law} {κ : C.State → ℝ}
    {c h b : ℝ} (hT : Contract.BoundedTransfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + mWorld c h h h) (hb : b ≠ h) : ¬ C.Justified lB :=
  Contract.BoundedTransfers.not_justified_of_total hT hlH hout hlB hlH' (by
    rw [border_adjustment, border_adjustment]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hb)
    nlinarith)

end Lex.TradeII.Bounded

