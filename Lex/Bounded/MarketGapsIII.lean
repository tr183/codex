/-
Lex.Bounded.MarketGapsIII: the results of `Lex.MarketGapsIII` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.MarketGapsIII` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.MarketGapsIII
import Lex.BoundedTransfers
import Lex.Bounded.MarketFailures

open Finset Filter


namespace Lex.MarketGapsIII.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **M79(1)(b): self-preferencing is ruled out (every chooser, given transfers within reach).** In a market (the beings of `G`:
the platform's owners, the rival seller, the buyers) where the law `lFree` lets the gatekeeper rank its own offer
(value `v₀`, cost `k₀`) first and the conduct rule `lRule` makes it rank by the criterion it applies to rivals, so that
the rival's offer (value `v₁`, cost `k₁`) is bought at the rule's cost `e`: if the rival's offer is the more efficient
by more than `e`, the free law is not justified. -/
theorem selfpref_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {v₀ k₀ v₁ k₁ e : ℝ} (hT : Contract.BoundedTransfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (v₀ - k₀)) (hRu : Contract.Surplus C G k0 lRule ((v₁ - k₁) - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < (v₁ - k₁) - (v₀ - k₀)) :
    ¬ C.Justified lFree :=
  MarketFailures.Bounded.rule_required (x := v₁ - k₁) (D := (v₁ - k₁) - (v₀ - k₀)) hT hR
    (by simpa using hF) hRu hout he

end Lex.MarketGapsIII.Bounded

namespace Lex.MarketGapsIII.Bounded
open Contract

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **M107: a discretionary reset is not justified where it forgoes a worthwhile investment (every chooser, given
transfers).** Under the committed period (`lCommit`) the producer invests and the market's beings get the surplus
`x + Δ H - k` (the saving over the horizon `H` less the cost); under discretion (`lDisc`) it does not invest and they
get `x`. If the saving exceeds the cost, the discretionary law is not justified. -/
theorem discretion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lDisc lCommit : C.Law}
    {x Δ H k : ℝ} (hT : Contract.BoundedTransfers C G) (hC : lCommit ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lDisc x) (hCs : Contract.Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hk : k < Δ * H) :
    ¬ C.Justified lDisc :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hC hD hCs hout (by linarith)

end Lex.MarketGapsIII.Bounded

