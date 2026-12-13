/-
Lex.Bounded.SocialInsurance: the results of `Lex.SocialInsurance` that assume the transfers premise, re-proved under transfers within reach.

Each theorem is the theorem of the same name in `Lex.SocialInsurance` with the hypothesis `Contract.Transfers C G` replaced by
`Contract.BoundedTransfers C G` (`Lex.BoundedTransfers`) and every other hypothesis unchanged, unless its docstring
says otherwise. The proofs are the originals, with each core step replaced by its bounded form.
-/
import Lex.SocialInsurance
import Lex.BoundedTransfers
import Lex.Bounded.Insurance

open Finset Filter Topology


namespace Lex.SocialInsurance.Bounded
open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

variable {X : Type*}

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(006.41) Tort claims against the employer are rejected where no-fault insurance is cheaper (every chooser,
given transfers within reach).** The beings of `G` (employers' owners, workers) get a common part plus the market's surplus less the
social cost of accidents: `x0 - adminCost … AT xT` under tort, `x0 - adminCost … AN xN` under no-fault with
experience-rated premiums. If no-fault is strictly cheaper to administer and accidents happen, the tort regime is not
justified (`Contract.BoundedTransfers.not_justified_of_surplus`). -/
theorem tort_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lT lN : C.Law}
    {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X} (hT : BoundedTransfers C G) (hlN : lN ∈ C.feasible)
    (hTs : Contract.Surplus C G k0 lT (x0 - adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b)
    (hmin : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) : ¬ C.Justified lT :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlN hTs hNs hout (by linarith [noFault_lt hmin hπ hA])

end Lex.SocialInsurance.Bounded

namespace Lex.SocialInsurance.Bounded
open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(b) The mandate is required where the polity rescues (every chooser, given transfers within reach).** Under `lM` (a mandate
to insure at the fair premium) the group's total is a sure `τ`; under `lN` (no mandate: the being stays out, the polity
rescues it at a deadweight cost) its mean total is lower. Where transfers within the group are feasible, `lN` is not
justified (`Insurance.Bounded.noRequirement_not_justified`, the shape of `Insolvency.not_justified_of_sure`). -/
theorem samaritan_mandate {G : Finset W.Being} {lN lM : C.Law} {τ : ℝ} (hT : BoundedTransfers C G)
    (hf : lM ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b)
    (hsure : ∀ s, total C G lM s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C s b (Contract.sureShare C G lN τ b)) : ¬ C.Justified lN :=
  Insurance.Bounded.noRequirement_not_justified hT hf hout hsure hmean hreach

end Lex.SocialInsurance.Bounded

namespace Lex.SocialInsurance.Bounded
open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(006.43) A tax on the technology's use is rejected where its gains can be shared by transfers (every chooser,
given transfers within reach).** Under `lX` (the use taxed at `t ≠ 0`) the beings of `G` get a common part plus the technology's
surplus at the taxed use; under `lG` (no tax on use; the insurance financed from the gains by transfers) at the
untaxed use. `lX` is not justified. -/
theorem useTax_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lG : C.Law}
    {x0 a t : ℝ} (hT : BoundedTransfers C G) (hlG : lG ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (ht : t ≠ 0) : ¬ C.Justified lX :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlG hX hG hout (by linarith [useTax_lt (a := a) ht])

end Lex.SocialInsurance.Bounded

namespace Lex.SocialInsurance.Bounded
open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedTransfers)

/-- **(007.20) Financing insurance by a general tax in place of linked contributions is rejected (every chooser, given
transfers).** Under `lC` the insurance is financed by contributions linked to its benefits (effective rate
`τ (1 - v)`), under `lX` by a tax at the rate `τ` with benefits unlinked; otherwise the beings of `G` get the same. `lX`
is not justified. Redistribution is then done by the earnings tax (Chapter 6, X5, X6), not by the contributions. -/
theorem unlinked_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lC : C.Law}
    {x0 w τ v : ℝ} (hT : BoundedTransfers C G) (hlC : lC ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) : ¬ C.Justified lX :=
  Contract.BoundedTransfers.not_justified_of_surplus hT hlC hX hC hout (by linarith [summers_strict hv0 hv1 hτw])

end Lex.SocialInsurance.Bounded

