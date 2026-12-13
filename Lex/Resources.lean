/-
Lex.Resources: water rights, electricity markets and transmission, agricultural support and public lands, derived
from the veil. Moved to the core: `lower_surplus_rejected` is the core's
`Contract.Transfers.not_justified_of_surplus`; `misprice_loss`, `misprice_loss_pos` went to `Lex.CostBenefit`.
Articles 004.92, 006.72 and 006.73.

IMPORTS. `Lex.PropertyII` and `Lex.DoubleDistortion`. Through them: `Lex.Space` (the race lemma, the Vickrey auction,
the charge fixed in advance, rents in trust), `Lex.CostBenefit` (the costlier regime rejected given transfers, the
many-user commons charge, the allocation models with G3), `Lex.Property`, `Lex.MarketFailures`, `Lex.Environment`,
`Lex.Subsidiarity` and the core. The
results of `Lex.Utilities` (Ramsey prices, access pricing, price caps), `Lex.SocialInsurance`,
`Lex.GlobalGoods` and `Lex.BasicIncome` (the resource dividend) are cited, not re-derived and not
imported.

THE VEIL'S TOOLS. (i) A law whose group surplus is lower than a feasible law's, leaving nobody outside the group
better off, is not justified given the core's transfers premise `Contract.Transfers` (every chooser):
`Contract.Transfers.not_justified_of_surplus` (this module's `lower_surplus_rejected`, merged into
it). (ii) Pareto rejection with no transfers premise
(`Contract.not_justified_of_better`), used through `Space.Race.not_justified` (the race), `CostBenefit.
charge_not_justified` (the commons) and `noLine_not_justified` (transmission). (iii) Jensen through
`Contract.superior_of_trust` (rents in trust; support by need, not occupation). (iv) One pricing identity used throughout:
`CostBenefit.misprice_loss`, a user facing the price `p` where the social marginal cost is `m` loses `(p - m)² / 2` (linear
demand of slope one; the general slope only rescales it).

DERIVED.
1. Water (004.92).
   (a) Markets allocate a fixed supply efficiently: with concave values `a i x - x²/2`, any allocation of the same
       total loses exactly `Σ (x i - x* i)² / 2` against the allocation that equalizes marginal values
       (`water_identity`, `water_market_ge`, `water_market_strict`); a common price reaches it (`price_takes`,
       `market_allocation_efficient`); riparian equal shares and seniority without trade are special cases
       (`riparian_example`). Needed: with equal marginal values equal shares are already efficient
       (`equal_values_equal_shares`).
   (b) Prior appropriation by first diversion is a race for a resource of known value: rejected where shares or an
       auction leave every racer better off (`appropriation_race_not_justified`, Space's race lemma).
   (c) Transfers and return flows (Burness and Quirk 1979; the "no injury" rule): a charge equal to the third-party
       harm is the best transfer rule for every trade (`harm_charge_best`); free transfer loses where the harm exceeds
       the gain (`freeTrade_strict`), the no-injury ban loses where the gain exceeds the harm (`noInjury_le`,
       `noInjury_strict`); needed: without third-party harm free transfer is the same (`free_trade_of_no_harm`);
       veil: `transferRule_not_justified`.
   (d) Groundwater is a commons of many pumpers: every charge other than `(n - 1) h`, the rule of capture (`t = 0`)
       included, is rejected, no transfers premise (`pumping_charge_not_justified`, `CostBenefit.charge_not_justified`).
   (e) Free water: at equal cost to the fund, cash of the same amount with water at its marginal cost gives each user
       `p²/2` more (`cash_beats_free`); a free first block below the user's use is a lump sum and distorts nothing
       (`freeBlock_payoff`, `freeBlock_best`); veil: `freeWater_not_justified`.
2. Electricity (006.72).
   (a) Energy-only markets with scarcity prices at the value of lost load invest exactly as efficiency requires
       (`scarcity_aligns`); a price cap below it leaves missing money (`cap_return_eq`, `missing_money`); a capacity
       payment equal to the expected scarcity rent cut off restores the criterion (`capacity_payment_restores`),
       a larger one over-builds (`capacity_overpay`); where the regulator cannot commit not to cap, the missing money
       is the cap's expected bite (`commitment_gap`, `capacity_payment_under_commitment`); veil:
       `missingMoney_not_justified`.
   (b) Nodal (locational marginal) prices: under one zonal price a generator sites by its own cost alone and can pick
       the node where its output is worth less (`zonal_misplaces`); under nodal prices its private gain is the social
       gain; needed: without congestion the two coincide (`zonal_eq_nodal_of_uncongested`); redispatch costs exactly
       `(c₂ - c₁)(Q - K)` (`redispatch_cost`); the congestion rent `(lmp₂ - lmp₁) K` funds transmission rights
       (`congestion_rent`); veil: `zonal_not_justified`.
   (c) Transmission cost allocation: with shares proportional to benefits every region gains exactly when the line is
       worth building (`beneficiary_pays`); equal ("postage stamp") shares can let a region veto an efficient line
       and regions alone under-build (`postage_example`); veil: the line with beneficiary pays is better for some
       and worse for none than no line (`noLine_not_justified`, no transfers premise); the level that reaches every
       beneficiary decides (Const. Art. 111, `Subsidiarity.spill_internalized`, cited).
   (d) Subsidies to consumption (price caps on all units, subsidized clean power without a charge on harm) lose
       `CostBenefit.misprice_loss`; an inframarginal price brake (a capped price on a base quantity only) is a lump sum and
       keeps the efficient use (`priceBrake_payoff`, `priceBrake_best`).
   (e) Nuclear plants: control before use (M30, cited); a liability cap below the harm under-deters
       (`liabilityCap_underdeters`); liability up to the harm deters exactly (`fullLiability_deters_iff`).
3. Agriculture and public lands (006.73).
   (a) Price supports and deficiency payments cost taxpayers more than they give farmers by `(P - p₀)²/2`
       (`farmer_supply`, `support_net_loss`); veil: `priceSupport_not_justified` (given transfers); without transfers
       the choosers split (`Models.support_needs_transfers`).
   (b) Supply quotas lose `(a - c - Q)²/2` (`quota_loss`); their rent is capitalized, so a later holder gains nothing
       and an earlier holder's gain is a windfall (`quota_capitalized`).
   (c) Support by occupation against support by need: the same budget paid per being to all equally poor beings is
       superior to paying it to farmers only (`needBased_superior`, every chooser weakly, the cautious strictly);
       subsidized premiums bring unprofitable land into use (`premiumSubsidy_margin`); payments per hectare are
       capitalized into land rents and reach landowners (`areaPayment_to_landowner`).
   (d) Self-sufficiency ("food sovereignty") by a domestic price above the world price loses `(P - p₀)²` with unit
       slopes (`selfSufficiency_loss`).
   (e) Public lands: leases by auction (`Space.vickrey_truthful`), open to non-use bidders (`openAuction_nonuse`); a
       lump-sum bonus changes no extraction (`Space.charge_neutral`) while a per-unit royalty strands units worth
       extracting (`royalty_strands`); rents held in trust per being (`publicLandRent_in_trust`, from
       `Contract.superior_of_trust`).
4. Models (all with G3, `Worlds.Gen3.econS_badMinority`): `Models.freeWater_consistent`,
   `Models.support_consistent`, `Models.zonal_consistent`, `Models.missingMoney_consistent`,
   `Models.support_needs_transfers`.

CHOOSERS. Every theorem marked "every chooser" holds for every increasing concave valuation (Rawls and Harsanyi at
once). The surplus verdicts need the transfers premise; without it the choosers split (`support_needs_transfers`,
as Utilities' `ramsey_needs_transfers`). The race, the commons, the transmission line and the trust need no transfers.

NOT DERIVABLE. The numbers (values of lost load, harms of lost return flows, benefits of
lines, the sustainable yield of an aquifer): DEFAULT, set by the regulator on evidence, open to review (M2). Auction
against equal shares for new water rights: both beat the race; DEFAULT auction (as Space S1, PropertyII PII1). The
capacity mechanism where commitment fails: a weighing (the regulator's credibility): DEFAULT energy-only with an
administrative scarcity price, a capacity mechanism only where the cap's bite is shown. No rule is added above the
veil.

CHOICES MADE. RS1 water rights tradable, quantified in
consumptive use, with a charge for remaining third-party harm; RS2 new water rights by auction, the rent in trust;
groundwater charged at the marginal harm; RS3 no free water: affordability by cash or an inframarginal free block
(against a human right to free water); RS4 energy-only market with scarcity pricing, capacity mechanisms
only as a fallback; RS5 nodal pricing; RS6 beneficiary pays for transmission, planned at the level reaching all
beneficiaries; RS7 no price supports or production quotas; farm income risk through general insurance and the safety
net (against food sovereignty); RS8 public lands leased by auction open to non-use bidders, lump-sum bonus
with a neutral rent tax, rents in trust.
-/
import Lex.PropertyII
import Lex.DoubleDistortion

open Finset

namespace Lex.Resources

open Contract

/-! ## 0. The veil's test and the pricing identity -/

section Tools

variable {W : World} {C : Contract W}

/-! The veil's test of this module, "the law with the lower surplus is not justified (every chooser, given
transfers)", is the core's `Contract.Transfers.not_justified_of_surplus` (this module's
`lower_surplus_rejected`, now a deprecated alias). In a group `G` (the users of a
basin, the customers and producers of a grid, the farmers and taxpayers of a support scheme) where a law gives the
total `κ s + x` and a feasible law `κ s + y` with `x < y`, and nobody outside `G` is better off under the first, the
first is not justified: the second, with its gain shared out by transfers (Const. Art. 129), is better for some being
and worse for none. -/

end Tools

section Pricing

/-- **A user takes the price (I1).** A user valuing `x` units at `a x - x²/2` and paying `p` per unit uses `a - p`,
whatever others do (`CostBenefit.user_best_response`). -/
theorem price_takes (a p x : ℝ) : CostBenefit.userW a p x ≤ CostBenefit.userW a p (a - p) :=
  CostBenefit.user_best_response a p x

/-! The cost of a wrong price, `(p - m)² / 2` (`misprice_loss`, `misprice_loss_pos`), is in
`Lex.CostBenefit`, beside `CostBenefit.userW` (`CostBenefit.misprice_loss`, `CostBenefit.misprice_loss_pos`). -/

end Pricing

/-! ## 1. Water rights (004.92) -/

section WaterMarkets

variable {ι : Type*}

/-- A user's value of `x` units of water: `a x - x²/2` (marginal value `a - x`, falling). -/
noncomputable def wv (a x : ℝ) : ℝ := a * x - x ^ 2 / 2

/-- **The allocation identity.** If the allocation `xs` equalizes marginal values (`a i - xs i = μ` for every user)
and `x` is any allocation of the same total, the total value of `xs` exceeds that of `x` by exactly
`Σ (x i - xs i)² / 2`. -/
theorem water_identity {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) :
    ∑ i ∈ s, wv (a i) (xs i) - ∑ i ∈ s, wv (a i) (x i) = ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := by
  have h : ∀ i ∈ s, wv (a i) (xs i) - wv (a i) (x i) = μ * (xs i - x i) + (x i - xs i) ^ 2 / 2 := by
    intro i hi
    have ha : a i = μ + xs i := by linarith [hμ i hi]
    unfold wv
    rw [ha]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum, sub_self, mul_zero, zero_add]

/-- **Equal marginal values are efficient.** No allocation of the same total is worth more than one that equalizes
marginal values. -/
theorem water_market_ge {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) : ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) (xs i) := by
  have e := water_identity hμ hsum
  have : 0 ≤ ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- **Strictly, whenever some user's quantity differs.** Riparian shares, seniority without trade and administrative
allotments that do not equalize marginal values lose a positive amount. -/
theorem water_market_strict {s : Finset ι} {a x xs : ι → ℝ} {μ : ℝ} (hμ : ∀ i ∈ s, a i - xs i = μ)
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, xs i) (hne : ∃ i ∈ s, x i ≠ xs i) :
    ∑ i ∈ s, wv (a i) (x i) < ∑ i ∈ s, wv (a i) (xs i) := by
  have e := water_identity hμ hsum
  have hpos : 0 < ∑ i ∈ s, (x i - xs i) ^ 2 / 2 := by
    refine Finset.sum_pos' (fun i _ => by positivity) ?_
    obtain ⟨i, hi, hx⟩ := hne
    exact ⟨i, hi, CostBenefit.misprice_loss_pos hx⟩
  linarith

/-- **A common price reaches the efficient allocation.** Where every user takes the same price `p` and uses `a i - p`
(`price_takes`), and the supply is exhausted at that price, every other allocation of the supply is worth no more:
tradable rights (or a scarcity price) allocate water efficiently, whoever held the rights at the start (Coase). -/
theorem market_allocation_efficient {s : Finset ι} {a x : ι → ℝ} {p : ℝ}
    (hsum : ∑ i ∈ s, x i = ∑ i ∈ s, (a i - p)) :
    ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) (a i - p) :=
  water_market_ge (μ := p) (fun i _ => by ring) hsum

/-- **The premise of unequal values is needed.** Where every user values water alike (`a i = α`), equal shares
already equalize marginal values: no reallocation of the same total gains anything, and riparian sharing is
efficient. -/
theorem equal_values_equal_shares {s : Finset ι} {a x : ι → ℝ} {α c : ℝ} (ha : ∀ i ∈ s, a i = α)
    (hsum : ∑ i ∈ s, x i = ∑ _i ∈ s, c) : ∑ i ∈ s, wv (a i) (x i) ≤ ∑ i ∈ s, wv (a i) c :=
  water_market_ge (xs := fun _ => c) (μ := α - c) (fun i hi => by rw [ha i hi]) hsum

/-- **A worked case.** Two users with marginal values `3 - x` and `1 - x` share 2 units. Equal (riparian) shares of
1 each give `5/2 + 1/2 = 3`; the market (price 1) gives 2 units to the first and none to the second, worth 4. -/
theorem riparian_example : wv 3 1 + wv 1 1 + 1 = wv 3 2 + wv 1 0 := by
  norm_num [wv]

end WaterMarkets

section Appropriation

variable {W : World} {C : Contract W}

/-- **Prior appropriation by first diversion is rejected (every chooser, no transfers premise).** Where the right to a
flow of known value goes to whoever first diverts it and puts it to use, appropriators race (Barzel; `Space.Race`):
diverting early, building ditches before they pay, claiming before the use is worth it. Where equal shares, or an
auction of the right with its proceeds paid out, leave every racer better off than without the water, the race is
not justified (`Space.Race.not_justified`; `PropertyII.firstPossession_not_justified`). Seniority itself is not
rejected: existing rights become tradable (section 1); what is rejected is acquiring new rights by racing. -/
theorem appropriation_race_not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law}
    {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ}
    {e : C.State → W.Being → ℝ} (hR : Space.Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr :=
  hR.not_justified hla hgain hout

end Appropriation

section ReturnFlows

/-- **The social gain of a water transfer under a charge.** A right is sold by a holder who values it at `vs` to a
buyer who values it at `vb`. Part of the seller's diversion returned to the stream and was used downstream; the
transfer (to a new place or a more consumptive use) takes that return flow, harming third parties by `h`. Under a rule
charging the parties `t` per transfer, the self-interested parties transfer exactly when `t ≤ vb - vs` (I1), and the
transfer's social gain is then `vb - vs - h`; otherwise nothing changes. -/
noncomputable def transferOutcome (vb vs h t : ℝ) : ℝ := if t ≤ vb - vs then vb - vs - h else 0

/-- **The charge equal to the third-party harm is the best transfer rule, for every trade.** Whatever the charge `t`
(free transfer at `t = 0`; a ban as any `t` above the gain), the outcome is no better than under the charge `t = h`:
the parties then transfer exactly when the transfer is worth more than the harm (Pigou, for water transfers). -/
theorem harm_charge_best (vb vs h t : ℝ) : transferOutcome vb vs h t ≤ transferOutcome vb vs h h := by
  unfold transferOutcome
  split_ifs <;> linarith

/-- **Free transfer loses where the harm exceeds the gain.** -/
theorem freeTrade_strict {vb vs h : ℝ} (h0 : 0 ≤ vb - vs) (hh : vb - vs < h) :
    transferOutcome vb vs h 0 < transferOutcome vb vs h h := by
  unfold transferOutcome
  rw [ite_eq_left h0, ite_eq_right (not_le.2 hh)]
  linarith

/-- The "no injury" rule: a transfer that harms any third party is barred; one that harms none is free. -/
noncomputable def noInjuryOutcome (vb vs h : ℝ) : ℝ := if 0 < h then 0 else transferOutcome vb vs h 0

/-- **The no-injury rule is never better than the charge.** -/
theorem noInjury_le (vb vs h : ℝ) : noInjuryOutcome vb vs h ≤ transferOutcome vb vs h h := by
  unfold noInjuryOutcome
  split_ifs with hp
  · unfold transferOutcome
    split_ifs <;> linarith
  · exact harm_charge_best vb vs h 0

/-- **The no-injury rule loses where the gain exceeds the harm**: it bars a transfer worth more than the harm it does,
which a charge (compensation of those harmed) would allow. -/
theorem noInjury_strict {vb vs h : ℝ} (hh0 : 0 < h) (hh : h < vb - vs) :
    noInjuryOutcome vb vs h < transferOutcome vb vs h h := by
  unfold noInjuryOutcome transferOutcome
  rw [ite_eq_left hh0, ite_eq_left hh.le]
  linarith

/-- **The harm premise is needed.** Where a transfer takes no return flow from anyone (`h = 0`: the right is
quantified in consumptive use, or nothing returns), free transfer is exactly the best rule. -/
theorem free_trade_of_no_harm {vb vs h : ℝ} (hh : h = 0) :
    transferOutcome vb vs h 0 = transferOutcome vb vs h h := by
  subst hh
  rfl

end ReturnFlows

section ReturnFlowVeil

variable {W : World} {C : Contract W}

/-- **A transfer rule without the harm charge is not justified (every chooser, given transfers).** In a basin (the
group `G`: holders, buyers, downstream users) where the transfers made under a rule `lX` (free transfer, or the
no-injury bar) give the total `κ s + gX`, and the charge rule `lH` gives `κ s + gH` with `gX < gH` (`freeTrade_strict`,
`noInjury_strict`, summed over the transfers proposed), `lX` is not justified. -/
theorem transferRule_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lX lH : C.Law}
    {gX gH : ℝ} (hT : Transfers C G) (hH : lH ∈ C.feasible) (hX : ∀ s, total C G lX s = κ s + gX)
    (hHt : ∀ s, total C G lH s = κ s + gH) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hg : gX < gH) : ¬ C.Justified lX :=
  Transfers.not_justified_of_surplus hT hH hX hHt hout hg

/-- **Groundwater: the rule of capture and every other wrong charge are rejected (every chooser, no transfers
premise).** An aquifer pumped by `n` users, each unit lowering the water table and raising every other user's cost
by `h`, is a commons (`CostBenefit.commonsW`). Under any rule charging `t ≠ (n - 1) h` per unit (the rule of capture
is `t = 0`), with revenue rebated equally, every pumper is worse off than under the charge `(n - 1) h`
(`CostBenefit.charge_not_justified`); the same holds for tradable pumping quotas summing to the efficient total
(Market-failures M13). -/
theorem pumping_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ} {a h t : ℝ}
    (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = CostBenefit.commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = CostBenefit.commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO :=
  CostBenefit.charge_not_justified hC ht hb₀ hO hCw hout

end ReturnFlowVeil

section FreeWater

/-- **Cash beats free water at the same cost to the fund.** Water costs `p` a unit to supply (or is worth `p` to the
users it would otherwise reach). Free water lets a user take `a` units, worth `a²/2` to it, and costs the fund `p a`.
The same sum `p a` paid in cash, with water at `p`, lets the user take `a - p` and leaves it `a²/2 + p²/2`: better by
`p²/2`, at the same cost. -/
theorem cash_beats_free (a p : ℝ) :
    CostBenefit.userW a p (a - p) + p * a = CostBenefit.userW a 0 a + p ^ 2 / 2 := by
  unfold CostBenefit.userW
  ring

/-- A user's payoff under a free first block of `q0` units, with every unit beyond it at `p`. -/
noncomputable def blockW (a p q0 x : ℝ) : ℝ := a * x - x ^ 2 / 2 - p * max (x - q0) 0

/-- **A free block below the user's use is a lump sum.** For every use at or above the block, the block tariff
gives the user exactly what the price `p` plus the cash `p q0` would. -/
theorem freeBlock_payoff {a p q0 x : ℝ} (hx : q0 ≤ x) :
    blockW a p q0 x = CostBenefit.userW a p x + p * q0 := by
  unfold blockW CostBenefit.userW
  rw [max_eq_left (by linarith)]
  ring

/-- **Under an inframarginal free block the user still uses `a - p`**, the efficient use: if the block is no larger
than that use, no other use pays the user more. So a free basic quantity of water (or a price brake on a base
quantity of power) distorts nothing where it lies below what the user takes. -/
theorem freeBlock_best {a p q0 : ℝ} (hp : 0 ≤ p) (hq : q0 ≤ a - p) (x : ℝ) :
    blockW a p q0 x ≤ blockW a p q0 (a - p) := by
  rw [freeBlock_payoff hq]
  rcases le_total q0 x with hx | hx
  · rw [freeBlock_payoff hx]
    linarith [price_takes a p x]
  · unfold blockW CostBenefit.userW
    rw [max_eq_right (by linarith)]
    have h1 : (a - q0) * (a - q0) ≤ (a - x) * (a - x) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - q0 - p), hp]


/-- A user's payoff under a price brake: the first `q0` units at the reduced price `p1`, every unit beyond at `p`.
(A free block is `p1 = 0`.) -/
noncomputable def brakeW (a p p1 q0 x : ℝ) : ℝ := a * x - x ^ 2 / 2 - p1 * min x q0 - p * max (x - q0) 0

/-- **An inframarginal price brake is a lump sum.** For every use at or above the base quantity, the brake gives the
user exactly what the full price `p` plus the cash `(p - p1) q0` would. -/
theorem priceBrake_payoff {a p p1 q0 x : ℝ} (hx : q0 ≤ x) :
    brakeW a p p1 q0 x = CostBenefit.userW a p x + (p - p1) * q0 := by
  unfold brakeW CostBenefit.userW
  rw [min_eq_right hx, max_eq_left (by linarith)]
  ring

/-- **Under an inframarginal price brake the user still uses `a - p`**, the use the full price calls for: where the
base quantity is no larger than that use and the reduced price is not above the full one, no other use pays more.
The brake keeps the marginal price, so it distorts nothing (the German electricity price brake of 2023 had this
form: a capped price on a base share of past consumption, the market price at the margin). -/
theorem priceBrake_best {a p p1 q0 : ℝ} (hp1 : p1 ≤ p) (hq : q0 ≤ a - p) (x : ℝ) :
    brakeW a p p1 q0 x ≤ brakeW a p p1 q0 (a - p) := by
  rw [priceBrake_payoff hq]
  rcases le_total q0 x with hx | hx
  · rw [priceBrake_payoff hx]
    linarith [price_takes a p x]
  · unfold brakeW CostBenefit.userW
    rw [min_eq_left hx, max_eq_right (by linarith)]
    have h1 : (a - p1 - q0) * (a - p1 - q0) ≤ (a - p1 - x) * (a - p1 - x) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - q0 - p), sq_nonneg (p - p1)]
end FreeWater

section FreeWaterVeil

variable {W : World} {C : Contract W}

/-- **Free water is not justified where cash is feasible (every chooser, given transfers).** In a group of `N` users
(and the taxpayers who fund supply), free water loses `p²/2` per user against cash of the same cost with water at its
cost `p` (`cash_beats_free`, `CostBenefit.misprice_loss` with `m = p`). If `p ≠ 0` (water is scarce or costly) and nobody outside
the group gains from free water, free water is not justified. The affordability aim is met by cash or by an
inframarginal free block (`freeBlock_best`), never by a zero price at the margin. -/
theorem freeWater_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lF lC : C.Law}
    {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) (hT : Transfers C G) (hC : lC ∈ C.feasible)
    (hF : ∀ s, total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) : ¬ C.Justified lF := by
  refine Transfers.not_justified_of_surplus hT hC hF hCt hout ?_
  have := CostBenefit.misprice_loss_pos (m := 0) hp
  simp only [sub_zero] at this
  have := mul_pos hN this
  linarith

end FreeWaterVeil

/-! ## 2. Electricity markets and transmission (006.72) -/

section Adequacy

/-- **The private return of a unit of peak capacity.** It runs only in the scarcity hours (chance `pk`), earning the
price `P` less its running cost `c`; it may get a capacity payment `ρ`; it costs `k` per period to keep. -/
def capReturn (pk P c k ρ : ℝ) : ℝ := pk * (P - c) + ρ - k

/-- **The social value of that unit**: in the scarcity hours it averts lost load worth `v` (the value of lost load)
at the running cost `c`; it costs `k`. -/
def capValue (pk v c k : ℝ) : ℝ := pk * (v - c) - k

/-- **Scarcity pricing aligns investment (energy-only market).** Where the price in the scarcity hours rises to the
value of lost load and there is no capacity payment, a unit's private return is its social value: self-interested
investors (I1) build exactly the units worth building. -/
theorem scarcity_aligns (pk v c k : ℝ) : capReturn pk v c k 0 = capValue pk v c k := by
  unfold capReturn capValue
  ring

/-- **A price cap cuts the return by the scarcity rent it removes.** Under a cap `Pbar` in the scarcity hours the
private return falls short of the social value by `pk (v - Pbar)`: the "missing money". -/
theorem cap_return_eq (pk Pbar v c k : ℝ) :
    capReturn pk Pbar c k 0 = capValue pk v c k - pk * (v - Pbar) := by
  unfold capReturn capValue
  ring

/-- **Missing money: a cap below the value of lost load leaves worthwhile capacity unbuilt.** With scarcity hours
possible (`0 < pk`) and the cap below the value of lost load, some unit is worth building but does not pay. -/
theorem missing_money {pk Pbar v c : ℝ} (hpk : 0 < pk) (hcap : Pbar < v) :
    ∃ k, 0 < capValue pk v c k ∧ capReturn pk Pbar c k 0 < 0 := by
  have hd : 0 < pk * (v - Pbar) := mul_pos hpk (by linarith)
  refine ⟨pk * (v - c) - pk * (v - Pbar) / 2, ?_, ?_⟩
  · unfold capValue
    linarith
  · rw [cap_return_eq pk Pbar v c]
    unfold capValue
    linarith

/-- **A capacity payment equal to the removed scarcity rent restores the criterion.** -/
theorem capacity_payment_restores (pk Pbar v c k : ℝ) :
    capReturn pk Pbar c k (pk * (v - Pbar)) = capValue pk v c k := by
  unfold capReturn capValue
  ring

/-- **A larger capacity payment over-builds**: some unit not worth building is then built. -/
theorem capacity_overpay {pk Pbar v c ρ : ℝ} (hρ : pk * (v - Pbar) < ρ) :
    ∃ k, capValue pk v c k < 0 ∧ 0 < capReturn pk Pbar c k ρ := by
  refine ⟨pk * (v - c) + (ρ - pk * (v - Pbar)) / 2, ?_, ?_⟩
  · unfold capValue
    linarith
  · unfold capReturn
    nlinarith

/-- **Without commitment, the missing money is the cap's expected bite.** If investors expect the regulator to cap
the scarcity price at `Pbar` with chance `q` (and to let it reach `v` otherwise), the private return falls short of
the social value by `q pk (v - Pbar)`. -/
theorem commitment_gap (pk Pbar v c k q : ℝ) :
    capReturn pk (q * Pbar + (1 - q) * v) c k 0 = capValue pk v c k - q * pk * (v - Pbar) := by
  unfold capReturn capValue
  ring

/-- **A capacity payment of exactly that bite restores the criterion** where commitment fails: the second best. -/
theorem capacity_payment_under_commitment (pk Pbar v c k q : ℝ) :
    capReturn pk (q * Pbar + (1 - q) * v) c k (q * pk * (v - Pbar)) = capValue pk v c k := by
  unfold capReturn capValue
  ring

/-- **The premise of a binding cap is needed**: with no cap (`q = 0`) there is no missing money. -/
theorem no_gap_without_cap (pk Pbar v c k : ℝ) :
    capReturn pk (0 * Pbar + (1 - 0) * v) c k 0 = capValue pk v c k := by
  unfold capReturn capValue
  ring

end Adequacy

section AdequacyVeil

variable {W : World} {C : Contract W}

/-- **A capped market without a correct capacity payment is not justified where scarcity pricing is feasible (every
chooser, given transfers).** Under the cap the units of social value `Vm > 0` that do not pay are not built
(`missing_money`); under scarcity pricing (or the cap with the payment of `capacity_payment_restores`) they are,
at the administrative cost `e` of the scarcity price or the mechanism. Where `e < Vm`, the capped market is not
justified. -/
theorem missingMoney_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lCap lS : C.Law}
    {Vm e : ℝ} (hT : Transfers C G) (hS : lS ∈ C.feasible) (hCap : ∀ s, total C G lCap s = κ s + -Vm)
    (hSt : ∀ s, total C G lS s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lCap s b ≤ C.welfare lS s b)
    (he : e < Vm) : ¬ C.Justified lCap :=
  Transfers.not_justified_of_surplus hT hS hCap hSt hout (by linarith)

end AdequacyVeil

section NuclearLiability

/-- **A liability cap below the harm under-deters (nuclear operators; Market-failures M29, M30).** An operator whose
liability for an accident of harm `h` is capped at `A < h` takes a precaution that cuts the accident's chance by
`Δ > 0` only if it costs at most `Δ A` (`CostBenefit.Deters` with sure suit, `q = 1`). Some precaution worth taking
(cost at most `Δ h`) is then not taken. Liability up to the harm, backed by insurance or pooled operator funds,
restores the criterion (`CostBenefit.deters_iff_of_full`); control before use (M30) applies beside it. -/
theorem liabilityCap_underdeters {Δ A h : ℝ} (hΔ : 0 < Δ) (hA : A < h) :
    ∃ c, c ≤ Δ * h ∧ ¬ CostBenefit.Deters c Δ 1 A h := by
  refine ⟨Δ * ((A + h) / 2), by nlinarith, ?_⟩
  unfold CostBenefit.Deters CostBenefit.liabPerHarm
  rw [min_eq_right hA.le, one_mul, not_le]
  nlinarith

/-- **Without a cap (or with the cap at least the harm) the operator takes exactly the precautions worth taking.** -/
theorem fullLiability_deters_iff {c Δ A h : ℝ} (hA : h ≤ A) :
    CostBenefit.Deters c Δ 1 A h ↔ c ≤ Δ * h :=
  CostBenefit.deters_iff_of_full hA

end NuclearLiability

section Nodal

/-- **Siting under one zonal price misplaces generation.** Two nodes joined by a congested line: a unit of output at
node `i` is worth its locational marginal price `lmpᵢ` (the cost of the generation it displaces there: cheap at the
exporting node 1, dear at the importing node 2). A new generator costs `eᵢ` per unit at node `i`. Under one zonal
price `p` it earns `p - eᵢ` and picks the cheaper site; if that is node 1 while node 2 is worth more
(`lmp₁ - e₁ < lmp₂ - e₂`), it sites at node 1 and society loses the difference. Under nodal prices it earns
`lmpᵢ - eᵢ`, the social gain, and sites where its output is worth most. -/
theorem zonal_misplaces {p lmp₁ lmp₂ e₁ e₂ : ℝ} (he : e₁ < e₂) (hs : lmp₁ - e₁ < lmp₂ - e₂) :
    p - e₂ < p - e₁ ∧ 0 < (lmp₂ - e₂) - (lmp₁ - e₁) := by
  constructor <;> linarith

/-- **The congestion premise is needed.** Without congestion the nodal prices are equal, and the zonal price ranks
the sites exactly as the nodal prices do. -/
theorem zonal_eq_nodal_of_uncongested {p lmp₁ lmp₂ e₁ e₂ : ℝ} (h : lmp₁ = lmp₂) :
    (p - e₁ ≤ p - e₂ ↔ lmp₁ - e₁ ≤ lmp₂ - e₂) := by
  subst h
  constructor <;> intro <;> linarith

/-- **Redispatch.** Under one zonal price the market schedules `Q` from the cheap node 1 (cost `c₁`) to serve load
at node 2, but the line carries only `K`; the operator then turns node 1 down by `Q - K` and node 2 (cost `c₂`) up.
The added cost is exactly `(c₂ - c₁)(Q - K)`, which zonal prices hide from producers and consumers (it is paid through
network charges); nodal prices put it into the price at node 2. -/
theorem redispatch_cost (c₁ c₂ Q K : ℝ) : (c₁ * K + c₂ * (Q - K)) - c₁ * Q = (c₂ - c₁) * (Q - K) := by
  ring


/-- **Congestion rent.** Under nodal prices the load at node 2 pays `lmp₂` for the `K` units imported over the line,
whose generators at node 1 receive `lmp₁`; the operator keeps `(lmp₂ - lmp₁) K`. That rent funds financial
transmission rights (hedges against price differences) or the line itself, and goes to the group by the transfers
premise; it is zero exactly when the line is not congested (`lmp₁ = lmp₂`). -/
theorem congestion_rent (lmp₁ lmp₂ K : ℝ) : lmp₂ * K - lmp₁ * K = (lmp₂ - lmp₁) * K := by
  ring
end Nodal

section NodalVeil

variable {W : World} {C : Contract W}

/-- **One zonal price is not justified where nodal prices are feasible (every chooser, given transfers).** Where the
siting and dispatch losses of the zonal market, `Lz` (`zonal_misplaces`, summed with the redispatch inefficiency),
exceed the administrative cost `e` of nodal prices (with hedges such as financial transmission rights), the zonal
market is not justified. The congestion rents of the nodal market are part of the group's total and are shared by
the transfers premise. -/
theorem zonal_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lZ lN : C.Law} {Lz e : ℝ}
    (hT : Transfers C G) (hN : lN ∈ C.feasible) (hZ : ∀ s, total C G lZ s = κ s + -Lz)
    (hNt : ∀ s, total C G lN s = κ s + -e) (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b)
    (he : e < Lz) : ¬ C.Justified lZ :=
  Transfers.not_justified_of_surplus hT hN hZ hNt hout (by linarith)

end NodalVeil

section Transmission

variable {J : Type*}

/-- **Beneficiary pays: every region gains exactly when the line is worth building.** A line costs `F` and benefits
region `j` by `b j ≥ 0` (cheaper power, reliability, access to remote renewables), with positive total benefit. If
each region pays the share `b j / Σ b` of the cost, every region's net is non-negative exactly when the total benefit
covers the cost. So under beneficiary pays no region can block an efficient line, and none is made to pay for an
inefficient one. -/
theorem beneficiary_pays {s : Finset J} {b : J → ℝ} {F : ℝ} (hb : ∀ j ∈ s, 0 ≤ b j)
    (hB : 0 < ∑ j ∈ s, b j) :
    (∀ j ∈ s, 0 ≤ b j - b j / (∑ k ∈ s, b k) * F) ↔ F ≤ ∑ j ∈ s, b j := by
  constructor
  · intro h
    have hsum := Finset.sum_nonneg h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, div_self hB.ne', one_mul] at hsum
    linarith
  · intro h j hj
    have e : b j - b j / (∑ k ∈ s, b k) * F = b j * ((∑ k ∈ s, b k) - F) / (∑ k ∈ s, b k) := by
      field_simp
    rw [e]
    exact div_nonneg (mul_nonneg (hb j hj) (sub_nonneg.2 h)) hB.le

/-- **A worked case: postage-stamp shares and regions alone both fail.** A line costing 3 benefits region A by 3 and
region B by 1: worth building (4 ≥ 3). Neither region builds it alone (B's benefit is below the cost); under equal
shares B pays 3/2 for a benefit of 1 and blocks it; under beneficiary pays A pays 9/4 and B 3/4, and both gain. -/
theorem postage_example :
    ((3 : ℝ) + 1 ≥ 3) ∧ ((1 : ℝ) < 3) ∧ ((1 : ℝ) - 3 / 2 < 0) ∧
      (0 < (3 : ℝ) - 3 / 4 * 3) ∧ (0 < (1 : ℝ) - 1 / 4 * 3) := by
  norm_num

end Transmission

section TransmissionVeil

variable {W : World} {C : Contract W}

/-- **No line is not justified where the line with beneficiary pays is feasible (every chooser, no transfers
premise).** Every being lives in a region (`home`); under `lL` each being's welfare is its welfare under no line
`lN` plus its region's net `b j - (b j / Σ b) F` from the line with beneficiary-pays shares. If the total benefit
exceeds the cost and some region benefits, `lL` is better for some being and worse for none. The level that decides
must reach every region that benefits (Const. Art. 111; `Subsidiarity.spill_internalized`): regions deciding alone
build only lines each could pay for alone. -/
theorem noLine_not_justified [Fintype J] [Nonempty C.State] {home : W.Being → J} {lN lL : C.Law}
    (hL : lL ∈ C.feasible) {b : J → ℝ} {F : ℝ} (hb : ∀ j, 0 ≤ b j) (hF : F < ∑ j, b j)
    (hw : ∀ s x, C.welfare lL s x = C.welfare lN s x + (b (home x) - b (home x) / (∑ j, b j) * F))
    {x₀ : W.Being} (hx₀ : 0 < b (home x₀)) : ¬ C.Justified lN := by
  have hB : 0 < ∑ j, b j := lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ _))
  have hnet : ∀ j, b j - b j / (∑ k, b k) * F = b j * ((∑ k, b k) - F) / (∑ k, b k) := by
    intro j
    field_simp
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hL (fun s x => ?_) ⟨s₀, x₀, ?_⟩
  · rw [hw, hnet]
    have : 0 ≤ b (home x) * ((∑ k, b k) - F) / (∑ k, b k) :=
      div_nonneg (mul_nonneg (hb _) (by linarith)) hB.le
    linarith
  · rw [hw, hnet]
    have : 0 < b (home x₀) * ((∑ k, b k) - F) / (∑ k, b k) :=
      div_pos (mul_pos hx₀ (by linarith)) hB
    linarith

end TransmissionVeil

/-! ## 3. Agricultural support and public lands (006.73) -/

section Support

/-- **A farmer supplies up to the price.** With the cost `x²/2` of producing `x` (marginal cost `x`), a farmer
facing the price `P` produces `P` (I1). -/
theorem farmer_supply (P x : ℝ) : P * x - x ^ 2 / 2 ≤ P * P - P ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - P)]

/-- **A price support costs taxpayers more than it gives farmers.** At the world price `p₀` farmers produce `p₀`; at
the support price `P` they produce `P`, gaining producer surplus `P²/2 - p₀²/2`. The state buys at `P` what sells at
`p₀` (or pays the deficiency `P - p₀` on every unit): it pays `(P - p₀) P`. The difference, `(P - p₀)²/2`, is the
cost of the overproduction. -/
theorem support_net_loss (P p₀ : ℝ) : (P - p₀) * P - (P ^ 2 / 2 - p₀ ^ 2 / 2) = (P - p₀) ^ 2 / 2 := by
  ring

/-- **A production quota loses the misallocated surplus.** With demand price `a - q` and constant cost `c`, a quota
`Q` raises the price to `a - Q` and loses `(a - c - Q)²/2` against the efficient output `a - c`
(`CostBenefit.misprice_loss` at the quota price). -/
theorem quota_loss (a c Q : ℝ) :
    CostBenefit.userW a c (a - c) - CostBenefit.userW a c Q = (a - c - Q) ^ 2 / 2 := by
  unfold CostBenefit.userW
  ring

/-- **Quota rents are capitalized (the transitional gains trap; Tullock 1975, Gardner 1987).** A tradable quota
earning the rent `r` each period, at the interest rate `i > 0`, sells for `r / i`. A later holder that bought it
gains nothing from the quota, `r / i - r / i = 0`; the first holders, given it free, gained `r / i > 0`. The support
benefits only those who held it when it was granted, while the loss of `quota_loss` recurs in every generation. -/
theorem quota_capitalized {r i : ℝ} (hr : 0 < r) (hi : 0 < i) : r / i - r / i = 0 ∧ 0 < r / i :=
  ⟨sub_self _, div_pos hr hi⟩

/-- **Subsidized insurance premiums bring unprofitable land into use.** A parcel planted only for its expected net
return `E - k` is planted under a premium subsidy `σ > 0` whenever `E - k + σ ≥ 0`, so a parcel with a negative
return (`E - k = -σ/2`) is planted. -/
theorem premiumSubsidy_margin {σ : ℝ} (hσ : 0 < σ) : ∃ E k : ℝ, E - k < 0 ∧ 0 ≤ E - k + σ :=
  ⟨0, σ / 2, by linarith, by linarith⟩

/-- **Self-sufficiency by a domestic price above the world price loses twice.** With a domestic price `P` held above
the world price `p₀` (by a tariff, an import quota or a self-sufficiency target), unit-slope supply (cost `x²/2`) and
demand (value `a q - q²/2`): producers produce `P` instead of `p₀` (loss `(P - p₀)²/2`) and consumers use `a - P`
instead of `a - p₀` (loss `(P - p₀)²/2`): `(P - p₀)²` in all. -/
theorem selfSufficiency_loss (a P p₀ : ℝ) :
    ((p₀ * p₀ - p₀ ^ 2 / 2) - (p₀ * P - P ^ 2 / 2)) +
        (CostBenefit.userW a p₀ (a - p₀) - CostBenefit.userW a p₀ (a - P)) = (P - p₀) ^ 2 := by
  unfold CostBenefit.userW
  ring


/-- **Area payments go to the landowner (the incidence of decoupled support).** Land is fixed; a hectare earns a
farmer the return `ret` and rents competitively for `r`. A payment `σ` per hectare farmed raises the competitive
rent by `σ` (tenants bid it away), so the tenant's net `(ret + σ) - (r + σ)` is what it was without the
payment: the support is capitalized into land rents and values and reaches the owners of land, not the farmers who
work it (CAP direct payments per hectare, Pillar 1). -/
theorem areaPayment_to_landowner (ret r σ : ℝ) : (ret + σ) - (r + σ) = ret - r := by
  ring
end Support

section SupportVeil

variable {W : World} {C : Contract W}

/-- **Price supports are not justified where direct transfers are feasible (every chooser, given transfers).** In the
group of `N` farmers and the taxpayers and consumers who fund them, a support price `P ≠ p₀` loses
`N (P - p₀)²/2` (`support_net_loss`); a direct transfer giving the farmers the same income loses nothing. The
support is not justified: the redistribution it achieves is made by transfers (`DoubleDistortion`). -/
theorem priceSupport_not_justified [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lS lD : C.Law}
    {N P p₀ : ℝ} (hN : 0 < N) (hP : P ≠ p₀) (hT : Transfers C G) (hD : lD ∈ C.feasible)
    (hS : ∀ s, total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) (hDt : ∀ s, total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) : ¬ C.Justified lS := by
  refine Transfers.not_justified_of_surplus hT hD hS hDt hout ?_
  have := mul_pos hN (CostBenefit.misprice_loss_pos hP)
  linarith

/-- **Support by need, not by occupation (every chooser weakly, the cautious chooser strictly).** `P` are farmers,
`L` other beings no better off than they, all of equal standing. Paying a budget `R > 0` to farmers only (each
`x + R/|P|`, the others `x`) is beaten by paying it per being to all of them (each `x + R/|P ∪ L|`): Jensen
(`Contract.superior_of_trust`). Farm income risk is met by insurance and the general safety net, kind- and
occupation-blind (Market-failures M55–M64). -/
theorem needBased_superior [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L)
    (hP : P.Nonempty) (hL : L.Nonempty) {lF lN : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lF s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lF s b = x) (hn : ∀ s b, b ∈ P ∪ L → C.welfare lN s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lF s b = C.welfare lN s b) : C.Superior lN lF :=
  Contract.superior_of_trust hdisj hP hL hR hch hp hl hn hout

end SupportVeil

section PublicLands

/-- **An auction open to non-use bidders gives the lease to the higher value.** A rancher values a grazing lease at
`v₁`, a conservation buyer (who would rest the land) at `v₂ > v₁`. In a second-price auction (`Space.vickrey`) the
conservation buyer wins and pays `v₁`; the rancher gets nothing. The trust receives `v₁` either way; a rule that
admits only bidders who will graze hands the lease to the lower value and loses `v₂ - v₁`. -/
theorem openAuction_nonuse {v₁ v₂ : ℝ} (h : v₁ < v₂) :
    Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Space.vickrey v₁ v₁ v₂ = 0 := by
  unfold Space.vickrey
  rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]
  exact ⟨rfl, rfl⟩

/-- **A per-unit royalty strands units worth extracting.** A lessee extracts a unit of value `v` and cost `c` exactly
when `v - c - ρ ≥ 0` (I1). Under a royalty `ρ > 0`, a unit with `c < v < c + ρ` stays in the ground although it is
worth extracting. A lump-sum bonus fixed in advance changes no extraction (`Space.charge_neutral`). -/
theorem royalty_strands {v c ρ : ℝ} (hv : c < v) (hvρ : v < c + ρ) : v - c - ρ < 0 ∧ 0 < v - c :=
  ⟨by linarith, by linarith⟩

variable {W : World} {C : Contract W}

/-- **Rents of public lands are held in trust per being (every chooser weakly, the cautious chooser strictly).**
Leases at fees below the rent hand it to the present lessees (each `x + R/|P|`), leaving later beings `x`; auctioned
leases with the rent paid per being across generations give each `x + R/|P ∪ L|`. The second is superior
(`Contract.superior_of_trust`; Market-failures M16, Civil V5). -/
theorem publicLandRent_in_trust [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being}
    (hdisj : Disjoint P L) (hP : P.Nonempty) (hL : L.Nonempty) {lp lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ P ∪ L, C.chance b = w0) (hp : ∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card)
    (hl : ∀ s b, b ∈ L → C.welfare lp s b = x) (ht : ∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) : C.Superior lt lp :=
  Contract.superior_of_trust hdisj hP hL hR hch hp hl ht hout

end PublicLands

/-! ## 4. Models (G3 in every one) -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

/-- Free water in the allocation model: the users (being 0) bear the waste `1/2`. -/
noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![-1 / 2, 0, 0]

/-- Cash with water at its cost: no waste. -/
noncomputable def lCash : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

/-- **The premises of `freeWater_not_justified` are consistent with every axiom and G3.** In the allocation model
(transfers within `{0, 1}`), free water with waste `1/2` (one user, `p = 1`) is not justified when cash is feasible. -/
theorem freeWater_consistent : ¬ (allocC fun _ => 0).Justified lFree ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine freeWater_not_justified (G := {0, 1}) (κ := fun _ => 0) (lC := lCash) (N := 1) (p := 1)
    (by norm_num) (by norm_num) (allocC_transfers _) (fun s => ⟨by norm_num [lCash], by norm_num [lCash]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_)
  · norm_num [Contract.total, lFree]
  · norm_num [Contract.total, lCash]
  · fin_cases b <;> simp_all [lFree, lCash]

/-- A price support with `P - p₀ = 1` for one farmer: the group loses `1/2`, borne by the taxpayer (being 1). -/
noncomputable def lSupport : Fin 3 → B3 → ℝ := fun _ => ![0, -1 / 2, 0]

/-- **The premises of `priceSupport_not_justified` are consistent with every axiom and G3.** -/
theorem support_consistent : ¬ (allocC fun _ => 0).Justified lSupport ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine priceSupport_not_justified (G := {0, 1}) (κ := fun _ => 0) (lD := lCash) (N := 1) (P := 1) (p₀ := 0)
    (by norm_num) (by norm_num) (allocC_transfers _) (fun s => ⟨by norm_num [lCash], by norm_num [lCash]⟩)
    (fun s => ?_) (fun s => ?_) (fun s b hb => ?_)
  · norm_num [Contract.total, lSupport]
  · norm_num [Contract.total, lCash]
  · fin_cases b <;> simp_all [lSupport, lCash]

/-- A zonal market losing 2 (misplaced siting and redispatch), borne by the customers (being 0). -/
noncomputable def lZonal : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

/-- Nodal prices at an administrative cost 1. -/
noncomputable def lNodal : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

/-- **The premises of `zonal_not_justified` are consistent with every axiom and G3.** -/
theorem zonal_consistent : ¬ (allocC fun _ => 0).Justified lZonal ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine zonal_not_justified (G := {0, 1}) (κ := fun _ => 0) (lN := lNodal) (Lz := 2) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lNodal], by norm_num [lNodal]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lZonal]
  · norm_num [Contract.total, lNodal]
  · fin_cases b <;> simp_all [lZonal, lNodal]

/-- A capped market leaving capacity of social value 3 unbuilt, the loss borne by the next generation's customers
(being 1). -/
noncomputable def lCapped : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

/-- Scarcity pricing at an administrative cost 1. -/
noncomputable def lScarce : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

/-- **The premises of `missingMoney_not_justified` are consistent with every axiom and G3.** -/
theorem missingMoney_consistent : ¬ (allocC fun _ => 0).Justified lCapped ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine missingMoney_not_justified (G := {0, 1}) (κ := fun _ => 0) (lS := lScarce) (Vm := 3) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lScarce], by norm_num [lScarce]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lCapped]
  · norm_num [Contract.total, lScarce]
  · fin_cases b <;> simp_all [lCapped, lScarce]

/-- Welfare in the support model without transfers: the farmer (being 0, the worse off), a being of the next
generation (1), unaffected, and the consumer-taxpayer (2). Support (`false`): 1, 0, 3. Market (`true`): 0, 0, 5.
Total surplus rises from 4 to 5 when the support goes; the farmer loses. -/
noncomputable def wSup (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

/-- The contract: support and market, both feasible, no transfers. -/
noncomputable abbrev supC : Contract world := econS Bool Set.univ wSup

/-- Removing the support is regressive at the level 1. -/
theorem sup_regressive : Regressive supC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wSup]

/-- **The transfers premise is needed: without it the choosers split on price supports.** In this model (G3 holds)
removing the support raises total surplus (5 against 4) and the farmer, the worse off, loses; both laws are
justified: the utilitarian strictly prefers the market, the cautious chooser `min (·, 1)` the support. Supports are
rejected only where direct transfers are feasible (`priceSupport_not_justified`). -/
theorem support_needs_transfers :
    (∑ b : B3, wSup false 0 b < ∑ b : B3, wSup true 0 b) ∧ supC.Justified false ∧ supC.Justified true ∧
      BadMinority supC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wSup], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact Contract.not_superior_of_regressive sup_regressive ⟨0, 0, by norm_num [wSup]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSup]
    · exact superior_irrefl _

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias lower_surplus_rejected := Contract.Transfers.not_justified_of_surplus
@[deprecated (since := "2026-12-11")] alias misprice_loss := CostBenefit.misprice_loss
@[deprecated (since := "2026-12-11")] alias misprice_loss_pos := CostBenefit.misprice_loss_pos

end Lex.Resources
