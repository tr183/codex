/-
Lex.Utilities: the regulation of network industries (electricity, gas, water, telecommunications, rail), derived from
the veil. Its veil tool `lower_surplus_not_justified` moved to the core as
`Contract.Transfers.not_justified_of_surplus`, with `Contract.Surplus`. Article 006.18, and Market-failures
Article M6's open item (does
a cap at marginal cost cover a producer's fixed costs?).

IMPORTS. `Lex.Antitrust`. It brings `Lex.Employment`, `Lex.CostBenefit`, `Lex.Concentration`,
`Lex.MarketFailures` and the core. No other module is edited.

THE VEIL'S TOOL. As in Lex.Antitrust: a law whose market surplus is lower than a feasible law's, and which leaves
nobody outside the market better off, is not justified given the transfers premise `Contract.Transfers` (every
chooser): `Contract.Transfers.not_justified_of_surplus` (once `Employment.not_justified_of_lower_surplus`, and this
module's `lower_surplus_not_justified`). Where the surplus figures
include the excess burden `λ` of public funds, `λ` is the cost of raising the money that pays a firm through the
general (self-selecting) tax of the code; the transfers premise then shares out the net surplus among the market's beings.
The clean models (statements about real numbers, with I1 where a firm chooses) say which law has the larger surplus.

DERIVED.
1. Rate of return against price caps (006.18(a)). `rorProfit_eq`: under rate-of-return regulation the firm earns
   `(s - r) K`, its allowed return over its cost of capital times its capital. Hence `aj_bias` and `aj_choice` (with
   `s > r` the firm prefers more capital whatever it costs: Averch and Johnson 1962), `aj_inefficient` (it never
   picks the least-cost technology when a more capital-intensive one exists), `ror_passes_costs` (operating costs
   pass through: no reward for cutting them); needed: `aj_needed` (with `s = r` there is no bias, and no profit).
   Under a price cap the firm's best technology is the least-cost one (`cap_minimizes_cost`) and it keeps every saving
   (`cap_keeps_saving`). Regulatory lag: `invests_iff` (a cost cut costing `k` and saving `Δ` a period is made iff
   `k ≤ σ Δ T`, with `T` periods before the cap is reset and `σ` the share the firm keeps), `invests_mono`,
   `ror_never_invests` (rate of return is `σ = 0`), `lag_short_loses`. Hidden quality: `quality_cut_iff` (under a cap a
   firm cuts unobserved quality unless the expected penalty exceeds the saving), so a cap comes with quality standards.
   Veil: `ror_not_justified` (every chooser, given transfers).
2. Hidden costs (006.18(a); Baron and Myerson 1982, Laffont and Tirole 1993). `info_rent` (the efficient type must
   be left a rent of at least `Δθ qH`), `ic_monotone`; with linear-quadratic value, `bm_optimal` (the second-best
   output of the costly type, `qH* = a - (1 + λ) θH - ν λ Δθ / (1 - ν)`, maximizes expected welfare), `bm_distorts`
   (it is below the first best), `bm_top_efficient` (no distortion at the top), and needed: `bm_needed_lambda`,
   `bm_needed_info` (without costly public funds, or without hidden costs, no distortion). The power of incentives:
   `fixed_effort`, `costPlus_effort`, `fixed_participation`, `power_tradeoff` (a fixed price, i.e. a cap, beats cost
   reimbursement iff `λ ν Δβ < (1 + λ)/2`), `power_tradeoff_example` (both sides occur).
3. Access pricing (006.18(b)). `ecpr_margin`, `ecpr_admits_iff` (at the efficient component price, with the retail
   price fixed, an entrant can enter iff it is at least as efficient downstream: Baumol and Willig), `costAccess_admits_iff`,
   `costAccess_admits_inefficient`, `entry_cost_change`; `ecpr_funds_network` (the incumbent's margin is kept,
   whatever the entrant's volume) against `costAccess_deficit`; the limit, `entrant_price_floor` (under ECPR the
   retail price can fall only by the entrant's cost advantage: ECPR keeps the margin, so it is right only where the
   margin is the regulated cover of fixed costs, not a rent). Veil: `costAccess_not_justified`.
4. Ramsey prices for fixed costs (006.18(c); M6's open item). `ramsey_identity`, `ramsey_optimal` (among linear
   price mark-ups that cover the fixed cost `F`, the Ramsey mark-ups `(1 + 2 μ) d m = μ q0` have the least deadweight
   loss), `ramsey_strict`, `ramsey_inverse_elasticity` (the Lerner index times the elasticity is `μ/(1 + μ)` in every
   market: mark-ups inversely proportional to elasticity), `ramsey_markup_eq`; `two_part_covers`,
   `two_part_excludes` (a fixed fee covers the cost with no loss iff no user's surplus at cost is below it). Veil:
   `uniform_markup_not_justified` (given transfers); `ramsey_not_superior_of_regressive` and
   `Models.ramsey_needs_transfers` (without transfers the cautious chooser may object: Ramsey prices fall hardest on
   captive users).
5. Universal service (006.18(d)). `cream_skim` (a cross-subsidy invites entry by every rival whose cost is below the
   subsidizing price, efficient or not), `direct_entry_iff` (with prices at cost and a direct subsidy, entry iff
   efficient), `subsidy_pigou` and `oversubsidy_waste` (a connection subsidy equal to the network benefit a new user
   brings others makes joining efficient; more induces wasteful joining), `cash_weakly_better` (for
   affordability, cash of the same cost is at least as good as a price subsidy). Veil: `crossSubsidy_not_justified`.

PREMISES. The transfers premise with `Contract.Surplus`: consistent with every axiom and G3
(`Models.ror_consistent`, `Models.access_consistent`), needed (`Models.ramsey_needs_transfers`: without transfers the
utilitarian and the cautious chooser split). The clean premises are each shown needed by a counter-case and
consistent by an instance.

CHOOSERS. The veil verdicts: every chooser, given transfers. Without transfers, Ramsey prices: the choosers split.

NOT DERIVABLE, AND RANKS. (1) The numbers (the allowed return, the X factor and the length of the price-control
period, the sharing factor, the quality standards, the Ramsey multiplier, the subsidy): DEFAULT for the regulator, on
evidence, under the capture test (Market-failures M2, M3). (2) The optimal menu of contracts in the Laffont–Tirole
model is not derived; only the trade-off between its two ends (`power_tradeoff`). (3) Ramsey prices without transfers:
the choosers split; DEFAULT Ramsey prices with transfers through the safety net. No rule is added above the
veil.

CHOICES MADE. 1. Incentive regulation (price caps
with quality standards and a published reset period), not rate of return. 2. Access at the efficient component price
where the retail price is regulated (the margin then being the regulated cover of fixed costs); at cost plus the
Ramsey mark-up where it is not. 3. Fixed costs covered by two-part tariffs where no user is excluded, else by Ramsey
mark-ups by use (never by kind, substrate or lineage), else from general revenue, whichever loses least. 4. Universal
service by a direct subsidy (from general revenue or a levy on all sellers alike), allocated by a least-subsidy
auction; connection subsidies only up to the network benefit; affordability by cash. Note: Ramsey prices
charge captive users most (the alternative: uniform or lifeline tariffs).
-/
import Lex.Antitrust

open Finset

namespace Lex.Utilities

open Contract

/-! ## 0. The veil's test

`lower_surplus_not_justified` moved to the core as `Contract.Transfers.not_justified_of_surplus`
(same arguments; deprecated alias at the end of this file). -/

/-! ## 1. Rate of return against price caps (006.18(a)) -/

section RateOfReturn

variable {τ : Type*}

/-- The firm's profit under rate-of-return regulation with technology `t`: it may charge its operating cost `O t`
plus the allowed return `s` on its capital `K t`; capital costs it `r` a unit. -/
def rorProfit (s r : ℝ) (O K : τ → ℝ) (t : τ) : ℝ := (O t + s * K t) - O t - r * K t

/-- The firm's profit under a price cap: its revenue `R` (the capped price times the output it must serve) less its
cost `O t + r K t`. -/
def capProfit (R r : ℝ) (O K : τ → ℝ) (t : τ) : ℝ := R - (O t + r * K t)

/-- **Rate-of-return profit.** Under rate-of-return regulation the firm earns `(s - r) K`: the excess of the allowed
return over the cost of capital, times its capital. Operating costs pass through. -/
theorem rorProfit_eq (s r : ℝ) (O K : τ → ℝ) (t : τ) : rorProfit s r O K t = (s - r) * K t := by
  unfold rorProfit; ring

/-- **The Averch–Johnson bias.** If the allowed return exceeds the cost of capital, the firm strictly prefers the
technology with more capital, whatever either technology costs. -/
theorem aj_bias {s r : ℝ} {O K : τ → ℝ} {t₁ t₂ : τ} (hsr : r < s) (hK : K t₁ < K t₂) :
    rorProfit s r O K t₁ < rorProfit s r O K t₂ := by
  rw [rorProfit_eq, rorProfit_eq]
  exact mul_lt_mul_of_pos_left hK (by linarith)

/-- **The firm's choice under rate of return carries the most capital.** If `t*` maximizes rate-of-return profit
over the available technologies and `s > r`, no available technology has more capital than `t*`. -/
theorem aj_choice {s r : ℝ} {O K : τ → ℝ} {T : Set τ} {ts : τ} (hsr : r < s)
    (hmax : ∀ t ∈ T, rorProfit s r O K t ≤ rorProfit s r O K ts) : ∀ t ∈ T, K t ≤ K ts := by
  intro t ht
  by_contra h
  exact absurd (hmax t ht) (not_le.2 (aj_bias hsr (lt_of_not_ge h)))

/-- **Rate of return never picks the least-cost technology if a more capital-intensive one exists.** With `s > r`,
if `t₁` is a least-cost technology and an available `t₂` uses more capital, then `t₁` does not maximize the firm's
profit: it chooses a technology that is not cheapest whenever all cheapest ones use less capital than another. -/
theorem aj_inefficient {s r : ℝ} {O K : τ → ℝ} {T : Set τ} {t₁ t₂ : τ} (hsr : r < s) (h₂ : t₂ ∈ T)
    (hK : K t₁ < K t₂) : ¬ ∀ t ∈ T, rorProfit s r O K t ≤ rorProfit s r O K t₁ :=
  fun hmax => absurd (hmax t₂ h₂) (not_le.2 (aj_bias hsr hK))

/-- **Operating costs pass through.** Under rate of return two technologies with the same capital earn the same
profit whatever their operating costs: cutting operating cost earns the firm nothing. -/
theorem ror_passes_costs {s r : ℝ} {O K : τ → ℝ} {t₁ t₂ : τ} (hK : K t₁ = K t₂) :
    rorProfit s r O K t₁ = rorProfit s r O K t₂ := by
  rw [rorProfit_eq, rorProfit_eq, hK]

/-- **Needed: the bias comes from the excess return.** With the allowed return equal to the cost of capital, every
technology earns zero: no bias (and no reward for anything). With the allowed return below it, the firm prefers less
capital. -/
theorem aj_needed {r : ℝ} {O K : τ → ℝ} :
    (∀ t, rorProfit r r O K t = 0) ∧
      ∀ {s : ℝ} {t₁ t₂ : τ}, s < r → K t₁ < K t₂ → rorProfit s r O K t₂ < rorProfit s r O K t₁ := by
  refine ⟨fun t => by rw [rorProfit_eq]; ring, fun {s t₁ t₂} hs hK => ?_⟩
  rw [rorProfit_eq, rorProfit_eq]
  nlinarith

/-- **Under a price cap the firm minimizes cost.** A technology maximizes the firm's profit under a cap iff it has the
least cost among the available technologies: the firm is the residual claimant of every saving. -/
theorem cap_minimizes_cost {R r : ℝ} {O K : τ → ℝ} {T : Set τ} {ts : τ} :
    (∀ t ∈ T, capProfit R r O K t ≤ capProfit R r O K ts) ↔ ∀ t ∈ T, O ts + r * K ts ≤ O t + r * K t := by
  unfold capProfit
  constructor <;> intro h t ht <;> have := h t ht <;> linarith

/-- **Under a price cap the firm keeps every saving.** A cut of `Δ` in cost raises the firm's profit by `Δ`. -/
theorem cap_keeps_saving (R c Δ : ℝ) : (R - (c - Δ)) - (R - c) = Δ := by ring

/-- **Regulatory lag.** A cost cut costing `k` once and saving `Δ` a period is made by the firm iff `k ≤ σ Δ T`, where
`T` is the number of periods before the regulator resets the price to cost and `σ ∈ [0, 1]` the share of the saving
the firm keeps meanwhile (earnings sharing). -/
def Invests (σ Δ T k : ℝ) : Prop := k ≤ σ * Δ * T

/-- `Invests` unfolded. -/
theorem invests_iff {σ Δ T k : ℝ} : Invests σ Δ T k ↔ k ≤ σ * Δ * T := Iff.rfl

/-- **Longer price-control periods and larger shares strengthen the incentive.** With `σ, Δ ≥ 0`, a cut made with a
period `T` is made with every longer period, and with every larger share. -/
theorem invests_mono {σ σ' Δ T T' k : ℝ} (hσ : 0 ≤ σ) (hΔ : 0 ≤ Δ) (hT0 : 0 ≤ T) (hσσ : σ ≤ σ') (hTT : T ≤ T')
    (h : Invests σ Δ T k) : Invests σ' Δ T' k := by
  unfold Invests at *
  have h1 : σ * Δ * T ≤ σ' * Δ * T := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσσ hΔ) hT0
  have h2 : σ' * Δ * T ≤ σ' * Δ * T' := mul_le_mul_of_nonneg_left hTT (mul_nonneg (le_trans hσ hσσ) hΔ)
  linarith

/-- **Rate of return is the case `σ = 0`: no costly cut is ever made.** -/
theorem ror_never_invests {Δ T k : ℝ} (hk : 0 < k) : ¬ Invests 0 Δ T k := by
  unfold Invests; simp; linarith

/-- **A period shorter than the cut's life loses efficient cuts.** With `σ = 1`, a cut saving `Δ > 0` a period for
`L` periods is efficient iff `k ≤ Δ L`; if the period `T` is shorter than `L`, every cut with `Δ T < k ≤ Δ L` is
efficient and not made (one exists: `k = Δ L`). -/
theorem lag_short_loses {Δ T L : ℝ} (hΔ : 0 < Δ) (hTL : T < L) :
    ∃ k, k ≤ Δ * L ∧ ¬ Invests 1 Δ T k := by
  refine ⟨Δ * L, le_rfl, ?_⟩
  unfold Invests
  have : Δ * T < Δ * L := mul_lt_mul_of_pos_left hTL hΔ
  linarith

/-- **A cap invites cuts in hidden quality.** Under a cap a quality cut that saves `σq` and is detected with chance
`π` at the penalty `f` is made iff `π f < σq`. Without a quality standard (`f = 0`) every saving cut is made: a price cap
must come with quality standards whose expected penalty is at least the saving. -/
theorem quality_cut_iff {σq π f : ℝ} : (0 < σq - π * f) ↔ π * f < σq := by
  constructor <;> intro h <;> linarith

end RateOfReturn

section RorVeil

variable {W : World} {C : Contract W}

/-- **Rate-of-return regulation is not justified where a cap with quality standards costs less than its waste (every
chooser, given transfers).** Under rate of return the market's surplus is `x - Wst` (the cost of the capital bias and
of the cuts not made, `aj_inefficient`, `ror_never_invests`); under a price cap with quality standards it is `x - e`
(the cost of the standards and of monitoring). If `e < Wst`, rate of return is not justified. Conversely, where the
cap's costs exceed the waste, the cap is not justified (the same theorem with the roles exchanged). -/
theorem ror_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRor lCap : C.Law}
    {x Wst e : ℝ} (hT : Contract.Transfers C G) (hC : lCap ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) (he : e < Wst) : ¬ C.Justified lRor :=
  Contract.Transfers.not_justified_of_surplus hT hC hR hCp hout (by linarith)

end RorVeil

/-! ## 2. Hidden costs: rents against efficiency (006.18(a)) -/

section HiddenCosts

/-- **The information rent.** Two cost types, `θL < θH`. The regulator offers a contract `(qL, tL)` meant for the
efficient type and `(qH, tH)` for the costly one; a type's profit is its payment less its cost. If the costly type
accepts (`tH - θH qH ≥ 0`) and the efficient type prefers its own contract (`tL - θL qL ≥ tH - θL qH`), the efficient
type earns at least `(θH - θL) qH`: whatever it produces, it can always claim to be costly. -/
theorem info_rent {θL θH qL qH tL tH : ℝ} (hIR : 0 ≤ tH - θH * qH) (hIC : tH - θL * qH ≤ tL - θL * qL) :
    (θH - θL) * qH ≤ tL - θL * qL := by
  nlinarith

/-- **Outputs are monotone.** If each type prefers its own contract, the efficient type produces at least as much. -/
theorem ic_monotone {θL θH qL qH tL tH : ℝ} (hθ : θL < θH) (hICL : tH - θL * qH ≤ tL - θL * qL)
    (hICH : tL - θH * qL ≤ tH - θH * qH) : qH ≤ qL := by
  nlinarith

/-- The part of expected welfare that depends on the costly type's output `q`, with the rents at their least (the
efficient type's rent `Δ q`): the costly type (chance `1 - ν`) brings value `a q - q²/2` at the social cost
`(1 + λ) θH q` (public funds cost `1 + λ`), and the efficient type's rent costs `λ Δ q` with chance `ν`. -/
noncomputable def bmW (a lam ν Δ θH q : ℝ) : ℝ := (1 - ν) * (a * q - q ^ 2 / 2 - (1 + lam) * θH * q) - ν * lam * Δ * q

/-- The second-best output of the costly type. -/
noncomputable def qStar (a lam ν Δ θH : ℝ) : ℝ := a - (1 + lam) * θH - ν * lam * Δ / (1 - ν)

/-- **The second-best output (Baron and Myerson 1982; Laffont and Tirole 1993).** With `0 < ν < 1`, the costly
type's output `qH* = a - (1 + λ) θH - ν λ Δ / (1 - ν)` maximizes expected welfare: every other output loses
`(1 - ν)(q - qH*)²/2`. -/
theorem bm_optimal {a lam ν Δ θH : ℝ} (hν1 : ν < 1) (q : ℝ) :
    bmW a lam ν Δ θH q = bmW a lam ν Δ θH (qStar a lam ν Δ θH) - (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 ∧
      bmW a lam ν Δ θH q ≤ bmW a lam ν Δ θH (qStar a lam ν Δ θH) := by
  have h1 : (1 - ν) ≠ 0 := by linarith
  have hq : (1 - ν) * qStar a lam ν Δ θH = (1 - ν) * (a - (1 + lam) * θH) - ν * lam * Δ := by
    unfold qStar; field_simp
  have key : bmW a lam ν Δ θH q =
      bmW a lam ν Δ θH (qStar a lam ν Δ θH) - (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 := by
    unfold bmW
    linear_combination (qStar a lam ν Δ θH - q) * hq
  refine ⟨key, ?_⟩
  rw [key]
  have : 0 ≤ (1 - ν) * (q - qStar a lam ν Δ θH) ^ 2 / 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  linarith

/-- **The costly type's output is distorted downward.** With costly public funds (`λ > 0`), a positive chance of the
efficient type (`0 < ν < 1`) and hidden costs (`Δ > 0`), the second-best output is below the first best
`a - (1 + λ) θH`: the regulator gives up efficiency to cut the efficient type's rent. -/
theorem bm_distorts {a lam ν Δ θH : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hν1 : ν < 1) (hΔ : 0 < Δ) :
    qStar a lam ν Δ θH < a - (1 + lam) * θH := by
  unfold qStar
  have : 0 < ν * lam * Δ / (1 - ν) := by
    apply div_pos (by positivity) (by linarith)
  linarith

/-- **No distortion at the top.** The efficient type's output enters welfare as `ν (a q - q²/2 - (1 + λ) θL q)` with
no rent term, so its first-best output `a - (1 + λ) θL` is optimal. -/
theorem bm_top_efficient {a lam ν θL : ℝ} (hν : 0 ≤ ν) (q : ℝ) :
    ν * (a * q - q ^ 2 / 2 - (1 + lam) * θL * q) ≤
      ν * (a * (a - (1 + lam) * θL) - (a - (1 + lam) * θL) ^ 2 / 2 - (1 + lam) * θL * (a - (1 + lam) * θL)) := by
  apply mul_le_mul_of_nonneg_left _ hν
  nlinarith [sq_nonneg (q - (a - (1 + lam) * θL))]

/-- **Needed: costly public funds.** With `λ = 0` (rents cost nothing socially) the second-best output is the first
best. -/
theorem bm_needed_lambda {a ν Δ θH : ℝ} : qStar a 0 ν Δ θH = a - (1 + 0) * θH := by
  unfold qStar; simp

/-- **Needed: hidden costs.** With `Δ = 0` (the costs are known) the second-best output is the first best. -/
theorem bm_needed_info {a lam ν θH : ℝ} : qStar a lam ν 0 θH = a - (1 + lam) * θH := by
  unfold qStar; simp

/-- **Effort under a fixed price.** A firm whose cost is `β - e` with effort disutility `e²/2`, paid a fixed price,
bears its cost: it chooses `e = 1` (`e - e²/2 ≤ 1/2`, with equality at 1). -/
theorem fixed_effort (e : ℝ) : e - e ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2 := by
  nlinarith [sq_nonneg (e - 1)]

/-- **Effort under cost reimbursement.** Reimbursed its cost, the firm gains nothing from effort: it chooses `e = 0`. -/
theorem costPlus_effort (e : ℝ) : -(e ^ 2 / 2) ≤ -((0 : ℝ) ^ 2 / 2) := by
  nlinarith [sq_nonneg e]

/-- **Participation under a fixed price.** The fixed price `P` keeps the costly type (`βH`) in iff
`P - βH + 1/2 ≥ 0`; at the least such price the efficient type (`βL`) earns the rent `βH - βL`. -/
theorem fixed_participation {P βL βH : ℝ} (hP : P = βH - 1 / 2) :
    P - βH + 1 / 2 = 0 ∧ P - βL + 1 / 2 = βH - βL := by
  subst hP; constructor <;> ring

/-- Expected welfare under a fixed price `βH - 1/2` (a price cap): each type exerts effort 1; the payment costs
`1 + λ`, the firm's profit counts once. -/
noncomputable def fixedW (lam ν βL βH : ℝ) : ℝ :=
  ν * (-(1 + lam) * (βH - 1 / 2) + ((βH - 1 / 2) - βL + 1 / 2)) +
    (1 - ν) * (-(1 + lam) * (βH - 1 / 2) + ((βH - 1 / 2) - βH + 1 / 2))

/-- Expected welfare under cost reimbursement: no effort, no rent, the cost paid at `1 + λ`. -/
noncomputable def costPlusW (lam ν βL βH : ℝ) : ℝ := ν * (-(1 + lam) * βL) + (1 - ν) * (-(1 + lam) * βH)

/-- **The power of incentives (Laffont and Tirole 1993).** A fixed price (a cap) beats cost reimbursement by
`(1 + λ)/2 - λ ν (βH - βL)`: it buys the value of effort, `(1 + λ)/2`, at the cost of the efficient type's rent,
`λ ν Δβ`. A cap is better iff `λ ν Δβ < (1 + λ)/2`. -/
theorem power_tradeoff (lam ν βL βH : ℝ) :
    fixedW lam ν βL βH - costPlusW lam ν βL βH = (1 + lam) / 2 - lam * ν * (βH - βL) ∧
      (costPlusW lam ν βL βH < fixedW lam ν βL βH ↔ lam * ν * (βH - βL) < (1 + lam) / 2) := by
  have h : fixedW lam ν βL βH - costPlusW lam ν βL βH = (1 + lam) / 2 - lam * ν * (βH - βL) := by
    unfold fixedW costPlusW; ring
  exact ⟨h, by constructor <;> intro h' <;> linarith⟩

/-- **Both sides of the trade-off occur.** With `λ = 0` (or small rents) the cap wins (`(1 + 0)/2 > 0`); with
`λ = 1`, `ν = 1/2` and `Δβ = 3`, cost reimbursement wins (`3/2 > 1`). The optimal regime is a menu between them
(Laffont and Tirole), whose numbers are the regulator's. -/
theorem power_tradeoff_example :
    costPlusW 0 (1 / 2) 1 4 < fixedW 0 (1 / 2) 1 4 ∧ fixedW 1 (1 / 2) 1 4 < costPlusW 1 (1 / 2) 1 4 := by
  unfold fixedW costPlusW; constructor <;> norm_num

end HiddenCosts

/-! ## 3. Access pricing: the efficient component pricing rule against cost (006.18(b)) -/

section Access

/-- **The efficient component price.** The incumbent sells the retail service at `P`, with its own downstream cost
`cI` and the bottleneck's marginal cost `a0`; its margin is `m = P - cI - a0`. The ECPR access price is `a0 + m`, the
bottleneck's cost plus the margin the incumbent loses on each unit the entrant takes: `P - cI`. -/
theorem ecpr_margin (P cI a0 : ℝ) : a0 + (P - cI - a0) = P - cI := by ring

/-- **At the ECPR, entry iff the entrant is at least as efficient (Baumol and Willig).** With the retail price `P`
fixed, an entrant with downstream cost `cE` paying `P - cI` for access breaks even iff `cE ≤ cI`. -/
theorem ecpr_admits_iff {P cI cE : ℝ} : 0 ≤ P - (P - cI) - cE ↔ cE ≤ cI := by
  constructor <;> intro h <;> linarith

/-- **At cost, entry iff the entrant's cost is below the incumbent's plus the margin.** -/
theorem costAccess_admits_iff {P cI cE a0 : ℝ} : 0 ≤ P - a0 - cE ↔ cE ≤ cI + (P - cI - a0) := by
  constructor <;> intro h <;> linarith

/-- **Access at cost admits less efficient entrants.** With a positive margin `m`, an entrant whose cost is
`cI + m/2 > cI` breaks even at access priced at cost. -/
theorem costAccess_admits_inefficient {P cI a0 : ℝ} (hm : 0 < P - cI - a0) :
    cI < cI + (P - cI - a0) / 2 ∧ 0 ≤ P - a0 - (cI + (P - cI - a0) / 2) := by
  constructor <;> linarith

/-- **Entry changes total cost by the cost difference.** Serving `Q` units with the entrant taking `qE` of them costs
`(cE - cI) qE` more than the incumbent alone (the bottleneck's cost is the same): entry by a less efficient rival
wastes, by a more efficient one saves. -/
theorem entry_cost_change (Q qE a0 cI cE : ℝ) :
    ((a0 + cI) * (Q - qE) + (a0 + cE) * qE) - (a0 + cI) * Q = (cE - cI) * qE := by ring

/-- **The ECPR keeps the network funded.** At the ECPR the incumbent earns its margin `m` on every unit, its own and
the entrant's, so its profit `m Q - F` does not depend on the entrant's volume. -/
theorem ecpr_funds_network (m Q qE F : ℝ) : m * (Q - qE) + m * qE - F = m * Q - F := by ring

/-- **Access at cost leaves a deficit where the margin covers fixed costs.** If the margin exactly covers the fixed
cost (`m Q = F`), access at cost leaves the incumbent `- m qE`: a deficit for every unit the entrant takes. -/
theorem costAccess_deficit {m Q qE F : ℝ} (hF : m * Q = F) : m * (Q - qE) - F = -(m * qE) := by
  linear_combination hF

/-- **The limit of the ECPR: it keeps the margin.** An entrant breaks even at the retail price `p` iff
`p ≥ P - (cI - cE)` under the ECPR, and iff `p ≥ a0 + cE` at cost; the two floors differ by the margin `m`. So under
the ECPR the retail price falls only by the entrant's cost advantage: right where the margin is the regulated cover of
fixed costs (a Ramsey mark-up, section 4), wrong where it is a monopoly rent. -/
theorem entrant_price_floor (P cI cE a0 : ℝ) :
    (P - (cI - cE)) - (a0 + cE) = P - cI - a0 := by ring

end Access

section AccessVeil

variable {W : World} {C : Contract W}

/-- **Access at cost is not justified where it admits a less efficient entrant (every chooser, given transfers).**
With the retail price regulated (its margin covering the fixed cost), access at cost admits an entrant with
`cI < cE ≤ cI + m` (`costAccess_admits_inefficient`), wasting `(cE - cI) qE` (`entry_cost_change`); the ECPR admits only
efficient entrants (`ecpr_admits_iff`) at an administrative cost `e`. If `e < (cE - cI) qE`, access at cost is not
justified. -/
theorem costAccess_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lCost lEcpr : C.Law}
    {x cE cI qE e : ℝ} (hT : Contract.Transfers C G) (hE : lEcpr ∈ C.feasible)
    (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE)) (hEc : Contract.Surplus C G k0 lEcpr (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b) (he : e < (cE - cI) * qE) :
    ¬ C.Justified lCost :=
  Contract.Transfers.not_justified_of_surplus hT hE hC hEc hout (by linarith)

end AccessVeil

/-! ## 4. Ramsey prices for fixed costs (006.18(c); Market-failures M6's open item) -/

section Ramsey

variable {ι : Type*}

/-- The deadweight loss of the mark-ups `m` over marginal cost in markets with linear demand of slope `d i`: the
triangles `d i (m i)²/2`. -/
noncomputable def dwl (s : Finset ι) (d m : ι → ℝ) : ℝ := ∑ i ∈ s, d i * m i ^ 2 / 2

/-- The revenue the mark-ups `m` raise over marginal cost: `m i` times the output `q0 i - d i m i`, where `q0 i` is
the efficient output at marginal cost. -/
noncomputable def rev (s : Finset ι) (q0 d m : ι → ℝ) : ℝ := ∑ i ∈ s, m i * (q0 i - d i * m i)

/-- **The Lagrangian identity.** If the mark-ups `ms` satisfy the Ramsey condition `(1 + 2 μ) d i ms i = μ q0 i` in
every market, then for any mark-ups `m` the deadweight loss differs by a sum of squares plus `μ` times the revenue
difference. -/
theorem ramsey_identity {s : Finset ι} {q0 d m ms : ι → ℝ} {μ : ℝ}
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) :
    dwl s d m - dwl s d ms = ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 + μ * (rev s q0 d m - rev s q0 d ms) := by
  unfold dwl rev
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  linear_combination (m i - ms i) * hR i hi

/-- **Ramsey prices cover the fixed cost at the least deadweight loss (Ramsey 1927; Boiteux 1956).** Let the Ramsey
mark-ups `ms` (with `μ ≥ 0`) raise exactly the fixed cost `F`. Every other set of linear mark-ups that raises at least
`F`, with non-negative demand slopes, has at least the deadweight loss of the Ramsey mark-ups. -/
theorem ramsey_optimal {s : Finset ι} {q0 d m ms : ι → ℝ} {μ F : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) (hF : rev s q0 d ms = F) (hm : F ≤ rev s q0 d m) :
    dwl s d ms ≤ dwl s d m := by
  have h := ramsey_identity (m := m) hR
  have h1 : 0 ≤ ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (by linarith) (hd i hi)) (sq_nonneg _)
  have h2 : 0 ≤ μ * (rev s q0 d m - rev s q0 d ms) := mul_nonneg hμ (by linarith)
  linarith

/-- **Strictly: any other mark-ups lose more.** If the demand slopes are positive and `m` differs from the Ramsey
mark-ups in some market, its deadweight loss is strictly larger (in particular a uniform mark-up, where elasticities
differ). -/
theorem ramsey_strict {s : Finset ι} {q0 d m ms : ι → ℝ} {μ F : ℝ} (hμ : 0 ≤ μ) (hd : ∀ i ∈ s, 0 < d i)
    (hR : ∀ i ∈ s, (1 + 2 * μ) * d i * ms i = μ * q0 i) (hF : rev s q0 d ms = F) (hm : F ≤ rev s q0 d m)
    {j : ι} (hj : j ∈ s) (hne : m j ≠ ms j) : dwl s d ms < dwl s d m := by
  have h := ramsey_identity (m := m) hR
  have hpos : 0 < (1 / 2 + μ) * d j * (m j - ms j) ^ 2 :=
    mul_pos (mul_pos (by linarith) (hd j hj)) (by
      have : m j - ms j ≠ 0 := sub_ne_zero.2 hne
      positivity)
  have h1 : 0 < ∑ i ∈ s, (1 / 2 + μ) * d i * (m i - ms i) ^ 2 := by
    apply lt_of_lt_of_le hpos
    exact Finset.single_le_sum (f := fun i => (1 / 2 + μ) * d i * (m i - ms i) ^ 2)
      (fun i hi => mul_nonneg (mul_nonneg (by linarith) (hd i hi).le) (sq_nonneg _)) hj
  have h2 : 0 ≤ μ * (rev s q0 d m - rev s q0 d ms) := mul_nonneg hμ (by linarith)
  linarith

/-- **The inverse-elasticity rule.** In a market with marginal cost `c`, price `p = c + m > 0`, output
`q = q0 - d m > 0` and elasticity `ε = d p / q`, the Ramsey condition gives the Lerner index `m/p` times the elasticity
equal to `μ/(1 + μ)`, the same in every market: mark-ups are inversely proportional to the elasticity of demand. -/
theorem ramsey_inverse_elasticity {q0 d m c μ : ℝ} (hμ : 0 ≤ μ) (hp : 0 < c + m) (hq : 0 < q0 - d * m)
    (hR : (1 + 2 * μ) * d * m = μ * q0) :
    m / (c + m) * (d * (c + m) / (q0 - d * m)) = μ / (1 + μ) := by
  have h1 : (1 + μ) ≠ 0 := by linarith
  have hp' : c + m ≠ 0 := hp.ne'
  have hq' : q0 - d * m ≠ 0 := hq.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp' hq') h1]
  linear_combination (c + m) * hR

/-- **Ramsey mark-ups, explicitly.** `m i = μ q0 i / ((1 + 2 μ) d i)`: for the same efficient output, the market with
the flatter demand response (smaller `d i`, less elastic) bears the larger mark-up. -/
theorem ramsey_markup_eq {q0 d m μ : ℝ} (hμ : 0 ≤ μ) (hd : 0 < d) (hR : (1 + 2 * μ) * d * m = μ * q0) :
    m = μ * q0 / ((1 + 2 * μ) * d) := by
  have : (1 + 2 * μ) * d ≠ 0 := by positivity
  rw [eq_div_iff this]; linarith

/-- **A two-part tariff covers the fixed cost without loss where no user is excluded.** With price at marginal cost
and an equal fee `F / n` on each of `n` users, the fees raise exactly `F`; a user joins iff its surplus at marginal
cost is at least the fee, so if every user's surplus is at least `F / n` all join and output is efficient. -/
theorem two_part_covers {U : Finset ι} {F : ℝ} {cs : ι → ℝ} (hU : U.Nonempty) (hcs : ∀ i ∈ U, F / U.card ≤ cs i) :
    ∑ _i ∈ U, F / U.card = F ∧ ∀ i ∈ U, 0 ≤ cs i - F / U.card := by
  refine ⟨?_, fun i hi => by linarith [hcs i hi]⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  field_simp

/-- **Needed: a fee above a user's surplus excludes it.** A user whose surplus at marginal cost `cs i > 0` is below
the fee does not join, and its whole surplus is lost: then Ramsey mark-ups or general revenue may lose less. -/
theorem two_part_excludes {f csi : ℝ} (hlt : csi < f) : csi - f < 0 := by linarith

end Ramsey

section RamseyVeil

variable {W : World} {C : Contract W}

/-- **A uniform mark-up is not justified where Ramsey mark-ups are feasible (every chooser, given transfers).** If the
uniform mark-up's deadweight loss `Du` exceeds the Ramsey loss `Dr` (`ramsey_strict`) by more than the administrative
cost `e` of the differentiated tariff, the uniform tariff is not justified. The same holds for financing from general
revenue at the excess burden `λ F` where `Dr + e < λ F`. -/
theorem uniform_markup_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {x Du Dr e : ℝ} (hT : Contract.Transfers C G) (hR : lR ∈ C.feasible)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (he : Dr + e < Du) : ¬ C.Justified lU :=
  Contract.Transfers.not_justified_of_surplus hT hR hUs hRs hout (by linarith)

/-- **Without transfers the cautious chooser may object to Ramsey prices.** Ramsey prices put the largest mark-up on
the least elastic users, who are often captive and worse off. Where the Ramsey tariff is regressive against the
uniform one (its gains go to beings at or above a level `m`, its losses to beings at or below it) and some being
loses, the Ramsey tariff is not superior to the uniform one (`Contract.not_superior_of_regressive`). -/
theorem ramsey_not_superior_of_regressive {lR lU : C.Law} {m : ℝ} (hR : C.Regressive lR lU m)
    (hloss : ∃ s b, C.welfare lR s b < C.welfare lU s b) : ¬ C.Superior lR lU :=
  Contract.not_superior_of_regressive hR hloss

end RamseyVeil

/-! ## 5. Universal service by direct subsidy (006.18(d)) -/

section Universal

/-- **A cross-subsidy invites cream-skimming.** If the incumbent prices the profitable service at `cI + m` (`m > 0`
funding the unprofitable service), every rival whose unit cost `cE` is below `cI + m` can undercut it at a profit,
efficient (`cE < cI`) or not (`cI ≤ cE < cI + m`). A cross-subsidy therefore survives only with an entry ban, which
forgoes the efficient entrant's saving `(cI - cE) q` (`entry_cost_change`). -/
theorem cream_skim {cI cE m : ℝ} (h : cE < cI + m) :
    ∃ p, p < cI + m ∧ 0 < p - cE := ⟨(cE + (cI + m)) / 2, by linarith, by linarith⟩

/-- **With prices at cost and a direct subsidy, entry iff efficient.** If the profitable service is priced at its
cost `cI` (the unprofitable service paid by a direct subsidy from general revenue or a levy on all sellers alike), a
rival can enter at a profit iff `cE < cI`. -/
theorem direct_entry_iff {cI cE : ℝ} : (∃ p, p ≤ cI ∧ 0 < p - cE) ↔ cE < cI := by
  constructor
  · rintro ⟨p, hp, h⟩; linarith
  · intro h; exact ⟨cI, le_rfl, by linarith⟩

/-- **A connection subsidy equal to the network benefit makes joining efficient.** A user who values the connection at
`v` and costs `k` to connect brings the other users a benefit `eN` (they can reach it). Joining is efficient iff
`v + eN ≥ k`; with the subsidy `sub = eN` the user joins exactly then (Pigou, as `Antitrust.aid_pigou`). -/
theorem subsidy_pigou {v k eN sub : ℝ} (h : sub = eN) : (k ≤ v + sub ↔ k ≤ v + eN) := by subst h; rfl

/-- **Needed: a larger subsidy induces wasteful joining.** With `sub > eN`, some user (one valuing the connection at
`k - sub`) joins though `v + eN < k`. -/
theorem oversubsidy_waste {k eN sub : ℝ} (h : eN < sub) : ∃ v, k ≤ v + sub ∧ v + eN < k :=
  ⟨k - sub, by linarith, by linarith⟩

/-- **For affordability, cash is at least as good.** A user subsidized at the rate `σ` per unit of service
chooses `x` and the fund pays `σ x`. Given instead cash `σ x` at the full price `p`, the user can buy the same `x`
with the same money left: so its best choice under cash (`xc`, maximizing `u y - p y + σ x`) is at least as good as
the subsidized choice. The two coincide only if the user would buy `x` anyway. -/
theorem cash_weakly_better {u : ℝ → ℝ} {Y : Set ℝ} {p σ x xc : ℝ} (hx : x ∈ Y)
    (hc : ∀ y ∈ Y, u y - p * y + σ * x ≤ u xc - p * xc + σ * x) :
    u x - (p - σ) * x ≤ u xc - p * xc + σ * x := by
  have := hc x hx
  linarith

end Universal

section UniversalVeil

variable {W : World} {C : Contract W}

/-- **A cross-subsidy is not justified where a direct subsidy costs less (every chooser, given transfers).** Under a
cross-subsidy the market loses `Dx` (the mark-up's deadweight loss on the subsidizing service, and either the efficient
entry an entry ban forgoes or the inefficient entry it invites, `cream_skim`); under a direct subsidy it loses
`λ S + e` (the excess burden of raising the subsidy `S` and the cost of the auction that allocates it). If
`λ S + e < Dx`, the cross-subsidy is not justified. -/
theorem crossSubsidy_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {x Dx lam S e : ℝ} (hT : Contract.Transfers C G) (hD : lD ∈ C.feasible)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : ¬ C.Justified lX :=
  Contract.Transfers.not_justified_of_surplus hT hD hXs hDs hout (by linarith)

end UniversalVeil

/-! ## 6. Models (all with G3) -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

/-- Rate of return in the allocation model: the users (being 0) bear the waste 2. -/
noncomputable def lRor : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

/-- A price cap with quality standards costing 1. -/
noncomputable def lCap : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

/-- **The premises of `ror_not_justified` are consistent with every axiom and G3.** In the allocation model
(transfers within `{0, 1}`), rate of return with waste 2 is not justified when a cap costing 1 is feasible. -/
theorem ror_consistent : ¬ (allocC fun _ => 0).Justified lRor ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine ror_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lCap := lCap) (x := 0) (Wst := 2) (e := 1)
    (allocC_transfers _) (fun s => ⟨by norm_num [lCap], by norm_num [lCap]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lRor]
  · norm_num [Contract.total, lCap]
  · fin_cases b <;> simp_all [lRor, lCap]

/-- Access at cost: an inefficient entrant (cost difference 1 on 3 units) wastes 3, borne by the incumbent's owner
(being 1). -/
noncomputable def lCostA : Fin 3 → B3 → ℝ := fun _ => ![0, -3, 0]

/-- The ECPR, at an administrative cost 1. -/
noncomputable def lEcprA : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

/-- **The premises of `costAccess_not_justified` are consistent with every axiom and G3.** -/
theorem access_consistent : ¬ (allocC fun _ => 0).Justified lCostA ∧ BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, econS_badMinority⟩
  refine costAccess_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lEcpr := lEcprA) (x := 0) (cE := 2) (cI := 1)
    (qE := 3) (e := 1) (allocC_transfers _) (fun s => ⟨by norm_num [lEcprA], by norm_num [lEcprA]⟩) (fun s => ?_)
    (fun s => ?_) (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lCostA]
  · norm_num [Contract.total, lEcprA]
  · fin_cases b <;> simp_all [lCostA, lEcprA]

/-- Welfare in the Ramsey model: the captive user (being 0), a being of the next generation (1), unaffected, and the
elastic user (being 2). Uniform tariff (`false`): 1, 0, 3. Ramsey tariff (`true`): 0, 0, 5. Total surplus rises from 4
to 5; the captive user, the worse off, loses. -/
noncomputable def wRam (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

/-- The contract: uniform and Ramsey tariffs, both feasible, no transfers. -/
noncomputable abbrev ramC : Contract world := econS Bool Set.univ wRam

/-- The Ramsey tariff is regressive at the level 1. -/
theorem ram_regressive : Regressive ramC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wRam]

/-- **Ramsey prices need transfers: without them the choosers split.** In this model (G3 holds) the Ramsey tariff
raises total surplus (5 against 4) and the captive user loses; both tariffs are justified: the utilitarian strictly
prefers Ramsey, the cautious chooser `min (·, 1)` the uniform tariff. Ramsey prices are the veil's only where their
gain can be shared (`uniform_markup_not_justified`). -/
theorem ramsey_needs_transfers :
    (∑ b : B3, wRam false 0 b < ∑ b : B3, wRam true 0 b) ∧ ramC.Justified false ∧ ramC.Justified true ∧
      BadMinority ramC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wRam], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact ramsey_not_superior_of_regressive ram_regressive ⟨0, 0, by norm_num [wRam]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wRam]
    · exact superior_irrefl _

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias lower_surplus_not_justified := Contract.Transfers.not_justified_of_surplus

end Lex.Utilities
