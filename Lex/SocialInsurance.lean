/-
Lex.SocialInsurance: social insurance, old-age provision and the safety net. Articles 006.39–006.44, 007.20
and 002.29 in part (the safety net and social insurance; education and health are Lex.Education's and Lex.Health's).

Imports `Lex.Employment` (with it `Lex.Insurance` and their own imports) and `Lex.Freedom`. Premises: the veil (`Contract.Justified`, the one normative axiom); G (G2; G3 in every model: three actors,
one bad per state); I1 and I2; the adopted premises that malice is not counted, that redistribution corrects the missing
insurance before birth, that regulation is limited to market failures, and the rule against hard paternalism (the
only rule above the veil used; none is added). "Every chooser" means every increasing concave `φ` (Rawls and Harsanyi
at once); each result says where it holds only for some choosers.

**Derived.**
* **Tool.** The cascade's freedom step implies the rule against hard paternalism
  (`Contract.exAnteFreedomStrict_of_weighed`, in the core): a mandate whose protection of others strictly exceeds its cost to its holder (utilitarian
  weighing) is never hard paternalism.
* **(006.39) Unemployment insurance.** Private insurance fails twice: by adverse selection (`Insurance.adverse_selection`,
  `Insurance.unravels`) and by correlated risk. In a recession every insured claims at once, so the capital needed per
  policy does not shrink with numbers (`correlated_capital_iff`, against `independent_all_claim`), and a mutual of the
  exposed gives nothing (`MarketFailures.pool_useless`); spread over every being the shock is insured
  (`MarketFailures.equalize_superior`; model U3). A positive benefit at a fair contribution beats none for every chooser
  weakly, the cautious strictly (`insured_superior`; its mean condition needed, `Models.u1_mean_needed`). **Baily and
  Chetty**, as a theorem: the marginal value of the benefit is the smoothing gain less the moral-hazard cost
  (`bc_deriv`, with the worker's own response removed by the envelope theorem); hence the optimal benefit is positive
  for every strictly concave utility (`bc_positive`) and below full replacement wherever there is moral hazard
  (`bc_below_full`), full replacement only without it (`bc_no_moral_hazard`); both sets of premises are consistent
  (`bc_positive_instance`, `bc_below_full_instance`). Behind the veil: inside the band of
  `Insurance.flat_not_justified_of_band` the partial benefit is the only justified law (model U1); outside it the
  choosers split (model U2).
* **(006.40) Old-age provision.** Fair annuities beat saving alone (`yaari`, `yaari_strict`, `annuity_fair`; Yaari);
  annuity markets select adversely like any other (`Insurance.adverse_selection`), so the basic annuity is the
  mandatory pooled policy of Chapter 5, Article M39. Pay-as-you-go pays the growth of the wage bill, funding the interest
  rate (`payg_return`, `aaron_iff`; Samuelson, Aaron); where growth exceeds the interest rate pay-as-you-go makes every
  generation better off (`samuelson`; model P1). **Breyer:** the gains of the old and of generations `0, …, T - 1` from a
  transition add up exactly to the excess of the debt left at `T` over pay-as-you-go's implicit debt
  (`breyer_identity`), so no transition is a Pareto improvement unless it pushes debt beyond `T` (`breyer`), and making
  the implicit debt explicit changes nothing (`breyer_neutral`). **With later generations counted** (no discount by
  date), a loss repeated in every later generation outweighs any gift to one (`Contract.netGain_eventually_neg`):
  where the
  interest rate exceeds growth, pay-as-you-go introduced at the expense of generations no better off than the first old
  is rejected by every chooser (`payg_not_justified`; model P2) and never superior to funding (`payg_not_superior`);
  where the first old are poorer the choosers split (model P3); an existing scheme may be kept, made explicit, or
  abolished without compensation, all three justified (model P4). Saving beyond the basic level: defaults raise
  participation (`optIn_imp_optOut`; Madrian and Shea), an opt-out default beats a mandate for every being
  (`optOut_ge_mandate`, `optOut_gt_mandate`), and the default should be the choice most beings would make
  (`default_gain`, `default_loss`; model D1).
* **(006.41) Disability, accident, long-term care.** The same structure as 006.39 (the theorems above apply to each
  risk). Workers' accident insurance with premiums rated on the employer's own accidents keeps deterrence
  (`rated_noFault_efficient`) and costs less where claims cost less to handle than lawsuits (`noFault_le`,
  `noFault_lt`); tort claims against the employer are then rejected, given transfers (`tort_not_justified`).
* **(006.42) The Samaritan's dilemma.** Where the polity cannot commit not to rescue, a being whose rescue floor is at
  least its insured position does not insure, whatever its utility (`samaritan_no_insurance`, `rescue_mono`; Buchanan,
  Coate); the rescue's excess burden lowers the group's mean (`samaritan_mean`), so the law without a mandate is not
  justified given transfers (`samaritan_mandate`), and the mandate is not paternalism (`samaritan_stands`; model S1,
  where the mandate is superior to the rescue for every chooser without transfers).
* **(006.43) Automation.** A skill's obsolescence is a common shock of its holders (`pool_useless`, `displaced_spread`);
  wage insurance keeps the reason to work again while unemployment benefits weaken it (`wageInsurance_incentive`); a
  tax on the technology's use wastes `t²/2` (`use_best`, `useTax_surplus`, `useTax_lt`) and is rejected given transfers
  (`useTax_not_justified`). Model A1: banning the technology and taxing its use are rejected whatever the transfers;
  adopting it with the gain shared (the displaced insured) is justified, without sharing it is not.
* **(006.44) In kind or in cash.** Cash is worth at least as much to a recipient that knows its needs
  (`kindSet_subset`, `cash_ge_kind`, `kind_lt_cash`). A screen (in kind, or a work requirement) that leaves the needy
  less than cash would is rejected by every chooser (`screen_not_justified`); one that gives them more is never beaten
  by cash, and beats it exactly when it wastes nothing (`screen_regressive`, `screen_verdict`; Nichols and Zeckhauser,
  Besley and Coate; models K1–K3). For a ward, the rule against hard paternalism is the veil's verdict (`ward_stands`), and care in kind beats
  cash to a guardian exactly when diversion costs more than the restriction (`guardian_iff`; model W1).
* **(007.20) Contributions.** A contribution that buys a benefit the worker values at `v` per unit is an effective tax
  of `τ (1 - v)`, and distorts less than a tax at `τ` (`hours_best`, `excess_burden`, `summers`, `summers_strict`;
  Summers 1989); unlinked financing is rejected given transfers (`unlinked_not_justified`).
* **(002.29, part) The safety net**, which Chapter 5, Article M45(3) relies on in place of a general minimum wage. A
  full top-up is a trap: below the floor work pays nothing (`topUp_trap`); a benefit withdrawn at a rate below one keeps
  the reason to work (`nit_gain`, `nit_works_iff`). The floor itself is Const. Arts 129 and 131 and Chapter 6, X6.

**Premises introduced** (each shown consistent; needed where stated): the hypotheses of `insured_superior` (consistent:
U1, U2; the mean condition needed: `u1_mean_needed`); of the Baily–Chetty theorems (consistent: the two instances); of
`Contract.netGain_eventually_neg` and `payg_not_justified` (consistent: P2, P4; regressivity needed: P3; the later losses needed:
P1); of the screen (consistent: K1–K3, `k_regressive`; `v < c` against `c ≤ v`: K2 against K1); the Samaritan's rescue
(consistent: S1; needed for the mandate to stand: `Worlds.Kinds.m5_results`); the ward's lack of capacity
(consistent: W1); transfers (`Contract.Transfers`, consistent: A1 through `Worlds.Kinds.mkT`, where the premises
of `useTax_not_justified` hold; needed: `Employment.Models.cN_results`). `tort_not_justified` and
`unlinked_not_justified` have the same premises as `useTax_not_justified` with other clean surpluses;
`samaritan_mandate` those of `Insurance.noRequirement_not_justified` (consistent:
`Insolvency.Models.gamble_consistent`). Every model is over `Worlds.Kinds.worldK` or over the generations world
`Worlds.Gens.worldG`
(three beings of different kinds in every generation), so every axiom of `Lex.Axioms` holds and G3 holds in each.

**Not derivable, with the suggested rank.**
1. The level of a benefit outside the band (model U2): DEFAULT below the veil, the Baily–Chetty level the legislature
   estimates, never below the safety-net floor (the utilitarian's choice, as in Lex.Insurance and Lex.Employment).
2. Pay-as-you-go against funding where the first old are poorer (model P3): DEFAULT funding for new provision where the
   interest rate exceeds growth (the utilitarian's choice); the legislature decides within the admissible set.
3. An existing pay-as-you-go scheme (model P4): the veil admits keeping it, making its debt explicit, and abolishing it
   without compensation. DEFAULT: rights accrued are honoured (the takings DEFAULT of Civil Article V11; under G a rule
   allowing uncompensated abolition invites abuse). Note: the utilitarian convention used elsewhere would abolish.
4. A screen that gives the needy more than cash but wastes something (model K1): DEFAULT cash (the recipient's liberty;
   the utilitarian's choice).
5. Opt-out against opt-in (model D1): DEFAULT the choice most beings would make, weighted by `min (|g|, κ)`
   (`default_gain`).
6. Numbers (claim-handling costs, replacement rates, the wage-insurance share, the floor): the legislature's estimates.

**Choices made.** SI1 basic social insurance
(unemployment, disability, accident, long-term care, the basic annuity) mandatory and community rated, financed across
all beings for common shocks; SI2 benefits below full replacement where moral hazard matters, at the Baily–Chetty level
as DEFAULT; SI3 funding for new old-age provision where the interest rate exceeds growth (DEFAULT), pay-as-you-go
where growth exceeds it; SI4 accrued rights honoured on transition (DEFAULT); SI5 saving beyond the basic level by an
opt-out default, never compulsion; SI6 workers' accident insurance no-fault with experience-rated premiums where cheaper
to administer; SI7 the Samaritan's mandate for risks the safety net would otherwise bear; SI8 wage insurance and
retraining against automation, financed from its gains, no tax on use; SI9 cash by default, in kind or work tests only
where they give the needy more than cash, care in kind for wards; SI10 contributions linked to benefits, redistribution
through the earnings tax; SI11 a minimum-income safety net withdrawn at a rate below one.
-/
import Lex.Employment
import Lex.Freedom

open Finset Filter Topology

namespace Lex.SocialInsurance

open Contract (mass gsum expect total Transfers valueP PrefersP judged netGain Regressive not_prefersP_of_util
  exAnteFreedomStrict_of_weighed netGain_eventually_neg exists_loss screen_verdict)
open MarketFailures (mean_of_common pool_useless)

/-! ## 1. Tools -/

section Tools

variable {W : World} {C : Contract W}

/-- A law's worth to a chooser is the worth of the welfare profile it gives. -/
theorem value_eq_valueP (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.value T φ l = valueP C T φ (C.welfare l) := rfl

end Tools

/-! ## 2. Unemployment insurance (006.39) -/

section Unemployment

/-- **(a) A recession cannot be diversified.** An insurer sells `n` policies paying `b` on unemployment at the premium
`p b` (fair for an unemployment chance `p`) and holds capital `K`. In a recession every insured worker claims at
once; the insurer pays them all exactly when `n (1 - p) b ≤ K`. The capital needed per policy, `(1 - p) b`, does not
shrink as the insurer grows: correlated risk is not diversified by numbers. -/
theorem correlated_capital_iff {n b p K : ℝ} : n * b ≤ n * (p * b) + K ↔ n * ((1 - p) * b) ≤ K := by
  have e : n * ((1 - p) * b) = n * b - n * (p * b) := by ring
  constructor <;> intro h <;> linarith

/-- **(a) Independent risks are diversified.** If the `n` workers' risks were independent, each of chance `p < 1`, the
chance that all claim at once is `p ^ n`, which vanishes as the pool grows: the contrast with a recession, where it
stays `p`. -/
theorem independent_all_claim {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : Tendsto (fun n : ℕ => p ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

variable {W : World} {C : Contract W}

/-- **(b) Insurance with a positive benefit beats none (every chooser weakly, a cautious chooser strictly).** Under
`lN` (no insurance) each member of `G` gets `lo` when unemployed and `hi` when employed. Under `lU` (a benefit,
financed by contributions) each member's welfare stays within `[m, hi]`, with `lo < m`, and its expected welfare is no
lower; everyone else fares alike. If some member is unemployed under `lN` in some state, `lU` is superior: every
chooser weakly prefers the narrower spread at no lower mean, and the chooser `min (·, m)` strictly. The benefit need
not be full: a partial benefit (moral hazard keeps it below full replacement, `bc_below_full`) already beats none. -/
theorem insured_superior {G : Finset W.Being} {lN lU : C.Law} {lo hi m : ℝ} (hlm : lo < m) (hmh : m ≤ hi)
    (hN : ∀ s, ∀ b ∈ G, C.welfare lN s b = lo ∨ C.welfare lN s b = hi)
    (hU : ∀ s, ∀ b ∈ G, m ≤ C.welfare lU s b ∧ C.welfare lU s b ≤ hi)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤
      ∑ s ∈ C.states, C.prob s * C.welfare lU s b)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lN s b)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lN s₀ b₀ = lo) :
    C.Superior lU lN := by
  have hall : ∀ φ, Chooser φ → ∀ b, expect C φ lN b ≤ expect C φ lU b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact Contract.expect_le_of_spread (hlm.le.trans hmh) (fun s => hN s b hb)
        (fun s => ⟨hlm.le.trans (hU s b hb).1, (hU s b hb).2⟩) (hmean b hb) hφ
    · unfold Contract.expect
      exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])
  refine Contract.superior_of_expect' hall (chooser_min m) (b0 := b₀) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    show min _ m ≤ min _ m
    rw [min_eq_right (hU s b₀ hb₀).1]
    exact min_le_right _ _
  · refine mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)
    show min _ m < min _ m
    rw [min_eq_right (hU s₀ b₀ hb₀).1, hlow, min_eq_left hlm.le]
    exact hlm

end Unemployment

/-! ### Baily and Chetty: the optimal benefit (006.39(b))

The clean model. A worker earns `y` when employed and produces `h < y` at home when unemployed. Under the benefit `b`
it pays the contribution `t b` when employed, and its chance of employment `e b` is what its own search effort, at the
cost `ψ`, makes it (I1: it chooses `e` to maximize its expected utility, so `u (y - t) - u (h + b) = ψ' (e)`). The scheme
balances its budget: `e b · t b = (1 - e b) · b`. The worker's (ex ante, behind the veil) expected utility is
`bcW b = e u (y - t) + (1 - e) u (h + b) - ψ (e)`. Moral hazard is `e' < 0`: a higher benefit lowers search. -/

section BailyChetty

/-- The worker's expected utility under the benefit `b` (Baily 1978; Chetty 2006). -/
noncomputable def bcW (u ψ e t : ℝ → ℝ) (y h b : ℝ) : ℝ :=
  e b * u (y - t b) + (1 - e b) * u (h + b) - ψ (e b)

/-- **(b) The Baily–Chetty formula.** At any benefit `b0`, the marginal value of raising the benefit is the marginal
gain from consumption smoothing, `(1 - e) (u'(c_u) - u'(c_e))`, less the moral-hazard cost, `-u'(c_e) (b + t) e'`: the
fiscal cost of the unemployment the benefit induces. The worker's own response to the benefit drops out (the envelope
theorem, from the worker's first-order condition `hfoc`); only the effect on the budget remains (`hbud`). The optimal
benefit equates the two. -/
theorem bc_deriv {u ψ e t : ℝ → ℝ} {y h b0 e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' b0) (ht : HasDerivAt t t' b0)
    (hue : HasDerivAt u ue (y - t b0)) (huu : HasDerivAt u uu (h + b0)) (hψ : HasDerivAt ψ ψ' (e b0))
    (hfoc : u (y - t b0) - u (h + b0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b) :
    HasDerivAt (bcW u ψ e t y h) ((1 - e b0) * (uu - ue) + ue * (b0 + t b0) * e') b0 := by
  have h1 : HasDerivAt (fun b => u (y - t b)) (ue * (0 - t')) b0 :=
    hue.comp b0 ((hasDerivAt_const b0 y).sub ht)
  have h2 : HasDerivAt (fun b => u (h + b)) (uu * (0 + 1)) b0 :=
    huu.comp b0 ((hasDerivAt_const b0 h).add (hasDerivAt_id b0))
  have h3 : HasDerivAt (fun b => ψ (e b)) (ψ' * e') b0 := hψ.comp b0 he
  have hW := ((he.mul h1).add (((hasDerivAt_const b0 (1 : ℝ)).sub he).mul h2)).sub h3
  have hL : HasDerivAt (fun b => e b * t b) (e' * t b0 + e b0 * t') b0 := he.mul ht
  have hR : HasDerivAt (fun b => (1 - e b) * b) ((0 - e') * b0 + (1 - e b0) * 1) b0 :=
    ((hasDerivAt_const b0 (1 : ℝ)).sub he).mul (hasDerivAt_id b0)
  have hfun : (fun b => e b * t b) = (fun b => (1 - e b) * b) := funext hbud
  rw [hfun] at hL
  have hd := hL.unique hR
  have key : (1 - e b0) * (uu - ue) + ue * (b0 + t b0) * e' =
      e' * u (y - t b0) + e b0 * (ue * (0 - t')) + ((0 - e') * u (h + b0) + (1 - e b0) * (uu * (0 + 1))) -
        ψ' * e' := by
    linear_combination (-e') * hfoc + ue * hd
  rw [key]
  exact hW

/-- The contribution is zero where the benefit is, if some workers are employed. -/
theorem bc_t_zero {e t : ℝ → ℝ} (hbud : ∀ b, e b * t b = (1 - e b) * b) (he0 : 0 < e 0) : t 0 = 0 := by
  have h := hbud 0
  rw [mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left he0.ne'

/-- **(b) The optimal benefit is positive (every utility strictly concave on a set `S` holding `h` and `y`).** At zero
benefit the moral-hazard cost
vanishes (there is nothing yet to pay for the induced unemployment) while the gain from smoothing is positive, since a
strictly concave utility has a higher marginal utility at home production `h` than at the wage `y > h`. So a small
positive benefit beats none. -/
theorem bc_positive {u ψ e t : ℝ → ℝ} {y h e' t' ue uu ψ' : ℝ} {S : Set ℝ} (hu : StrictConcaveOn ℝ S u)
    (hhS : h ∈ S) (hyS : y ∈ S) (hhy : h < y) (he : HasDerivAt e e' 0) (ht : HasDerivAt t t' 0)
    (hue : HasDerivAt u ue (y - t 0)) (huu : HasDerivAt u uu (h + 0)) (hψ : HasDerivAt ψ ψ' (e 0))
    (hfoc : u (y - t 0) - u (h + 0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b)
    (he0 : 0 < e 0) (he1 : e 0 < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW u ψ e t y h 0 < bcW u ψ e t y h ε := by
  have ht0 := bc_t_zero hbud he0
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  rw [ht0, sub_zero] at hue
  rw [add_zero] at huu
  have hsm : ue < uu := (hu.lt_slope_of_hasDerivAt hhS hyS hhy hue).trans
    (hu.slope_lt_of_hasDerivAt hhS hyS hhy huu)
  refine eventually_lt_of_hasDerivAt_pos hd ?_
  rw [ht0]
  have : 0 < (1 - e 0) * (uu - ue) := mul_pos (by linarith) (by linarith)
  linarith

/-- **(b) The optimal benefit is below full replacement wherever there is moral hazard.** At full replacement (the
unemployed consume what the employed do, `y - t = h + b`) the smoothing gain vanishes while the moral-hazard cost does
not: if a higher benefit lowers employment (`e' < 0`), marginal utility is positive and the scheme pays something
(`b + t > 0`), a slightly lower benefit is better. -/
theorem bc_below_full {u ψ e t : ℝ → ℝ} {y h bF e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' bF) (ht : HasDerivAt t t' bF)
    (hue : HasDerivAt u ue (y - t bF)) (huu : HasDerivAt u uu (h + bF)) (hψ : HasDerivAt ψ ψ' (e bF))
    (hfoc : u (y - t bF) - u (h + bF) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b)
    (hfull : y - t bF = h + bF) (hmh : e' < 0) (hue0 : 0 < ue) (hpos : 0 < bF + t bF) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW u ψ e t y h bF < bcW u ψ e t y h (bF - ε) := by
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  have huu' : HasDerivAt u ue (h + bF) := by rw [← hfull]; exact hue
  have heq : uu = ue := huu.unique huu'
  rw [heq, sub_self, mul_zero, zero_add] at hd
  have hd0 : HasDerivAt (bcW u ψ e t y h) (ue * (bF + t bF) * e') (bF - 0) := by rw [sub_zero]; exact hd
  have hc := hd0.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) bF).sub (hasDerivAt_id (0 : ℝ)))
  have hneg : ue * (bF + t bF) * e' * (0 - 1) > 0 := by
    have : ue * (bF + t bF) * e' < 0 := mul_neg_of_pos_of_neg (mul_pos hue0 hpos) hmh
    linarith
  have hev := eventually_lt_of_hasDerivAt_pos hc hneg
  refine hev.mono fun ε hε => ?_
  simpa [Function.comp] using hε

/-- **(b) Without moral hazard, full replacement.** If the benefit does not change behaviour (`e' = 0`), the marginal
value of the benefit is the smoothing gain alone, `(1 - e) (u'(c_u) - u'(c_e))`: it vanishes only where marginal
utilities are equal, at full replacement for a strictly concave utility. Full insurance at a fair premium is then the
best fair contract (`Insurance.eu_fair_le`). -/
theorem bc_no_moral_hazard {u ψ e t : ℝ → ℝ} {y h b0 e' t' ue uu ψ' : ℝ}
    (he : HasDerivAt e e' b0) (ht : HasDerivAt t t' b0)
    (hue : HasDerivAt u ue (y - t b0)) (huu : HasDerivAt u uu (h + b0)) (hψ : HasDerivAt ψ ψ' (e b0))
    (hfoc : u (y - t b0) - u (h + b0) = ψ') (hbud : ∀ b, e b * t b = (1 - e b) * b) (hnomh : e' = 0) :
    HasDerivAt (bcW u ψ e t y h) ((1 - e b0) * (uu - ue)) b0 := by
  have hd := bc_deriv he ht hue huu hψ hfoc hbud
  rw [hnomh, mul_zero, add_zero] at hd
  exact hd

/-- The employment chance of the first instance: `1/(2 + b²)`. -/
noncomputable def eP (b : ℝ) : ℝ := (2 + b ^ 2)⁻¹

/-- The balanced contribution of the first instance: `b + b³`. -/
def tP (b : ℝ) : ℝ := b + b ^ 3

/-- **The premises of `bc_positive` are consistent.** Logarithmic utility (strictly concave on the positive reals),
the wage `3`, home production `1`, the employment chance `1/(2 + b²)`, the balanced contribution `b + b³`, and a search
cost linear in effort with the slope the worker's first-order condition requires: every hypothesis holds, and a small
positive benefit beats none. -/
theorem bc_positive_instance :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW Real.log (fun x => Real.log 3 * x) eP tP 3 1 0 <
      bcW Real.log (fun x => Real.log 3 * x) eP tP 3 1 ε := by
  have ht0 : tP 0 = 0 := by norm_num [tP]
  have he : HasDerivAt eP (-(0 + ((2 : ℕ) : ℝ) * 0 ^ (2 - 1)) / (2 + 0 ^ 2) ^ 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add (hasDerivAt_pow 2 (0 : ℝ))).inv (by norm_num)
  have ht : HasDerivAt tP (1 + ((3 : ℕ) : ℝ) * 0 ^ (3 - 1)) 0 := (hasDerivAt_id (0 : ℝ)).add (hasDerivAt_pow 3 0)
  have hue : HasDerivAt Real.log (3 - tP 0)⁻¹ (3 - tP 0) := Real.hasDerivAt_log (by rw [ht0]; norm_num)
  have huu : HasDerivAt Real.log (1 + 0 : ℝ)⁻¹ (1 + 0) := Real.hasDerivAt_log (by norm_num)
  have hψ : HasDerivAt (fun x => Real.log 3 * x) (Real.log 3 * 1) (eP 0) := (hasDerivAt_id (eP 0)).const_mul _
  have hfoc : Real.log (3 - tP 0) - Real.log (1 + 0) = Real.log 3 * 1 := by
    rw [ht0]
    simp
  have hbud : ∀ b, eP b * tP b = (1 - eP b) * b := by
    intro b
    have hb : (2 + b ^ 2) ≠ 0 := by positivity
    unfold eP tP
    field_simp
    ring
  exact bc_positive strictConcaveOn_log_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) (by norm_num) he ht hue huu hψ hfoc hbud (by norm_num [eP])
    (by norm_num [eP])

/-- The employment chance of the second instance: `1/(1 + b²)`, falling in the benefit for `b > 0`. -/
noncomputable def eF (b : ℝ) : ℝ := (1 + b ^ 2)⁻¹

/-- The balanced contribution of the second instance: `b³`. -/
def tF (b : ℝ) : ℝ := b ^ 3

/-- **The premises of `bc_below_full` are consistent.** Logarithmic utility, the wage `3`, home production `1`, the
employment chance `1/(1 + b²)` (moral hazard: it falls with the benefit), the balanced contribution `b³`, and no search
cost at the margin: at the benefit `1` the unemployed consume what the employed do (`2`), and a slightly lower benefit is
better. -/
theorem bc_below_full_instance :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bcW Real.log (fun _ => 0) eF tF 3 1 1 < bcW Real.log (fun _ => 0) eF tF 3 1 (1 - ε) := by
  have ht1 : tF 1 = 1 := by norm_num [tF]
  have he : HasDerivAt eF (-(0 + ((2 : ℕ) : ℝ) * 1 ^ (2 - 1)) / (1 + 1 ^ 2) ^ 2) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (1 : ℝ))).inv (by norm_num)
  have ht : HasDerivAt tF (((3 : ℕ) : ℝ) * 1 ^ (3 - 1)) 1 := hasDerivAt_pow 3 1
  have hue : HasDerivAt Real.log (3 - tF 1)⁻¹ (3 - tF 1) := Real.hasDerivAt_log (by rw [ht1]; norm_num)
  have huu : HasDerivAt Real.log (1 + 1 : ℝ)⁻¹ (1 + 1) := Real.hasDerivAt_log (by norm_num)
  have hψ : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (eF 1) := hasDerivAt_const _ _
  have hfoc : Real.log (3 - tF 1) - Real.log (1 + 1) = 0 := by
    rw [ht1]
    norm_num
  have hbud : ∀ b, eF b * tF b = (1 - eF b) * b := by
    intro b
    have hb : (1 + b ^ 2) ≠ 0 := by positivity
    unfold eF tF
    field_simp
    ring
  exact bc_below_full he ht hue huu hψ hfoc hbud (by rw [ht1]; norm_num) (by norm_num)
    (by rw [ht1]; norm_num) (by rw [ht1]; norm_num)

end BailyChetty

/-! ## 3. Old-age provision (006.40) -/

section OldAge

/-- **(a) Annuities beat saving alone (Yaari 1965).** A being saves `A` for old age, which it reaches with chance
`π ∈ (0, 1]`, at the gross return `R ≥ 0`; it holds `B` in bonds and the rest in a fair annuity, which pays `1/π` per
unit to those alive. What it can consume if alive, `R B + R (A - B)/π`, is largest when it holds no bonds: bonds pay
the dead, annuities only the living. -/
theorem yaari {π R A B : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hR : 0 ≤ R) (hB0 : 0 ≤ B) :
    R * B + R * (A - B) / π ≤ R * A / π := by
  have h1 : R * B ≤ R * B / π := by
    rw [le_div_iff₀ hπ0]
    nlinarith [mul_nonneg hR hB0]
  have e : R * A / π = R * B / π + R * (A - B) / π := by
    field_simp
    ring
  linarith

/-- **(a) Strictly, where survival is uncertain** (`π < 1`), the return positive and some bonds held. -/
theorem yaari_strict {π R A B : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 0 < R) (hB0 : 0 < B) :
    R * B + R * (A - B) / π < R * A / π := by
  have h1 : R * B < R * B / π := by
    rw [lt_div_iff₀ hπ0]
    nlinarith [mul_pos hR hB0]
  have e : R * A / π = R * B / π + R * (A - B) / π := by
    field_simp
    ring
  linarith

/-- **(a) The fair annuity breaks even.** Paying `R X / π` to each of the survivors (a share `π`) costs what the funds
`X` earn, `R X`. -/
theorem annuity_fair {π R X : ℝ} (hπ : π ≠ 0) : π * (R * X / π) = R * X := by
  field_simp

/-- **(b) Pay-as-you-go pays the growth of the wage bill (Samuelson 1958; Aaron 1966).** Each generation's
contribution `C t` pays the pensions of the generation before it. If the wage bill grows by the factor `G = (1 + n)(1 +
g)` (population growth `n`, wage growth `g`), so that `C (t + 1) = G C t`, a generation that paid `C t` receives
`G C t`; a funded scheme would have paid it `(1 + r) C t`. -/
theorem payg_return {C : ℕ → ℝ} {n g : ℝ} (hC : ∀ t, C (t + 1) = (1 + n) * (1 + g) * C t) (t : ℕ) :
    C (t + 1) = (1 + (n + g + n * g)) * C t := by
  rw [hC t]
  ring

/-- **(b) Aaron's condition.** For a generation that contributes (`C t > 0`), pay-as-you-go pays more than funding
exactly when the wage bill grows faster than the interest rate: `(1 + r) C t < C (t + 1) ↔ 1 + r < G`. -/
theorem aaron_iff {C : ℕ → ℝ} {G r : ℝ} (hC : ∀ t, C (t + 1) = G * C t) {t : ℕ} (ht : 0 < C t) :
    (1 + r) * C t < C (t + 1) ↔ 1 + r < G := by
  rw [hC t]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_right h ht.le
  · intro h
    exact mul_lt_mul_of_pos_right h ht

/-- **(b) Samuelson's gift.** Where the wage bill grows faster than the interest rate (`1 + r < G`, a dynamically
inefficient economy) and contributions are positive, introducing pay-as-you-go makes every generation better off: the
first old receive `C 0` without having paid, and every later generation receives `C (t + 1)`, more than the `(1 + r) C t`
its contribution would have earned. -/
theorem samuelson {C : ℕ → ℝ} {G r : ℝ} (hC : ∀ t, C (t + 1) = G * C t) (h0 : 0 < C 0) (hG : 1 + r < G)
    (hr : 0 < 1 + r) : 0 < C 0 ∧ ∀ t, (1 + r) * C t < C (t + 1) := by
  have hpos : ∀ t, 0 < C t := by
    intro t
    induction t with
    | zero => exact h0
    | succ k ih => rw [hC k]; exact mul_pos (by linarith) ih
  exact ⟨h0, fun t => (aaron_iff hC (hpos t)).2 hG⟩

/-- **(c) Breyer's identity.** A pay-as-you-go scheme is replaced by a funded one at date `0`. Under pay-as-you-go the
old of date `0` would receive `C 0`, and each generation `t` would pay `C (t + 1)` to the old of date `t + 1` and receive
`C (t + 1)`; under funding it receives `(1 + r) C t` instead (all in the money of its old age). The transition pays the
old of date `0` the compensation `κ`, financed by public debt `D` (`D 0 = κ`), which generation `t` services by the tax
`τ t` (`D (t + 1) = (1 + r) D t - τ t`). Then the gains of the old and of generations `0, …, T - 1`, each discounted to
date `0` at the interest rate, add up exactly to the excess of the debt left at `T` over the implicit debt that
pay-as-you-go would have left there (`C T`): `(D T - C T) / (1 + r) ^ T`. The implicit debt of pay-as-you-go is real. -/
theorem breyer_identity {r κ : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = κ)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (T : ℕ) :
    (κ - C 0) + ∑ t ∈ Finset.range T, (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) =
      (D T - C T) / (1 + r) ^ T := by
  induction T with
  | zero => simp [hD0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hτ : τ k = (1 + r) * D k - D (k + 1) := by rw [hD k]; ring
    rw [hτ]
    have hp : (1 + r) ^ k ≠ 0 := pow_ne_zero _ hr.ne'
    have hp1 : (1 + r) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    rw [pow_succ] at hp1 ⊢
    field_simp
    ring

/-- **(c) Breyer's impossibility (Breyer 1989).** No transition from pay-as-you-go to funding makes the old and the
generations `0, …, T - 1` all at least as well off, and one of them better off, unless it leaves at `T` more debt than the
implicit debt pay-as-you-go would have left (`C T < D T`): whatever the earlier generations gain is borrowed from the
generations after `T`. A Pareto-improving transition does not exist; funding helps later generations only by taking
from the old, or the reverse. -/
theorem breyer {r κ : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = κ)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (T : ℕ)
    (hold : C 0 ≤ κ) (hgen : ∀ t < T, τ t ≤ C t * (1 + r) - C (t + 1))
    (hsome : C 0 < κ ∨ ∃ t < T, τ t < C t * (1 + r) - C (t + 1)) : C T < D T := by
  have hid := breyer_identity hr C D τ hD0 hD T
  have hterm : ∀ t ∈ Finset.range T, 0 ≤ (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) :=
    fun t ht => div_nonneg (by linarith [hgen t (Finset.mem_range.1 ht)]) (pow_pos hr _).le
  have hpos : 0 < (κ - C 0) + ∑ t ∈ Finset.range T, (C t * (1 + r) - C (t + 1) - τ t) / (1 + r) ^ (t + 1) := by
    rcases hsome with h | ⟨t0, ht0, hlt⟩
    · have := Finset.sum_nonneg hterm
      linarith
    · have h1 : 0 < (C t0 * (1 + r) - C (t0 + 1) - τ t0) / (1 + r) ^ (t0 + 1) :=
        div_pos (by linarith) (pow_pos hr _)
      have h2 := Finset.single_le_sum hterm (Finset.mem_range.2 ht0)
      linarith
  rw [hid] at hpos
  have := (div_pos_iff_of_pos_right (pow_pos hr T)).1 hpos
  linarith

/-- **(c) Making the implicit debt explicit changes nothing.** If the transition compensates the old exactly
(`κ = C 0`) and taxes each generation exactly its gain from funding, the explicit debt equals the implicit debt at
every date: `D T = C T`. Every generation is as well off as under pay-as-you-go. -/
theorem breyer_neutral {r : ℝ} (hr : 0 < 1 + r) (C D τ : ℕ → ℝ) (hD0 : D 0 = C 0)
    (hD : ∀ t, D (t + 1) = (1 + r) * D t - τ t) (hτ : ∀ t, τ t = C t * (1 + r) - C (t + 1)) (T : ℕ) :
    D T = C T := by
  have hid := breyer_identity hr C D τ hD0 hD T
  simp only [hτ, sub_self, zero_div, Finset.sum_const_zero, add_zero] at hid
  have hp : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
  rw [eq_comm, div_eq_zero_iff] at hid
  rcases hid with h | h
  · linarith
  · exact absurd h hp

variable {W : World} {C : Contract W}

/-- **(d) Pay-as-you-go introduced where the interest rate exceeds growth is rejected by every chooser, if it takes
from generations no better off than the first old.** Let `l` (pay-as-you-go introduced) against `l'` (funding) be
regressive at `m`: the first old gain, and they are at or above `m` under funding; every later generation loses, and
they are at or below `m` (`Contract.Regressive`). If each of infinitely many later generations loses at least `δ > 0`
(where `r > G`: `(1 + r - G) C t` each), pay-as-you-go is not justified, for every chooser (the core's
`not_justified_of_regressive`, with the net gain eventually negative by `netGain_eventually_neg`). -/
theorem payg_not_justified {G0 : Finset W.Being} {l l' : C.Law} {δ m : ℝ} (hδ : 0 < δ) (hl' : l' ∈ C.feasible)
    (hR : Regressive C l l' m) (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ¬ C.Justified l := by
  obtain ⟨s, hs⟩ := exists_loss (lt_of_lt_of_le hδ (hloss 0))
  exact Contract.not_justified_of_regressive hl' hR ⟨s, g 0, hs⟩
    ((netGain_eventually_neg hδ hrest g hg hgG hgen hloss).mono fun _ h => h.le)

/-- **(d) Funding is never beaten by a gift that later generations repay with more (the utilitarian).** Under the same
losses, `l` is not superior to `l'`: the utilitarian strictly prefers `l'` over every long enough horizon. This holds
whatever the levels: where the first old are poorer, the cautious chooser may still want the gift (model P3), and then
both are justified. -/
theorem payg_not_superior {G0 : Finset W.Being} {l l' : C.Law} {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id ((netGain_eventually_neg hδ hrest g hg hgG hgen hloss).mono fun T h => by
    have := Contract.value_id_sub (C := C) l l' T
    linarith)

end OldAge

/-! ### Defaults for saving beyond the basic level (Madrian and Shea 2001; 006.40(d))

A being gains `g` (by its own lights) from saving through the scheme rather than not, and acting against a default
costs it `κ ≥ 0` (attention, inertia). Under an opt-out default it stays enrolled unless leaving pays more than it
costs; under an opt-in default it enrols only if enrolling pays more than it costs; under a mandate it saves. Its
welfare, measured from not saving: `max g (-κ)` under opt-out, `max (g - κ) 0` under opt-in, `g` under a mandate. -/

section Defaults

/-- **(d) A self-interested being stays enrolled under an opt-out default exactly when leaving does not pay:**
`-κ ≤ g`. -/
theorem stays_iff {g κ : ℝ} : max g (-κ) = g ↔ -κ ≤ g := max_eq_left_iff

/-- **(d) Defaults raise participation (Madrian and Shea).** Every being that would enrol under opt-in stays under
opt-out; the beings in the band `-κ ≤ g ≤ κ` save under opt-out and not under opt-in. -/
theorem optIn_imp_optOut {g κ : ℝ} (hκ : 0 ≤ κ) (h : κ < g) : -κ ≤ g := by linarith

/-- **(d) An opt-out default beats a mandate for every being (Pareto).** A being that would not save loses `-g` under
a mandate but at most `κ` under the default, and a being that would save is as well off: `g ≤ max g (-κ)`. Strictly for
a being whose loss from saving exceeds the cost of opting out (`g < -κ`). So a mandate to save beyond the basic level,
whose only effect is on the saver, is rejected by the veil wherever an opt-out default is feasible, and it breaks the
rule against hard paternalism (`Insurance.selfMandate_breaks_rule`). -/
theorem optOut_ge_mandate (g κ : ℝ) : g ≤ max g (-κ) := le_max_left _ _

/-- **(d) Strictly, where opting out pays.** -/
theorem optOut_gt_mandate {g κ : ℝ} (h : g < -κ) : g < max g (-κ) := by
  rw [max_eq_right h.le]
  exact h

/-- **(d) Which default (the choice most beings would make).** Opt-out against opt-in differs, for a being that gains
from saving (`0 ≤ g`), by `min g κ` in favour of opt-out, and for a being that loses (`g ≤ 0`) by `min (-g) κ` in favour
of opt-in. So the default should be the choice that the beings would make, weighted by `min (|g|, κ)`: the utilitarian's
default. -/
theorem default_gain {g κ : ℝ} (hκ : 0 ≤ κ) (hg : 0 ≤ g) : max g (-κ) - max (g - κ) 0 = min g κ := by
  rw [max_eq_left (by linarith)]
  rcases le_total g κ with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]
    ring
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

/-- The same for a being that loses from saving. -/
theorem default_loss {g κ : ℝ} (hκ : 0 ≤ κ) (hg : g ≤ 0) : max g (-κ) - max (g - κ) 0 = -min (-g) κ := by
  rw [max_eq_right (by linarith : g - κ ≤ 0)]
  rcases le_total (-g) κ with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]
    ring
  · rw [max_eq_right (by linarith), min_eq_right h]
    ring

end Defaults

/-! ## 4. Disability, accident and long-term care (006.41): no-fault against tort -/

section NoFault

variable {X : Type*}

/-- The social cost of care `x` where each accident causes the harm `H` and costs `A` to administer (a lawsuit under
tort, a claim under no-fault insurance). -/
def adminCost (c π : X → ℝ) (H A : ℝ) (x : X) : ℝ := c x + π x * (H + A)

/-- **Experience rating keeps deterrence.** Under workers' accident insurance whose premium is rated on the employer's
own accidents (`π x (H + A)` for care `x`), the employer that minimizes its cost chooses the care that minimizes the
social cost (`Torts.rated_premium_iff`, with the administrative cost counted in the harm). A flat premium would lose it
(`Torts.flat_premium_iff`, `Insurance.pauly`). -/
theorem rated_noFault_efficient {c π : X → ℝ} {H A : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + π y * (H + A)) x ↔ Torts.EfficientCare c π (H + A) x :=
  Torts.rated_premium_iff

/-- **No-fault costs no more where it is cheaper to administer.** If no-fault claims cost no more to handle than
lawsuits (`AN ≤ AT`) and the employer chooses care efficiently under each (experience-rated premiums; liability), the
social cost under no-fault is at most that under tort. -/
theorem noFault_le {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hN : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 ≤ π xT) (hA : AN ≤ AT) :
    adminCost c π H AN xN ≤ adminCost c π H AT xT := by
  refine (hN xT).trans ?_
  unfold adminCost
  nlinarith

/-- **Strictly, where accidents happen and no-fault is strictly cheaper.** -/
theorem noFault_lt {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hN : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) :
    adminCost c π H AN xN < adminCost c π H AT xT := by
  refine (hN xT).trans_lt ?_
  unfold adminCost
  nlinarith

variable {W : World} {C : Contract W}

/-- **(006.41) Tort claims against the employer are rejected where no-fault insurance is cheaper (every chooser,
given transfers).** The beings of `G` (employers' owners, workers) get a common part plus the market's surplus less the
social cost of accidents: `x0 - adminCost … AT xT` under tort, `x0 - adminCost … AN xN` under no-fault with
experience-rated premiums. If no-fault is strictly cheaper to administer and accidents happen, the tort regime is not
justified (`Contract.Transfers.not_justified_of_surplus`). -/
theorem tort_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lT lN : C.Law}
    {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X} (hT : Transfers C G) (hlN : lN ∈ C.feasible)
    (hTs : Contract.Surplus C G k0 lT (x0 - adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b)
    (hmin : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) : ¬ C.Justified lT :=
  Contract.Transfers.not_justified_of_surplus hT hlN hTs hNs hout (by linarith [noFault_lt hmin hπ hA])

end NoFault

/-! ## 5. The Samaritan's dilemma (006.42) -/

section Samaritan

/-- **(a) A rescue crowds out insurance (Buchanan 1975; Coate 1995).** A being with wealth `w` faces a loss `L` with
chance `p`. Insured at the fair premium it has `w - p L` for sure. Uninsured it keeps `w`, or after the loss whatever
the polity's rescue leaves it, at least the floor `f`: `max (w - L) f`. If the polity cannot commit not to rescue, and
the floor is at least the insured position, not insuring is worth at least as much to the being, whatever its
(increasing) utility: it does not insure. -/
theorem samaritan_no_insurance {u : ℝ → ℝ} (hu : Monotone u) {w L p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : 0 ≤ L) (hf : w - p * L ≤ f) :
    u (w - p * L) ≤ (1 - p) * u w + p * u (max (w - L) f) := by
  have h1 : u (w - p * L) ≤ u w := hu (by nlinarith)
  have h2 : u (w - p * L) ≤ u (max (w - L) f) := hu (hf.trans (le_max_right _ _))
  nlinarith

/-- **(a) A higher floor makes going uninsured more attractive** (every increasing utility). -/
theorem rescue_mono {u : ℝ → ℝ} (hu : Monotone u) {w L p f f' : ℝ} (hp0 : 0 ≤ p) (hff : f ≤ f') :
    (1 - p) * u w + p * u (max (w - L) f) ≤ (1 - p) * u w + p * u (max (w - L) f') := by
  have := hu (max_le_max (le_refl (w - L)) hff)
  nlinarith

/-- **(a) The rescue's deadweight cost is borne by others.** The uninsured being gains the premium in the good states
and is lifted to the floor `f` in the bad one, at the cost `(1 + λ) R` to the others (the rescue `R = f - (w - L)`
raised with the excess burden `λ`). Against the insured law, the group's total gains `p L` in the good states and loses
`(1 - p) L + λ R` in the bad one: on average it loses `p λ R`. -/
theorem samaritan_mean (τ p L lam R : ℝ) :
    (1 - p) * (τ + p * L) + p * (τ - (1 - p) * L - lam * R) = τ - p * lam * R := by ring

variable {W : World} {C : Contract W}

/-- **(b) The mandate is required where the polity rescues (every chooser, given transfers).** Under `lM` (a mandate
to insure at the fair premium) the group's total is a sure `τ`; under `lN` (no mandate: the being stays out, the polity
rescues it at a deadweight cost) its mean total is lower. Where transfers within the group are feasible, `lN` is not
justified (`Insurance.noRequirement_not_justified`, the shape of `Insolvency.not_justified_of_sure`). -/
theorem samaritan_mandate {G : Finset W.Being} {lN lM : C.Law} {τ : ℝ} (hT : Transfers C G)
    (hf : lM ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b)
    (hsure : ∀ s, total C G lM s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ) :
    ¬ C.Justified lN :=
  Insurance.noRequirement_not_justified hT hf hout hsure hmean

/-- **(b) The Samaritan mandate is not paternalism.** If lifting the mandate for the being `b` (judged as the rule against hard
paternalism judges it, `b`'s own welfare floored at its welfare under the mandate) lowers the utilitarian value strictly, because
the rescue costs the others more than `b` gains, the curtailment stands under that rule: not every chooser weakly prefers
the lift. -/
theorem samaritan_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (h : ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l) :
    ¬ PrefersP C (judged C compt l l' b) (C.welfare l) :=
  not_prefersP_of_util (h.mono fun _ hT => by rwa [value_eq_valueP] at hT)

end Samaritan

/-! ## 6. Insurance of skills against automation (006.43) -/

section Automation

/-- The surplus from using a technology at the intensity `x`, whose marginal gain falls from `a`: `a x - x²/2`. -/
noncomputable def techSurplus (a x : ℝ) : ℝ := a * x - x ^ 2 / 2

/-- **Under a tax `t` per unit of use, a self-interested user chooses `a - t`** (I1): it maximizes
`(a - t) x - x²/2`. -/
theorem use_best (a t x : ℝ) : (a - t) * x - x ^ 2 / 2 ≤ (a - t) * (a - t) - (a - t) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - (a - t))]

/-- **Taxing the technology's use wastes `t²/2`** (production efficiency; Diamond and Mirrlees 1971): the surplus at
the use a tax `t` induces is `a²/2 - t²/2`, below the untaxed `a²/2` whenever `t ≠ 0`. -/
theorem useTax_surplus (a t : ℝ) : techSurplus a (a - t) = a ^ 2 / 2 - t ^ 2 / 2 := by
  unfold techSurplus
  ring

/-- **Strictly, for any nonzero tax.** -/
theorem useTax_lt {a t : ℝ} (ht : t ≠ 0) : techSurplus a (a - t) < techSurplus a a := by
  rw [useTax_surplus]
  unfold techSurplus
  have := pow_pos (abs_pos.2 ht) 2
  rw [sq_abs] at this
  nlinarith

/-- **Wage insurance keeps the reason to work again; unemployment benefits weaken it.** A displaced worker earned `w0`
and is offered a new job at `w1 ≤ w0`, against the value `ℓ` of not working. Wage insurance paying the share `s ≥ 0` of
the wage loss on re-employment raises the gain from taking the job to `(1 - s) w1 + s w0 - ℓ ≥ w1 - ℓ`; a benefit `b ≥ 0`
paid only while unemployed lowers it to `w1 - (ℓ + b) ≤ w1 - ℓ`. -/
theorem wageInsurance_incentive {w0 w1 ℓ s b : ℝ} (hw : w1 ≤ w0) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    w1 - (ℓ + b) ≤ w1 - ℓ ∧ w1 - ℓ ≤ (1 - s) * w1 + s * w0 - ℓ := by
  constructor
  · linarith
  · nlinarith

variable {W : World} {C : Contract W}

/-- **The skill's risk is common to its holders.** When a technology makes a skill obsolete, every holder loses at
once: a common shock, which a mutual of the holders cannot insure (`pool_useless`), and whose exposure each worker
knows better than an insurer (`Insurance.adverse_selection`). Spread over all beings, it is insured
(`MarketFailures.equalize_superior`): this is that theorem, read for the displaced and the rest. -/
theorem displaced_spread {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

/-- **(006.43) A tax on the technology's use is rejected where its gains can be shared by transfers (every chooser,
given transfers).** Under `lX` (the use taxed at `t ≠ 0`) the beings of `G` get a common part plus the technology's
surplus at the taxed use; under `lG` (no tax on use; the insurance financed from the gains by transfers) at the
untaxed use. `lX` is not justified. -/
theorem useTax_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lG : C.Law}
    {x0 a t : ℝ} (hT : Transfers C G) (hlG : lG ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (ht : t ≠ 0) : ¬ C.Justified lX :=
  Contract.Transfers.not_justified_of_surplus hT hlG hX hG hout (by linarith [useTax_lt (a := a) ht])

end Automation

/-! ## 7. Transfers in kind or in cash (006.44) -/

section InKind

/-- The bundles (of a good and everything else) a being with money `m` can buy after receiving `c` in cash. -/
def cashSet (m c : ℝ) : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ m + c}

/-- The bundles it can have after receiving `c` units of the good in kind (which it cannot sell): at least `c` of the
good. -/
def kindSet (m c : ℝ) : Set (ℝ × ℝ) := {q | c ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ m + c}

/-- In kind is a restriction of cash. -/
theorem kindSet_subset {m c : ℝ} (hc : 0 ≤ c) : kindSet m c ⊆ cashSet m c :=
  fun _ hq => ⟨hc.trans hq.1, hq.2.1, hq.2.2⟩

/-- **(a) Cash is worth at least as much to a recipient that knows its needs** (whatever its preferences `U`): its
best bundle with cash is at least as good as any bundle in kind. -/
theorem cash_ge_kind {m c : ℝ} (hc : 0 ≤ c) {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ} (hbest : ∀ q ∈ cashSet m c, U q ≤ U qC)
    {q : ℝ × ℝ} (hq : q ∈ kindSet m c) : U q ≤ U qC :=
  hbest q (kindSet_subset hc hq)

/-- **(a) Strictly, where the recipient wants less of the good than it is given.** If its best bundle with cash is its
only best, and contains less of the good than `c`, every bundle in kind is strictly worse. -/
theorem kind_lt_cash {m c : ℝ} {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ} (hbest : ∀ q ∈ cashSet m c, q ≠ qC → U q < U qC)
    (hc : 0 ≤ c) (hless : qC.1 < c) {q : ℝ × ℝ} (hq : q ∈ kindSet m c) : U q < U qC :=
  hbest q (kindSet_subset hc hq) fun h => by rw [h] at hq; exact absurd hq.1 (not_le.2 hless)

/-- **(c) A guardian's diversion.** A ward's guardian receives `c` in cash; with chance `p` the guardian is bad and
diverts the share `δ`. In kind, the ward gets the share `θ` of the value (the restriction's cost). In kind is worth more
to the ward exactly when `1 - p δ < θ`. Under G every guardian is bad with a positive chance (`Contract.pBad_pos`), so
care in kind that costs nothing in value (`θ = 1`) is strictly better wherever diversion is possible. -/
theorem guardian_iff {c p δ θ : ℝ} (hc : 0 < c) :
    (1 - p) * c + p * ((1 - δ) * c) < θ * c ↔ 1 - p * δ < θ := by
  have e : (1 - p) * c + p * ((1 - δ) * c) = (1 - p * δ) * c := by ring
  rw [e]
  exact mul_lt_mul_iff_of_pos_right hc

variable {W : World} {C : Contract W}

/-- **(b) A screen that leaves the needy less than cash would is rejected (every chooser).** Under `lC` (cash) every
claimant, needy (`N`) or not (`R`), gets the share `c ≥ 0`; under `lS` (a screen: transfers in kind, or a work
requirement) only the needy claim, and get the value `v` net of the screen's cost. If `v < c` (the restriction costs
more than the targeting gains), every needy being and every other claimant is worse off under the screen: it is not
justified. -/
theorem screen_not_justified {N R : Finset W.Being} {lC lS : C.Law} {v c : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lS s b = C.welfare lC s b)
    (hvc : v < c) (hc : 0 ≤ c) {b₀ : W.Being} (hb₀ : b₀ ∈ N) (s₀ : C.State) (hC : lC ∈ C.feasible) :
    ¬ C.Justified lS := by
  refine Contract.not_justified_of_better hC (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hbN : b ∈ N
    · rw [hN s b hbN]; linarith
    · by_cases hbR : b ∈ R
      · rw [hR s b hbR hbN]; linarith
      · rw [hout s b hbN hbR]
  · rw [hN s₀ b₀ hb₀]; linarith

/-- **(b) The screen's structure.** If the needy gain `v - c ≥ 0` and stay at or below `m` under the screen, the other
claimants lose `c ≥ 0` and stay at or above `m`, and nobody else is affected, the move from the screen to cash is
regressive at `m` (`Contract.Regressive`): it takes from the needy to give to the better off. -/
theorem screen_regressive {N R : Finset W.Being} {lC lS : C.Law} {v c m : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lS s b = C.welfare lC s b)
    (hcv : c ≤ v) (hc : 0 ≤ c) (hNm : ∀ s, ∀ b ∈ N, C.welfare lS s b ≤ m)
    (hRm : ∀ s, ∀ b ∈ R, b ∉ N → m ≤ C.welfare lS s b) : Regressive C lC lS m := by
  intro s b
  by_cases hbN : b ∈ N
  · have e := hN s b hbN
    exact ⟨fun h => by linarith, fun _ => hNm s b hbN⟩
  · by_cases hbR : b ∈ R
    · have e := hR s b hbR hbN
      exact ⟨fun _ => hRm s b hbR hbN, fun h => by linarith⟩
    · have e := hout s b hbN hbR
      exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **(c) For a being that cannot judge its own good, the rule against hard paternalism is the veil's own verdict.** If `b` lacks capacity in
every state, the lift of a curtailment of `b` (cash in place of care in kind, say) is judged by what it actually gives
`b`: the curtailment stands under that rule exactly where some chooser does not weakly prefer the lift. Here: if some
chooser strictly prefers the in-kind law `l` to the lift `l'` over every long enough horizon, it stands. -/
theorem ward_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} (hb : ∀ s, ¬ compt s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) :
    ¬ PrefersP C (judged C compt l l' b) (C.welfare l) := by
  have hj : judged C compt l l' b = C.welfare l' := by
    funext s c
    exact Freedom.judged_of_not_capable (hb s)
  rw [hj]
  intro hp
  obtain ⟨T, h1, h2⟩ := ((hp φ hφ).and h).exists
  rw [value_eq_valueP, value_eq_valueP] at h2
  linarith

end InKind

/-! ## 8. Contributions linked to benefits (007.20; Summers 1989) -/

section Contributions

/-- The surplus of `x` hours at the wage `w`: earnings less the disutility of work `x²/2`. -/
noncomputable def laborSurplus (w x : ℝ) : ℝ := w * x - x ^ 2 / 2

/-- **A worker facing the effective rate `τe` on its earnings works `(1 - τe) w` hours** (I1: that maximizes
`(1 - τe) w x - x²/2`). -/
theorem hours_best (w τe x : ℝ) :
    (1 - τe) * w * x - x ^ 2 / 2 ≤ (1 - τe) * w * ((1 - τe) * w) - ((1 - τe) * w) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - (1 - τe) * w)]

/-- **The excess burden of the effective rate `τe` is `(τe w)²/2`.** -/
theorem excess_burden (w τe : ℝ) : laborSurplus w w - laborSurplus w ((1 - τe) * w) = (τe * w) ^ 2 / 2 := by
  unfold laborSurplus
  ring

/-- **Summers (1989): a contribution that buys a valued benefit distorts less than a tax of the same rate.** A
contribution at the rate `τ` whose benefit the worker values at `v ∈ [0, 1]` per unit is an effective tax of `τ (1 - v)`:
the worker counts the benefit as part of its pay. Its excess burden is at most that of the tax `τ`. -/
theorem summers {w τ v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    laborSurplus w w - laborSurplus w ((1 - τ * (1 - v)) * w) ≤ laborSurplus w w - laborSurplus w ((1 - τ) * w) := by
  rw [excess_burden, excess_burden]
  have h : (τ * (1 - v) * w) ^ 2 = (1 - v) ^ 2 * (τ * w) ^ 2 := by ring
  have h2 : (1 - v) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (τ * w)]

/-- **Strictly, where the benefit is valued and the tax bites** (`0 < v ≤ 1`, `τ w ≠ 0`). -/
theorem summers_strict {w τ v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) :
    laborSurplus w w - laborSurplus w ((1 - τ * (1 - v)) * w) < laborSurplus w w - laborSurplus w ((1 - τ) * w) := by
  rw [excess_burden, excess_burden]
  have h : (τ * (1 - v) * w) ^ 2 = (1 - v) ^ 2 * (τ * w) ^ 2 := by ring
  have h2 : (1 - v) ^ 2 < 1 := by nlinarith
  have h3 : 0 < (τ * w) ^ 2 := by positivity
  nlinarith

variable {W : World} {C : Contract W}

/-- **(007.20) Financing insurance by a general tax in place of linked contributions is rejected (every chooser, given
transfers).** Under `lC` the insurance is financed by contributions linked to its benefits (effective rate
`τ (1 - v)`), under `lX` by a tax at the rate `τ` with benefits unlinked; otherwise the beings of `G` get the same. `lX`
is not justified. Redistribution is then done by the earnings tax (Chapter 6, X5, X6), not by the contributions. -/
theorem unlinked_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lC : C.Law}
    {x0 w τ v : ℝ} (hT : Transfers C G) (hlC : lC ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) : ¬ C.Justified lX :=
  Contract.Transfers.not_justified_of_surplus hT hlC hX hC hout (by linarith [summers_strict hv0 hv1 hτw])

end Contributions

/-! ## 9. The safety net (002.29 part): the floor, and the rate at which it is withdrawn -/

section SafetyNet

/-- **A safety net that withdraws its benefit one for one is a trap.** Under a full top-up a being's income is
`max e f` (its earnings `e`, topped up to the floor `f`). A being whose earnings would be at most the floor gains nothing
by working, so if work costs it anything (`k > 0`) it does not work (I1): the floor becomes a ceiling. -/
theorem topUp_trap {e f k : ℝ} (he : e ≤ f) (hk : 0 < k) : max e f - k < max 0 f := by
  rw [max_eq_right he]
  have : f ≤ max 0 f := le_max_right _ _
  linarith

/-- **Withdrawn at a rate below one, it keeps the reason to work.** Under a benefit `max (f - ρ e) 0` (a negative income
tax at the withdrawal rate `ρ ≤ 1`, with `f ≥ 0`), a being whose earnings stay within the phase-out (`ρ e ≤ f`) gains
`(1 - ρ) e` by working: it works exactly when that exceeds the cost `k`. The rate `ρ` is Chapter 6, Article X6's bottom
rate, which the contract keeps within its band. -/
theorem nit_gain {e f ρ : ℝ} (hf : 0 ≤ f) (hph : ρ * e ≤ f) :
    (e + max (f - ρ * e) 0) - (0 + max (f - ρ * 0) 0) = (1 - ρ) * e := by
  rw [max_eq_left (by linarith), mul_zero, sub_zero, max_eq_left hf]
  ring

/-- The work decision under a negative income tax. -/
theorem nit_works_iff {e f ρ k : ℝ} (hf : 0 ≤ f) (hph : ρ * e ≤ f) :
    0 + max (f - ρ * 0) 0 < e + max (f - ρ * e) 0 - k ↔ k < (1 - ρ) * e := by
  have := nit_gain hf hph
  constructor <;> intro h <;> linarith

end SafetyNet

/-! ## 10. Models over three beings of different kinds

Every model is a contract over `Worlds.Kinds.worldK` (an individual in a body, an AI in a robot, a merged being in
cyberspace; all actors and parties, each a lineage of one), built by `Worlds.Kinds.mk` (three equally likely
states, one bad actor in each), or by `Worlds.Kinds.mkT` (its transfer-closed form). So every axiom of
`Lex.Axioms` holds in each, and G3 holds (`mk_badMinority`). -/

namespace Models

open Classical
open Worlds.Kinds (worldK mk mk_value mk_badMinority upto_univ)

/-! ### Model U1: unemployment insurance inside the band

In state `s` the being of index `s` is unemployed (chance `1/3` each). Without insurance it gets `3` unemployed, `9`
employed (mean `7`). Full replacement induces moral hazard, lowering the mean to `11/2` for everyone; a partial benefit
keeps the mean at `7` and gives `11/2` unemployed, `31/4` employed. -/

/-- The laws of models U1 and U2. -/
inductive LU
  /-- No unemployment insurance. -/
  | none
  /-- Full replacement. -/
  | full
  /-- A partial benefit (below full replacement). -/
  | part

/-- Welfare in model U1. -/
noncomputable def wU1 : LU → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if s = b then 3 else 9
  | .full, _, _ => 11 / 2
  | .part, s, b => if s = b then 11 / 2 else 31 / 4

/-- **Model U1.** -/
noncomputable abbrev cU1 : Contract worldK := mk LU Set.univ wU1

/-- **Model U1's verdicts.** The partial benefit is the only justified law: no insurance is beaten by it
(`insured_superior`: a positive benefit beats none), and so is full replacement (its worst outcome is no better than the
partial benefit's, which is the band of `Insurance.flat_not_justified_of_band`: Pareto here). G3 holds. -/
theorem u1_results : cU1.Justified .part ∧ ¬ cU1.Justified .none ∧ ¬ cU1.Justified .full ∧ BadMinority cU1 := by
  have hpart : ∀ s b, (11 / 2 : ℝ) ≤ cU1.welfare .part s b := fun s b => by
    show (11 / 2 : ℝ) ≤ wU1 .part s b
    simp only [wU1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => ?_, fun hj => ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hpart ⟨0, 0, by show wU1 .none 0 0 < 11 / 2; norm_num [wU1]⟩
    | full => exact Contract.not_superior_of_le fun s b => by show wU1 .full s b ≤ wU1 .part s b; exact hpart s b
    | part => exact Contract.superior_irrefl _
  · have h := insured_superior (C := cU1) (G := Finset.univ) (lN := .none) (lU := .part) (lo := 3) (hi := 9)
      (m := 11 / 2) (by norm_num) (by norm_num)
      (fun s b _ => by show wU1 .none s b = 3 ∨ wU1 .none s b = 9; simp only [wU1]; split_ifs <;> simp)
      (fun s b _ => ⟨hpart s b, by show wU1 .part s b ≤ 9; simp only [wU1]; split_ifs <;> norm_num⟩)
      (fun b _ => by
        show ∑ s : Fin 3, (1 : ℝ) * wU1 .none s b ≤ ∑ s : Fin 3, (1 : ℝ) * wU1 .part s b
        fin_cases b <;> norm_num [Fin.sum_univ_three, wU1])
      (fun _ b hb => absurd (Finset.mem_univ b) hb) (s₀ := 0) (Finset.mem_univ (0 : Fin 3))
      (by show wU1 .none 0 0 = 3; norm_num [wU1])
    exact hj.2 _ (Set.mem_univ _) h
  · exact Contract.not_justified_of_better (C := cU1) (l' := LU.part) (Set.mem_univ _)
      (fun s b => by show wU1 .full s b ≤ wU1 .part s b; exact hpart s b)
      ⟨1, 0, by show wU1 .full 1 0 < wU1 .part 1 0; norm_num [wU1]⟩ hj

/-- **The mean condition of `insured_superior` is needed.** In model U1 full replacement narrows the spread (every
outcome `11/2`) but lowers the mean below no insurance's (`7`): it is not superior to no insurance, the utilitarian
objecting. -/
theorem u1_mean_needed : ¬ cU1.Superior .full .none :=
  Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wU1])

/-! ### Model U2: outside the band, the choosers split -/

/-- Welfare in model U2: as U1, with full replacement costing less in moral hazard (everyone gets `13/2`, above the
partial benefit's worst outcome `11/2`). -/
noncomputable def wU2 : LU → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if s = b then 3 else 9
  | .full, _, _ => 13 / 2
  | .part, s, b => if s = b then 11 / 2 else 31 / 4

/-- **Model U2.** -/
noncomputable abbrev cU2 : Contract worldK := mk LU Set.univ wU2

/-- **Model U2's verdicts: the band is needed.** Outside it, full replacement and the partial benefit are both justified
(the cautious chooser keeps full replacement, the utilitarian the partial benefit, whose mean `7` is higher); no
insurance is still rejected. G3 holds. -/
theorem u2_results : cU2.Justified .full ∧ cU2.Justified .part ∧ ¬ cU2.Justified .none ∧ BadMinority cU2 := by
  have hpart : ∀ s b, (11 / 2 : ℝ) ≤ cU2.welfare .part s b := fun s b => by
    show (11 / 2 : ℝ) ≤ wU2 .part s b
    simp only [wU2]
    split_ifs <;> norm_num
  have hfull : ∀ s b, (13 / 2 : ℝ) ≤ cU2.welfare .full s b := fun _ _ => le_rfl
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hfull ⟨0, 0, by show wU2 .none 0 0 < 13 / 2; norm_num [wU2]⟩
    | full => exact Contract.superior_irrefl _
    | part => exact Contract.not_superior_of_floor hfull ⟨0, 0, by show wU2 .part 0 0 < 13 / 2; norm_num [wU2]⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hpart ⟨0, 0, by show wU2 .none 0 0 < 11 / 2; norm_num [wU2]⟩
    | full =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wU2])
    | part => exact Contract.superior_irrefl _
  · have h := insured_superior (C := cU2) (G := Finset.univ) (lN := .none) (lU := .part) (lo := 3) (hi := 9)
      (m := 11 / 2) (by norm_num) (by norm_num)
      (fun s b _ => by show wU2 .none s b = 3 ∨ wU2 .none s b = 9; simp only [wU2]; split_ifs <;> simp)
      (fun s b _ => ⟨hpart s b, by show wU2 .part s b ≤ 9; simp only [wU2]; split_ifs <;> norm_num⟩)
      (fun b _ => by
        show ∑ s : Fin 3, (1 : ℝ) * wU2 .none s b ≤ ∑ s : Fin 3, (1 : ℝ) * wU2 .part s b
        fin_cases b <;> norm_num [Fin.sum_univ_three, wU2])
      (fun _ b hb => absurd (Finset.mem_univ b) hb) (s₀ := 0) (Finset.mem_univ (0 : Fin 3))
      (by show wU2 .none 0 0 = 3; norm_num [wU2])
    exact hj.2 _ (Set.mem_univ _) h

/-! ### Model U3: a recession (a common shock)

Being `0` is not exposed (a retiree or an owner: `8` always); beings `1` and `2` are workers, both unemployed in the
recession (state `0`: `2` each) and employed otherwise (`8`). -/

/-- The laws of model U3. -/
inductive LR
  /-- No insurance. -/
  | none
  /-- A mutual of the workers: each gets the workers' mean. -/
  | mutualPool
  /-- Public insurance financed by every being: everyone gets the mean of all. -/
  | spread

/-- Welfare in model U3. -/
noncomputable def wR : LR → Fin 3 → Fin 3 → ℝ
  | .none, s, b => if b = 0 then 8 else if s = 0 then 2 else 8
  | .mutualPool, s, b => if b = 0 then 8 else if s = 0 then 2 else 8
  | .spread, s, _ => if s = 0 then 4 else 8

/-- **Model U3.** -/
noncomputable abbrev cR : Contract worldK := mk LR Set.univ wR

/-- **Model U3's verdicts.** The workers' mutual gives each the workers' mean in every state, and changes nothing
(`pool_useless`); public insurance spreading the shock over every being is superior to both
(`MarketFailures.equalize_superior`) and is the only justified law. G3 holds. -/
theorem r_results : (¬ cR.Superior .mutualPool .none ∧ ¬ cR.Superior .none .mutualPool) ∧ cR.Superior .spread .none ∧
    cR.Justified .spread ∧ ¬ cR.Justified .none ∧ ¬ cR.Justified .mutualPool ∧ BadMinority cR := by
  have hG : ({1, 2} : Finset (Fin 3)).Nonempty := ⟨1, by simp⟩
  have hcommon : ∀ s, ∀ b ∈ ({1, 2} : Finset (Fin 3)), cR.welfare .none s b = if s = 0 then 2 else 8 := by
    intro s b hb
    show wR .none s b = _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wR]
  have hmean_all : ∀ s, MarketFailures.mean cR Finset.univ .none s = if s = 0 then 4 else 8 := by
    intro s
    show (∑ b : Fin 3, (1 : ℝ) * wR .none s b) / ∑ _b : Fin 3, (1 : ℝ) = _
    fin_cases s <;> norm_num [Fin.sum_univ_three, wR]
    decide
  have hpool := pool_useless (C := cR) (l := LR.none) (lM := LR.mutualPool) hG hcommon
    (fun s b hb => by
      rw [mean_of_common hG hcommon s]
      show wR .mutualPool s b = _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [wR])
    (fun s b hb => by
      show wR .mutualPool s b = wR .none s b
      simp [wR])
  have hpub : cR.Superior .spread .none := MarketFailures.equalize_superior (G := Finset.univ)
    (fun s b _ => by rw [hmean_all s]; show wR .spread s b = _; simp [wR])
    (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, 1, Finset.mem_univ _, by rw [hmean_all 0]; show wR .none 0 1 ≠ _; norm_num [wR]⟩
  have hfl : ∀ s b, (4 : ℝ) ≤ cR.welfare .spread s b := fun s b => by
    show (4 : ℝ) ≤ wR .spread s b
    simp only [wR]
    split_ifs <;> norm_num
  refine ⟨⟨hpool.2.1, hpool.2.2⟩, hpub, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 _ (Set.mem_univ _) hpub,
    fun hj => hj.2 LR.spread (Set.mem_univ _) ?_, mk_badMinority⟩
  · cases l' with
    | none => exact Contract.not_superior_of_floor hfl ⟨0, 1, by show wR .none 0 1 < 4; norm_num [wR]⟩
    | mutualPool => exact Contract.not_superior_of_floor hfl ⟨0, 1, by show wR .mutualPool 0 1 < 4; norm_num [wR]⟩
    | spread => exact Contract.superior_irrefl _
  · exact Contract.superior_of_superior_of_prefers hpub
      (Contract.prefers_of_le fun s b => (hpool.1 s b).ge)

/-! ### Model S1: the Samaritan's dilemma

Being `1` (wealth `9`, a loss `6` in state `1`, chance `1/3`) can insure at the fair premium `2` and have `7` for sure.
The polity rescues it up to the floor `7`, at the cost `4` raised with the excess burden `1/2`: `3` from each of the
beings `0` and `2` (who have `8`). With the floor at the insured position, being `1` does not insure
(`samaritan_no_insurance`). -/

/-- The laws of model S1. -/
inductive LS
  /-- A mandate to insure. -/
  | mand
  /-- No mandate: being `1` stays out and is rescued. -/
  | free

/-- Welfare in model S1. -/
noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .mand, _, b => if b = 1 then 7 else 8
  | .free, s, b => if b = 1 then (if s = 1 then 7 else 9) else (if s = 1 then 5 else 8)

/-- **Model S1.** -/
noncomputable abbrev cS : Contract worldK := mk LS Set.univ wS

/-- **Model S1's verdicts.** The mandate is superior to the rescue (every chooser weakly, the utilitarian strictly: the
excess burden is pure loss, and the rescue spreads outcomes) and is the only justified law; being `1` does not insure
without it (for every increasing utility, `samaritan_no_insurance`); and the mandate stands under the rule against hard paternalism:
lifting it for being `1`, judged as that rule judges it, lowers the utilitarian value (`samaritan_stands`). G3 holds. -/
theorem s_results : cS.Superior .mand .free ∧ cS.Justified .mand ∧ ¬ cS.Justified .free ∧
    (∀ u : ℝ → ℝ, Monotone u → u (9 - 1 / 3 * 6) ≤ (1 - 1 / 3) * u 9 + 1 / 3 * u (max (9 - 6) 7)) ∧
    (∀ compt : cS.State → worldK.Being → Prop,
      ¬ cS.PrefersP (cS.judged compt .mand .free 1) (cS.welfare .mand)) ∧ BadMinority cS := by
  have hsup : cS.Superior .mand .free := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk_value, mk_value]
      simp only [Fin.sum_univ_three, wS]
      norm_num
      have := Contract.spread_le hφ (a := 8) (b := 7) (a' := 5) (b' := 9) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · rw [mk_value, mk_value]
      norm_num [Fin.sum_univ_three, wS]
  have hfl : ∀ s b, (7 : ℝ) ≤ cS.welfare .mand s b := fun s b => by
    show (7 : ℝ) ≤ wS .mand s b
    simp only [wS]
    split_ifs <;> norm_num
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 _ (Set.mem_univ _) hsup,
    fun u hu => samaritan_no_insurance hu (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun compt => samaritan_stands (Filter.Eventually.of_forall fun T => ?_), mk_badMinority⟩
  · cases l' with
    | mand => exact Contract.superior_irrefl _
    | free => exact Contract.not_superior_of_floor hfl ⟨1, 0, by show wS .free 1 0 < 7; norm_num [wS]⟩
  · rw [value_eq_valueP]
    simp only [Contract.valueP, upto_univ]
    simp only [Contract.judged]
    show ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * id (if b = 1 ∧ compt s 1 then max (wS .free s b) (wS .mand s b)
        else wS .free s b) < ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * id (wS .mand s b)
    have hle : ∀ s b, (if b = 1 ∧ compt s 1 then max (wS .free s b) (wS .mand s b) else wS .free s b) =
        wS .free s b := by
      intro s b
      split_ifs with h
      · rw [max_eq_left]
        rw [h.1]
        fin_cases s <;> norm_num [wS]
      · rfl
    simp only [hle, id]
    norm_num [Fin.sum_univ_three, wS]

/-! ### Models K1–K3: in kind or in cash

Being `0` is needy (`2` of its own), beings `1` and `2` are not (`8`). The budget is `3`. Cash gives every claimant
`1` (`c = 1`): all three claim. A screen (care in kind, or a work requirement) deters the others; the needy being gets
the value `v` of the whole budget net of the screen's cost: `2` in K1 (the restriction costs a third), `3/4` in K2 (it
costs three quarters), `3` in K3 (it costs nothing). -/

/-- The laws of models K. -/
inductive LK
  /-- Cash to every claimant. -/
  | cash
  /-- A screen: only the needy claim. -/
  | screen

/-- Welfare in model K with the screen's net value `v` to the needy being. -/
noncomputable def wK (v : ℝ) : LK → Fin 3 → Fin 3 → ℝ
  | .cash, _, b => if b = 0 then 3 else 9
  | .screen, _, b => if b = 0 then 2 + v else 8

/-- **Model K** with the screen's net value `v`. -/
noncomputable abbrev cK (v : ℝ) : Contract worldK := mk LK Set.univ (wK v)

/-- The screen's structure holds in model K whenever `v ≥ 1`: the move from the screen to cash is regressive at `2 + v`
(`screen_regressive`; its premises are consistent). -/
theorem k_regressive {v : ℝ} (hv : 1 ≤ v) (hv8 : 2 + v ≤ 8) : Regressive (cK v) .cash .screen (2 + v) :=
  screen_regressive (N := {0}) (R := {1, 2}) (v := v) (c := 1)
    (fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; show wK v .screen s 0 = wK v .cash s 0 + (v - 1)
                      simp [wK]; ring)
    (fun s b hb hbN => by
      show wK v .screen s b = wK v .cash s b - 1
      have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
      simp [wK, this]; norm_num)
    (fun s b hbN hbR => by
      exfalso
      fin_cases b <;> simp_all)
    hv (by norm_num)
    (fun s b hb => by rw [Finset.mem_singleton] at hb; subst hb; show wK v .screen s 0 ≤ 2 + v; simp [wK])
    (fun s b hb hbN => by
      show 2 + v ≤ wK v .screen s b
      have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
      simp [wK, this]; linarith)

/-- **Model K1 (`v = 2`, the restriction costs less than targeting gains): both laws are justified.** The cautious
chooser keeps the screen, the utilitarian cash (`screen_verdict`). G3 holds. -/
theorem k1_results : (cK 2).Justified .cash ∧ (cK 2).Justified .screen ∧ BadMinority (cK 2) := by
  have hfl : ∀ s b, (4 : ℝ) ≤ (cK 2).welfare .screen s b := fun s b => by
    show (4 : ℝ) ≤ wK 2 .screen s b
    simp only [wK]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | cash => exact Contract.superior_irrefl _
    | screen =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wK])
  · cases l' with
    | cash => exact Contract.not_superior_of_floor hfl ⟨0, 0, by show wK 2 .cash 0 0 < 4; norm_num [wK]⟩
    | screen => exact Contract.superior_irrefl _

/-- **Model K2 (`v = 3/4 < 1 = c`): the screen is rejected** (`screen_not_justified`: cash is better for every being);
cash is justified. G3 holds. -/
theorem k2_results : ¬ (cK (3 / 4)).Justified .screen ∧ (cK (3 / 4)).Justified .cash ∧ BadMinority (cK (3 / 4)) := by
  have hrej : ¬ (cK (3 / 4)).Justified .screen :=
    screen_not_justified (C := cK (3 / 4)) (lC := LK.cash) (lS := LK.screen) (N := {0}) (R := {1, 2}) (c := 1)
      (v := 3 / 4)
      (fun s b hb => by
        rw [Finset.mem_singleton] at hb; subst hb
        show wK (3 / 4) .screen s 0 = wK (3 / 4) .cash s 0 + (3 / 4 - 1)
        norm_num [wK])
      (fun s b hb hbN => by
        show wK (3 / 4) .screen s b = wK (3 / 4) .cash s b - 1
        have : b ≠ 0 := fun h => hbN (by rw [h]; exact Finset.mem_singleton_self 0)
        simp [wK, this]; norm_num)
      (fun s b hbN hbR => by exfalso; fin_cases b <;> simp_all)
      (by norm_num) (by norm_num) (Finset.mem_singleton_self 0) 0 (Set.mem_univ _)
  refine ⟨hrej, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | cash => exact Contract.superior_irrefl _
  | screen =>
    exact Contract.not_superior_of_le fun s b => by
      show wK (3 / 4) .screen s b ≤ wK (3 / 4) .cash s b
      simp only [wK]
      split_ifs <;> norm_num

/-- **Model K3 (`v = 3`, a costless screen): the screen is superior to cash and cash is not justified** (the
regressive move that only redistributes, `screen_verdict`). G3 holds. -/
theorem k3_results : (cK 3).Superior .screen .cash ∧ ¬ (cK 3).Justified .cash ∧ BadMinority (cK 3) := by
  have hR := k_regressive (v := 3) (by norm_num) (by norm_num)
  have hloss : ∃ s b, (cK 3).welfare .cash s b < (cK 3).welfare .screen s b :=
    ⟨0, 0, by show wK 3 .cash 0 0 < wK 3 .screen 0 0; norm_num [wK]⟩
  have hsup : (cK 3).Superior .screen .cash := (screen_verdict hR hloss).1.2
    (Filter.Eventually.of_forall fun T => by
      simp only [Contract.netGain, upto_univ]
      show ∑ s : Fin 3, ∑ b : Fin 3, (1 : ℝ) * 1 * (wK 3 .cash s b - wK 3 .screen s b) ≤ 0
      norm_num [Fin.sum_univ_three, wK])
  exact ⟨hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup, mk_badMinority⟩

/-! ### Model A1: automation, with transfers

Being `0` owns a technology; being `1`'s skill is made obsolete by it; being `2` is another worker. Banning the
technology leaves everyone `5` (total `15`); adopting it gives `9`, `3`, `6` (total `18`: `16` plus the technology's
surplus `techSurplus 2 2 = 2`); adopting it with its use taxed at `1` gives `8`, `4`, `11/2` (total `35/2`: the surplus
falls to `techSurplus 2 1 = 3/2`, `useTax_surplus`). Laws come with every budget-balanced transfer scheme
(`Worlds.Kinds.mkT`). -/

/-- The base laws of model A1. -/
inductive LA
  /-- Ban the technology. -/
  | ban
  /-- Adopt it. -/
  | adopt
  /-- Adopt it with its use taxed. -/
  | tax

/-- Base welfare in model A1. -/
noncomputable def wA : LA → Fin 3 → Fin 3 → ℝ
  | .ban, _, _ => 5
  | .adopt, _, b => if b = 0 then 9 else if b = 1 then 3 else 6
  | .tax, _, b => if b = 0 then 8 else if b = 1 then 4 else 11 / 2

/-- **Model A1.** -/
noncomputable abbrev cA : Contract worldK := Worlds.Kinds.mkT LA Set.univ wA

instance : Nonempty cA.State := ⟨(0 : Fin 3)⟩

/-- The total of a law of model A1, whatever its transfers. -/
theorem cA_surplus (l : LA) (τ : Worlds.Kinds.Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cA Finset.univ (fun _ => 0) (l, τ) (∑ b, wA l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wA l s b + τ s b) = 0 + ∑ b, wA l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wA, Fin.sum_univ_three]

/-- The transfers that share the technology's gain equally: everyone gets `6`. -/
noncomputable def eqA : Worlds.Kinds.Tr := fun s b => 6 - wA .adopt s b

/-- **Model A1's verdicts.** Whatever the transfers, banning the technology and taxing its use are not justified (the
tax through `useTax_not_justified`, whose premises the model meets); adopting it without sharing its gain (the
displaced worker left at `3`) is not justified; adopting it with the gain shared, so that the displaced worker is
insured, is justified. G3 holds. -/
theorem a_results :
    (∀ τ : Worlds.Kinds.Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cA.Justified (LA.ban, τ)) ∧
    (∀ τ : Worlds.Kinds.Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cA.Justified (LA.tax, τ)) ∧
    ¬ cA.Justified (LA.adopt, 0) ∧ cA.Justified (LA.adopt, eqA) ∧ BadMinority cA := by
  have hadopt : ((LA.adopt, (0 : Worlds.Kinds.Tr)) : cA.Law) ∈ cA.feasible :=
    ⟨Set.mem_univ _, fun s => by simp⟩
  have hsure : ∀ s b, cA.welfare (LA.adopt, eqA) s b = 6 := fun s b => by
    show wA .adopt s b + (6 - wA .adopt s b) = 6
    ring
  have heqf : ((LA.adopt, eqA) : cA.Law) ∈ cA.feasible := ⟨Set.mem_univ _, fun s => by
    show ∑ b, (6 - wA .adopt s b) = 0
    norm_num [wA, Fin.sum_univ_three]⟩
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun hj => ?_, ?_, Worlds.Kinds.mkF_badMinority⟩
  · refine Contract.Transfers.not_justified_of_surplus Worlds.Kinds.mkT_transfers hadopt
      (cA_surplus .ban τ hτ) (cA_surplus .adopt 0 (fun s => by simp)) (fun s b hb => absurd (Finset.mem_univ b) hb) ?_
    norm_num [wA, Fin.sum_univ_three]
  · have hX : (∑ b, wA .tax 0 b) = 16 + techSurplus 2 (2 - 1) := by
      norm_num [wA, Fin.sum_univ_three, techSurplus]
    have hG : (∑ b, wA .adopt 0 b) = 16 + techSurplus 2 2 := by
      norm_num [wA, Fin.sum_univ_three, techSurplus]
    have sX := cA_surplus .tax τ hτ
    have sG := cA_surplus .adopt 0 (fun s => by simp)
    rw [hX] at sX
    rw [hG] at sG
    exact useTax_not_justified Worlds.Kinds.mkT_transfers hadopt sX sG
      (fun s b hb => absurd (Finset.mem_univ b) hb) one_ne_zero
  · refine hj.2 (LA.adopt, eqA) heqf (Contract.superior_of_equalize (G := Finset.univ) (w0 := 1) (m := fun _ => 6)
      (fun _ _ => rfl) (fun s b _ => hsure s b) (fun s => ?_) (fun _ b hb => absurd (Finset.mem_univ b) hb)
      ⟨0, 1, Finset.mem_univ _, ?_⟩)
    · show ∑ b ∈ Finset.univ, (wA .adopt s b + 0) ≤ (Finset.univ : Finset (Fin 3)).card * 6
      norm_num [wA, Fin.sum_univ_three]
    · show wA .adopt 0 1 + 0 < 6
      norm_num [wA]
  · refine ⟨heqf, ?_⟩
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hsup
    by_cases hlow : ∃ s b, cA.welfare (l, τ) s b < 6
    · exact Contract.not_superior_of_floor (fun s b => (hsure s b).ge) hlow hsup
    · have hge : ∀ s b, (6 : ℝ) ≤ cA.welfare (l, τ) s b := fun s b => not_lt.1 fun h => hlow ⟨s, b, h⟩
      refine Contract.not_superior_of_le (fun s b => ?_) hsup
      rw [hsure s b]
      have hsum : cA.welfare (l, τ) s 0 + cA.welfare (l, τ) s 1 + cA.welfare (l, τ) s 2 ≤ 3 * 6 := by
        have h := hτ s
        simp only [Fin.sum_univ_three] at h
        show (wA l s 0 + τ s 0) + (wA l s 1 + τ s 1) + (wA l s 2 + τ s 2) ≤ 3 * 6
        cases l <;> norm_num [wA] <;> linarith
      exact Employment.Models.le_of_three (f := fun b => cA.welfare (l, τ) s b) (hge s) hsum b

/-! ### Model D1: defaults for saving beyond the basic level

Each being has `5` without saving. Being `0` gains `2` from saving, being `1` loses `3`, being `2` gains `1/2`; acting
against a default costs `1`. -/

/-- The laws of model D1. -/
inductive LD
  /-- Everyone must save. -/
  | mandate
  /-- Enrolled by default, with the right to opt out. -/
  | optOut
  /-- Not enrolled unless one opts in. -/
  | optIn
  /-- No scheme. -/
  | none

/-- Welfare in model D1: `5 + max g (-1)` under opt-out, `5 + max (g - 1) 0` under opt-in, `5 + g` under the
mandate. -/
noncomputable def wD : LD → Fin 3 → Fin 3 → ℝ
  | .mandate, _, b => if b = 0 then 7 else if b = 1 then 2 else 11 / 2
  | .optOut, _, b => if b = 0 then 7 else if b = 1 then 4 else 11 / 2
  | .optIn, _, b => if b = 0 then 6 else 5
  | .none, _, _ => 5

/-- **Model D1.** -/
noncomputable abbrev cD : Contract worldK := mk LD Set.univ wD

/-- **Model D1's verdicts.** The mandate is beaten by the opt-out default (`optOut_ge_mandate`: better for being `1`,
as good for the others), and no scheme by opt-in; opt-out and opt-in are both justified (the utilitarian takes opt-out,
the default most beings gain from, `default_gain`; the cautious chooser takes opt-in). G3 holds. -/
theorem d_results : ¬ cD.Justified .mandate ∧ ¬ cD.Justified .none ∧ cD.Justified .optOut ∧ cD.Justified .optIn ∧
    BadMinority cD := by
  have hOI : ∀ s b, cD.welfare .optIn s b ≥ 5 := fun s b => by
    show (5 : ℝ) ≤ wD .optIn s b
    simp only [wD]
    split_ifs <;> norm_num
  refine ⟨fun hj => ?_, fun hj => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk_badMinority⟩
  · refine Contract.not_justified_of_better (C := cD) (l' := LD.optOut) (Set.mem_univ _) (fun s b => ?_)
      ⟨0, 1, by show wD .mandate 0 1 < wD .optOut 0 1; norm_num [wD]⟩ hj
    show wD .mandate s b ≤ wD .optOut s b
    simp only [wD]
    split_ifs <;> norm_num
  · refine Contract.not_justified_of_better (C := cD) (l' := LD.optIn) (Set.mem_univ _)
      (fun s b => by show (5 : ℝ) ≤ wD .optIn s b; exact hOI s b)
      ⟨0, 0, by show wD .none 0 0 < wD .optIn 0 0; norm_num [wD]⟩ hj
  · have hu : ∀ l : LD, l ≠ .optOut → ¬ cD.Superior l .optOut := by
      intro l hl
      refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mk_value, mk_value]
      cases l <;> first | exact absurd rfl hl | norm_num [Fin.sum_univ_three, wD]
    by_cases hl : l' = .optOut
    · subst hl; exact Contract.superior_irrefl _
    · exact hu l' hl
  · cases l' with
    | optIn => exact Contract.superior_irrefl _
    | mandate =>
      exact Contract.not_superior_of_floor (t := 5) (fun s b => hOI s b)
        ⟨0, 1, by show wD .mandate 0 1 < 5; norm_num [wD]⟩
    | optOut =>
      exact Contract.not_superior_of_floor (t := 5) (fun s b => hOI s b)
        ⟨0, 1, by show wD .optOut 0 1 < 5; norm_num [wD]⟩
    | none =>
      exact Contract.not_superior_of_le fun s b => by show (5 : ℝ) ≤ wD .optIn s b; exact hOI s b

/-! ### Model W1: care in kind for a ward

Being `2` cannot judge its own good (a ward); being `0` is its guardian, bad in state `0`. Care in kind gives the ward
`6`; cash to the guardian gives it `7` (the restriction's cost is a seventh), except in state `0`, where the bad guardian
diverts five sevenths of it and the ward gets `2`. The guardian's diverted gain is a gain from harming the ward, which
the veil does not count (the malice rule): it has `8` under both laws, as has being `1`. -/

/-- The laws of model W1. -/
inductive LW
  /-- Care in kind. -/
  | kind
  /-- Cash to the guardian. -/
  | cash

/-- Welfare in model W1. -/
noncomputable def wW : LW → Fin 3 → Fin 3 → ℝ
  | .kind, _, b => if b = 2 then 6 else 8
  | .cash, s, b => if b = 2 then (if s = 0 then 2 else 7) else 8

/-- **Model W1.** -/
noncomputable abbrev cW : Contract worldK := mk LW Set.univ wW

/-- **Model W1's verdicts.** The numbers meet `guardian_iff`'s condition (`1 - p δ = 16/21 < 6/7 = θ`); care in kind is
superior to cash to the guardian (every chooser weakly, the utilitarian strictly) and cash is not justified; and the
in-kind law stands under the rule against hard paternalism whatever the ward is judged to lack, since it lacks capacity (`ward_stands`). G3
holds. -/
theorem w_results : ((1 - 1 / 3 : ℝ) * 7 + 1 / 3 * ((1 - 5 / 7) * 7) < 6 / 7 * 7) ∧ cW.Superior .kind .cash ∧
    ¬ cW.Justified .cash ∧
    (∀ compt : cW.State → worldK.Being → Prop, (∀ s, ¬ compt s 2) →
      ¬ cW.PrefersP (cW.judged compt .kind .cash 2) (cW.welfare .kind)) ∧ BadMinority cW := by
  have hv : ∀ T, cW.value T id .cash < cW.value T id .kind := fun T => by
    rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wW]
  have hsup : cW.Superior .kind .cash := by
    refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨2, ?_⟩
    · by_cases hb : b = 2
      · subst hb
        refine Contract.expect_le_of_floor (x := 6) (fun s => ?_) ?_ hφ
        · show (6 : ℝ) ≤ wW .kind s 2
          norm_num [wW]
        · show ∑ s : Fin 3, (1 : ℝ) * wW .cash s 2 ≤ (∑ _s : Fin 3, (1 : ℝ)) * 6
          norm_num [Fin.sum_univ_three, wW]
      · unfold Contract.expect
        refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
        show (1 : ℝ) * φ (wW .cash s b) = 1 * φ (wW .kind s b)
        simp [wW, hb]
    · show ∑ s : Fin 3, (1 : ℝ) * id (wW .cash s 2) < ∑ s : Fin 3, (1 : ℝ) * id (wW .kind s 2)
      norm_num [Fin.sum_univ_three, wW]
  exact ⟨by norm_num, hsup, fun hj => hj.2 _ (Set.mem_univ _) hsup,
    fun compt hc => ward_stands hc chooser_id (Filter.Eventually.of_forall hv), mk_badMinority⟩

end Models

/-! ## 11. Models over generations

Old-age provision needs later generations. The world `worldG` has three beings in every generation `n` (an
individual in a body, an AI in a robot, a merged being in cyberspace), all actors and parties, each a lineage of one;
the states are three, equally likely, and in state `s` the member `s` of every generation is bad, so every actor is bad
with chance `1/3` (G3). The environment plays no part in these models: for its bookkeeping (E1–E3) the first generation
is on Earth and each later generation `n` at its own site, so that no generation draws on another's resources. The
builder (`worldG`, `mkG`, `firstGen`, `later`) moved to `Lex.Worlds` (`Worlds.Gens`). -/

namespace GenModels

open Worlds.Gens
/-! ### Models P1–P4: pay-as-you-go and funding, with later generations counted

Welfare is measured over a lifetime. Under funding every generation has `10`. -/

/-- The laws of models P1–P3. -/
inductive LP
  /-- A funded scheme. -/
  | funded
  /-- Pay-as-you-go, introduced at the start: the first old receive a pension they did not pay for. -/
  | payg

/-- Welfare in model P1 (Samuelson: growth above the interest rate): the first generation gains `1`, every later one
`1/2`. -/
noncomputable def wP1 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, _ => 10
  | .payg, _, b => if b.1 = 0 then 11 else 21 / 2

/-- **Model P1.** -/
noncomputable abbrev cP1 : Contract worldG := mkG LP Set.univ wP1

/-- **Model P1's verdicts (Samuelson 1958).** Where the wage bill grows faster than the interest rate, pay-as-you-go
makes every generation better off: funding is not justified, pay-as-you-go is. G3 holds. -/
theorem p1_results : ¬ cP1.Justified .funded ∧ cP1.Justified .payg ∧ BadMinority cP1 := by
  have hle : ∀ s b, cP1.welfare .funded s b ≤ cP1.welfare .payg s b := fun s b => by
    show wP1 .funded s b ≤ wP1 .payg s b
    simp only [wP1]
    split_ifs <;> norm_num
  refine ⟨fun hj => Contract.not_justified_of_better (C := cP1) (l' := LP.payg) (Set.mem_univ _) hle
      ⟨0, (0, 0), by show wP1 .funded 0 (0, 0) < wP1 .payg 0 (0, 0); norm_num [wP1]⟩ hj,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | funded => exact Contract.not_superior_of_le hle
  | payg => exact Contract.superior_irrefl _

/-- Welfare in model P2 (Aaron: the interest rate above growth; generations equally well off under funding): the
first generation gains `1`, every later one loses `1/2`. -/
noncomputable def wP2 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, _ => 10
  | .payg, _, b => if b.1 = 0 then 11 else 19 / 2

/-- **Model P2.** -/
noncomputable abbrev cP2 : Contract worldG := mkG LP Set.univ wP2

/-- **Model P2's verdicts.** Where the interest rate exceeds growth and pay-as-you-go would take from generations no
better off than the first old, it is rejected by every chooser (`payg_not_justified`: the move is regressive at `10`,
and the losses of the later generations, counted without discount, eventually outweigh the gift); funding is
justified. G3 holds. -/
theorem p2_results : ¬ cP2.Justified .payg ∧ cP2.Justified .funded ∧ BadMinority cP2 := by
  have hrest : ∀ s b, b ∉ firstGen → cP2.welfare .payg s b ≤ cP2.welfare .funded s b := fun s b hb => by
    show wP2 .payg s b ≤ wP2 .funded s b
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    simp only [wP2, this, ite_false]
    norm_num
  have hloss : ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP2.states, cP2.prob s * cP2.chance (later n) *
      (cP2.welfare .funded s (later n) - cP2.welfare .payg s (later n)) := fun n => by
    show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP2 .funded s (later n) - wP2 .payg s (later n))
    simp [wP2, later]
    norm_num
  have hgen : ∀ n, worldG.gen (later n) ≤ n + 1 := fun n => le_rfl
  refine ⟨payg_not_justified (G0 := firstGen) (m := 10) (by norm_num) (Set.mem_univ LP.funded)
      (fun s b => ⟨fun _ => le_rfl, fun _ => le_rfl⟩) hrest later later_injective later_not_first hgen hloss,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | funded => exact Contract.superior_irrefl _
  | payg => exact payg_not_superior (by norm_num) hrest later later_injective later_not_first hgen hloss

/-- Welfare in model P3: as P2, but the first generation is poorer (`6` under funding, `7` with the gift). -/
noncomputable def wP3 : LP → Fin 3 → ℕ × Fin 3 → ℝ
  | .funded, _, b => if b.1 = 0 then 6 else 10
  | .payg, _, b => if b.1 = 0 then 7 else 19 / 2

/-- **Model P3.** -/
noncomputable abbrev cP3 : Contract worldG := mkG LP Set.univ wP3

/-- **Model P3's verdicts: regressivity is needed.** Where the first old are poorer than the later generations, the
interest rate above growth does not settle it: both laws are justified (the cautious chooser takes the gift to the
poorer first old, the utilitarian funding, `payg_not_superior`). G3 holds. -/
theorem p3_results : cP3.Justified .payg ∧ cP3.Justified .funded ∧ BadMinority cP3 := by
  have hrest : ∀ s b, b ∉ firstGen → cP3.welfare .payg s b ≤ cP3.welfare .funded s b := fun s b hb => by
    show wP3 .payg s b ≤ wP3 .funded s b
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    simp only [wP3, this, ite_false]
    norm_num
  have hloss : ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP3.states, cP3.prob s * cP3.chance (later n) *
      (cP3.welfare .funded s (later n) - cP3.welfare .payg s (later n)) := fun n => by
    show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP3 .funded s (later n) - wP3 .payg s (later n))
    simp [wP3, later]
    norm_num
  have hfl : ∀ s b, (7 : ℝ) ≤ cP3.welfare .payg s b := fun s b => by
    show (7 : ℝ) ≤ wP3 .payg s b
    simp only [wP3]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  · cases l' with
    | funded =>
      exact Contract.not_superior_of_floor hfl ⟨0, (0, 0), by show wP3 .funded 0 (0, 0) < 7; norm_num [wP3]⟩
    | payg => exact Contract.superior_irrefl _
  · cases l' with
    | funded => exact Contract.superior_irrefl _
    | payg => exact payg_not_superior (by norm_num) hrest later later_injective later_not_first (fun n => le_rfl) hloss

/-- The laws of model P4: an existing pay-as-you-go scheme. -/
inductive LB
  /-- Keep it. -/
  | keep
  /-- Abolish it without compensating the old. -/
  | abolish
  /-- Move to funding, compensating the old with debt that later generations service (Breyer). -/
  | compensated
  deriving DecidableEq

/-- Welfare in model P4 (the interest rate above growth): keeping, or the compensated transition, gives everyone `10`;
abolition without compensation takes `1` from the first old and gives every later generation `1/2`. -/
noncomputable def wP4 : LB → Fin 3 → ℕ × Fin 3 → ℝ
  | .keep, _, _ => 10
  | .abolish, _, b => if b.1 = 0 then 9 else 21 / 2
  | .compensated, _, _ => 10

/-- **Model P4.** -/
noncomputable abbrev cP4 : Contract worldG := mkG LB Set.univ wP4

/-- **Model P4's verdicts (Breyer 1989).** The compensated transition changes nobody's welfare (`breyer_neutral`); the
uncompensated abolition is a regressive move (at `10`) whose net gain grows without bound, so the veil neither rejects
it nor requires it: keeping, the compensated transition and the uncompensated abolition are all justified. G3 holds. -/
theorem p4_results : (∀ s b, cP4.welfare .compensated s b = cP4.welfare .keep s b) ∧
    Regressive cP4 .abolish .keep 10 ∧ cP4.Justified .keep ∧ cP4.Justified .compensated ∧
    cP4.Justified .abolish ∧ BadMinority cP4 := by
  have hrest : ∀ (l : LB), l ≠ .abolish → ∀ s b, b ∉ firstGen → cP4.welfare l s b ≤ cP4.welfare .abolish s b := by
    intro l hl s b hb
    have : b.1 ≠ 0 := fun h => hb (mem_firstGen.2 h)
    cases l
    · show wP4 .keep s b ≤ wP4 .abolish s b
      simp only [wP4, this, ite_false]
      norm_num
    · exact absurd rfl hl
    · show wP4 .compensated s b ≤ wP4 .abolish s b
      simp only [wP4, this, ite_false]
      norm_num
  have hloss : ∀ (l : LB), l ≠ .abolish → ∀ n, (3 / 2 : ℝ) ≤ ∑ s ∈ cP4.states, cP4.prob s *
      cP4.chance (later n) * (cP4.welfare .abolish s (later n) - cP4.welfare l s (later n)) := by
    intro l hl n
    cases l
    · show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP4 .abolish s (later n) - wP4 .keep s (later n))
      simp [wP4, later]
      norm_num
    · exact absurd rfl hl
    · show (3 / 2 : ℝ) ≤ ∑ s : Fin 3, (1 : ℝ) * 1 * (wP4 .abolish s (later n) - wP4 .compensated s (later n))
      simp [wP4, later]
      norm_num
  have heq : ∀ s b, cP4.welfare .compensated s b = cP4.welfare .keep s b := fun _ _ => rfl
  have hfl : ∀ s b, (10 : ℝ) ≤ cP4.welfare .keep s b := fun _ _ => le_rfl
  have hkeep : cP4.Justified .keep := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l' with
    | keep => exact Contract.superior_irrefl _
    | abolish =>
      exact Contract.not_superior_of_floor hfl ⟨0, (0, 0), by show wP4 .abolish 0 (0, 0) < 10; norm_num [wP4]⟩
    | compensated => exact Contract.not_superior_of_le fun s b => (heq s b).le
  refine ⟨heq, fun s b => ⟨fun _ => le_rfl, fun _ => le_rfl⟩, hkeep,
    Contract.justified_congr hkeep (Set.mem_univ _) heq, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkG_badMinority⟩
  cases l' with
  | keep =>
    exact payg_not_superior (by norm_num) (hrest .keep (by decide)) later later_injective later_not_first
      (fun n => le_rfl) (hloss .keep (by decide))
  | abolish => exact Contract.superior_irrefl _
  | compensated =>
    exact payg_not_superior (by norm_num) (hrest .compensated (by decide)) later later_injective later_not_first
      (fun n => le_rfl) (hloss .compensated (by decide))


/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias kindG := Worlds.Gens.kindG
@[deprecated (since := "2026-12-11")] alias substrateG := Worlds.Gens.substrateG
@[deprecated (since := "2026-12-11")] alias kindG_ne_animal := Worlds.Gens.kindG_ne_animal
@[deprecated (since := "2026-12-11")] alias site := Worlds.Gens.site
@[deprecated (since := "2026-12-11")] alias host := Worlds.Gens.host
@[deprecated (since := "2026-12-11")] alias host_site := Worlds.Gens.host_site
@[deprecated (since := "2026-12-11")] alias worldG := Worlds.Gens.worldG
@[deprecated (since := "2026-12-11")] alias totG := Worlds.Gens.totG
@[deprecated (since := "2026-12-11")] alias envO := Worlds.Gens.envO
@[deprecated (since := "2026-12-11")] alias useO := Worlds.Gens.useO
@[deprecated (since := "2026-12-11")] alias envO_step := Worlds.Gens.envO_step
@[deprecated (since := "2026-12-11")] alias envO_nonneg := Worlds.Gens.envO_nonneg
@[deprecated (since := "2026-12-11")] alias useO_nonneg := Worlds.Gens.useO_nonneg
@[deprecated (since := "2026-12-11")] alias totG_nonneg := Worlds.Gens.totG_nonneg
@[deprecated (since := "2026-12-11")] alias mkG := Worlds.Gens.mkG
@[deprecated (since := "2026-12-11")] alias mkG_badMinority := Worlds.Gens.mkG_badMinority
@[deprecated (since := "2026-12-11")] alias firstGen := Worlds.Gens.firstGen
@[deprecated (since := "2026-12-11")] alias mem_firstGen := Worlds.Gens.mem_firstGen
@[deprecated (since := "2026-12-11")] alias later := Worlds.Gens.later
@[deprecated (since := "2026-12-11")] alias later_injective := Worlds.Gens.later_injective
@[deprecated (since := "2026-12-11")] alias later_not_first := Worlds.Gens.later_not_first

end GenModels

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias not_prefersP_of_util := Contract.not_prefersP_of_util
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_weighed := Contract.exAnteFreedomStrict_of_weighed
@[deprecated (since := "2026-12-11")] alias netGain_eventually_neg := Contract.netGain_eventually_neg
@[deprecated (since := "2026-12-11")] alias exists_loss := Contract.exists_loss
@[deprecated (since := "2026-12-11")] alias screen_verdict := Contract.screen_verdict
@[deprecated (since := "2026-12-11")] alias mean_of_common := MarketFailures.mean_of_common
@[deprecated (since := "2026-12-11")] alias pool_useless := MarketFailures.pool_useless

end Lex.SocialInsurance
