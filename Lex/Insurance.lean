/-
Lex.Insurance: insurance markets and insurance law. Articles 004.24, 006.36, 006.37,
006.54 and 002.07 in part (statistical discrimination in insurance).

Imports `Lex.Finance`, `Lex.MarketFailures`, `Lex.Torts`, `Lex.EqualRights` and
`Lex.Worlds`. Lex.Insolvency's tools (`Cut`, `Waste`, `Choice`, `not_justified_of_sure`),
this module's `Pool` and `Fair`, the calculus helpers, the mandate lemmas and the models' world are in the core
(`Contract.*`, `Lex.*`, `Worlds.Kinds`), with deprecated aliases at the end of this file. Premises: the veil (`Contract.Justified`, the one normative
axiom); G (G2: every actor equally likely to be bad; G3: bad actors a minority, in every model: three actors, one bad
per state, `Worlds.Kinds.mk_badMinority`); I1 and I2 (incentives); the adopted premises that malice is not counted, that a bad
actor's own welfare counts, that redistribution corrects the missing insurance before birth, and that regulation is
limited to market failures. Every result holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at
once) unless it says otherwise.

**Two tools: insurance at one's own price, and pooling.**
* `Fair` (being by being): a law that gives each member of a group, for sure, at least its own expected welfare under
  another law is weakly preferred by every chooser, strictly by a cautious one where the other law left the member
  below that level somewhere (`Fair.prefers`, `Fair.superior`, `Fair.not_justified`). This holds even for a being that
  knows who it is: it is full insurance at a fair price.
* `Pool` (the group, behind the veil): a law that gives every member of a group the same sure level, at least the
  chance-weighted mean over the members and the states of what another law gives them, is weakly preferred by every
  chooser (`gsum_le_of_sure`, Jensen over beings and states together), strictly by a cautious chooser where some member
  fell below that level (`Pool.superior`), and by the utilitarian where the mean was lower (`Pool.superior_util`). It
  needs the veil: a low risk who knew its type would refuse the pool. It generalizes `MarketFailures.equalize_superior`
  (which equalizes state by state) to pooling across beings and states at once.

**Derived.**
* (a) **Rothschild and Stiglitz (1976)** (006.36(a)), in the clean model `eu` (cover `c`, premium `P`, loss `d` with
  chance `p`, any utility `u`). Full insurance at a fair price is the best fair contract for every concave `u`
  (`eu_fair_le`; strictly for strictly concave `u`, `eu_fair_lt`). **No pooling equilibrium:** any contract bought by
  both types that does not lose money on the low risks is undercut by a contract that only the low risks buy and that
  makes a profit on them (`cream_skim`, by the single-crossing of the two types' indifference curves; `no_pooling` for
  the pool at its break-even price). **Low risks are under-insured:** in any separating menu at fair prices, the high
  risks' incentive constraint leaves the low risks less than full cover (`separation_underinsures`) and strictly worse
  off than full fair insurance (`low_risks_lose`, `rs_separation`). **A separating equilibrium may not exist:** in the
  worked model (`rs_example_menu`, kinked utility `uk`) the separating menu is computed exactly, and with a tenth of
  the buyers high risks a contract that both types prefer makes a profit (`rs_example_upset`).
* (b) **Wilson and Miyazaki; the mandate with community rating** (006.36(b)). In the worked model the community-rated
  policy at the pooled fair price makes both types better off than the separating menu (`wm_example`: an interim
  Pareto improvement, in that stated case). Adverse selection is Akerlof's lemons market (`adverse_selection`, from
  `MarketFailures.lemons_unravel`): without a mandate the low risks leave a pool priced above what they will pay
  (`opt_out_example`; under I1, `optOut`) and the pool then loses money (`unravels`), so community rating needs the
  mandate. Behind the veil the mandatory community-rated basic policy beats risk rating, separation and the unravelled
  voluntary market, for every chooser weakly and the cautious strictly, whatever the shares of the types
  (`mandate_superior`, through `Pool`; `Models.m1_results`, where it is the only justified law). The utilitarian alone
  is indifferent where the pooled premium is the fair one (`Pool.gsum_id_eq`). **The mandate is not hard paternalism:** it protects others
  (the pool), so it meets the rule above the veil (`mandate_stands`, `exAnteFreedomStrict_of_floor`,
  `Models.m1_mandate_stands`); a mandate whose only effect is on the insured itself breaks that rule
  (`selfMandate_fails`, `selfMandate_breaks_rule`, `Models.m5_results`), and soft measures are the tools there.
* (c) **Hirshleifer (1971); luck and choice** (006.36(c)). Information that reveals risk types before insurance is
  bought destroys insurance: the sure pooled position beats the type lottery for every concave chooser
  (`hirshleifer`, `hirshleifer_strict`). Pricing on unchosen traits revealed by tests is rejected for every chooser
  weakly, the cautious strictly (`testPricing_not_justified`), and so is a duty to test (`noDutyToTest_superior`).
  Pricing on chosen conduct is kept: a flat premium removes the incentive to take care (`flat_no_care`, I1), a premium
  rated on care restores it (`rated_care`), and where care is efficient the rated law is better for every being in
  every state (`flat_not_justified`).
* (d) **Kind-blind rating; statistical discrimination** (006.36(d), 002.07 part). A rating factor that carries no cost
  information (kind, substrate, lineage, or a proxy for them) is a pure transfer between groups and is rejected
  (`traitRating_not_justified`, `kindRating_not_justified`; by equal rights between interchangeable beings of
  different kinds, `kindPremium_not_justified`, from `EqualRights.expWelfare_eq`); fraud risk carries no kind, since
  under G2 every actor's expected fraud cost is the same (`fraud_cost_eq`). Where a trait observable from creation
  carries cost information and pooled voluntary cover would unravel, pricing on it beats the unravelled market
  (`rated_beats_unravelled`, being by being): the insurance before birth against such traits is the redistribution of
  C-129 and the mandatory basic policy, not the premium of voluntary cover.
* (e) **Moral hazard and deductibles** (006.37, 004.24(b); Pauly 1968, Shavell 1979). Under full cover care never pays
  (`pauly`; `flatPremium_minimizes`, from `Torts.flat_premium_iff`); a premium rated on observable care makes the
  insured choose efficient care (`ratedPremium_efficient`, from `Torts.rated_premium_iff`); a deductible induces care
  exactly when it exceeds the cost of care over the fall in the loss chance (`deductible_deters_iff`); among
  deductibles that induce care the least is preferred by every chooser (`least_deductible`). Where care is observable
  and contracted, full cover at a premium rated on care beats any deductible (`deductible_not_justified_of_observable`;
  every chooser weakly, the cautious strictly). Where it is not, the deductible beats full cover without care for the
  utilitarian wherever care is efficient (`flat_not_superior_util`), and for every chooser where the deductible's
  worst outcome is no worse than full cover without care (`flat_not_justified_of_band`); outside that band the
  choosers split (`Models.m4b_results`).
* (f) **Insurance contract law** (004.24). Disclosure of risk information the applicant already has beats separation
  by self-selection, being by being (`disclosure_beats_separation`); a duty to test is rejected (above). Proportional
  reduction of cover for an innocent nondisclosure leaves the concealer the same expected wealth as honesty with more
  risk (`concealment_mean_eq`, `proportional_no_gain`): no incentive to conceal and no forfeiture needed, whereas
  avoidance takes more than the price (`avoidance_mean_lt`). Insurable interest: a wager on another's loss gives its
  holder a reason to cause the loss (`wager_harms`, I1), the indemnity principle removes it (`indemnity_no_harm`), and
  the veil rejects wagers that cause harm (`wager_not_justified` given transfers; `wager_not_superior` for the
  utilitarian without them).
* (g) **Insurers' solvency** (006.54). An insurer is a bank whose liabilities are claims that fall due later: the
  owners' gain from excess risk is the put that limited liability gives them, less the loss of mean
  (`insurer_gain_eq`, from `Finance.riskGain_eq`); below `Finance.kStar` a self-interested owner gambles
  (`insurer_gambles`), above it holds the safe course (`insurer_capital_deters`). The veil rejects the law without a
  requirement, given transfers (`noRequirement_not_justified`). A guarantee fund at a fair levy is insurance of the
  insurer's failure (`fund_superior`); a flat levy leaves the owners the put (`flatLevy_hazard`), a levy rated on the
  put removes it (`ratedLevy_deters`).

**Premises introduced** (each shown consistent; needed where stated):
* `Pool C G lR lP v`: consistent (`Models.m1_pool_rated`, `m1_pool_sep`, `m1_pool_vol`, `Models.m2_results`); its mean
  condition is needed (`Models.m3_results`: with a pool loaded above the mean, both laws are justified).
* `Fair C G lU lF v`: consistent (`Models.m1_fair_sep`, `Models.m1_fair_vol`, `Models.m4a_results`); its fair-price
  condition is needed (`Models.m6_results`: with the cover loaded above the fair price, both laws are justified).
* The band of (e): consistent (`Models.m4a_results`) and needed (`Models.m4b_results`).
* The mandate: needed for community rating to be an outcome (`opt_out_example`, `adverse_selection`, `unravels`).
* The premise of `mandate_stands` (lifting the mandate leaves others short): consistent (`Models.m1_mandate_stands`)
  and needed (`Models.m5_results`: without it the mandate breaks the rule against hard paternalism).
* Reused: `Contract.Choice` (consistent: `Insolvency.Models.choice_consistent`), `Contract.Waste` with
  `Contract.Transfers` (`Insolvency.Models.waste_consistent`; transfers needed: `Insolvency.Models.transfers_needed`),
  the sure total of `Contract.not_justified_of_sure` (`Insolvency.Models.gamble_consistent`), `Contract.Cut`
  (`Insolvency.Models.cut_consistent`, fair price needed: `Insolvency.Models.fairPrice_needed`), `Finance.Incentive`
  (`Finance.Models.bk_incentives`).
All models are contracts over `Worlds.Kinds.worldK` (an individual, an AI in a robot, a merged being in cyberspace), so every
axiom of `Lex.Axioms` holds in them, and G3 holds in each.

**Not derivable, with the suggested rank.**
1. Whether a deductible beats full cover where care is unobservable and the incentive deductible's worst case is below
   full cover without care: the choosers split (`Models.m4b_results`). Rank: DEFAULT below the veil, the least
   deductible that induces care (the utilitarian's choice), never below the safety-net floor.
2. Whether a ban on pricing test results in voluntary cover beyond the basic policy survives adverse selection: the
   pool may unravel (`unravels`) or survive; not derivable in general. Rank: a ban on pricing test results as a DEFAULT, with a sum
   insured set by the legislature above which results of tests already taken are disclosed.
3. Where pooled voluntary cover on an observable cost-relevant trait would survive without a mandate, `Pool` prefers it;
   whether the legislature extends community rating to such a line is the majority's (step 6).
4. Lineages of different sizes: the veil's pool condition is chance-weighted, the insurer's budget per policy; they agree
   when risk does not vary with lineage size. Not further derived.

**Choices made**:
1. No pricing on unchosen traits learned from tests (no use, no request, no duty to
   test); pricing on chosen conduct kept.
2. The basic policy is mandatory and community rated on every unchosen trait; it is admissible under the paternalism rules only
   because opting out costs others (`mandate_stands`); where it would not, enrolment by default with opt-out.
3. Voluntary cover beyond the basic policy may be rated on an unchosen trait observable from creation only where the
   trait carries cost information about the risk insured (kind, substrate and lineage never as such).
4. Innocent nondisclosure: proportional reduction, not avoidance; avoidance only for fraud.
5. Deductibles: the least that induces care, and only where care cannot be observed and contracted.
6. Insurers: capital requirement on the bank model, plus a guarantee fund with levies rated on risk.
-/
import Lex.Finance
import Lex.MarketFailures
import Lex.Torts
import Lex.EqualRights
import Lex.Worlds

open Finset Filter Topology

namespace Lex.Insurance

open Contract (mass gsum expect prefers_of_gsum superior_of_gsum not_justified_of_superior superior_of_expect'
  prefers_of_expect expect_le_of_floor not_justified_of_better not_superior_of_floor not_superior_of_lt two_contract
  total Transfers superior_of_paretoBetter not_superior_of_util gsum_eq gsum_le_of_sure Pool Fair mandate_stands
  exAnteFreedomStrict_of_floor selfMandate_fails selfMandate_breaks_rule)

/-! ## 1. Tools (in the core)

Insurance at one's own fair price (`Contract.Fair`) and pooling behind the veil (`Contract.Pool`), with `gsum_eq` and
`gsum_le_of_sure`, moved to the core, with deprecated
aliases at the end of this file. `Fair` is unified there with Lex.Insolvency's stop-loss cut (`Contract.Fair.toCut`)
and with Lex.Torts' full insurance (`Contract.superior_of_fullInsurance`; one Jensen step,
`Contract.expect_le_of_mean_floor`). -/

/-! ## 2. (a), (b) The insurance market with hidden risk types (Rothschild and Stiglitz 1976)

A buyer has wealth `w` and suffers the loss `d` with chance `p`; a contract pays the cover `c` in a loss and costs the
premium `P`. The buyer's own utility `u` (increasing, concave) decides what it buys (I1); the veil's choosers judge
the laws in sections 3 to 8. Two types: low risks `pL` and high risks `pH > pL`. -/

section Market

/-- What a contract with cover `c` and premium `P` is worth to a buyer with wealth `w`, a loss `d` with chance `p`,
and utility `u`: its expected utility. -/
noncomputable def eu (u : ℝ → ℝ) (w d p c P : ℝ) : ℝ := (1 - p) * u (w - P) + p * u (w - d + c - P)

/-- Full cover leaves the buyer the same wealth in both states. -/
theorem eu_full (u : ℝ → ℝ) (w d p P : ℝ) : eu u w d p d P = u (w - P) := by
  unfold eu
  rw [show w - d + d - P = w - P by ring]
  ring

/-- **Full insurance is the best fair contract (every concave utility).** At the fair premium `p c` any cover is
worth no more than full cover at the fair premium `p d`: the fair contract's wealth has mean `w - p d` (Jensen). -/
theorem eu_fair_le {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    eu u w d p c (p * c) ≤ u (w - p * d) := by
  have key := hu.2 (Set.mem_univ (w - p * c)) (Set.mem_univ (w - d + c - p * c)) (sub_nonneg.2 hp1) hp0
    (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - p) * (w - p * c) + p * (w - d + c - p * c) = w - p * d by ring] at key
  exact key

/-- **Strictly so for a strictly concave utility**, unless the cover is full. -/
theorem eu_fair_lt {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) {w d p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : c ≠ d) : eu u w d p c (p * c) < u (w - p * d) := by
  have hne : w - p * c ≠ w - d + c - p * c := fun e => hc (by linarith)
  have key := hu.2 (Set.mem_univ (w - p * c)) (Set.mem_univ (w - d + c - p * c)) hne (sub_pos.2 hp1) hp0
    (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - p) * (w - p * c) + p * (w - d + c - p * c) = w - p * d by ring] at key
  exact key

/-- **(a) Low risks are under-insured** (Rothschild and Stiglitz). In a separating menu at fair prices the high risks
are fully insured at `pH d`; the low risks' contract (cover `cL ≤ d` at `pL cL`) must not tempt the high risks (their
incentive constraint). Then the low risks' cover is less than full: full cover at the low risks' price would tempt the
high risks. -/
theorem separation_underinsures {u : ℝ → ℝ} (hu : StrictMono u) {w d pL pH cL : ℝ} (hd : 0 < d) (hpLH : pL < pH)
    (hcL : cL ≤ d) (hIC : eu u w d pH cL (pL * cL) ≤ u (w - pH * d)) : cL < d := by
  rcases hcL.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [h, eu_full] at hIC
    have h1 : u (w - pH * d) < u (w - pL * d) := hu (by nlinarith)
    linarith

/-- **(a) Low risks lose by it.** With a strictly concave utility, low risks with less than full cover at their fair
price are strictly worse off than with full cover at that price. -/
theorem low_risks_lose {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) {w d pL cL : ℝ} (hp0 : 0 < pL)
    (hp1 : pL < 1) (hcL : cL < d) : eu u w d pL cL (pL * cL) < u (w - pL * d) :=
  eu_fair_lt hu hp0 hp1 hcL.ne

/-- **(a) The separating menu, in one statement.** Under the high risks' incentive constraint the low risks get less
than full cover and are strictly worse off than under full insurance at their own fair price. -/
theorem rs_separation {u : ℝ → ℝ} (hmono : StrictMono u) (hu : StrictConcaveOn ℝ Set.univ u) {w d pL pH cL : ℝ}
    (hd : 0 < d) (hp0 : 0 < pL) (hpLH : pL < pH) (hpH : pH ≤ 1) (hcL : cL ≤ d)
    (hIC : eu u w d pH cL (pL * cL) ≤ u (w - pH * d)) :
    cL < d ∧ eu u w d pL cL (pL * cL) < u (w - pL * d) := by
  have h1 := separation_underinsures hmono hd hpLH hcL hIC
  exact ⟨h1, low_risks_lose hu hp0 (by linarith) h1⟩

/-! The calculus helpers (`hasDerivAt_line`, `eventually_lt_of_hasDerivAt_pos`, `eventually_gt_of_hasDerivAt_neg`)
are in the core (`Lex.hasDerivAt_line` and the others). -/

/-- **(a) Cream skimming** (Rothschild and Stiglitz). Let both types buy the contract `(c0, P0)`, with `0 < c0`, at a
premium that does not lose money on the low risks (`pL c0 < P0`), and let the buyers' utility have positive marginal
utility at the contract's two wealth levels. Then some contract with a little less cover and a lower premium is
strictly preferred by the low risks, strictly not by the high risks, and makes a profit on the low risks alone: the
two types' indifference curves cross only once, the high risks valuing cover more at the margin. -/
theorem cream_skim {u : ℝ → ℝ} {w d pL pH c0 P0 A B : ℝ} (hpL : 0 ≤ pL) (hpLH : pL < pH) (hpH : pH ≤ 1)
    (hA : HasDerivAt u A (w - P0)) (hB : HasDerivAt u B (w - d + c0 - P0)) (hA0 : 0 < A) (hB0 : 0 < B)
    (hc0 : 0 < c0) (hprof : pL * c0 < P0) :
    ∃ c P, 0 ≤ c ∧ c < c0 ∧ eu u w d pL c0 P0 < eu u w d pL c P ∧ eu u w d pH c P < eu u w d pH c0 P0 ∧
      pL * c < P := by
  have hpL1 : 0 < 1 - pL := by linarith
  have hpH0 : 0 < pH := by linarith
  set SL := (1 - pL) * A + pL * B with hSL
  set SH := (1 - pH) * A + pH * B with hSH
  have hSL0 : 0 < SL := by
    have h1 := mul_pos hpL1 hA0
    have h2 := mul_nonneg hpL hB0.le
    rw [hSL]
    linarith
  have hSH0 : 0 < SH := by
    have h1 := mul_nonneg (sub_nonneg.2 hpH) hA0.le
    have h2 := mul_pos hpH0 hB0
    rw [hSH]
    linarith
  have hm : pL * B / SL < pH * B / SH := by
    rw [div_lt_div_iff₀ hSL0 hSH0]
    have e : pL * B * SH - pH * B * SL = - (A * B * (pH - pL)) := by rw [hSL, hSH]; ring
    have h3 := mul_pos (mul_pos hA0 hB0) (sub_pos.2 hpLH)
    linarith
  set k := (pL * B / SL + pH * B / SH) / 2 with hk
  have hkL : pL * B < k * SL := by
    have h1 : pL * B / SL < k := by rw [hk]; linarith
    exact (div_lt_iff₀ hSL0).1 h1
  have hkH : k * SH < pH * B := by
    have h1 : k < pH * B / SH := by rw [hk]; linarith
    exact (lt_div_iff₀ hSH0).1 h1
  -- the path `ε ↦ (c0 - ε, P0 - k ε)`
  have key : ∀ p ε, eu u w d p (c0 - ε) (P0 - k * ε) =
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))) ε := by
    intro p ε
    show eu u w d p (c0 - ε) (P0 - k * ε) =
      (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))
    unfold eu
    rw [show w - (P0 - k * ε) = (w - P0) + ε * k by ring,
      show w - d + (c0 - ε) - (P0 - k * ε) = (w - d + c0 - P0) + ε * (k - 1) by ring]
  have key0 : ∀ p, eu u w d p c0 P0 =
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1))) 0 := by
    intro p
    show eu u w d p c0 P0 = (1 - p) * u ((w - P0) + 0 * k) + p * u ((w - d + c0 - P0) + 0 * (k - 1))
    simp only [zero_mul, add_zero, eu]
  have hderiv : ∀ p, HasDerivAt
      (fun ε => (1 - p) * u ((w - P0) + ε * k) + p * u ((w - d + c0 - P0) + ε * (k - 1)))
      ((1 - p) * (A * k) + p * (B * (k - 1))) 0 := fun p =>
    ((hasDerivAt_line k hA).const_mul (1 - p)).add ((hasDerivAt_line (k - 1) hB).const_mul p)
  have hDL : 0 < (1 - pL) * (A * k) + pL * (B * (k - 1)) := by
    have e : (1 - pL) * (A * k) + pL * (B * (k - 1)) = k * SL - pL * B := by rw [hSL]; ring
    rw [e]
    linarith
  have hDH : (1 - pH) * (A * k) + pH * (B * (k - 1)) < 0 := by
    have e : (1 - pH) * (A * k) + pH * (B * (k - 1)) = k * SH - pH * B := by rw [hSH]; ring
    rw [e]
    linarith
  have hevL := eventually_lt_of_hasDerivAt_pos (hderiv pL) hDL
  have hevH := eventually_gt_of_hasDerivAt_neg (hderiv pH) hDH
  have hevc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c0 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc0)
  have ht : Tendsto (fun ε : ℝ => (k - pL) * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := k - pL)).mul
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    rw [mul_zero] at h1
    exact h1
  have hevp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (k - pL) * ε < P0 - pL * c0 :=
    ht.eventually (gt_mem_nhds (by linarith))
  have hevpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hL, hH, hc, hp, hpos⟩ := (hevL.and (hevH.and (hevc.and (hevp.and hevpos)))).exists
  refine ⟨c0 - ε, P0 - k * ε, by linarith, by linarith, ?_, ?_, by nlinarith⟩
  · rw [key0 pL, key pL ε]
    exact hL
  · rw [key0 pH, key pH ε]
    exact hH

/-- **(a) No pooling equilibrium** (Rothschild and Stiglitz 1976). Let a share `lam > 0` of the buyers be high risks
and both types buy the contract with cover `c0 > 0` at the premium that breaks even on the pool,
`(lam pH + (1 - lam) pL) c0`. Then another contract is bought by the low risks alone (they strictly prefer it, the
high risks strictly do not) and makes a profit on them: competition undoes every pooling contract. -/
theorem no_pooling {u : ℝ → ℝ} {w d pL pH lam c0 A B : ℝ} (hpL : 0 ≤ pL) (hpLH : pL < pH) (hpH : pH ≤ 1)
    (hlam : 0 < lam) (hA : HasDerivAt u A (w - (lam * pH + (1 - lam) * pL) * c0))
    (hB : HasDerivAt u B (w - d + c0 - (lam * pH + (1 - lam) * pL) * c0)) (hA0 : 0 < A) (hB0 : 0 < B)
    (hc0 : 0 < c0) :
    ∃ c P, 0 ≤ c ∧ c < c0 ∧ eu u w d pL c0 ((lam * pH + (1 - lam) * pL) * c0) < eu u w d pL c P ∧
      eu u w d pH c P < eu u w d pH c0 ((lam * pH + (1 - lam) * pL) * c0) ∧ pL * c < P :=
  cream_skim hpL hpLH hpH hA hB hA0 hB0 hc0 (by nlinarith [mul_pos (mul_pos hlam (sub_pos.2 hpLH)) hc0])

/-! ### The worked market: a kinked utility -/

/-- A kinked utility: wealth counts once above `7` and twice below it (`x + min x 7`). It is increasing and concave:
the buyers are averse to risk. -/
noncomputable def uk (x : ℝ) : ℝ := x + min x 7

/-- The kinked utility is strictly increasing. -/
theorem uk_strictMono : StrictMono uk := fun x y h => by
  unfold uk
  have := min_le_min_right 7 h.le
  linarith

/-- The kinked utility is concave. -/
theorem uk_concave : ConcaveOn ℝ Set.univ uk := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, uk]
  have h1 : a * min x 7 + b * min y 7 ≤ a * x + b * y := by
    have := mul_le_mul_of_nonneg_left (min_le_left x 7) ha
    have := mul_le_mul_of_nonneg_left (min_le_left y 7) hb
    linarith
  have h2 : a * min x 7 + b * min y 7 ≤ 7 := by
    have := mul_le_mul_of_nonneg_left (min_le_right x 7) ha
    have := mul_le_mul_of_nonneg_left (min_le_right y 7) hb
    have e : a * 7 + b * 7 = 7 := by rw [← add_mul, hab, one_mul]
    linarith
  have h3 := le_min h1 h2
  have e : a * (x + min x 7) + b * (y + min y 7) = (a * x + b * y) + (a * min x 7 + b * min y 7) := by ring
  rw [e]
  linarith

/-- The kinked utility above the kink. -/
theorem uk_hi {x : ℝ} (hx : 7 ≤ x) : uk x = x + 7 := by
  unfold uk
  rw [min_eq_right hx]

/-- The kinked utility below the kink. -/
theorem uk_lo {x : ℝ} (hx : x ≤ 7) : uk x = 2 * x := by
  unfold uk
  rw [min_eq_left hx]
  ring

/-- In the worked market (wealth `10`, loss `6`, low risks `1/4`, high risks `1/2`), a high risk's value of a low-risk
contract with cover `c ≤ 4` at the low risks' fair price. -/
theorem rs_high_lo {c : ℝ} (h4 : c ≤ 4) : eu uk 10 6 (1 / 2) c (1 / 4 * c) = 25 / 2 + 5 / 8 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 2 * (10 - 6 + c - 1 / 4 * c) := uk_lo (by linarith)
  unfold eu
  rw [h1, h2]
  ring

/-- The same for cover between `4` and `6`. -/
theorem rs_high_hi {c : ℝ} (h4 : 4 ≤ c) (h6 : c ≤ 6) : eu uk 10 6 (1 / 2) c (1 / 4 * c) = 14 + 1 / 4 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 10 - 6 + c - 1 / 4 * c + 7 := uk_hi (by linarith)
  unfold eu
  rw [h1, h2]
  ring

/-- A low risk's value of its own fair contract with cover `c ≤ 4`. -/
theorem rs_low_lo {c : ℝ} (h4 : c ≤ 4) : eu uk 10 6 (1 / 4) c (1 / 4 * c) = 59 / 4 + 3 / 16 * c := by
  have h1 : uk (10 - 1 / 4 * c) = 10 - 1 / 4 * c + 7 := uk_hi (by linarith)
  have h2 : uk (10 - 6 + c - 1 / 4 * c) = 2 * (10 - 6 + c - 1 / 4 * c) := uk_lo (by linarith)
  unfold eu
  rw [h1, h2]
  ring

/-- **(a) The separating menu, computed** (Rothschild and Stiglitz in the worked market). The high risks are fully
insured at their fair price `3`, worth `14` to them. A low-risk contract with cover `c ∈ [0, 6]` at the low risks'
fair price leaves the high risks content with their own exactly when `c ≤ 12/5`; over those covers the low risks'
value rises with the cover, so the separating contract gives them `12/5`, less than the loss `6`, worth `76/5` to
them. -/
theorem rs_example_menu :
    (∀ c, 0 ≤ c → c ≤ 6 → (eu uk 10 6 (1 / 2) c (1 / 4 * c) ≤ eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) ↔ c ≤ 12 / 5)) ∧
    (∀ c, 0 ≤ c → c ≤ 12 / 5 → eu uk 10 6 (1 / 4) c (1 / 4 * c) ≤ eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5))) ∧
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) = 76 / 5 ∧ eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) = 14 ∧
    (12 / 5 : ℝ) < 6 := by
  have h14 : eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) = 14 := by
    have e : uk (10 - 1 / 2 * 6) = 10 - 1 / 2 * 6 + 7 := uk_hi (by norm_num)
    rw [eu_full, e]
    norm_num
  have h76 : eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) = 76 / 5 := by
    rw [rs_low_lo (c := 12 / 5) (by norm_num)]
    norm_num
  refine ⟨fun c _ h6 => ?_, fun c _ h12 => ?_, h76, h14, by norm_num⟩
  · rw [h14]
    rcases le_total c 4 with h4 | h4
    · rw [rs_high_lo h4]
      constructor <;> intro h <;> linarith
    · rw [rs_high_hi h4 h6]
      constructor <;> intro h <;> linarith
  · rw [h76, rs_low_lo (c := c) (by linarith)]
    linarith

/-- **(a) A separating equilibrium may not exist** (Rothschild and Stiglitz). In the worked market with a tenth of the
buyers high risks, full cover at the premium `17/10` is strictly preferred to the separating menu by both types and
makes a profit on the pool (`17/10` against the pooled fair price `33/20`): the separating menu is not an equilibrium. -/
theorem rs_example_upset :
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) < eu uk 10 6 (1 / 4) 6 (17 / 10) ∧
    eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) < eu uk 10 6 (1 / 2) 6 (17 / 10) ∧
    0 < 17 / 10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * (6 : ℝ) := by
  have e : uk (10 - 17 / 10) = 10 - 17 / 10 + 7 := uk_hi (by norm_num)
  have hp : eu uk 10 6 (1 / 4) 6 (17 / 10) = 153 / 10 := by
    rw [eu_full, e]
    norm_num
  have hp' : eu uk 10 6 (1 / 2) 6 (17 / 10) = 153 / 10 := by
    rw [eu_full, e]
    norm_num
  rw [hp, hp', (rs_example_menu).2.2.1, (rs_example_menu).2.2.2.1]
  norm_num

/-- **(b) The community-rated policy beats separation for both types, in the stated case** (Wilson 1977; Miyazaki
1977). With a tenth of the buyers high risks, full cover at the pooled fair premium `(11/40) · 6` is worth `307/20` to
every buyer: more than the separating menu gives the low risks (`76/5`) and the high risks (`14`). -/
theorem wm_example :
    eu uk 10 6 (1 / 4) (12 / 5) (1 / 4 * (12 / 5)) <
      eu uk 10 6 (1 / 4) 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) ∧
    eu uk 10 6 (1 / 2) 6 (1 / 2 * 6) < eu uk 10 6 (1 / 2) 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) := by
  have e : uk (10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) =
      10 - (1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6 + 7 := uk_hi (by norm_num)
  have hp : ∀ p : ℝ, eu uk 10 6 p 6 ((1 / 10 * (1 / 2) + 9 / 10 * (1 / 4)) * 6) = 307 / 20 := fun p => by
    rw [eu_full, e]
    norm_num
  rw [hp, hp, (rs_example_menu).2.2.1, (rs_example_menu).2.2.2.1]
  norm_num

/-- **(b) Without a mandate the low risks leave the pool.** With three quarters of the buyers high risks, a low risk
values full cover at the pooled fair premium `(7/16) · 6` at `115/8`, below what it gets uninsured (`59/4`); and the
pooled premium is below the high risks' fair price `3`, so the pool loses money once the low risks leave. -/
theorem opt_out_example :
    eu uk 10 6 (1 / 4) 6 ((3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) < eu uk 10 6 (1 / 4) 0 0 ∧
    (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6 < (1 / 2 * 6 : ℝ) := by
  have h1 : eu uk 10 6 (1 / 4) 6 ((3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) = 115 / 8 := by
    have e : uk (10 - (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6) =
        10 - (3 / 4 * (1 / 2) + 1 / 4 * (1 / 4)) * 6 + 7 := uk_hi (by norm_num)
    rw [eu_full, e]
    norm_num
  have h2 : eu uk 10 6 (1 / 4) 0 0 = 59 / 4 := by
    have e1 : uk (10 - 0) = 10 - 0 + 7 := uk_hi (by norm_num)
    have e2 : uk (10 - 6 + 0 - 0) = 2 * (10 - 6 + 0 - 0) := uk_lo (by norm_num)
    unfold eu
    rw [e1, e2]
    norm_num
  rw [h1, h2]
  norm_num

/-- **(b) Adverse selection is Akerlof's market for lemons** (`MarketFailures.lemons_unravel`, read for insurance).
An insured sells its risk to the insurer at the price `-P` (it pays the premium `P`). Low risks (a share `lam` of the
buyers) cost the insurer `pL d` and will pay at most `rL` for full cover; high risks cost `pH d` and will pay at least
as much. If `rL` is below the pooled expected cost, then at every premium that breaks even on the buyers it attracts
(a competitive premium), the premium exceeds `rL`: the low risks do not buy. -/
theorem adverse_selection {lam pL pH d rL : ℝ} (hfail : rL < lam * (pL * d) + (1 - lam) * (pH * d)) :
    ∀ P : ℝ, -P = MarketFailures.lemonValue lam (-rL) (-(pL * d)) (-(pH * d)) (-P) → rL < P := by
  intro P hP
  have h := MarketFailures.lemons_unravel (lam := lam) (sG := -rL) (bG := -(pL * d)) (bB := -(pH * d))
    (by nlinarith) (-P) hP
  linarith

/-- **(b) The pool unravels** (the lemons logic of `MarketFailures.lemons_unravel`, for insurance). If the low risks
leave, a community-rated premium at the pooled fair price `(lam pH + (1 - lam) pL) d`, with `lam < 1`, is below the
high risks' fair price `pH d`: the insurer loses on every policy it still sells. -/
theorem unravels {pL pH lam d : ℝ} (hpLH : pL < pH) (hlam : lam < 1) (hd : 0 < d) :
    (lam * pH + (1 - lam) * pL) * d < pH * d := by
  nlinarith [mul_pos (mul_pos (sub_pos.2 hlam) (sub_pos.2 hpLH)) hd]

/-! ### (c) Hirshleifer: information before insurance destroys insurance -/

/-- **(c) The Hirshleifer effect (every concave chooser).** Before a test, a buyer who will turn out a high risk with
chance `lam` can insure fully at the pooled fair premium; after a test that the premium may use, it faces the lottery of
the two rated premiums, with the same mean. The pooled position is worth at least the lottery to every concave
valuation: information that arrives before insurance is bought destroys the insurance against what it reveals. -/
theorem hirshleifer {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w d pL pH lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) ≤ φ (w - (lam * pH + (1 - lam) * pL) * d) := by
  have key := hφ.2 (Set.mem_univ (w - pH * d)) (Set.mem_univ (w - pL * d)) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at key
  rw [show lam * (w - pH * d) + (1 - lam) * (w - pL * d) = w - (lam * pH + (1 - lam) * pL) * d by ring] at key
  exact key

/-- **(c) Strictly, for strictly concave valuations**, when the test can change the premium (`pL ≠ pH`, `d ≠ 0`) and
its outcome is uncertain (`0 < lam < 1`). -/
theorem hirshleifer_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {w d pL pH lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (hp : pL ≠ pH) (hd : d ≠ 0) :
    lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) < φ (w - (lam * pH + (1 - lam) * pL) * d) := by
  have hne : w - pH * d ≠ w - pL * d := by
    intro e
    have h2 : (pH - pL) * d = 0 := by rw [sub_mul]; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hp (by linarith)
    · exact hd h3
  have key := hφ.2 (Set.mem_univ (w - pH * d)) (Set.mem_univ (w - pL * d)) hne h0 (sub_pos.2 h1) (by ring)
  simp only [smul_eq_mul] at key
  rw [show lam * (w - pH * d) + (1 - lam) * (w - pL * d) = w - (lam * pH + (1 - lam) * pL) * d by ring] at key
  exact key

/-! ### (e) Moral hazard: the insured's care, as I1 counts it -/

/-- The insured's expected net position, as its incentives count it: wealth `w`, premium `P`, the deductible `D` it
bears in a loss of chance `p`, and the cost `c` of the care it takes. -/
def net (w P D p c : ℝ) : ℝ := w - P - p * D - c

/-- **(e) Full cover removes the incentive to take care** (Pauly 1968). With full cover (no deductible) and a premium
that does not depend on care, care (loss chance `p1`, cost `c > 0`) leaves the insured worse off than no care (loss
chance `p0`, no cost), whatever the two chances. -/
theorem pauly {w P p1 p0 c : ℝ} (hc : 0 < c) : net w P 0 p1 c < net w P 0 p0 0 := by
  unfold net
  linarith

/-- **(e) A deductible induces care exactly when it exceeds the cost of care over the fall in the loss chance**
(Shavell 1979): care pays the insured iff `c < (p0 - p1) D`. -/
theorem deductible_deters_iff {w P D p1 p0 c : ℝ} : net w P D p0 0 < net w P D p1 c ↔ c < (p0 - p1) * D := by
  unfold net
  rw [sub_mul]
  constructor <;> intro h <;> linarith

/-- **(e) A premium rated on observable care makes the insured's cost the social cost** (`Torts.rated_premium_iff`,
read for first-party cover: the loss `d` in place of the harm): an insured who pays `π x d` for the care `x` it takes,
besides the care's cost, chooses efficient care. -/
theorem ratedPremium_efficient {X : Type*} {c π : X → ℝ} {d : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + π y * d) x ↔ Torts.EfficientCare c π d x :=
  Torts.rated_premium_iff

/-- **(e) A flat premium leaves care to its private cost** (`Torts.flat_premium_iff`, read for first-party cover): an
insured whose premium `P` does not depend on care takes the care that costs it least. -/
theorem flatPremium_minimizes {X : Type*} {c : X → ℝ} {P : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + P) x ↔ Lex.Minimizes c x :=
  Torts.flat_premium_iff

/-- **(e) The least deductible that induces care is best (every chooser).** With care taken and the premium fair for
the cover (`p (d - D)`), a deductible `D` leaves the insured `w - p (d - D) - c` without a loss and `D` less with one.
For `0 ≤ D ≤ D'` both outcomes under `D` lie between those under `D'`, with the same mean `w - p d - c`: the larger
deductible is a mean-preserving spread, which every chooser weakly dislikes. -/
theorem least_deductible {φ : ℝ → ℝ} (hφ : Chooser φ) {w d p c D D' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hD : 0 ≤ D) (hDD : D ≤ D') :
    p * φ (w - p * (d - D') - c - D') + (1 - p) * φ (w - p * (d - D') - c) ≤
      p * φ (w - p * (d - D) - c - D) + (1 - p) * φ (w - p * (d - D) - c) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp1
  refine two_contract hφ hp0 hq ?_ ?_ ?_ ?_ (le_of_eq (by ring))
  · nlinarith [mul_nonneg hq (sub_nonneg.2 hDD)]
  · nlinarith [mul_nonneg hq hD, mul_nonneg hp0 (hD.trans hDD)]
  · nlinarith [mul_nonneg hq (hD.trans hDD), mul_nonneg hp0 hD]
  · nlinarith [mul_nonneg hp0 (sub_nonneg.2 hDD)]

/-! ### (f) Nondisclosure: proportional reduction -/

/-- **(f) Concealment gains nothing in expectation under proportional reduction.** A high risk (`pH > 0`) that
declares itself a low risk pays `pL d`; when a loss reveals the truth, the cover is reduced in proportion to the
premium paid, to `(pL/pH) d`. Its expected wealth is `w - pH d`, as if it had disclosed. -/
theorem concealment_mean_eq {w d pL pH : ℝ} (hpH : pH ≠ 0) :
    (1 - pH) * (w - pL * d) + pH * (w - pL * d - d + pL / pH * d) = w - pH * d := by
  have e : pH * (pL / pH * d) = pL * d := by
    rw [show pH * (pL / pH * d) = pL / pH * pH * d by ring, div_mul_cancel₀ _ hpH]
  linear_combination e

/-- **(f) Every concave chooser weakly prefers disclosure to concealment under proportional reduction**: concealment
gives the same mean with risk added. -/
theorem proportional_no_gain {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w d pL pH : ℝ} (hpH0 : 0 < pH)
    (hpH1 : pH ≤ 1) :
    (1 - pH) * φ (w - pL * d) + pH * φ (w - pL * d - d + pL / pH * d) ≤ φ (w - pH * d) := by
  have key := hφ.2 (Set.mem_univ (w - pL * d)) (Set.mem_univ (w - pL * d - d + pL / pH * d))
    (sub_nonneg.2 hpH1) hpH0.le (by ring)
  simp only [smul_eq_mul] at key
  rw [concealment_mean_eq hpH0.ne'] at key
  exact key

/-- **(f) Avoidance takes more than the price.** If concealment voids the cover altogether, the concealer's expected
wealth falls below what disclosure gives by `pL d`: avoidance is a sanction, not the restoration of the price. -/
theorem avoidance_mean_lt {w d pL pH : ℝ} (hpos : 0 < pL * d) :
    (1 - pH) * (w - pL * d) + pH * (w - pL * d - d) < w - pH * d := by
  nlinarith

/-! ### (g) Insurers' solvency: the bank result with long-tailed liabilities

An insurer holds assets `1` against claims `1 - k` that fall due later (its technical reserves) and its owners' stake
`k`. It can invest safely (return `Rs`) or take an excess risk (return `Rh` with chance `θ`, else `0`, with
`θ Rh < Rs`). Policyholders cannot withdraw before their claims fall due, so no run disciplines the owners: the
results of `Lex.Finance` hold with deposits read as claims. -/

/-- **(g) The owners' gain from excess risk is the put, less the loss of mean** (`Finance.riskGain_eq`, read for an
insurer): limited liability gives the owners a put on the policyholders (or on a guarantee fund). -/
theorem insurer_gain_eq (θ Rh Rs k : ℝ) :
    Finance.riskGain θ Rh Rs k = Finance.putValue θ k - (Rs - θ * Rh) :=
  Finance.riskGain_eq θ Rh Rs k

/-- **(g) A flat levy leaves the hazard.** If a guarantee fund pays the policyholders when the insurer fails and charges
a levy that does not depend on the insurer's risk, the owners keep the put: below `k*` the excess risk pays them. -/
theorem flatLevy_hazard {θ Rh Rs k : ℝ} (hθ : θ < 1) (hk : k < Finance.kStar θ Rh Rs) :
    0 < Finance.riskGain θ Rh Rs k :=
  (Finance.riskGain_pos_iff hθ).2 hk

/-- **(g) A levy rated on the put removes it.** If the fund charges the owners the put's value whenever they take the
excess risk, the risk loses them its loss of mean. -/
theorem ratedLevy_deters {θ Rh Rs k : ℝ} (hΔ : θ * Rh < Rs) :
    Finance.riskGain θ Rh Rs k - Finance.putValue θ k < 0 := by
  rw [Finance.riskGain_eq]
  linarith

end Market

/-! ## 3. (c) Behind the veil: tests, the mandate, luck and choice -/

section Veil

variable {W : World} {C : Contract W}

/-- **(c) Pricing on traits revealed by tests is rejected (every chooser weakly, the cautious strictly).** Under `lT`
a test reveals each member's unchosen risk type and the premium uses it: member `b` pays `π b` and is fully insured.
Under `lC` (no use of the test, the mandatory basic policy at the community rate `q`) every member pays `q`, which
raises, chance-weighted, no more than the rated premiums. If some member pays more than `q` under `lT`, `lC` is
superior and `lT` is not justified. Behind the veil nobody knows its type: this is the insurance the test would
destroy (Hirshleifer). The utilitarian is indifferent when the pooled premium is the fair one; the cautious chooser is
not. -/
theorem testPricing_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lC : C.Law} {a q : ℝ}
    {π : W.Being → ℝ} (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b)
    (hC : ∀ s, ∀ b ∈ G, C.welfare lC s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lC s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < π b₀) (hf : lC ∈ C.feasible) : C.Superior lC lT ∧ ¬ C.Justified lT := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  have hP := Pool.of_rated hT hC hbud hout
  have hlow : C.welfare lT s₀ b₀ < a - q := by rw [hT s₀ b₀ hb₀]; linarith
  exact ⟨hP.superior hb₀ hlow, hP.not_justified hb₀ hlow hf⟩

/-- **(c) No duty to test.** A law that requires tests before insurance and prices on their results (`lT`) is beaten
by the law that requires neither, under which everybody buys at the pooled premium (`lN`): the same pool as
`testPricing_not_justified` (every chooser weakly, the cautious strictly). -/
theorem noDutyToTest_superior [Nonempty C.State] {G : Finset W.Being} {lT lN : C.Law} {a q : ℝ}
    {π : W.Being → ℝ} (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b)
    (hN : ∀ s, ∀ b ∈ G, C.welfare lN s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < π b₀) : C.Superior lN lT := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  exact (Pool.of_rated hT hN hbud hout).superior hb₀ (s₀ := s₀) (by rw [hT s₀ b₀ hb₀]; linarith)

/-- **(b) The mandate with community rating beats any law that leaves the group no more on average (every chooser
weakly, the cautious strictly).** This is `Pool` stated for the mandatory basic policy `lM`: every member gets the
sure level `v`; the alternative `lA` (risk rating, the separating menu, or the voluntary market that unravelled)
leaves the members, on the chance-weighted average over members and states, no more than `v`, and some member below
`v` somewhere. -/
theorem mandate_superior {G : Finset W.Being} {lA lM : C.Law} {v : ℝ} (hP : Pool C G lA lM v) {s₀ : C.State}
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lA s₀ b₀ < v) (hf : lM ∈ C.feasible) :
    C.Superior lM lA ∧ ¬ C.Justified lA :=
  ⟨hP.superior hb₀ hlow, hP.not_justified hb₀ hlow hf⟩

/-! The mandate beside the rule against hard paternalism (`mandate_stands`, `exAnteFreedomStrict_of_floor`, `selfMandate_fails`,
`selfMandate_breaks_rule`) is in the core, next to `Contract.ExAnteFreedomStrict`:
a curtailment that guarantees a floor and whose lift leaves others below it stands
under that rule; one whose lift changes only its holder's welfare breaks it. -/

/-- **(b) Without a mandate, a self-interested low risk declines the pooled policy (I1).** If buying the pooled policy
pays a low risk less than declining it (`g < 0`), then in every state in which it follows its self-interest it does not
buy. -/
theorem optOut {l : C.Law} {s : C.State} {b : W.Being} {buy decline : C.Action} {p g : ℝ}
    (h : Contract.Choice C l s b buy decline p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ buy :=
  h.declines hb hs hg

/-- **(c) A flat premium removes the incentive to take care (I1).** If care costs the insured `c > 0` and a premium
that does not depend on care leaves it nothing in return, a self-interested insured takes no care. -/
theorem flat_no_care {l : C.Law} {s : C.State} {b : W.Being} {care noCare : C.Action} {p c : ℝ}
    (h : Contract.Choice C l s b care noCare p (-c)) (hb : W.actor b) (hs : C.selfish s b) (hc : 0 < c) :
    C.act l s b ≠ care :=
  h.declines hb hs (by linarith)

/-- **(c) A premium rated on care restores it (I1).** If care saves the insured more premium (`g`) than it costs
(`c`), a self-interested insured takes care. -/
theorem rated_care {l : C.Law} {s : C.State} {b : W.Being} {care noCare : C.Action} {p g c : ℝ}
    (h : Contract.Choice C l s b care noCare p (g - c)) (hb : W.actor b) (hs : C.selfish s b) (hgc : c < g) :
    C.act l s b ≠ noCare :=
  h.takes hb hs (by linarith)

/-- **(c) Pricing on chosen conduct is kept (every chooser).** Under the flat law `lF` the insured take no care and
every member of `G` gets `xF` for sure (full cover at the fair premium for the higher loss chance); under the rated
law `lR` they take care and every member gets `xR > xF` (care is efficient). Everyone else fares no worse. Then `lF` is
better for no being and worse for some: it is not justified. -/
theorem flat_not_justified {G : Finset W.Being} {lF lR : C.Law} {xF xR : ℝ}
    (hF : ∀ s, ∀ b ∈ G, C.welfare lF s b = xF) (hR : ∀ s, ∀ b ∈ G, C.welfare lR s b = xR) (hx : xF < xR)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G) (s₀ : C.State)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lF := by
  refine not_justified_of_better hf (fun s b => ?_) ⟨s₀, b₀, by rw [hF s₀ b₀ hb₀, hR s₀ b₀ hb₀]; exact hx⟩
  by_cases hb : b ∈ G
  · rw [hF s b hb, hR s b hb]
    exact hx.le
  · exact hout s b hb

/-! ## 4. (d) Kind-blind rating and statistical discrimination -/

open Classical in
/-- **(d) Fraud risk carries no kind (G2).** If each actor, when bad, makes a fraudulent claim costing `F`, its
expected fraud cost is the same as any other actor's: every actor is bad with the same chance. A loading for fraud risk
by kind, substrate or lineage has no cost basis. -/
theorem fraud_cost_eq {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (F : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then F else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then F else 0) :=
  Contract.same_chance (C := C) hx hy F 0

/-- **(d) Rating by a trait that carries no cost information is rejected (every chooser weakly, the cautious
strictly).** Under `lT` the premium depends on a trait `τ b` (kind, substrate, lineage, or a proxy for them) through
`ρ`, but the cover is the same and the trait says nothing about cost, so the pooled premium `q` raises as much; under
`lB` every member pays `q`. If some member pays more than `q` under `lT`, `lB` is superior and `lT` is not justified:
the rating is a pure transfer between groups, which the veil, not knowing which group it is in, refuses. -/
theorem traitRating_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  testPricing_not_justified (π := fun b => ρ (τ b)) hT hB hbud hout hb₀ hdiff hf

/-- **(d) Kind-blind rating (Const. Art. 8).** The case of `traitRating_not_justified` with the trait the being's kind:
a premium by kind (individual, AI, merged being, animal) without cost information is rejected. -/
theorem kindRating_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lB : C.Law} {a q : ℝ}
    (ρ : Kind → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (W.kind b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (W.kind b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lT ∧ ¬ C.Justified lT :=
  traitRating_not_justified W.kind ρ hT hB hbud hout hb₀ hdiff hf

/-- **(d) Kind-blind rating, by equal rights** (`EqualRights.expWelfare_eq`). If two beings of different kinds (an
individual and an AI, say) are interchangeable for the veil (the same chance behind the veil; every feasible law has a
feasible mirror image across them, and the even split of a law and its mirror is feasible), a justified law leaves
them the same expected welfare: a law under which one of them, for the same cover at the same cost, can expect less
(a higher premium by kind) is not justified. -/
theorem kindPremium_not_justified {l : C.Law} {b b' : W.Being} (hp : EqualRights.Interchangeable C b b')
    (hne : C.expWelfare l b ≠ C.expWelfare l b') : ¬ C.Justified l :=
  fun h => hne (EqualRights.expWelfare_eq h hp)

/-- **(d) Where a trait carries cost information and pooled voluntary cover unravels, pricing on it is better than
the unravelled market (every chooser weakly, the cautious strictly; being by being).** Under `lU` (the unravelled
market: some members uninsured or partly insured) member `b` can expect no more than `v b`; under `lR` (premiums rated
on the trait, full cover at each member's own fair price) it gets `v b` for sure. -/
theorem rated_beats_unravelled {G : Finset W.Being} {lU lR : C.Law} {v : W.Being → ℝ} (h : Fair C G lU lR v)
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lU s₀ b₀ < v b₀) (hf : lR ∈ C.feasible) :
    C.Superior lR lU ∧ ¬ C.Justified lU :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

/-! ## 5. (e) Moral hazard behind the veil -/

/-- **(e) Where care is observable and contracted, full cover beats a deductible (every chooser weakly, the cautious
strictly).** Under the deductible law `lD` each member can expect, at most, what it gets for sure under `lR` (full
cover, premium rated on the care taken): `Fair`. -/
theorem deductible_not_justified_of_observable {G : Finset W.Being} {lD lR : C.Law} {v : W.Being → ℝ}
    (h : Fair C G lD lR v) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lD s₀ b₀ < v b₀)
    (hf : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

/-- **(e) Where care is unobservable, the deductible beats full cover without care, for every chooser, inside the
band.** Under `lF` (full cover, no care) every member gets `xF` for sure; under `lD` (a deductible that induces care)
every member gets `lo` after a loss and `hi` otherwise, with `xF ≤ lo` (the deductible's worst outcome is no worse) and
`xF < hi`, `hi` occurring somewhere; nobody else is worse off. Then `lF` is not justified. -/
theorem flat_not_justified_of_band {G : Finset W.Being} {lF lD : C.Law} {xF lo hi : ℝ}
    (hF : ∀ s, ∀ b ∈ G, C.welfare lF s b = xF)
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = lo ∨ C.welfare lD s b = hi)
    (hlo : xF ≤ lo) (hhi : xF < hi) (hsome : ∃ s, ∃ b ∈ G, C.welfare lD s b = hi)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lD s b) (hf : lD ∈ C.feasible) : ¬ C.Justified lF := by
  refine not_justified_of_better hf (fun s b => ?_) ?_
  · by_cases hb : b ∈ G
    · rw [hF s b hb]
      rcases hD s b hb with h | h <;> rw [h] <;> linarith
    · exact hout s b hb
  · obtain ⟨s, b, hb, h⟩ := hsome
    exact ⟨s, b, by rw [hF s b hb, h]; exact hhi⟩

/-- **(e) Outside the band the utilitarian still objects to full cover without care (utilitarian only).** If every
being can expect at least as much under the deductible law as under full cover without care, and some being strictly
more (care is efficient), full cover is not superior to the deductible. `Models.m4b_results` shows that a cautious
chooser may prefer full cover there, so the veil does not reject it. -/
theorem flat_not_superior_util {lF lD : C.Law} (hle : ∀ b, expect C id lF b ≤ expect C id lD b)
    (hlt : ∃ b, expect C id lF b < expect C id lD b) : ¬ C.Superior lF lD :=
  not_superior_of_util hle hlt

/-! ## 6. (f) Insurance contract law behind the veil -/

/-- **(f) Disclosure of what the applicant knows beats separation by self-selection (every chooser weakly, the
cautious strictly; being by being).** Under `lS` (types private: the separating menu, low risks partly insured) each
member can expect no more than under `lD` (the applicant discloses the risk information it has; each is fully insured
at its own fair price). -/
theorem disclosure_beats_separation {G : Finset W.Being} {lS lD : C.Law} {v : W.Being → ℝ} (h : Fair C G lS lD v)
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State} (hlow : C.welfare lS s₀ b₀ < v b₀) (hf : lD ∈ C.feasible) :
    C.Superior lD lS ∧ ¬ C.Justified lS :=
  ⟨h.superior hb₀ hlow, h.not_justified hb₀ hlow hf⟩

/-- **(f) A wager on another's loss gives its holder a reason to cause it (I1).** If causing the loss (at cost `e`)
brings the holder the payout `B > e`, a self-interested holder causes it. -/
theorem wager_harms {l : C.Law} {s : C.State} {b : W.Being} {harm refrain : C.Action} {p B e : ℝ}
    (h : Contract.Choice C l s b harm refrain p (B - e)) (hb : W.actor b) (hs : C.selfish s b) (hBe : e < B) :
    C.act l s b ≠ refrain :=
  h.takes hb hs (by linarith)

/-- **(f) The indemnity principle removes it (I1).** If the payout never exceeds the holder's own loss (`B ≤ L`), and
causing the loss costs something (`e > 0`), a self-interested holder does not cause it. -/
theorem indemnity_no_harm {l : C.Law} {s : C.State} {b : W.Being} {harm refrain : C.Action} {p B L e : ℝ}
    (h : Contract.Choice C l s b harm refrain p (B - L - e)) (hb : W.actor b) (hs : C.selfish s b) (hBL : B ≤ L)
    (he : 0 < e) : C.act l s b ≠ harm :=
  h.declines hb hs (by linarith)

/-- **(f) The veil rejects wagers that cause harm, given transfers (every chooser).** Where a wager on another's loss
leads its holder to cause the loss, the group's total falls (the victim's loss and the cost of causing it; the payout
is a transfer): premise `Contract.Waste`. Where premiums and payouts can move value within the group, the law that
enforces such wagers is not justified. -/
theorem wager_not_justified {G : Finset W.Being} {lW lI : C.Law} (h : Contract.Waste C G lW lI)
    (hT : Transfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified hT hf

/-- **(f) Without transfers, the utilitarian still rejects it (utilitarian only)**, when the group's members have equal
chances. -/
theorem wager_not_superior {G : Finset W.Being} {lW lI : C.Law} {w0 : ℝ} (h : Contract.Waste C G lW lI)
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lW lI :=
  h.not_superior hch

/-! ## 7. (g) Insurers' solvency behind the veil -/

/-- **(g) Without a capital requirement the owners gamble (I1, `Finance.hazard`).** -/
theorem insurer_gambles {l : C.Law} {s : C.State} {owner : W.Being} {safe risky : C.Action} {θ Rh Rs k μ : ℝ}
    (h : Finance.Incentive C l s owner safe risky θ Rh Rs k μ) (ho : W.actor owner) (hs : C.selfish s owner)
    (hθ : θ < 1) (hk : k < Finance.kStar θ Rh Rs) : C.act l s owner ≠ safe :=
  Finance.hazard h ho hs hθ hk

/-- **(g) A requirement above `k*` restores the safe course (I1, `Finance.capital_deters`)**, for owners who are good;
a bad owner needs the margin of `Finance.bad_deterred_iff`. -/
theorem insurer_capital_deters {l : C.Law} {s : C.State} {owner : W.Being} {safe risky : C.Action}
    {θ Rh Rs k μ : ℝ} (h : Finance.Incentive C l s owner safe risky θ Rh Rs k μ) (ho : W.actor owner)
    (hs : C.selfish s owner) (hgood : ¬ C.bad s owner) (hθ : θ < 1) (hk : Finance.kStar θ Rh Rs < k) :
    C.act l s owner ≠ risky :=
  Finance.capital_deters h ho hs hgood hθ hk

/-- **(g) The veil rejects the law without a requirement, given transfers (every chooser).** Under `lK` (a requirement
that keeps the owners on the safe course) the group of owners and policyholders gets a sure total `τ`; under `lN` the
owners gamble and the group's mean total is lower (the excess risk loses mean). Where premiums and the terms of cover
can move value within the group (`Contract.not_justified_of_sure`), `lN` is not justified. -/
theorem noRequirement_not_justified {G : Finset W.Being} {lN lK : C.Law} {τ : ℝ} (hT : Transfers C G)
    (hf : lK ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lK s b)
    (hsure : ∀ s, total C G lK s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * τ) :
    ¬ C.Justified lN :=
  Contract.not_justified_of_sure (hT lK hf) hout hsure hmean

/-- **(g) A guarantee fund at a fair levy is insurance of the insurer's failure** (every chooser weakly, the cautious
strictly): an `Contract.Cut` for the policyholders. -/
theorem fund_superior {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ} (h : Contract.Cut C D lN lF t)
    {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State} (hs₀ : C.welfare lN s₀ b₀ < t b₀) : C.Superior lF lN :=
  h.superior hb₀ hs₀

end Veil

/-! ## 8. Models: every axiom of `Lex.Axioms` holds, and G3

Three beings, one of each kind that makes the contract: an individual (`0`, in a body), an AI (`1`, in a robot) and a
merged being (`2`, in cyberspace); three equally likely states, the being of the same index bad in each (G1, G2, G3).
Wealth `10`, a loss `9`. -/

namespace Models

open Classical

/-! The models' world and builder are `Lex.Worlds.Kinds` (one set of model builders):
an individual in a body, an AI in a robot and a merged being in cyberspace, three
equally likely states with one bad actor each. The names below are deprecated aliases of it, kept at the end of this
namespace. -/

open Worlds.Kinds (B kindK substrateK worldK pos_sub_neg mk mk_badMinority upto_univ mk_value)

/-! ### Model M1: the four laws of the market with hidden types

Being `0` is a high risk (a loss in states `0` and `1`, chance `2/3`); beings `1` and `2` are low risks (a loss in the
state of their own index, chance `1/3`). The risk type is a trait a test reveals; it has nothing to do with kind. -/

/-- The laws of model M1. -/
inductive L1
  /-- The mandatory basic policy at the community rate `4` (the pooled fair premium): everyone gets `6`. -/
  | mand
  /-- Premiums rated on the test-revealed type (`6` and `3`), full cover. -/
  | rated
  /-- The separating menu: the high risk fully insured at `6`; the low risks covered `3` of the loss at `1`. -/
  | sep
  /-- Community rating without a mandate, unravelled: the high risk insured at `6`, the low risks uninsured. -/
  | vol

/-- Welfare in model M1. -/
noncomputable def w1 : L1 → Fin 3 → B → ℝ
  | .mand, _, _ => 6
  | .rated, _, b => if b = 0 then 4 else 7
  | .sep, s, b => if b = 0 then 4 else if s = b then 3 else 9
  | .vol, s, b => if b = 0 then 4 else if s = b then 1 else 10

/-- **Model M1.** -/
noncomputable abbrev c1 : Contract worldK := mk L1 Set.univ w1

/-- What each type gets when fully insured at its own fair price in model M1: `4` for the high risk, `7` for the low
risks. -/
def v1 (b : B) : ℝ := if b = 0 then 4 else 7

/-- **Premise `Pool` is consistent: the mandate pools the rated law.** -/
theorem m1_pool_rated : Pool c1 Finset.univ .rated .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .rated s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

/-- **The mandate pools the separating menu.** -/
theorem m1_pool_sep : Pool c1 Finset.univ .sep .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .sep s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

/-- **The mandate pools the unravelled voluntary market.** -/
theorem m1_pool_vol : Pool c1 Finset.univ .vol .mand 6 where
  sure _ _ _ := rfl
  mean := by
    show ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w1 .vol s b - 6) ≤ 0
    norm_num [Fin.sum_univ_three, w1]
  others _ b hb := absurd (Finset.mem_univ b) hb

/-- **Premise `Fair` is consistent: the rated law insures each type at its own fair price, against separation.** -/
theorem m1_fair_sep : Fair c1 Finset.univ .sep .rated v1 where
  sure _ _ _ := rfl
  mean b _ := by
    show ∑ s : Fin 3, (1 : ℝ) * w1 .sep s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * v1 b
    fin_cases b <;> norm_num [Fin.sum_univ_three, w1, v1]
  others _ b hb := absurd (Finset.mem_univ b) hb

/-- **The rated law against the unravelled market.** -/
theorem m1_fair_vol : Fair c1 Finset.univ .vol .rated v1 where
  sure _ _ _ := rfl
  mean b _ := by
    show ∑ s : Fin 3, (1 : ℝ) * w1 .vol s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * v1 b
    fin_cases b <;> norm_num [Fin.sum_univ_three, w1, v1]
  others _ b hb := absurd (Finset.mem_univ b) hb

/-- **The mandate stands under the rule against hard paternalism in model M1.** Freeing the low risk `1` to stay out, with the outcome of the
unravelled market, leaves the high risk `0` below the pooled level `6`: whoever is judged competent, the cautious
chooser strictly prefers the mandate (`mandate_stands`). -/
theorem m1_mandate_stands (compt : c1.State → worldK.Being → Prop) :
    ¬ c1.PrefersP (c1.judged compt .mand .vol 1) (c1.welfare .mand) :=
  mandate_stands (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by decide, by show w1 .vol 0 0 < 6; norm_num [w1]⟩

/-- **Model M1's verdicts.** The mandatory community-rated basic policy is justified; risk rating on the test result,
the separating menu and the unravelled voluntary market are not; being by being, risk rating with disclosure beats
both separation and the unravelled market; G3 holds. -/
theorem m1_results : c1.Justified .mand ∧ ¬ c1.Justified .rated ∧ ¬ c1.Justified .sep ∧ ¬ c1.Justified .vol ∧
    c1.Superior .rated .sep ∧ c1.Superior .rated .vol ∧ BadMinority c1 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, ?_, ?_, ?_, ?_, mk_badMinority⟩
  · cases l' with
    | mand => exact Contract.superior_irrefl _
    | rated =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .rated 0 0 < 6; norm_num [w1]⟩
    | sep =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .sep 0 0 < 6; norm_num [w1]⟩
    | vol =>
      exact not_superior_of_floor (t := 6) (fun _ _ => le_rfl) ⟨0, 0, by show w1 .vol 0 0 < 6; norm_num [w1]⟩
  · exact m1_pool_rated.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .rated 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_pool_sep.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .sep 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_pool_vol.not_justified (Finset.mem_univ 0) (s₀ := 0)
      (by show w1 .vol 0 0 < 6; norm_num [w1]) (Set.mem_univ _)
  · exact m1_fair_sep.superior (Finset.mem_univ 1) (s₀ := 1)
      (by show w1 .sep 1 1 < v1 1; norm_num [w1, v1])
  · exact m1_fair_vol.superior (Finset.mem_univ 1) (s₀ := 1)
      (by show w1 .vol 1 1 < v1 1; norm_num [w1, v1])

/-! ### Model M2: rating by kind without cost information

Every being has the same loss chance `1/3` (a loss in the state of its own index), so kind carries no cost information;
the fair premium is `3` for each. -/

/-- The laws of model M2. -/
inductive L2
  /-- Kind-blind: every being pays `3`. -/
  | blind
  /-- Rated by kind: the AI pays `5`, the individual and the merged being `2` each (the same total). -/
  | byKind

/-- The premium by kind in model M2. -/
def ρ2 (k : Kind) : ℝ := if k = .ai then 5 else 2

/-- Welfare in model M2. -/
noncomputable def w2 : L2 → Fin 3 → B → ℝ
  | .blind, _, _ => 7
  | .byKind, _, b => 10 - ρ2 (kindK b)

/-- **Model M2.** -/
noncomputable abbrev c2 : Contract worldK := mk L2 Set.univ w2

/-- **Model M2's verdicts.** The rating by kind is rejected (through `kindRating_not_justified`), the kind-blind law
is justified, and G3 holds. -/
theorem m2_results : c2.Superior .blind .byKind ∧ ¬ c2.Justified .byKind ∧ c2.Justified .blind ∧
    BadMinority c2 := by
  have h := kindRating_not_justified (C := c2) (G := Finset.univ) (lT := .byKind) (lB := .blind) (a := 10) (q := 3)
    ρ2 (fun _ _ _ => rfl) (fun _ _ _ => by show (7 : ℝ) = 10 - 3; norm_num)
    (by show ∑ _b : B, (1 : ℝ) * 3 ≤ ∑ b : B, (1 : ℝ) * ρ2 (kindK b)
        norm_num [Fin.sum_univ_three, ρ2, kindK])
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Finset.mem_univ 1)
    (by show (3 : ℝ) < ρ2 (kindK 1); norm_num [ρ2, kindK]) (Set.mem_univ _)
  refine ⟨h.1, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | blind => exact Contract.superior_irrefl _
  | byKind =>
    exact not_superior_of_floor (t := 7) (fun _ _ => le_rfl)
      ⟨0, 1, by show 10 - ρ2 (kindK 1) < 7; norm_num [ρ2, kindK]⟩

/-! ### Model M3: the pool's mean condition is needed -/

/-- The laws of model M3. -/
inductive L3
  /-- Premiums rated on type, as in model M1. -/
  | rated
  /-- A mandatory pool loaded above the fair premium: everyone gets `11/2`. -/
  | loaded

/-- Welfare in model M3. -/
noncomputable def w3 : L3 → Fin 3 → B → ℝ
  | .rated, _, b => if b = 0 then 4 else 7
  | .loaded, _, _ => 11 / 2

/-- **Model M3.** -/
noncomputable abbrev c3 : Contract worldK := mk L3 Set.univ w3

/-- **The pool's mean condition is needed.** With the pool loaded above the mean of the rated law, `Pool` fails, and
both laws are justified: the utilitarian prefers the rated law, the cautious chooser the pool. G3 holds. -/
theorem m3_results : ¬ Pool c3 Finset.univ .rated .loaded (11 / 2) ∧ c3.Justified .rated ∧ c3.Justified .loaded ∧
    BadMinority c3 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have h1 := h.mean
    change ∑ b : B, ∑ s : Fin 3, (1 : ℝ) * 1 * (w3 .rated s b - 11 / 2) ≤ 0 at h1
    norm_num [Fin.sum_univ_three, w3] at h1
  · cases l' with
    | rated => exact Contract.superior_irrefl _
    | loaded =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w3])
  · cases l' with
    | rated =>
      exact not_superior_of_floor (t := 11 / 2) (fun _ _ => le_rfl)
        ⟨0, 0, by show w3 .rated 0 0 < 11 / 2; norm_num [w3]⟩
    | loaded => exact Contract.superior_irrefl _

/-! ### Model M6: the fair price is needed for `Fair` -/

/-- The laws of model M6. -/
inductive L6
  /-- The separating menu of model M1. -/
  | sep
  /-- Full cover for every type, the low risks' premium loaded above their fair price: they get `13/2`. -/
  | loaded

/-- Welfare in model M6. -/
noncomputable def w6 : L6 → Fin 3 → B → ℝ
  | .sep, s, b => if b = 0 then 4 else if s = b then 3 else 9
  | .loaded, _, b => if b = 0 then 4 else 13 / 2

/-- **Model M6.** -/
noncomputable abbrev c6 : Contract worldK := mk L6 Set.univ w6

/-- What each type gets under the loaded law of model M6. -/
noncomputable def v6 (b : B) : ℝ := if b = 0 then 4 else 13 / 2

/-- **`Fair`'s fair-price condition is needed.** With the low risks' full cover loaded above their fair price, `Fair`
fails, and both laws are justified: the utilitarian prefers partial cover at the fair price, the cautious chooser
full cover at the loaded one. G3 holds. -/
theorem m6_results : ¬ Fair c6 Finset.univ .sep .loaded v6 ∧ c6.Justified .sep ∧ c6.Justified .loaded ∧
    BadMinority c6 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have h1 := h.mean 1 (Finset.mem_univ _)
    change ∑ s : Fin 3, (1 : ℝ) * w6 .sep s 1 ≤ (∑ _s : Fin 3, (1 : ℝ)) * v6 1 at h1
    norm_num [Fin.sum_univ_three, w6, v6] at h1
  · cases l' with
    | sep => exact Contract.superior_irrefl _
    | loaded =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w6])
  · cases l' with
    | sep =>
      refine not_superior_of_floor (t := 4) (fun s b => ?_) ⟨1, 1, by show w6 .sep 1 1 < 4; norm_num [w6]⟩
      show (4 : ℝ) ≤ w6 .loaded s b
      simp only [w6]
      split_ifs <;> norm_num
    | loaded => exact Contract.superior_irrefl _

/-! ### Model M4: moral hazard and deductibles

Wealth `10`, loss `9`; the loss chance is `2/3` without care and `1/3` with it (a loss in the state of the being's
own index). In M4a care costs `1/2` and the deductible is `3`; in M4b care costs `1` and the deductible `6`. -/

/-- The laws of model M4. -/
inductive L4
  /-- Full cover at a flat premium: no care, premium `6`. -/
  | flat
  /-- Care observable and contracted: full cover, premium `3`, care taken. -/
  | rated
  /-- Care unobservable: a deductible that induces care, at the fair premium for the cover left. -/
  | ded

/-- Welfare in model M4a: care costs `1/2`, the deductible is `3` (premium `2`). -/
noncomputable def w4a : L4 → Fin 3 → B → ℝ
  | .flat, _, _ => 4
  | .rated, _, _ => 13 / 2
  | .ded, s, b => if s = b then 9 / 2 else 15 / 2

/-- Welfare in model M4b: care costs `1`, the deductible is `6` (premium `1`). -/
noncomputable def w4b : L4 → Fin 3 → B → ℝ
  | .flat, _, _ => 4
  | .rated, _, _ => 6
  | .ded, s, b => if s = b then 2 else 8

/-- **Model M4a**, every law feasible. -/
noncomputable abbrev c4a : Contract worldK := mk L4 Set.univ w4a

/-- **Model M4a with care unobservable**: the rated law is not feasible. -/
noncomputable abbrev c4a' : Contract worldK := mk L4 {L4.flat, L4.ded} w4a

/-- **Model M4b with care unobservable.** -/
noncomputable abbrev c4b : Contract worldK := mk L4 {L4.flat, L4.ded} w4b

/-- **Model M4a's verdicts: the band is consistent.** The deductible `3` induces care (`1/2 < (2/3 - 1/3) · 3`) and
lies in the band (`(1 - 1/3) · 3 ≤ (2/3 - 1/3) · 9 - 1/2`). Where care is observable, full cover rated on care beats
the deductible and full cover without care; where it is not, full cover without care is not justified. G3 holds. -/
theorem m4a_results : (1 / 2 : ℝ) < (2 / 3 - 1 / 3) * 3 ∧ (1 - 1 / 3) * 3 ≤ (2 / 3 - 1 / 3) * 9 - (1 / 2 : ℝ) ∧
    c4a.Superior .rated .ded ∧ c4a.Superior .rated .flat ∧ ¬ c4a'.Justified .flat ∧ BadMinority c4a' := by
  have hfair : Fair c4a Finset.univ .ded .rated (fun _ => 13 / 2) := by
    refine ⟨fun _ _ _ => rfl, fun b _ => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩
    show ∑ s : Fin 3, (1 : ℝ) * w4a .ded s b ≤ (∑ _s : Fin 3, (1 : ℝ)) * (13 / 2)
    fin_cases b <;> norm_num [Fin.sum_univ_three, w4a]
  refine ⟨by norm_num, by norm_num, hfair.superior (Finset.mem_univ 0) (s₀ := 0)
    (by show w4a .ded 0 0 < 13 / 2; norm_num [w4a]),
    superior_of_paretoBetter ⟨fun s b => by show w4a .flat s b ≤ w4a .rated s b; norm_num [w4a],
      0, 0, by show w4a .flat 0 0 < w4a .rated 0 0; norm_num [w4a]⟩, ?_, mk_badMinority⟩
  refine flat_not_justified_of_band (C := c4a') (G := Finset.univ) (lF := L4.flat) (lD := L4.ded) (xF := 4)
    (lo := 9 / 2) (hi := 15 / 2)
    (fun _ _ _ => rfl) (fun s b _ => ?_) (by norm_num) (by norm_num)
    ⟨0, 1, Finset.mem_univ _, by show w4a .ded 0 1 = 15 / 2; norm_num [w4a]⟩
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Or.inr rfl)
  show w4a .ded s b = 9 / 2 ∨ w4a .ded s b = 15 / 2
  by_cases h : s = b
  · left
    simp [w4a, h]
  · right
    simp [w4a, h]

/-- **Model M4b's verdicts: the band is needed.** The deductible `6` induces care (`1 < (2/3 - 1/3) · 6`) but lies
outside the band (its worst outcome `2` is below full cover's `4`). Both full cover without care and the deductible are
justified: the cautious chooser keeps full cover, the utilitarian the deductible. -/
theorem m4b_results : (1 : ℝ) < (2 / 3 - 1 / 3) * 6 ∧ ¬ ((1 - 1 / 3) * 6 ≤ (2 / 3 - 1 / 3) * 9 - (1 : ℝ)) ∧
    c4b.Justified .flat ∧ c4b.Justified .ded ∧ BadMinority c4b := by
  refine ⟨by norm_num, by norm_num, ⟨Or.inl rfl, fun l' hl' => ?_⟩, ⟨Or.inr rfl, fun l' hl' => ?_⟩,
    mk_badMinority⟩
  · obtain rfl | rfl : l' = L4.flat ∨ l' = L4.ded := hl'
    · exact Contract.superior_irrefl _
    · exact not_superior_of_floor (t := 4) (fun _ _ => le_rfl)
        ⟨0, 0, by show w4b .ded 0 0 < 4; norm_num [w4b]⟩
  · obtain rfl | rfl : l' = L4.flat ∨ l' = L4.ded := hl'
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, w4b])
    · exact Contract.superior_irrefl _

/-! ### Model M5: a mandate that protects no one else

Every being has the loss chance `1/3`; insurance at the fair premium gives `7`. Under the optional law the being `1`
stays out (and gets `10` or `1`); the others are insured as before. -/

/-- The laws of model M5. -/
inductive L5
  /-- Everyone must insure, at the fair premium. -/
  | mandSelf
  /-- The being `1` may stay out, and does. -/
  | optional

/-- Welfare in model M5. -/
noncomputable def w5 : L5 → Fin 3 → B → ℝ
  | .mandSelf, _, _ => 7
  | .optional, s, b => if b = 1 then (if s = 1 then 1 else 10) else 7

/-- **Model M5.** -/
noncomputable abbrev c5 : Contract worldK := mk L5 Set.univ w5

/-- **The premise of `mandate_stands` is needed.** In model M5, freeing the being `1` changes no one else's welfare,
so, with `1` able to judge its own good, every chooser weakly prefers the lift as the rule against hard paternalism judges it: the mandate to
insure oneself is hard paternalism there, although the veil alone would prefer it (`Fair`: being `1` insured at its
fair price). G3 holds. -/
theorem m5_results : c5.PrefersP (c5.judged (fun _ _ => True) .mandSelf .optional 1) (c5.welfare .mandSelf) ∧
    c5.Superior .mandSelf .optional ∧ BadMinority c5 := by
  have hfair : Fair c5 {1} .optional .mandSelf (fun _ => 7) := by
    refine ⟨fun _ _ _ => rfl, fun b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show ∑ s : Fin 3, (1 : ℝ) * w5 .optional s 1 ≤ (∑ _s : Fin 3, (1 : ℝ)) * 7
      norm_num [Fin.sum_univ_three, w5]
    · rw [Finset.mem_singleton] at hb
      show w5 .mandSelf s b = w5 .optional s b
      simp [w5, hb]
  refine ⟨selfMandate_fails (fun _ => trivial) (fun s c hc => ?_),
    hfair.superior (Finset.mem_singleton_self 1) (s₀ := 1) (by show w5 .optional 1 1 < 7; norm_num [w5]),
    mk_badMinority⟩
  show w5 .optional s c = w5 .mandSelf s c
  simp [w5, hc]

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias B := Worlds.Kinds.B
@[deprecated (since := "2026-12-11")] alias kindK := Worlds.Kinds.kindK
@[deprecated (since := "2026-12-11")] alias substrateK := Worlds.Kinds.substrateK
@[deprecated (since := "2026-12-11")] alias worldK := Worlds.Kinds.worldK
@[deprecated (since := "2026-12-11")] alias pos_sub_neg := Worlds.Kinds.pos_sub_neg
@[deprecated (since := "2026-12-11")] alias mk := Worlds.Kinds.mk
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.Kinds.mk_badMinority
@[deprecated (since := "2026-12-11")] alias upto_univ := Worlds.Kinds.upto_univ
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.Kinds.mk_value

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias gsum_eq := Contract.gsum_eq
@[deprecated (since := "2026-12-11")] alias gsum_le_of_sure := Contract.gsum_le_of_sure
@[deprecated (since := "2026-12-11")] alias Pool := Contract.Pool
@[deprecated (since := "2026-12-11")] alias Pool.gsum_le := Contract.Pool.gsum_le
@[deprecated (since := "2026-12-11")] alias Pool.prefers := Contract.Pool.prefers
@[deprecated (since := "2026-12-11")] alias Pool.superior := Contract.Pool.superior
@[deprecated (since := "2026-12-11")] alias Pool.superior_util := Contract.Pool.superior_util
@[deprecated (since := "2026-12-11")] alias Pool.gsum_id_eq := Contract.Pool.gsum_id_eq
@[deprecated (since := "2026-12-11")] alias Pool.not_justified := Contract.Pool.not_justified
@[deprecated (since := "2026-12-11")] alias Pool.of_rated := Contract.Pool.of_rated
@[deprecated (since := "2026-12-11")] alias Fair := Contract.Fair
@[deprecated (since := "2026-12-11")] alias Fair.expect_le := Contract.Fair.expect_le
@[deprecated (since := "2026-12-11")] alias Fair.prefers := Contract.Fair.prefers
@[deprecated (since := "2026-12-11")] alias Fair.superior := Contract.Fair.superior
@[deprecated (since := "2026-12-11")] alias Fair.not_justified := Contract.Fair.not_justified
@[deprecated (since := "2026-12-11")] alias hasDerivAt_line := Lex.hasDerivAt_line
@[deprecated (since := "2026-12-11")] alias eventually_lt_of_hasDerivAt_pos := Lex.eventually_lt_of_hasDerivAt_pos
@[deprecated (since := "2026-12-11")] alias eventually_gt_of_hasDerivAt_neg := Lex.eventually_gt_of_hasDerivAt_neg
@[deprecated (since := "2026-12-11")] alias mandate_stands := Contract.mandate_stands
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_floor := Contract.exAnteFreedomStrict_of_floor
@[deprecated (since := "2026-12-11")] alias selfMandate_fails := Contract.selfMandate_fails
@[deprecated (since := "2026-12-11")] alias selfMandate_breaks_rule := Contract.selfMandate_breaks_rule

end Lex.Insurance
