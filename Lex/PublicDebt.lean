/-
Lex.PublicDebt: the budget and public debt, the audit of public accounts, seigniorage, user charges, and sovereign
debt. Premise SH (`Contract.Shift`), the weight of an event (`Contract.chanceOf`) and `Contract.mass_pos` are in the
core, with deprecated aliases here.

Articles 002.60 (audit of public accounts), 002.70 (budget and public debt), 007.25 (user charges and benefit
taxes), 007.39 (public debt), 007.40 (seigniorage) and 008.26 (sovereign debt). Imports `Lex.CostBenefit` (the growth
discount and no discount by date; its model builder `econS`, now `Worlds.Gen3.econS`), `Lex.Insolvency` (the
creditors' race and the stay; with it `Lex.Finance`, money and the bound central bank), `Lex.Elections`
(referendums on the representatives' own stake; weights of events) and
`Lex.WeightedSupermajority` (entrenchment and unamendability with votes weighted by standing, Const. Art. 60).
`Lex.Tax` comes in through `Lex.CostBenefit`. `Lex.Supermajority` (its equal-weight `QuotaVote.unamendable`),
`Lex.Environment` and `Lex.LongRun` are cited, not imported: nothing of theirs is used in a proof.
Later generations sit behind the same veil at their standing, with no
discount by date (`CostBenefit.delta_single_eq`). "Every chooser" means every increasing concave valuation
(Rawls and Harsanyi at once); where a result holds for fewer, it says so.

WHAT IS DERIVED
1. **Who bears a debt** (002.70(a); clean). Without bequests, a debt raises the present generation's consumption by
   `D` and lowers the next one's by `R D` (`burden_shift`, `burden_on_later`; Diamond 1965); at the market rate it is a
   pure transfer between generations (`debt_pv_zero`). With linked generations (bequests of either sign) the dynasty's
   options do not depend on the debt (`reach_eq_line`, `ricardian`), so its choice does not either
   (`ricardian_equivalence`; Barro 1974). With bequests that cannot be negative, equivalence holds exactly where the
   bequest is operative (`ricardian_of_operative`) and fails where it is not (`ricardian_fails`; a parent that leaves
   nothing takes the whole debt: `selfish_parent`). The premise of linked generations is therefore needed.
2. **Debt for consumption behind the veil** (002.70(a), (d); 007.39; general axiom system). Premise SH (`Shift`): the
   debt gives the present generation `g` and takes the service `c` from later ones. The utilitarian's ledger is exact
   (`Shift.netGain_eq`). Where later generations are no better off than the present one and the service, at the
   chances, is at least what the debt gave (RP, `Repays`: an interest factor of at least one), the law without the
   debt is superior (`consumption_debt_superior`; every chooser weakly, the cautious chooser strictly) and the debt is
   not justified (`consumption_debt_not_justified`); without growth no consumption debt is ever superior to none
   (`consumption_debt_not_superior`). The deficit bias overshoots: beyond the debt that equalizes the generations, a
   further debt is rejected for every chooser (`overshoot_not_justified`). With growth, the veil leaves a band: a debt
   that does not overshoot is not beaten by its absence (`debt_not_rejected_of_growth`, the cautious chooser objects,
   via `CostBenefit.richer_future`), and the utilitarian rejects it at an interest factor above one
   (`util_rejects_debt`); together `growth_band`. At an interest factor below one (dynamic inefficiency, Diamond 1965)
   the utilitarian keeps the debt (`util_keeps_debt`).
3. **The golden rule** (002.70(c)). A debt-financed investment whose return to the repaying generations covers its
   service is weakly preferred by every chooser and never beaten by not investing (`golden_rule`); with a return above
   the service it is superior and not investing is not justified (`golden_rule_superior`). Paying for it by taxes on
   the present (pay-as-you-go) instead is a transfer to later generations and lies in the band of item 2.
4. **Tax smoothing** (002.70(b); Barro 1979). With a convex cost of taxation, raising the weighted mean of spending every
   year costs no more than balancing every year (`smoothing_le`, Jensen); the cycle's deficits and surpluses balance in
   present value (`cycle_balances`); for a quadratic cost (the shape of `Tax.effort_dwl`) the saving is exactly half
   the weighted variance of spending (`smoothing_gain_quadratic`), positive wherever spending varies
   (`smoothing_gain_pos`), and zero for a linear cost (`linear_cost_no_gain`: convexity is needed). In the axioms
   (premise TS, `Smoothing`): every chooser prefers smoothing (`Smoothing.prefers`) and, with a strict gap, the annually
   balanced budget is not justified (`Smoothing.superior`).
5. **The debt brake, entrenched for the side that bears the harm** (002.70(d)). A measure every voter favours passes
   under every quota up to unanimity (`all_for_passes`), and every self-interested living voter favours a debt whose
   service falls on later generations (`selfish_votes_for_debt`, I1): no supermajority of the living, and no
   referendum among them (the referendum's cure works only where the voters do not share the stake), protects later generations.
   Where the repeal's harm to them at their standing exceeds the most it can give the voters, every justified quota
   law never passes it (`brake_unamendable`, from `WeightedSupermajority.WVote.unamendable`; consistent:
   `Models.brake_model`). A veto for the trustees of later generations confined to breaches of the floor vetoes only
   laws the cascade's floor step excludes (`floor_breach_not_in_cascade`).
6. **The audit office** (002.60). Premise AU (`Audit`). An independent audit whose sure cost is at most the expected
   misuse it deters is preferred by every chooser (`Audit.prefers`: a sure cost no larger than an expected loss is
   insurance), and superior with the law without it not justified where it costs less (`Audit.superior`); the
   utilitarian rejects it where it costs more (`Audit.not_superior_of_costly`). Under G misuse happens at least where
   the official is bad (`chanceOf_mis_ge_pBad`). An audit the audited can remove is removed when it would report
   (`selfish_removes`, I1), deters nothing, and is not justified (`dependent_audit_not_justified`): removal for cause
   only (Const. Art. 100) is what gives it value.
7. **Seigniorage** (007.40; 002.70(e)). Inflation is a tax on money holdings (`inflation_tax`). With quadratic costs
   the least costly mix of the inflation tax and another tax is Ramsey's (`ramsey_split`, `ramsey_raises`): inflation is
   the lower rate exactly where money is the smaller or costlier base, and zero beside a costless tax
   (`inflation_below_other`; the Friedman rule's direction). Inflation above the revenue peak is dominated
   (`inflation_laffer`; C-131). An office that keeps seigniorage inflates and a bound one does better
   (`seigniorage_bias`, from `Finance.discretion_best`, `Finance.commitment_better`; in the axioms
   `Finance.Monetary.superior`, M-28).
8. **User charges, Lindahl, earmarking** (007.25). A charge equal to marginal cost is the efficient price
   (`charge_at_cost_best`); free provision wastes where some user values the service below its cost (`free_wastes`),
   and given transfers it is not justified (`Models.charge_model`). Lindahl taxes cover the cost and give the efficient
   level under true reports (`lindahl_budget`, `lindahl_efficient`) but reward understating (`lindahl_understate`,
   `lindahl_not_ic`): hence compulsory finance (M-21). Earmarking loses exactly `(e - y*)²` against a general fund
   (`earmark_loss`), nothing for a benefit tax whose yield is the efficient spending; Buchanan's (1963) case for it,
   with diversion by a bad legislature at chance `β`, holds exactly when `V - Ve < β V` (`buchanan_iff`).
9. **Sovereign debt** (008.26). Holdouts: whenever an exchange succeeds without it, a creditor gains by holding out
   (`holdout_gain`), and paying holdouts in full overstrains the debtor (`holdouts_cost_more`); under a collective
   action clause voting for the exchange is weakly dominant (`cac_accept_dominant`) and, all voting for it, everyone
   gets `α` (`cac_all_accept`). In the axioms (premise RS, `Restructure`) the clause (or a statutory procedure) is
   superior and its absence not justified (`cac_superior`); the procedure's stay is required where creditors race
   for the sovereign's assets (`sovereign_stay`, from `Insolvency.Race.not_justified`; Krueger 2002). Reputation alone
   cannot sustain lending over a finite horizon (`no_lending_finite`; the backward-induction core of Bulow and Rogoff
   1989, whose infinite-horizon theorem is cited, not proved). Sanctions for default fall on the responsible beings,
   not the polity (`targeted_sanction_superior`). Odious debt, by the least-cost avoider: enforcement against a
   population that got nothing, where the lender could have known at a cost below the harm, is not justified
   (`odious_debt_not_enforced`, premise SH read for enforcement), and under the rule a lender that can tell refuses
   the loan (`selfish_lender_refuses`, I1).

PREMISES (hypotheses and premise structures; no new axiom)
- SH `Shift` (a shift of welfare from `F` to `P`); RP `Repays` (an interest factor of at least one at equal standing);
  the no-growth separation (`hP`, `hF` hypotheses). Consistent: `Models.cd_model`. Needed: no growth
  (`Models.growth_model`: both laws justified), RP (`Models.inefficient_model`: both laws justified).
- GR `Invest`. Consistent: `Models.golden_model`.
- TS `Smoothing` with a convex cost. Consistent: `Models.smoothing_model`. Convexity needed: `linear_cost_no_gain`.
- Linked generations (bequests of either sign, or operative ones): needed, `ricardian_fails`, `selfish_parent`.
- AU `Audit`. Consistent: `Models.audit_model`. The cost condition needed: `Models.audit_cost_needed`. Independence
  needed: law 2 of `Models.audit_model`.
- RS `Restructure`. Consistent: `Models.cac_model`.
- The odious-debt reading of SH. Consistent: `Models.odious_model`. Separation needed: `Models.odious_separation_needed`.
- Targeted sanctions (hypotheses). Consistent: `Models.sanction_model`.
- Transfers (core) for free provision: `Models.charge_model`.
- The entrenchment premise of `brake_unamendable` (WV with `b W < m F₁`): consistent, `Models.brake_model`.
- G3 holds in every model (`Worlds.Gen3.econS_badMinority`, `Insolvency.Models.mk3u_badMinority`).

NOT DERIVABLE, AND THE RANK PROPOSED (all below the veil; no rule above it)
1. How much to borrow from a richer future for present consumption: the veil leaves the band of `growth_band`.
   DEFAULT: no structural deficit for consumption (the utilitarian's end where the interest factor exceeds one);
   departure within the band only by the entrenched procedure; never beyond the equalizing debt (derived).
2. Pay-as-you-use (debt) against pay-as-you-go (taxes) for investment: in the band. DEFAULT: debt for investment whose
   return accrues to the repaying generations (the golden rule).
3. Where the interest factor is below one (dynamic inefficiency), consumption debt is not rejected (`Models.inefficient_model`):
   a fact to be certified by the independent fiscal office before any such debt.
4. The audit's scope where its cost lies between the cautious chooser's and the utilitarian's thresholds: the expected
   cost test (the capture test) as tie-break.
5. Earmarking beyond benefit taxes: Buchanan's condition is a fact about diversion; DEFAULT no earmarking but for
   benefit taxes, diversion being checked by the audit office.
6. Bulow–Rogoff's infinite-horizon theorem: cited, not proved.

CHOICES MADE
1. The debt brake: structural deficits only for investment whose return to the repaying generations covers its
   service; cyclical deficits allowed; no structural deficit for consumption by DEFAULT.
2. The brake's core is unamendable by the living; its parameters change only with the concurrence of the trustees for
   later generations (a veto confined to breaches of the floor); no referendum substitutes for it.
3. An independent fiscal office (removal for cause only) certifies the cycle, the investment returns and the
   generational ledger; every budget states its debt's burden on later generations, undiscounted.
4. An independent audit office, removal for cause only, reporting to the legislature and the public.
5. Seigniorage to general revenue; the central bank bound to price stability (M-28); no monetary financing of deficits
   by DEFAULT; never inflation above the revenue peak.
6. User charges at marginal cost where users are identifiable and exclusion cheap; earmarking only for benefit taxes.
7. Collective action clauses with aggregation in every sovereign bond, and a statutory procedure with a stay at the
   level reaching every creditor; sanctions for default only on the responsible beings.
8. Odious debt unenforceable against a polity's beings where the contracting government was not checked, the
   proceeds did not benefit them, and the lender could have known at a cost below the harm; the lender bears the
   burden of showing it checked.
-/
import Lex.CostBenefit
import Lex.Insolvency
import Lex.Elections
import Lex.WeightedSupermajority

open Finset Filter

namespace Lex.PublicDebt

open Contract

/-! ## 1. Who bears a debt (002.70(a)): overlapping generations (Diamond 1965) and Ricardian equivalence (Barro 1974)

A clean model of one dynasty over two generations: a parent (the present generation) and its heir (the next). A
public debt `D` gives the present generation `D` now; the next generation services it, `R D`, where `R` is the
interest factor. The parent may leave a bequest `b`, which reaches the heir as `R b`. -/

section Burden

/-- The present generation's consumption: its endowment `y0`, plus what the debt `D` gives it now, less the bequest
`b` it leaves. -/
def cNow (y0 D b : ℝ) : ℝ := y0 + D - b

/-- The next generation's consumption: its endowment `y1`, plus the bequest with interest, less the service of the
debt, `R D`. -/
def cNext (y1 R D b : ℝ) : ℝ := y1 + R * b - R * D

/-- **Debt moves consumption across generations** (Diamond 1965). Without a bequest the present generation consumes
its endowment plus the debt, and the next generation its endowment less the debt's service. -/
theorem burden_shift (y0 y1 R D : ℝ) : cNow y0 D 0 = y0 + D ∧ cNext y1 R D 0 = y1 - R * D := by
  unfold cNow cNext
  constructor <;> ring

/-- **The burden falls on the later generation** (Diamond 1965). With a positive interest factor and no bequest, a
positive debt raises the present generation's consumption and lowers the next generation's. -/
theorem burden_on_later {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    cNow y0 0 0 < cNow y0 D 0 ∧ cNext y1 R D 0 < cNext y1 R 0 0 := by
  unfold cNow cNext
  constructor <;> nlinarith

/-- **A debt is a transfer between generations, at the market rate.** Whatever the bequest, what the debt gives the
present generation and what it takes from the next, discounted at the interest factor, add up to zero. -/
theorem debt_pv_zero {R : ℝ} (hR : R ≠ 0) (y0 y1 D b : ℝ) :
    (cNow y0 D b - cNow y0 0 b) + (cNext y1 R D b - cNext y1 R 0 b) / R = 0 := by
  unfold cNow cNext
  field_simp
  ring

/-- The pairs of consumption (now, next) the dynasty can reach under the debt `D` by choosing a bequest of any sign
(a negative bequest is a transfer from the heir: the generations are linked both ways). -/
def reach (y0 y1 R D : ℝ) : Set (ℝ × ℝ) := {p | ∃ b, p = (cNow y0 D b, cNext y1 R D b)}

/-- The dynasty's budget line: `R` times consumption now plus consumption next equals `R y0 + y1`. -/
def line (y0 y1 R : ℝ) : Set (ℝ × ℝ) := {p | R * p.1 + p.2 = R * y0 + y1}

/-- **The linked dynasty's options do not depend on the debt.** With bequests of either sign, the dynasty can reach
exactly its budget line, whatever the debt. -/
theorem reach_eq_line (y0 y1 R D : ℝ) : reach y0 y1 R D = line y0 y1 R := by
  ext ⟨x, z⟩
  simp only [reach, line, Set.mem_ofPred_eq, Prod.mk.injEq, cNow, cNext]
  constructor
  · rintro ⟨b, rfl, rfl⟩
    ring
  · intro h
    exact ⟨y0 + D - x, by ring, by linear_combination h⟩

/-- **Ricardian equivalence** (Barro 1974): with linked generations the dynasty's options are the same under every
debt. -/
theorem ricardian (y0 y1 R D D' : ℝ) : reach y0 y1 R D = reach y0 y1 R D' := by
  rw [reach_eq_line, reach_eq_line]

/-- `p` is a best point of the set `S` for the preference `U`. -/
def IsBest (U : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := p ∈ S ∧ ∀ q ∈ S, U q ≤ U p

/-- **Ricardian equivalence, for any preference** (Barro 1974). With linked generations, a consumption plan is best
for the dynasty under one debt exactly when it is best under any other: the debt changes nothing. -/
theorem ricardian_equivalence (U : ℝ × ℝ → ℝ) (y0 y1 R D D' : ℝ) (p : ℝ × ℝ) :
    IsBest U (reach y0 y1 R D) p ↔ IsBest U (reach y0 y1 R D') p := by
  rw [ricardian y0 y1 R D D']

/-- The pairs the dynasty can reach when a bequest cannot be negative: a parent cannot take from its heir. -/
def reachNN (y0 y1 R D : ℝ) : Set (ℝ × ℝ) := {p | ∃ b, 0 ≤ b ∧ p = (cNow y0 D b, cNext y1 R D b)}

/-- With nonnegative bequests the dynasty reaches the part of its budget line where the heir consumes at least its
endowment less the debt's service. -/
theorem reachNN_eq {y0 y1 R : ℝ} (hR : 0 < R) (D : ℝ) :
    reachNN y0 y1 R D = {p | p ∈ line y0 y1 R ∧ y1 - R * D ≤ p.2} := by
  ext ⟨x, z⟩
  simp only [reachNN, line, Set.mem_ofPred_eq, Prod.mk.injEq, cNow, cNext]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩
    exact ⟨by ring, by nlinarith [mul_nonneg hR.le hb]⟩
  · rintro ⟨h, hz⟩
    refine ⟨y0 + D - x, ?_, by ring, by linear_combination h⟩
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hR hneg]

/-- A larger debt widens the options of a dynasty whose bequests cannot be negative. -/
theorem reachNN_mono {y0 y1 R D D' : ℝ} (hR : 0 < R) (h : D ≤ D') : reachNN y0 y1 R D ⊆ reachNN y0 y1 R D' := by
  rw [reachNN_eq hR, reachNN_eq hR]
  rintro p ⟨hp, hz⟩
  exact ⟨hp, by nlinarith⟩

/-- **Ricardian equivalence holds where the bequest is operative** (Barro 1974). If the dynasty's best plan on its
whole budget line leaves the heir at least its endowment (the parent would leave a nonnegative bequest without any
debt), that plan stays best under every debt `D ≥ 0`, though bequests cannot be negative: the parent raises its
bequest by the debt and the heir pays the service out of it. -/
theorem ricardian_of_operative {U : ℝ × ℝ → ℝ} {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) {p : ℝ × ℝ}
    (hbest : IsBest U (line y0 y1 R) p) (hop : y1 ≤ p.2) : IsBest U (reachNN y0 y1 R D) p := by
  rw [reachNN_eq hR]
  exact ⟨⟨hbest.1, by nlinarith [mul_nonneg hR.le hD]⟩, fun q hq => hbest.2 q hq.1⟩

/-- **Ricardian equivalence fails where the bequest is not operative.** Under a positive debt the dynasty can reach a
plan (the parent consumes the debt, the heir services it) that it could not reach without the debt. -/
theorem ricardian_fails {y0 y1 R D : ℝ} (hR : 0 < R) (hD : 0 < D) :
    (y0 + D, y1 - R * D) ∈ reachNN y0 y1 R D ∧ (y0 + D, y1 - R * D) ∉ reachNN y0 y1 R 0 := by
  rw [reachNN_eq hR, reachNN_eq hR]
  refine ⟨⟨show R * (y0 + D) + (y1 - R * D) = R * y0 + y1 by ring, le_rfl⟩, fun h => ?_⟩
  have h2 : y1 - R * 0 ≤ y1 - R * D := h.2
  nlinarith [mul_pos hR hD]

/-- **A parent who leaves nothing by choice takes the whole debt** (Diamond 1965). For a parent who values only its
own consumption, the best plan under the debt `D ≥ 0` is to consume `y0 + D` and leave the heir `y1 - R D`: the debt
raises the present generation's consumption by `D` and lowers the next generation's by `R D`. -/
theorem selfish_parent {y0 y1 R D : ℝ} (hR : 0 < R) :
    IsBest Prod.fst (reachNN y0 y1 R D) (y0 + D, y1 - R * D) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [reachNN_eq hR]
    exact ⟨show R * (y0 + D) + (y1 - R * D) = R * y0 + y1 by ring, le_rfl⟩
  · obtain ⟨b, hb, rfl⟩ := hq
    show cNow y0 D b ≤ y0 + D
    unfold cNow
    linarith

end Burden

/-! ## 2. Debt for consumption behind the veil (002.70(a), (d); 007.39)

In the general axiom system. A debt-financed transfer moves welfare from the beings who service the debt (later
generations) to the beings it is spent on (the present one). Later generations sit behind the same veil, at their
standing, with no discount by date (`CostBenefit.delta_single_eq`). -/

section ConsumptionDebt

open Classical

variable {W : World} {C : Contract W}

/- Premise SH (a shift of welfare, `Shift`) moved to the core: `Contract.Shift`, with its ledger
`Contract.Shift.netGain_eq` and its two separations `Contract.Shift.regressive`, `Contract.Shift.regressive_back`. -/

/-- **Premise RP (repayment with interest).** What the shift takes from `F`, at the beings' chances behind the veil,
is at least what it gives `P`: an interest factor of at least one, with beings of equal standing. -/
def Repays (C : Contract W) (P F : Finset W.Being) (g c : ℝ) : Prop :=
  (∑ b ∈ P, C.chance b) * g ≤ (∑ b ∈ F, C.chance b) * c

variable {P F : Finset W.Being} {l0 lD : C.Law} {g c : ℝ}

/-- **(a) Debt for consumption is rejected where later generations are no better off** (002.70(a), (d); every chooser
weakly, the cautious chooser `min (·, m)` strictly). If the debt is spent on the present generation and serviced by
later ones with an interest factor of at least one (RP), and without it the later generations would be no better off
than the present one (no growth: SH regressive at some level `m`), then the law without the debt is superior to the
law with it. Later generations count behind the veil at their standing, undiscounted. -/
theorem consumption_debt_superior [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m)
    (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) : C.Superior l0 lD := by
  refine (superior_iff_of_regressive (h.regressive hP hF) ?_).2 ?_
  · obtain ⟨b, hb⟩ := hFne
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, b, by rw [h.later s b hb]; linarith⟩
  · filter_upwards [h.netGain_eq] with T hT
    rw [hT]
    exact mul_nonpos_of_nonneg_of_nonpos mass_pos.le (by unfold Repays at hrep; linarith)

/-- **(a) The same, as a rejection**: where the law without the debt is feasible, the law with it is not justified. -/
theorem consumption_debt_not_justified [Nonempty C.State] (h : Shift C P F l0 lD g c) (hl0 : l0 ∈ C.feasible)
    {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m)
    (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) : ¬ C.Justified lD :=
  not_justified_of_superior hl0 (consumption_debt_superior h hP hF hrep hc hFne)

/-- **(d) The deficit bias overshoots, and the overshoot is rejected** (every chooser). Let `lE` be a debt at which the
present generation is no worse off than the later ones (at or above a level `m`, they at or below it), and let `lX`
borrow more, spending it on the present generation and servicing it from the later ones with interest. Then `lE` is
superior to `lX`, and `lX` is not justified: a majority of the living, which gains from every further unit of debt and
pays none of its service, votes for a debt the veil rejects for every chooser. -/
theorem overshoot_not_justified [Nonempty C.State] {lE lX : C.Law} (h : Shift C P F lE lX g c)
    (hlE : lE ∈ C.feasible) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare lE s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare lE s b ≤ m) (hrep : Repays C P F g c) (hc : 0 < c) (hFne : F.Nonempty) :
    C.Superior lE lX ∧ ¬ C.Justified lX :=
  ⟨consumption_debt_superior h hP hF hrep hc hFne, consumption_debt_not_justified h hlE hP hF hrep hc hFne⟩

/-- **(a) With growth, the no-debt law does not beat a debt that does not overshoot** (the cautious chooser objects;
`CostBenefit.richer_future`). If with the debt the present generation is still no better off than the later
ones (it at or below a level `m`, they at or above it), and the debt gives the present something, the law without the
debt is not superior to the law with it: a later generation's loss is discounted only because, and only as far as,
it is better off. -/
theorem debt_not_rejected_of_growth [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m) (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) (hg : 0 < g)
    (hPne : P.Nonempty) : ¬ C.Superior l0 lD := by
  refine (CostBenefit.richer_future (h.regressive_back hP hF)).2 ?_
  obtain ⟨b, hb⟩ := hPne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact ⟨s, b, by rw [h.present s b hb]; linarith⟩

/-- **(a) The utilitarian rejects consumption debt that is serviced with positive interest** (utilitarian only). If
what the later generations service, at their chances, exceeds what the present generation got, the law with the debt is
not superior to the law without it. -/
theorem util_rejects_debt [Nonempty C.State] (h : Shift C P F l0 lD g c)
    (hrep : (∑ b ∈ P, C.chance b) * g < (∑ b ∈ F, C.chance b) * c) : ¬ C.Superior lD l0 := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [h.netGain_eq] with T hT
  have e := value_id_sub (C := C) lD l0 T
  rw [hT] at e
  have : mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) < 0 :=
    mul_neg_of_pos_of_neg mass_pos (by linarith)
  linarith

/-- **(a) The growth band** (002.70(a)). Where later generations stay better off than the present one even after
servicing the debt, and the service exceeds what the debt gave, neither law beats the other: the utilitarian rejects the
debt, the cautious chooser rejects its absence. How much to borrow from a richer future for present consumption is not
settled by the veil; it lies in the band between no such debt and the debt that equalizes the generations. -/
theorem growth_band [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m) (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) (hg : 0 < g)
    (hPne : P.Nonempty) (hrep : (∑ b ∈ P, C.chance b) * g < (∑ b ∈ F, C.chance b) * c) :
    ¬ C.Superior l0 lD ∧ ¬ C.Superior lD l0 :=
  ⟨debt_not_rejected_of_growth h hP hF hg hPne, util_rejects_debt h hrep⟩

/-- **(a) Dynamic inefficiency** (Diamond 1965; utilitarian only). Where the debt gives the present generation more,
at the chances, than the later generations service (an interest factor below one), the utilitarian strictly prefers
the debt: the law without it is not superior. -/
theorem util_keeps_debt [Nonempty C.State] (h : Shift C P F l0 lD g c)
    (hgain : (∑ b ∈ F, C.chance b) * c < (∑ b ∈ P, C.chance b) * g) : ¬ C.Superior l0 lD := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [h.netGain_eq] with T hT
  have e := value_id_sub (C := C) lD l0 T
  rw [hT] at e
  have : 0 < mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) :=
    mul_pos mass_pos (by linarith)
  linarith

/-- **(a) Without growth, no consumption debt is superior to none** (every chooser family; the cautious chooser
objects), whatever the interest factor: if without the debt the later generations are no better off than the present
one and they lose something, the debt is not superior to its absence. -/
theorem consumption_debt_not_superior [Nonempty C.State] (h : Shift C P F l0 lD g c) {m : ℝ}
    (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b) (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m) (hc : 0 < c)
    (hFne : F.Nonempty) : ¬ C.Superior lD l0 := by
  obtain ⟨b, hb⟩ := hFne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact Contract.not_superior_of_regressive (h.regressive hP hF) ⟨s, b, by rw [h.later s b hb]; linarith⟩

end ConsumptionDebt

/-! ## 3. The golden rule (002.70(c)): borrowing for investment whose return accrues to those who repay -/

section GoldenRule

variable {W : World} {C : Contract W}

/-- **Premise GR (a debt-financed investment).** Under `lI` the present generation borrows to invest and is otherwise
unaffected; each being of `F` (the generations that service the debt) receives the investment's return `ρ` and pays its
service `c`; nobody else is affected. -/
structure Invest (C : Contract W) (F : Finset W.Being) (l0 lI : C.Law) (ρ c : ℝ) : Prop where
  later : ∀ s, ∀ b ∈ F, C.welfare lI s b = C.welfare l0 s b + (ρ - c)
  rest : ∀ s b, b ∉ F → C.welfare lI s b = C.welfare l0 s b

variable {F : Finset W.Being} {l0 lI : C.Law} {ρ c : ℝ}

/-- **(c) The golden rule** (every chooser). A debt-financed investment whose return to the repaying generations covers
its service leaves no being worse off: every chooser weakly prefers it to not investing, and not investing is never
superior to it. -/
theorem golden_rule (h : Invest C F l0 lI ρ c) (hρ : c ≤ ρ) : C.Prefers lI l0 ∧ ¬ C.Superior l0 lI := by
  have hle : ∀ s b, C.welfare l0 s b ≤ C.welfare lI s b := fun s b => by
    by_cases hb : b ∈ F
    · rw [h.later s b hb]; linarith
    · rw [h.rest s b hb]
  exact ⟨prefers_of_le hle, not_superior_of_le hle⟩

/-- **(c) The golden rule, strictly** (every chooser weakly, the utilitarian strictly). Where the return exceeds the
service, the investment is superior to not investing, and not investing is not justified. -/
theorem golden_rule_superior [Nonempty C.State] (h : Invest C F l0 lI ρ c) (hρ : c < ρ) (hF : F.Nonempty)
    (hlI : lI ∈ C.feasible) : C.Superior lI l0 ∧ ¬ C.Justified l0 := by
  have hpb : C.ParetoBetter lI l0 := by
    refine ⟨fun s b => ?_, ?_⟩
    · by_cases hb : b ∈ F
      · rw [h.later s b hb]; linarith
      · rw [h.rest s b hb]
    · obtain ⟨b, hb⟩ := hF
      obtain ⟨s⟩ := ‹Nonempty C.State›
      exact ⟨s, b, by rw [h.later s b hb]; linarith⟩
  exact ⟨superior_of_paretoBetter hpb, not_justified_of_superior hlI (superior_of_paretoBetter hpb)⟩

end GoldenRule

/-! ## 4. Tax smoothing (002.70(b); Barro 1979): deficits in bad years, surpluses in good ones -/

section Smoothing

/-- **Smoothing beats balancing every year** (Barro 1979; Jensen). With a convex cost of taxation `h` and years
weighted by `w` (discount factors, adding up to one), raising every year the weighted mean `m` of spending costs no
more than raising each year's spending `g t` in that year. -/
theorem smoothing_le {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {h : ℝ → ℝ} {m : ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    h m ≤ ∑ t ∈ Y, w t * h (g t) := by
  have := hh.map_sum_le hw h1 (fun t _ => Set.mem_univ (g t))
  simp only [smul_eq_mul, hm] at this
  exact this

/-- **The cycle balances** (present value). The deficits of the bad years (`g t > m`) and the surpluses of the good
years (`g t < m`) add up to zero at the weights: the debt run up in a downturn is repaid in the upturn. -/
theorem cycle_balances {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (h1 : ∑ t ∈ Y, w t = 1)
    (hm : ∑ t ∈ Y, w t * g t = m) : ∑ t ∈ Y, w t * (g t - m) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, hm, sub_self]

/-- **The saving from smoothing, exactly, for a quadratic cost** (Barro 1979). With the cost of taxation `a x²/2`
(the shape of `Lex.Tax`'s deadweight loss, `Tax.effort_dwl`), raising the weighted mean every year saves `a/2` times
the weighted variance of spending. -/
theorem smoothing_gain_quadratic {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (a : ℝ)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) - a * m ^ 2 / 2 = a / 2 * ∑ t ∈ Y, w t * (g t - m) ^ 2 := by
  have e : ∑ t ∈ Y, w t * (g t - m) ^ 2 =
      ∑ t ∈ Y, w t * g t ^ 2 - 2 * m * ∑ t ∈ Y, w t * g t + m ^ 2 * ∑ t ∈ Y, w t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e2 : ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) = a / 2 * ∑ t ∈ Y, w t * g t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, e2, hm, h1]
  ring

/-- **The saving is positive wherever spending varies** (strictly convex quadratic cost). If `a > 0` and some year of
positive weight has spending away from the mean, smoothing saves a positive amount. -/
theorem smoothing_gain_pos {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m a : ℝ} (ha : 0 < a)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m)
    (hvar : ∃ t ∈ Y, 0 < w t ∧ g t ≠ m) :
    a * m ^ 2 / 2 < ∑ t ∈ Y, w t * (a * g t ^ 2 / 2) := by
  have e := smoothing_gain_quadratic a h1 hm
  have hpos : 0 < ∑ t ∈ Y, w t * (g t - m) ^ 2 := by
    obtain ⟨t, ht, hwt, hgt⟩ := hvar
    exact Finset.sum_pos' (fun u hu => mul_nonneg (hw u hu) (sq_nonneg _))
      ⟨t, ht, mul_pos hwt (by positivity)⟩
  nlinarith

/-- **Without convexity smoothing gains nothing** (the premise is needed). With a linear (affine) cost of taxation the
weighted cost of balancing every year equals the cost of smoothing. -/
theorem linear_cost_no_gain {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} (a b0 : ℝ)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) :
    ∑ t ∈ Y, w t * (a * g t + b0) = a * m + b0 := by
  have : ∑ t ∈ Y, w t * (a * g t + b0) = a * ∑ t ∈ Y, w t * g t + b0 * ∑ t ∈ Y, w t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [this, hm, h1, mul_one]

variable {W : World} {C : Contract W}

/-- **Premise TS (taxes over a cycle).** Each being of `G` lives through the years `Y` and bears the share `κ b ≥ 0` of
each year's cost of taxation `h`. Under the balanced law `lB` each year's spending `g t` is raised in that year; under
the smoothing law `lS` the weighted mean `m` is raised every year (the debt balancing over the cycle,
`cycle_balances`). Nobody else is affected. -/
structure Smoothing (C : Contract W) (G : Finset W.Being) (lB lS : C.Law) {ι : Type} (Y : Finset ι) (w g : ι → ℝ)
    (m : ℝ) (h : ℝ → ℝ) (κ base : W.Being → ℝ) : Prop where
  κ_nonneg : ∀ b ∈ G, 0 ≤ κ b
  balanced : ∀ s, ∀ b ∈ G, C.welfare lB s b = base b - κ b * ∑ t ∈ Y, w t * h (g t)
  smooth : ∀ s, ∀ b ∈ G, C.welfare lS s b = base b - κ b * h m
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lB s b

namespace Smoothing

variable {G : Finset W.Being} {lB lS : C.Law} {ι : Type} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} {h : ℝ → ℝ}
  {κ base : W.Being → ℝ}

/-- Under convexity no being is worse off when the budget is smoothed. -/
theorem le (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h) (hw : ∀ t ∈ Y, 0 ≤ w t)
    (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) : ∀ s b, C.welfare lB s b ≤ C.welfare lS s b := by
  intro s b
  by_cases hb : b ∈ G
  · rw [hS.balanced s b hb, hS.smooth s b hb]
    have := mul_le_mul_of_nonneg_left (smoothing_le hh hw h1 hm) (hS.κ_nonneg b hb)
    linarith
  · rw [hS.outside s b hb]

/-- **(b) Every chooser weakly prefers smoothing to an annually balanced budget** (Barro 1979; every chooser). -/
theorem prefers (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m) : C.Prefers lS lB :=
  prefers_of_le (hS.le hh hw h1 hm)

/-- **(b) Smoothing is superior, and an annually balanced budget is not justified** (every chooser weakly, the
utilitarian strictly), where the cost of taxation is strictly convex over the cycle (`h m < ∑ w h(g)`, as
`smoothing_gain_pos` gives for a quadratic cost and varying spending) and some being bears a positive share. -/
theorem superior [Nonempty C.State] (hS : Smoothing C G lB lS Y w g m h κ base) (hh : ConvexOn ℝ Set.univ h)
    (hw : ∀ t ∈ Y, 0 ≤ w t) (h1 : ∑ t ∈ Y, w t = 1) (hm : ∑ t ∈ Y, w t * g t = m)
    (hgap : h m < ∑ t ∈ Y, w t * h (g t)) (hκ : ∃ b ∈ G, 0 < κ b) (hlS : lS ∈ C.feasible) :
    C.Superior lS lB ∧ ¬ C.Justified lB := by
  obtain ⟨b, hb, hκb⟩ := hκ
  obtain ⟨s⟩ := ‹Nonempty C.State›
  have hlt : C.welfare lB s b < C.welfare lS s b := by
    rw [hS.balanced s b hb, hS.smooth s b hb]
    nlinarith [mul_lt_mul_of_pos_left hgap hκb]
  have hpb : C.ParetoBetter lS lB := ⟨hS.le hh hw h1 hm, s, b, hlt⟩
  exact ⟨superior_of_paretoBetter hpb, not_justified_of_superior hlS (superior_of_paretoBetter hpb)⟩

end Smoothing

end Smoothing

/-! ## 5. The deficit bias, and a brake entrenched for the side that bears the harm (002.70(d)) -/

section Bias

/-- **A measure every voter favours passes under every quota up to unanimity** (clean). If every voter of `V` is for
it, the count in favour is `|V|`: the measure passes under a quota `q` exactly when `q ≤ |V|`. Only a rule that never
passes it stops it. A debt whose proceeds go to the living and whose service falls on later generations is such a
measure among the living: a referendum (`Elections.referendum_on_own_stake`) cures a representative's own stake
because the voters do not share it, but on the debt every living voter shares it, so a referendum among the living is
no protection for later generations. -/
theorem all_for_passes {ι : Type*} (V : Finset ι) (vote : ι → Prop) [DecidablePred vote]
    (hall : ∀ v ∈ V, vote v) (q : ℕ) : q ≤ (V.filter vote).card ↔ q ≤ V.card := by
  rw [Finset.filter_true_of_mem hall]

variable {W : World} {C : Contract W}

/-- **The living vote for the debt (I1).** A self-interested living voter for whom voting to relax the debt brake pays
`g > 0` more than voting against (the debt's proceeds are its; the service falls on later generations, who have no
vote) does not vote against. -/
theorem selfish_votes_for_debt {l : C.Law} {s : C.State} {v : W.Being} {yes no : C.Action} {g : ℝ}
    (hv : W.actor v) (hs : C.selfish s v) (hpay : C.payoffIf l s v yes = C.payoffIf l s v no + g) (hg : 0 < g) :
    C.act l s v ≠ no :=
  act_ne_of_lt hv hs (a' := yes) (by rw [hpay]; linarith)

/-- **(d) The core of the debt brake is unamendable by the living** (every chooser;
`WeightedSupermajority.WVote.unamendable`, Const. Art. 60). Read the vote on repealing the brake: the living vote,
weighted by standing (total `W`); later generations (`others`, total chance `m`) have no vote and lose `F₁` if the
repeal passes. If the most the repeal can give the voters is below its harm to later generations at their standing,
`b W < m F₁`, every justified quota law never passes the repeal: the threshold follows the side that bears the
irreversible harm, and that side has no vote. -/
theorem brake_unamendable (Q : WeightedSupermajority.WVote C) (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b)
    (hbF : Q.b ≤ Q.F₁) (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s :=
  Q.unamendable hF₂ ha hb hbF hharm hnever hfeas hJ s

/-- **(d) The trustees' veto agrees with the cascade's floor** (Const. Art. 63, step 5: trustees for
those who cannot vote hold a veto confined to breaches of the floor). If some law that survives the rights step leaves
every position at or above the floor `t`, no law leaving some position below `t` (a later generation pushed below the
floor by debt) is in the cascade: a veto confined to such breaches vetoes only laws the order of decision excludes. -/
theorem floor_breach_not_in_cascade {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeRights C I, Floor C t l)
    {l : C.Law} (hbreach : ∃ s b, C.welfare l s b < t) : l ∉ Cascade C I t := fun hl => by
  obtain ⟨s, b, hb⟩ := hbreach
  exact absurd (cascade_floor h hl s b) (not_le.2 hb)

end Bias

/-! ## 6. The audit of public accounts (002.60) -/

section Audit

open Classical

variable {W : World} {C : Contract W}

/-- **Premise AU (an audit of public money).** Without the audit (`lN`), misuse of public money costs each being of
`G` the amount `m` in the states `mis` in which it happens (the official bad, or self-interested and undeterred); an
independent audit (`lA`) deters it, at a cost `κ` to each being of `G` in every state. Nobody else is affected (the
official's own gain from misuse is a gain from harming others: malice, which the veil does not count). -/
structure Audit (C : Contract W) (G : Finset W.Being) (lN lA : C.Law) (w0 m κ : ℝ) (mis : C.State → Prop) :
    Prop where
  none : ∀ s, ∀ b ∈ G, C.welfare lN s b = if mis s then w0 - m else w0
  audited : ∀ s, ∀ b ∈ G, C.welfare lA s b = w0 - κ
  outside : ∀ s b, b ∉ G → C.welfare lA s b = C.welfare lN s b

namespace Audit

variable {G : Finset W.Being} {lN lA : C.Law} {w0 m κ : ℝ} {mis : C.State → Prop}

/-- A member's expected welfare without the audit: `w0` less `m` times the weight of the misuse states. -/
theorem mean (h : Audit C G lN lA w0 m κ mis) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lN s b = mass C * w0 - m * Contract.chanceOf C mis := by
  have e : ∀ s ∈ C.states, C.prob s * C.welfare lN s b = C.prob s * w0 - m * (if mis s then C.prob s else 0) :=
    fun s _ => by rw [h.none s b hb]; split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter]
  rfl

/-- A member's expected welfare with the audit: `w0 - κ` in every state. -/
theorem mean_audited (h : Audit C G lN lA w0 m κ mis) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lA s b = mass C * (w0 - κ) := by
  rw [Finset.sum_congr rfl fun s _ => by rw [h.audited s b hb], ← Finset.sum_mul]
  rfl

/-- **The audit is preferred by every chooser where it costs no more than the misuse it deters** (002.60; every
chooser). If the audit's sure cost is at most the expected misuse, `mass κ ≤ m · P(misuse)`, every chooser weakly
prefers the law with the independent audit: a sure cost no larger than an expected loss is insurance. -/
theorem prefers (h : Audit C G lN lA w0 m κ mis) (hκ : mass C * κ ≤ m * Contract.chanceOf C mis) :
    C.Prefers lA lN :=
  prefers_of_group (G := G) h.outside fun φ hφ b hb =>
    expect_le_of_floor (fun s => (h.audited s b hb).ge) (by rw [h.mean hb]; nlinarith) hφ

/-- **The audit is superior where it costs less than the misuse it deters** (every chooser weakly, the utilitarian
strictly), and the law without it is then not justified. -/
theorem superior (h : Audit C G lN lA w0 m κ mis) (hκ : mass C * κ < m * Contract.chanceOf C mis)
    (hG : G.Nonempty) (hlA : lA ∈ C.feasible) : C.Superior lA lN ∧ ¬ C.Justified lN := by
  have hsup : C.Superior lA lN := by
    refine superior_of_group (G := G) h.outside (fun φ hφ b hb =>
      expect_le_of_floor (fun s => (h.audited s b hb).ge) (by rw [h.mean hb]; nlinarith) hφ) ?_
    obtain ⟨b, hb⟩ := hG
    refine ⟨b, hb, ?_⟩
    have e1 : C.expect id lN b = mass C * w0 - m * Contract.chanceOf C mis := h.mean hb
    have e2 : C.expect id lA b = mass C * (w0 - κ) := h.mean_audited hb
    rw [e1, e2]
    linarith
  exact ⟨hsup, not_justified_of_superior hlA hsup⟩

/-- **A costly audit is rejected by the utilitarian where it costs more than the misuse it deters** (utilitarian
only): the condition of `superior` is needed. -/
theorem not_superior_of_costly [Nonempty C.State] (h : Audit C G lN lA w0 m κ mis)
    (hκ : m * Contract.chanceOf C mis < mass C * κ) (hG : G.Nonempty) : ¬ C.Superior lA lN := by
  refine not_superior_of_lt chooser_id ?_
  filter_upwards [eventually_value_sub G (fun s b hb => h.outside s b hb) id] with T hT
  have hd : delta C G id lA lN < 0 := by
    unfold delta
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b))
        = C.chance b * (m * Contract.chanceOf C mis - mass C * κ) := by
      intro b hb
      have e : ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b)) =
          C.chance b * (∑ s ∈ C.states, C.prob s * C.welfare lA s b -
            ∑ s ∈ C.states, C.prob s * C.welfare lN s b) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
      rw [e, h.mean_audited hb, h.mean hb]
      ring
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨b0, hb0⟩ := hG
    exact Finset.sum_neg (fun b _ => mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)) ⟨b0, hb0⟩
  linarith

end Audit

/-- **Misuse happens at least where the official is bad** (G). If misuse happens in every state in which the official
`o` is bad, the weight of misuse is at least `o`'s chance of being bad, which is positive for an actor: under G an
audit is worth at least `m` times that chance, whatever deters self-interested officials. -/
theorem chanceOf_mis_ge_pBad {mis : C.State → Prop} {o : W.Being} (hmis : ∀ s, C.bad s o → mis s) :
    pBad C o ≤ Contract.chanceOf C mis := by
  unfold pBad Contract.chanceOf
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) (fun s _ _ => (C.prob_pos s).le)
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hmis s hs.2⟩

/-- **An audit office the audited can remove is worthless, and is rejected** (002.60; every chooser). If the audited
office can remove an auditor at will, a self-interested official removes one that would report it (I1:
`selfish_removes`), so the audit deters nothing; it then only costs each member of `G` the amount `κ > 0`, and the law
with it is not justified (the law without it is better for some and worse for none). Removal for cause only (Const.
Art. 100) is what gives an audit its value. -/
theorem dependent_audit_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {κ : ℝ}
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) (hκ : 0 < κ) (hG : G.Nonempty)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD := by
  refine not_justified_of_better hlN (fun s b => ?_) ?_
  · by_cases hb : b ∈ G
    · rw [hD s b hb]; linarith
    · rw [hout s b hb]
  · obtain ⟨b, hb⟩ := hG
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, b, by rw [hD s b hb]; linarith⟩

/-- **The audited official removes an auditor who would report it (I1)** where it can: if removing the auditor pays
it more than keeping it, a self-interested official does not keep it. -/
theorem selfish_removes {l : C.Law} {s : C.State} {o : W.Being} {keep remove : C.Action}
    (ho : W.actor o) (hs : C.selfish s o) (hlt : C.payoffIf l s o keep < C.payoffIf l s o remove) :
    C.act l s o ≠ keep :=
  act_ne_of_lt ho hs hlt

end Audit

/-! ## 7. Seigniorage (007.40; 002.70(e)) -/

section Seigniorage

/-- **Inflation is a tax on money holdings** (007.40). Money `M` held at the price level `P` loses the real value
`(M/P) · π/(1 + π)` when prices rise by the factor `1 + π`: what holders lose, the issuer gains. -/
theorem inflation_tax {M P π : ℝ} (hP : 0 < P) (hπ : 0 < 1 + π) :
    M / P - M / ((1 + π) * P) = M / P * (π / (1 + π)) := by
  field_simp
  ring

/-- **The least costly mix of the inflation tax and another tax** (Ramsey; quadratic costs). To raise `G` from the
inflation tax on money `M` (rate `π`, cost `a π²/2`) and a tax on a base `Y` (rate `τ`, cost `c τ²/2`), no mix costs
less than `π* = G M c / D`, `τ* = G Y a / D`, with `D = M² c + Y² a`. -/
theorem ramsey_split {a c M Y G π τ : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < M ^ 2 * c + Y ^ 2 * a)
    (hrev : π * M + τ * Y = G) :
    a * (G * M * c / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 + c * (G * Y * a / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 ≤
      a * π ^ 2 / 2 + c * τ ^ 2 / 2 := by
  have key : a * c * G ^ 2 ≤ (a * π ^ 2 + c * τ ^ 2) * (M ^ 2 * c + Y ^ 2 * a) := by
    rw [← hrev]
    nlinarith [sq_nonneg (a * π * Y - c * τ * M)]
  have hD0 : M ^ 2 * c + Y ^ 2 * a ≠ 0 := hD.ne'
  have lhs : a * (G * M * c / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2 + c * (G * Y * a / (M ^ 2 * c + Y ^ 2 * a)) ^ 2 / 2
      = a * c * G ^ 2 / (2 * (M ^ 2 * c + Y ^ 2 * a)) := by
    field_simp
  rw [lhs, div_le_iff₀ (by positivity)]
  nlinarith

/-- The least costly mix raises exactly `G`. -/
theorem ramsey_raises {c M Y G a : ℝ} (hD : 0 < M ^ 2 * c + Y ^ 2 * a) :
    G * M * c / (M ^ 2 * c + Y ^ 2 * a) * M + G * Y * a / (M ^ 2 * c + Y ^ 2 * a) * Y = G := by
  field_simp

/-- **The Friedman rule's direction** (007.40). In the least costly mix the inflation tax is the lower rate exactly
when money is the smaller or more costly base (`M c < Y a`); with a costless other tax (`c = 0`) it is zero. -/
theorem inflation_below_other {a c M Y G : ℝ} (hG : 0 < G) (hD : 0 < M ^ 2 * c + Y ^ 2 * a) :
    (G * M * c / (M ^ 2 * c + Y ^ 2 * a) < G * Y * a / (M ^ 2 * c + Y ^ 2 * a) ↔ M * c < Y * a) ∧
      (c = 0 → G * M * c / (M ^ 2 * c + Y ^ 2 * a) = 0) := by
  refine ⟨?_, fun h0 => by rw [h0]; simp⟩
  rw [div_lt_div_iff_of_pos_right hD]
  constructor <;> intro h <;> nlinarith

/-- The inflation tax's revenue when money demand falls linearly with inflation, `M (1 - π/k)`. -/
noncomputable def inflRev (M k π : ℝ) : ℝ := π * (M * (1 - π / k))

/-- **Inflation above the revenue peak is dominated** (C-131's revenue peak, for the inflation tax). Above `k/2`, the
lower inflation `k - π` raises the same revenue and leaves holders more real money. -/
theorem inflation_laffer {M k π : ℝ} (hM : 0 < M) (hk : 0 < k) (hπ : k / 2 < π) :
    inflRev M k (k - π) = inflRev M k π ∧ k - π < π ∧ M * (1 - π / k) < M * (1 - (k - π) / k) := by
  refine ⟨?_, by linarith, ?_⟩
  · unfold inflRev
    field_simp
    ring
  · have : (k - π) / k < π / k := (div_lt_div_iff_of_pos_right hk).2 (by linarith)
    nlinarith

/-- **An office that keeps seigniorage inflates; a bound authority does better** (007.40; `Lex.Finance` (e),
Kydland–Prescott). An office that gains `s` per unit of surprise inflation and bears inflation's cost `π²/2` picks `π = s`
whatever is expected (`Finance.discretion_best`); bound to price stability it does better by its own measure
(`Finance.commitment_better`). In the axioms the bound, independent authority is superior
(`Finance.Monetary.superior`, Const. M28). -/
theorem seigniorage_bias (s πe : ℝ) :
    (∀ π, Finance.bgLoss s s πe ≤ Finance.bgLoss s π πe) ∧ (s ≠ 0 → Finance.bgLoss s 0 0 < Finance.bgLoss s s s) :=
  ⟨fun π => Finance.discretion_best s π πe, Finance.commitment_better⟩

end Seigniorage

/-! ## 8. User charges, Lindahl prices and earmarking (007.25) -/

section Charges

open Classical in
/-- Total surplus of a service with constant marginal cost `mc` when it is charged at the price `p`: the beings of
`U` with value `v i` use it exactly when `p ≤ v i` (I1), and each use adds `v i - mc`; the charge itself is a
transfer. -/
noncomputable def useSurplus {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc p : ℝ) : ℝ :=
  ∑ i ∈ U, if p ≤ v i then v i - mc else 0

/-- **(a) A charge equal to marginal cost is the efficient price** (007.25(a)). Where the users are identifiable and
exclusion is cheap, no price gives a larger total surplus than the marginal cost. -/
theorem charge_at_cost_best {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc p : ℝ) :
    useSurplus U v mc p ≤ useSurplus U v mc mc := by
  unfold useSurplus
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2 h2 <;> linarith

/-- **(a) Free provision wastes** where some user values the service below its cost: a free service (price `0`) is
used by every being with a value of at least `0`, and each use worth less than the cost loses surplus. -/
theorem free_wastes {ι : Type*} (U : Finset ι) (v : ι → ℝ) (mc : ℝ) (hw : ∃ i ∈ U, 0 ≤ v i ∧ v i < mc) :
    useSurplus U v mc 0 < useSurplus U v mc mc := by
  unfold useSurplus
  obtain ⟨i, hi, h0, hlt⟩ := hw
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, hi, ?_⟩
  · split_ifs with h1 h2 h2 <;> linarith
  · rw [ite_eq_left h0, ite_eq_right (not_le.2 hlt)]
    linarith

/-- Being `i`'s payoff under Lindahl taxes when it reports the marginal value `r` and the others report `R` in all: the
public good is provided at `q = r + R` (cost `q²/2`), `i` values it at `θ q` and pays the share `r/q` of the cost. -/
noncomputable def lindahlPay (θ r R : ℝ) : ℝ := θ * (r + R) - r * (r + R) / 2

/-- **(b) Lindahl taxes cover the cost**: the shares `r i (∑ r)/2` add up to the cost `(∑ r)²/2`. -/
theorem lindahl_budget {ι : Type*} (U : Finset ι) (r : ι → ℝ) :
    ∑ i ∈ U, r i * (∑ j ∈ U, r j) / 2 = (∑ j ∈ U, r j) ^ 2 / 2 := by
  rw [← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- **(b) With true reports the level is efficient** (Samuelson): `q = ∑ θ` maximizes `(∑ θ) q - q²/2`. -/
theorem lindahl_efficient (Θ q : ℝ) : Θ * q - q ^ 2 / 2 ≤ Θ * Θ - Θ ^ 2 / 2 := by
  nlinarith [sq_nonneg (q - Θ)]

/-- **(b) Lindahl taxes are not incentive-compatible** (007.25(b)). A being that understates its value by half of the
others' reports gains `R²/8`: the benefit principle's ideal invites free riding, which is why public goods are paid
for by compulsory taxes (Chapter 5 M21). -/
theorem lindahl_understate (θ R : ℝ) : lindahlPay θ (θ - R / 2) R - lindahlPay θ θ R = R ^ 2 / 8 := by
  unfold lindahlPay
  ring

/-- **(b) Truth-telling is not a best response** wherever the others report anything. -/
theorem lindahl_not_ic {θ R : ℝ} (hR : R ≠ 0) : lindahlPay θ θ R < lindahlPay θ (θ - R / 2) R := by
  have := lindahl_understate θ R
  have : 0 < R ^ 2 / 8 := by positivity
  linarith

/-- Value of revenue `G` split between two uses, `y` to the first: `β₁ y - y²/2 + β₂ (G - y) - (G - y)²/2`. -/
noncomputable def twoUses (β₁ β₂ G y : ℝ) : ℝ := (β₁ * y - y ^ 2 / 2) + (β₂ * (G - y) - (G - y) ^ 2 / 2)

/-- **(c) Earmarking removes the comparison of uses** (007.25(c)). A general fund spends `y* = (β₁ - β₂ + G)/2` on the
first use; an earmark that fixes it at `e` loses exactly `(e - y*)²`. A benefit tax whose yield is what the
efficient use needs (a road charge spent on the roads) loses nothing. -/
theorem earmark_loss (β₁ β₂ G e : ℝ) :
    twoUses β₁ β₂ G ((β₁ - β₂ + G) / 2) - twoUses β₁ β₂ G e = (e - (β₁ - β₂ + G) / 2) ^ 2 := by
  unfold twoUses
  ring

/-- **(c) Buchanan's case for earmarking, stated** (Buchanan 1963). If a legislature diverts the general fund with
chance `β` (G: a bad legislature; value `0` to the public) and an earmark binds it, the earmark is better exactly when
the expected diversion exceeds the misallocation, `V - Ve < β V`. -/
theorem buchanan_iff {β V Ve : ℝ} : (1 - β) * V < Ve ↔ V - Ve < β * V := by
  constructor <;> intro h <;> linarith

end Charges

/-! ## 9. Sovereign debt (008.26) -/

section Sovereign

/-- A creditor's payoff in an exchange offer without a collective action clause. `k` other creditors accept; the
exchange succeeds if at least `q` accept; an accepting creditor then gets `α`, a holdout keeps its full claim `1` (and
litigates for it); if the exchange fails every creditor gets the default recovery `d`. -/
noncomputable def holdPay (q k : ℕ) (accepts : Bool) (α d : ℝ) : ℝ :=
  if accepts then (if q ≤ k + 1 then α else d) else (if q ≤ k then 1 else d)

/-- **(a) The holdout problem** (008.26(a)). Whenever the exchange succeeds without it, a creditor gains by holding
out. So where the exchange needs fewer than all `n` creditors (`q ≤ n - 1`), "every creditor accepts" is not an
equilibrium. -/
theorem holdout_gain {q k : ℕ} {α d : ℝ} (hk : q ≤ k) (hα : α < 1) : holdPay q k true α d < holdPay q k false α d := by
  simp only [holdPay, ite_true, Bool.false_eq_true, ite_false, ite_eq_left hk, ite_eq_left (Nat.le_succ_of_le hk)]
  exact hα

/-- **(a) Paying holdouts in full overstrains the debtor.** If `k < n` creditors accept `α < 1` and the `n - k`
holdouts are paid in full, the debtor pays more than `n α`: where that is the most it can pay, the exchange fails and
every creditor gets `d`. -/
theorem holdouts_cost_more {n k : ℕ} {α : ℝ} (hk : k < n) (hα : α < 1) : (n : ℝ) * α < k * α + (n - k) * 1 := by
  have h : (k : ℝ) < n := by exact_mod_cast hk
  nlinarith

/-- A creditor's payoff under a collective action clause: if at least `q` creditors vote for the exchange, it binds
every creditor at `α`; otherwise every creditor gets `d`. -/
noncomputable def cacPay (q k : ℕ) (accepts : Bool) (α d : ℝ) : ℝ :=
  if (if accepts then q ≤ k + 1 else q ≤ k) then α else d

/-- **(a) Under a collective action clause, voting for the exchange is weakly dominant** (with `d ≤ α`): holding out
never pays more. -/
theorem cac_accept_dominant {q k : ℕ} {α d : ℝ} (hαd : d ≤ α) (accepts : Bool) :
    cacPay q k accepts α d ≤ cacPay q k true α d := by
  cases accepts
  · simp only [cacPay, Bool.false_eq_true, ite_false, ite_true]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hαd | omega
  · exact le_rfl

/-- **(a) Under the clause, when every creditor votes for it, every creditor gets `α`** (`q ≤ n`, `1 ≤ n`). -/
theorem cac_all_accept {n q : ℕ} {α d : ℝ} (hn : 1 ≤ n) (hq : q ≤ n) : cacPay q (n - 1) true α d = α := by
  simp only [cacPay, ite_true]
  rw [ite_eq_left (by omega)]

variable {W : World} {C : Contract W}

open Classical in
/-- **Premise RS (a restructuring).** In the states `distress` where the debtor cannot pay, without a collective
action clause or a procedure (`lN`) the restructuring fails (`holdout_gain`, `holdouts_cost_more`): each creditor of
`Cr` recovers `d` instead of `α`, and each being of the debtor's polity `H` bears the extra cost `x ≥ 0` of a disorderly
default. Otherwise the laws agree. -/
structure Restructure (C : Contract W) (Cr H : Finset W.Being) (lN lC : C.Law) (d α x : ℝ)
    (distress : C.State → Prop) : Prop where
  disjoint : Disjoint Cr H
  d_le : d ≤ α
  x_nonneg : 0 ≤ x
  creditors : ∀ s, ∀ b ∈ Cr, C.welfare lN s b = C.welfare lC s b - (if distress s then α - d else 0)
  polity : ∀ s, ∀ b ∈ H, C.welfare lN s b = C.welfare lC s b - (if distress s then x else 0)
  rest : ∀ s b, b ∉ Cr → b ∉ H → C.welfare lN s b = C.welfare lC s b

/-- **(a) Collective action clauses (or a statutory procedure) are superior** (008.26(a); every chooser weakly, the
utilitarian strictly), and the law without them is not justified, wherever distress can occur and either the creditors
or the polity lose from a failed restructuring. -/
theorem cac_superior {Cr H : Finset W.Being} {lN lC : C.Law} {d α x : ℝ} {distress : C.State → Prop}
    (h : Restructure C Cr H lN lC d α x distress) (s₀ : C.State) (hs₀ : distress s₀)
    (hloss : (d < α ∧ Cr.Nonempty) ∨ (0 < x ∧ H.Nonempty)) (hlC : lC ∈ C.feasible) :
    C.Superior lC lN ∧ ¬ C.Justified lN := by
  classical
  have hle : ∀ s b, C.welfare lN s b ≤ C.welfare lC s b := by
    intro s b
    by_cases hb : b ∈ Cr
    · rw [h.creditors s b hb]
      split_ifs <;> linarith [h.d_le]
    · by_cases hbH : b ∈ H
      · rw [h.polity s b hbH]
        split_ifs <;> linarith [h.x_nonneg]
      · rw [h.rest s b hb hbH]
  have hlt : ∃ s b, C.welfare lN s b < C.welfare lC s b := by
    rcases hloss with ⟨hd, b, hb⟩ | ⟨hx, b, hb⟩
    · exact ⟨s₀, b, by rw [h.creditors s₀ b hb, ite_eq_left hs₀]; linarith⟩
    · exact ⟨s₀, b, by rw [h.polity s₀ b hb, ite_eq_left hs₀]; linarith⟩
  have hsup := superior_of_paretoBetter (C := C) ⟨hle, hlt⟩
  exact ⟨hsup, not_justified_of_superior hlC hsup⟩

/-- **(a) The statutory procedure's stay** (Krueger 2002; `Lex.Insolvency`'s creditors' race). Where creditors race
to attach a sovereign's assets and the race leaves some creditor below its pro-rata share, individual enforcement is
not justified (`Insolvency.Race.not_justified`): the stay of a procedure at the level reaching every creditor is
required. -/
theorem sovereign_stay {G : Finset W.Being} {lR lS : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (h : Insolvency.Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  h.not_justified hrace hf

/-- **(c) Reputation alone cannot sustain lending over a finite horizon** (008.26(c); the backward-induction core of
Bulow and Rogoff 1989, whose infinite-horizon theorem with a savings alternative is cited, not proved). Lenders lend in
a period only if the sovereign repays in it; the sovereign repays `P > 0` only if that is at most what repaying keeps
for it, access `A` to the next period's loan; there is no loan after `T`. Then no loan is ever made. -/
theorem no_lending_finite {T : ℕ} {P A : ℝ} (hP : 0 < P) {lend repay : ℕ → Bool}
    (hlend : ∀ t, lend t = true → repay t = true)
    (hrepay : ∀ t, repay t = true → P ≤ if lend (t + 1) = true then A else 0)
    (hend : ∀ t, T < t → lend t = false) : ∀ t, lend t = false := by
  have key : ∀ n t, T < t + n → lend t = false := by
    intro n
    induction n with
    | zero => exact fun t ht => hend t (by simpa using ht)
    | succ n ih =>
      intro t ht
      have hnext : lend (t + 1) = false := ih (t + 1) (by omega)
      by_contra hl
      have hl' : lend t = true := by simpa using hl
      have := hrepay t (hlend t hl')
      rw [hnext] at this
      simp at this
      linarith
  exact fun t => key (T + 1) t (by omega)

/-- **(c) Sanctions on beings, not polities** (008.26(c); every chooser). To deter a decision-maker, a sanction must
cost it a given amount; a sanction on its whole polity `H` costs every being of `H` the same, the later generations and
those who had no part included, while a sanction confined to the responsible beings `R` gives the same deterrence and
spares the rest. Where some being of the polity is not responsible, the targeted sanction is superior and the
polity-wide one is not justified. -/
theorem targeted_sanction_superior [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP := by
  have hle : ∀ s b, C.welfare lP s b ≤ C.welfare lT s b := by
    intro s b
    by_cases hb : b ∈ H ∧ b ∉ R
    · rw [hP s b hb.1 hb.2]; linarith
    · rw [hsame s b (by tauto)]
  obtain ⟨b, hbH, hbR⟩ := hne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  have hsup := superior_of_paretoBetter (C := C) ⟨hle, s, b, by rw [hP s b hbH hbR]; linarith⟩
  exact ⟨hsup, not_justified_of_superior hlT hsup⟩

/-- **(b) Odious debt, by the least-cost avoider** (008.26(b); every chooser). Read premise SH for the enforcement
`lE` of a debt contracted by a government that was not checked (P3) and spent on nothing for its population, against
the rule `lR` that leaves it unenforced where the lender could have known: enforcement gives each lender in `L` what
the rule would cost it, `μ` (its margin and the cost of checking), and takes the debt's service `h` from each being of
the later population `F`, who had no part in the loan. If the lenders are no worse off than that population (at or
above a level, it at or below) and, at their chances, what the lenders save is at most what the population pays (the
lender could have known at a cost below the harm), the rule is superior and enforcement is not justified. -/
theorem odious_debt_not_enforced [Nonempty C.State] {L F : Finset W.Being} {lR lE : C.Law} {μ h : ℝ}
    (hS : Shift C L F lR lE μ h) (hlR : lR ∈ C.feasible) {m : ℝ} (hL : ∀ s, ∀ b ∈ L, m ≤ C.welfare lR s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare lR s b ≤ m) (hcost : Repays C L F μ h) (hh : 0 < h) (hFne : F.Nonempty) :
    C.Superior lR lE ∧ ¬ C.Justified lE :=
  ⟨consumption_debt_superior hS hL hF hcost hh hFne, consumption_debt_not_justified hS hlR hL hF hcost hh hFne⟩

/-- **(b) Under the rule, a lender who can tell refuses an odious loan (I1).** If lending to a government that will
divert the loan pays the lender less than refusing (the debt will not be enforced against the population), a
self-interested lender does not lend. -/
theorem selfish_lender_refuses {l : C.Law} {s : C.State} {k : W.Being} {lendA refuse : C.Action}
    (hk : W.actor k) (hs : C.selfish s k) (hlt : C.payoffIf l s k lendA < C.payoffIf l s k refuse) :
    C.act l s k ≠ lendA :=
  act_ne_of_lt hk hs hlt

end Sovereign

/-! ## 10. Models: every premise consistent with the axioms and G3; the main premises shown needed

Every model but the last is a contract over the three-being world of `Lex.MarketFailures` (beings 0 and 2 of the
present generation, being 1 of the next) built by `Worlds.Gen3.econS`: three equally likely states, one bad actor
in each, so G1–G3 hold (`Worlds.Gen3.econS_badMinority`). The last is `Lex.Insolvency`'s model with transfers
(`Insolvency.Models.mkT`). -/

namespace Models

open Worlds.Gen3 (world B3 upto_univ genM econS econS_value econS_badMinority allocC allocC_transfers)

/-- Every `econS` model has a state. -/
instance econS_nonempty (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ) : Nonempty (econS L F w).State :=
  ⟨(0 : Fin 3)⟩

/-- The present generation of the model world: beings 0 and 2. -/
def Pres : Finset B3 := {0, 2}

/-- The next generation of the model world: being 1. -/
def Next : Finset B3 := {1}

/-- Beings 0 and 2 are of generation 0 and being 1 of generation 1. -/
theorem gens : (∀ b ∈ Pres, world.gen b = 0) ∧ ∀ b ∈ Next, world.gen b = 1 := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩ <;> fin_cases b <;> simp_all [Pres, Next, genM]

/-- In every `econS` model each being has chance 1, so the present generation weighs 2 and the next 1. -/
theorem sums {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} :
    ∑ b ∈ Pres, (econS L F w).chance b = 2 ∧ ∑ b ∈ Next, (econS L F w).chance b = 1 := by
  refine ⟨?_, ?_⟩
  · show ∑ b ∈ Pres, (1 : ℝ) = 2
    simp [Pres]
  · show ∑ b ∈ Next, (1 : ℝ) = 1
    simp [Next]

/-- A being of the model world that is neither 0 nor 1 is 2. -/
theorem two_of {b : B3} (h0 : b ≠ 0) (h1 : b ≠ 1) : b = 2 := by
  fin_cases b <;> simp_all

/-! ### Model CD: debt for consumption without growth (premises SH, RP) -/

/-- Welfare in model CD. Without the debt (`false`) every being has 2. With it (`true`) each present being gets 1
more (3), and the next generation's being services 3 (it has -1): an interest factor of 3/2. -/
noncomputable def wCD (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then (if b = 1 then -1 else 3) else 2

/-- **Model CD.** -/
noncomputable abbrev cCD : Contract world := econS Bool Set.univ wCD

/-- **Premises SH and RP are consistent with G3, and the debt is rejected** (`consumption_debt_superior`): the law
without the debt is superior and the law with it is not justified. -/
theorem cd_model : Shift cCD Pres Next false true 1 3 ∧ Repays cCD Pres Next 1 3 ∧ cCD.Superior false true ∧
    ¬ cCD.Justified true ∧ BadMinority cCD := by
  have hS : Shift cCD Pres Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wCD]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wCD]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hR : Repays cCD Pres Next 1 3 := by
    unfold Repays
    rw [sums.1, sums.2]
    norm_num
  have hP : ∀ s, ∀ b ∈ Pres, (2 : ℝ) ≤ cCD.welfare false s b := fun s b _ => by
    show (2 : ℝ) ≤ wCD false s b
    norm_num [wCD]
  have hF : ∀ s, ∀ b ∈ Next, cCD.welfare false s b ≤ 2 := fun s b _ => by
    show wCD false s b ≤ 2
    norm_num [wCD]
  have hne : Next.Nonempty := ⟨1, by simp [Next]⟩
  exact ⟨hS, hR, consumption_debt_superior hS hP hF hR (by norm_num) hne,
    consumption_debt_not_justified hS (Set.mem_univ _) hP hF hR (by norm_num) hne, econS_badMinority⟩

/-! ### Model GB: the growth band (the no-growth premise is needed) -/

/-- Welfare in model GB. Without the debt the present beings have 0 and the next generation's being 6 (growth); with
it the present beings have 1 and the next 3. -/
noncomputable def wGB (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then (if b = 1 then 3 else 1) else (if b = 1 then 6 else 0)

/-- **Model GB.** -/
noncomputable abbrev cGB : Contract world := econS Bool Set.univ wGB

/-- **The no-growth premise is needed** (`growth_band`). Premises SH and RP hold (strictly: 2 < 3), G3 holds, but the
later generation is better off; then both the law with the debt and the law without it are justified. -/
theorem growth_model : Shift cGB Pres Next false true 1 3 ∧ Repays cGB Pres Next 1 3 ∧ cGB.Justified false ∧
    cGB.Justified true ∧ BadMinority cGB := by
  have hS : Shift cGB Pres Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wGB]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wGB]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hrep : (∑ b ∈ Pres, cGB.chance b) * 1 < (∑ b ∈ Next, cGB.chance b) * 3 := by
    rw [sums.1, sums.2]
    norm_num
  have hP : ∀ s, ∀ b ∈ Pres, cGB.welfare true s b ≤ 2 := fun s b hb => by
    show wGB true s b ≤ 2
    fin_cases b <;> simp [Pres] at hb
    all_goals norm_num [wGB]
  have hF : ∀ s, ∀ b ∈ Next, 2 ≤ cGB.welfare true s b := fun s b hb => by
    show 2 ≤ wGB true s b
    obtain rfl : b = 1 := Finset.mem_singleton.1 hb
    norm_num [wGB]
  have hne : Pres.Nonempty := ⟨0, by simp [Pres]⟩
  have hband := growth_band hS hP hF (by norm_num) hne hrep
  refine ⟨hS, hrep.le, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩,
    econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _ hsup
    · exact hband.2 hsup
  · cases l'
    · exact hband.1 hsup
    · exact superior_irrefl _ hsup

/-! ### Model DI: dynamic inefficiency (premise RP is needed) -/

/-- Welfare in model DI. Without the debt every being has 2; with it the present beings have 3 and the next
generation's being 1: the debt gives 2 in all and its service costs 1 (an interest factor of 1/2). -/
noncomputable def wDI (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then (if b = 1 then 1 else 3) else 2

/-- **Model DI.** -/
noncomputable abbrev cDI : Contract world := econS Bool Set.univ wDI

/-- **Premise RP is needed** (Diamond's dynamic inefficiency). Without growth, but with an interest factor below one,
both laws are justified: the utilitarian prefers the debt (`util_keeps_debt`), the cautious chooser its absence
(`consumption_debt_not_superior`). -/
theorem inefficient_model : Shift cDI Pres Next false true 1 1 ∧ ¬ Repays cDI Pres Next 1 1 ∧
    cDI.Justified false ∧ cDI.Justified true ∧ BadMinority cDI := by
  have hS : Shift cDI Pres Next false true 1 1 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · fin_cases b <;> simp [Pres] at hb
      all_goals norm_num [wDI]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wDI]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have hP : ∀ s, ∀ b ∈ Pres, (2 : ℝ) ≤ cDI.welfare false s b := fun s b _ => by
    show (2 : ℝ) ≤ wDI false s b
    norm_num [wDI]
  have hF : ∀ s, ∀ b ∈ Next, cDI.welfare false s b ≤ 2 := fun s b _ => by
    show wDI false s b ≤ 2
    norm_num [wDI]
  have hgain : (∑ b ∈ Next, cDI.chance b) * 1 < (∑ b ∈ Pres, cDI.chance b) * 1 := by
    rw [sums.1, sums.2]
    norm_num
  refine ⟨hS, fun h => by unfold Repays at h; rw [sums.1, sums.2] at h; norm_num at h,
    ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _ hsup
    · exact consumption_debt_not_superior hS hP hF (by norm_num) ⟨1, by simp [Next]⟩ hsup
  · cases l'
    · exact util_keeps_debt hS hgain hsup
    · exact superior_irrefl _ hsup

/-! ### Model GR: the golden rule -/

/-- Welfare in model GR. Without the investment every being has 2; with it the next generation's being has 3 (the
return 2 less the service 1), the others 2. -/
noncomputable def wGR (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l ∧ b = 1 then 3 else 2

/-- **Model GR.** -/
noncomputable abbrev cGR : Contract world := econS Bool Set.univ wGR

/-- **Premise GR is consistent with G3, and the golden rule bites**: the debt-financed investment is superior and not
investing is not justified. -/
theorem golden_model : Invest cGR Next false true 2 1 ∧ cGR.Superior true false ∧ ¬ cGR.Justified false ∧
    BadMinority cGR := by
  have hI : Invest cGR Next false true 2 1 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_⟩
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wGR]
    · fin_cases b <;> simp [Next] at hb <;> norm_num [wGR]
  have h := golden_rule_superior hI (by norm_num) ⟨1, by simp [Next]⟩ (Set.mem_univ _)
  exact ⟨hI, h.1, h.2, econS_badMinority⟩

/-! ### Model TS: tax smoothing -/

/-- Welfare in model TS: spending 1 and 3 in two equally weighted years, the cost of taxation `x²`, each being bearing
half of it: balancing every year costs each being `(1 + 9)/4 = 5/2`, smoothing `4/2 = 2`. -/
noncomputable def wTS (l : Bool) (_ : Fin 3) (_ : B3) : ℝ := if l then -2 else -5 / 2

/-- **Model TS.** -/
noncomputable abbrev cTS : Contract world := econS Bool Set.univ wTS

/-- **Premise TS is consistent with G3, and smoothing bites**: smoothing is superior and an annually balanced budget is
not justified. -/
theorem smoothing_model :
    Smoothing cTS Finset.univ false true (Finset.univ : Finset (Fin 2)) (fun _ => 1 / 2) ![1, 3] 2
      (fun x => x ^ 2) (fun _ => 1 / 2) (fun _ => 0) ∧ cTS.Superior true false ∧ ¬ cTS.Justified false ∧
      BadMinority cTS := by
  have hS : Smoothing cTS Finset.univ false true (Finset.univ : Finset (Fin 2)) (fun _ => 1 / 2) ![1, 3] 2
      (fun x => x ^ 2) (fun _ => 1 / 2) (fun _ => 0) := by
    refine ⟨fun _ _ => by norm_num, fun s b _ => ?_, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    · show wTS false s b = _
      norm_num [wTS, Fin.sum_univ_two]
    · show wTS true s b = _
      norm_num [wTS]
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := Even.convexOn_pow even_two
  have h := hS.superior hconv (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) ⟨0, Finset.mem_univ _, by norm_num⟩
    (Set.mem_univ _)
  exact ⟨hS, h.1, h.2, econS_badMinority⟩

/-! ### Model AU: the audit office -/

/-- Welfare in model AU. Beings 0 and 1 are the public, being 2 the official, bad in state 2 (and only there). Law 0:
no audit, misuse in state 2 costs each member 3. Law 1: an independent audit at 1/2 each, no misuse. Law 2: an audit
the official can remove, which costs 1/2 each and deters nothing. The official's own gain from misuse is malice and
is not counted. -/
noncomputable def wAU (l : Fin 3) (s : Fin 3) (b : B3) : ℝ :=
  if b = 2 then 0 else if l = 1 then -1 / 2 else (if s = 2 then -3 else 0) - (if l = 2 then 1 / 2 else 0)

/-- **Model AU.** -/
noncomputable abbrev cAU : Contract world := econS (Fin 3) Set.univ wAU

/-- The public of model AU. -/
def Pub : Finset B3 := {0, 1}

/-- In model AU misuse (state 2) has weight at least 1, of the states' total 3. -/
theorem au_weights : 1 ≤ Contract.chanceOf cAU (fun s => s = 2) ∧ Contract.mass cAU = 3 := by
  constructor
  · unfold Contract.chanceOf
    refine Finset.single_le_sum (f := cAU.prob) (fun s _ => (cAU.prob_pos s).le) (a := (2 : Fin 3)) ?_
    simp
  · simp [Contract.mass]

/-- **Premise AU is consistent with G3, and the audit bites** (`Audit.superior`): the independent audit is superior and
the law without it is not justified; the audit the official can remove is not justified either
(`dependent_audit_not_justified`). -/
theorem audit_model : Audit cAU Pub 0 1 0 3 (1 / 2) (fun s => s = 2) ∧ cAU.Superior 1 0 ∧ ¬ cAU.Justified 0 ∧
    ¬ cAU.Justified 2 ∧ BadMinority cAU := by
  have hA : Audit cAU Pub 0 1 0 3 (1 / 2) (fun s => s = 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show wAU 0 s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals fin_cases s <;> norm_num [wAU] <;> decide
    · show wAU 1 s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU]
    · show wAU 1 s b = wAU 0 s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU]
  have hκ : Contract.mass cAU * (1 / 2) < 3 * Contract.chanceOf cAU (fun s => s = 2) := by
    rw [au_weights.2]
    linarith [au_weights.1]
  have h := hA.superior hκ ⟨0, by simp [Pub]⟩ (Set.mem_univ _)
  have hD : ¬ cAU.Justified 2 := dependent_audit_not_justified (G := Pub) (κ := 1 / 2)
    (fun s b hb => by
      show wAU 2 s b = wAU 0 s b - 1 / 2
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU])
    (fun s b hb => by
      show wAU 2 s b = wAU 0 s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU])
    (by norm_num) ⟨0, by simp [Pub]⟩ (Set.mem_univ _)
  exact ⟨hA, h.1, h.2, hD, econS_badMinority⟩

/-- Welfare in model AU₂: as model AU's laws 0 and 1, but the audit costs each member 4. -/
noncomputable def wAU2 (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if b = 2 then 0 else if l then -4 else (if s = 2 then -3 else 0)

/-- **Model AU₂.** -/
noncomputable abbrev cAU2 : Contract world := econS Bool Set.univ wAU2

/-- **The cost condition is needed** (`Audit.not_superior_of_costly`): where the audit costs more than the misuse it
deters (12 against at most 9), it is not superior to no audit. -/
theorem audit_cost_needed : Audit cAU2 Pub false true 0 3 4 (fun s => s = 2) ∧ ¬ cAU2.Superior true false ∧
    BadMinority cAU2 := by
  have hA : Audit cAU2 Pub false true 0 3 4 (fun s => s = 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show wAU2 false s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals fin_cases s <;> norm_num [wAU2] <;> decide
    · show wAU2 true s b = _
      fin_cases b <;> simp [Pub] at hb
      all_goals norm_num [wAU2]
    · show wAU2 true s b = wAU2 false s b
      obtain rfl : b = 2 := two_of (fun h => hb (by simp [Pub, h])) (fun h => hb (by simp [Pub, h]))
      norm_num [wAU2]
  have hle : Contract.chanceOf cAU2 (fun s => s = 2) ≤ Contract.mass cAU2 := by
    unfold Contract.chanceOf Contract.mass
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_univ x) fun s _ _ => (cAU2.prob_pos s).le
  have hm : Contract.mass cAU2 = 3 := by simp [Contract.mass]
  have hκ : 3 * Contract.chanceOf cAU2 (fun s => s = 2) < Contract.mass cAU2 * 4 := by
    rw [hm] at hle ⊢
    linarith
  exact ⟨hA, hA.not_superior_of_costly hκ ⟨0, by simp [Pub]⟩, econS_badMinority⟩

/-! ### Model OD: odious debt -/

/-- The lender of model OD: being 0. -/
def Lender : Finset B3 := {0}

/-- Welfare in model OD. Under the rule (`false`) the lender has 2, the later population (being 1) 0, the official
(being 2) 0; under enforcement (`true`) the lender gains its margin 1 and the population services 3 for a loan it got
nothing from. The official's gain is malice and is not counted. -/
noncomputable def wOD (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (if l then 3 else 2) else if b = 1 then (if l then -3 else 0) else 0

/-- **Model OD.** -/
noncomputable abbrev cOD : Contract world := econS Bool Set.univ wOD

/-- **The odious-debt reading of SH is consistent with G3, and the rule bites** (`odious_debt_not_enforced`). -/
theorem odious_model : Shift cOD Lender Next false true 1 3 ∧ cOD.Superior false true ∧ ¬ cOD.Justified true ∧
    BadMinority cOD := by
  have hS : Shift cOD Lender Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD]
    · obtain rfl : b = 2 := two_of (fun h => h1 (by simp [Lender, h])) (fun h => h2 (by simp [Next, h]))
      norm_num [wOD]
  have hrep : Repays cOD Lender Next 1 3 := by
    unfold Repays
    rw [sums.2]
    show (∑ b ∈ Lender, (1 : ℝ)) * 1 ≤ 1 * 3
    simp [Lender]
  have h := odious_debt_not_enforced hS (Set.mem_univ _) (m := 1)
    (fun s b hb => by
      show (1 : ℝ) ≤ wOD false s b
      obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD])
    (fun s b hb => by
      show wOD false s b ≤ 1
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD])
    hrep (by norm_num) ⟨1, by simp [Next]⟩
  exact ⟨hS, h.1, h.2, econS_badMinority⟩

/-- Welfare in model OD₂: a poor lender (a savers' fund at -2) and a rich later population (5) under the rule; under
enforcement the lender gains 1 and the population services 3. -/
noncomputable def wOD2 (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (if l then -1 else -2) else if b = 1 then (if l then 2 else 5) else 0

/-- **Model OD₂.** -/
noncomputable abbrev cOD2 : Contract world := econS Bool Set.univ wOD2

/-- **The separation premise of `odious_debt_not_enforced` is needed.** Where the lender is poorer than the population
even after enforcement, enforcement is justified: the cautious chooser objects to the rule
(`debt_not_rejected_of_growth`). -/
theorem odious_separation_needed : Shift cOD2 Lender Next false true 1 3 ∧ cOD2.Justified true ∧
    BadMinority cOD2 := by
  have hS : Shift cOD2 Lender Next false true 1 3 := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD2]
    · obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD2]
    · obtain rfl : b = 2 := two_of (fun h => h1 (by simp [Lender, h])) (fun h => h2 (by simp [Next, h]))
      norm_num [wOD2]
  have hnot := debt_not_rejected_of_growth hS (m := 0)
    (fun s b hb => by
      show wOD2 true s b ≤ 0
      obtain rfl : b = 0 := Finset.mem_singleton.1 hb
      norm_num [wOD2])
    (fun s b hb => by
      show 0 ≤ wOD2 true s b
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      norm_num [wOD2])
    (by norm_num) ⟨0, by simp [Lender]⟩
  refine ⟨hS, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, econS_badMinority⟩
  cases l'
  · exact hnot hsup
  · exact superior_irrefl _ hsup

/-! ### Model RS: collective action clauses -/

/-- Welfare in model RS. With the clause (`true`) the creditors (beings 0 and 2) have 2 and the polity's later being
0 in every state; without it, in the distress state 0 the restructuring fails: the creditors recover 1 less and the
polity bears 1 more. -/
noncomputable def wRS (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  (if b = 1 then 0 else 2) - (if l = false ∧ s = 0 then 1 else 0)

/-- **Model RS.** -/
noncomputable abbrev cRS : Contract world := econS Bool Set.univ wRS

/-- **Premise RS is consistent with G3, and the clause bites** (`cac_superior`). -/
theorem cac_model : Restructure cRS Pres Next false true 1 2 1 (fun s => s = 0) ∧ cRS.Superior true false ∧
    ¬ cRS.Justified false ∧ BadMinority cRS := by
  have hR : Restructure cRS Pres Next false true 1 2 1 (fun s => s = 0) := by
    refine ⟨by decide, by norm_num, by norm_num, fun s b hb => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_⟩
    · show wRS false s b = wRS true s b - _
      fin_cases b <;> simp [Pres] at hb
      all_goals by_cases hs : s = 0 <;> norm_num [wRS, hs]
    · show wRS false s b = wRS true s b - _
      obtain rfl : b = 1 := Finset.mem_singleton.1 hb
      by_cases hs : s = 0 <;> norm_num [wRS, hs]
    · fin_cases b <;> simp [Pres, Next] at h1 h2
  have h := cac_superior hR 0 rfl (Or.inl ⟨by norm_num, 0, by simp [Pres]⟩) (Set.mem_univ _)
  exact ⟨hR, h.1, h.2, econS_badMinority⟩

/-! ### Model SA: sanctions on beings, not polities -/

/-- The polity of model SA: beings 0 (its responsible official) and 1 (a later being); being 2 is abroad. -/
def Pol : Finset B3 := {0, 1}

/-- The responsible being of model SA. -/
def Resp : Finset B3 := {0}

/-- Welfare in model SA: the polity-wide sanction (`false`) costs beings 0 and 1 one each; the targeted one (`true`)
only being 0. -/
noncomputable def wSA (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if b = 0 then -1 else if b = 1 ∧ l = false then -1 else 0

/-- **Model SA.** -/
noncomputable abbrev cSA : Contract world := econS Bool Set.univ wSA

/-- **Targeted sanctions bite, consistently with G3** (`targeted_sanction_superior`). -/
theorem sanction_model : cSA.Superior true false ∧ ¬ cSA.Justified false ∧ BadMinority cSA := by
  have h := targeted_sanction_superior (C := cSA) (H := Pol) (R := Resp) (σ := 1)
    (fun s b hb hr => by
      show wSA false s b = wSA true s b - 1
      obtain rfl : b = 1 := by fin_cases b <;> simp_all [Pol, Resp]
      norm_num [wSA])
    (fun s b hb => by
      show wSA false s b = wSA true s b
      fin_cases b <;> simp [Pol, Resp] at hb
      all_goals norm_num [wSA])
    (by norm_num) ⟨1, by simp [Pol], by simp [Resp]⟩ (Set.mem_univ _)
  exact ⟨h.1, h.2, econS_badMinority⟩

/-! ### Model UC: user charges, with transfers -/

/-- Base welfare in model UC (over `Lex.Insolvency`'s model with transfers): free provision (`false`) gives every being
0; the charge at marginal cost (`true`) adds the surplus 1 that free provision wastes (`free_wastes`), here to being 0. -/
noncomputable def baseUC (l : Bool) (_ : Fin 3) (b : Insolvency.Models.B) : ℝ := if l ∧ b = 0 then 1 else 0

/-- **Free provision is rejected given transfers, consistently with G3** (`Contract.not_justified_of_redistribution`):
the law that charges marginal cost raises the group's total in every state, and its gain can be shared out. -/
theorem charge_model : Transfers (Insolvency.Models.mkT baseUC) Finset.univ ∧
    ¬ (Insolvency.Models.mkT baseUC).Justified (false, 0) ∧ BadMinority (Insolvency.Models.mkT baseUC) := by
  have hT := Insolvency.Models.mkT_transfers baseUC
  refine ⟨hT, ?_, Insolvency.Models.mk3u_badMinority⟩
  refine not_justified_of_redistribution (G := Finset.univ) (l' := (true, 0))
    (hT _ (Insolvency.Models.mkT_zero_feasible baseUC true)) (fun s b hb => absurd (Finset.mem_univ b) hb)
    (fun s => ?_) ⟨0, ?_⟩
  · show ∑ b, (baseUC false s b + (0 : Fin 3 → Insolvency.Models.B → ℝ) s b) ≤
      ∑ b, (baseUC true s b + (0 : Fin 3 → Insolvency.Models.B → ℝ) s b)
    simp [baseUC]
  · show ∑ b, (baseUC false 0 b + (0 : Fin 3 → Insolvency.Models.B → ℝ) 0 b) <
      ∑ b, (baseUC true 0 b + (0 : Fin 3 → Insolvency.Models.B → ℝ) 0 b)
    simp [baseUC]

/-! ### The brake's unamendability, in a model -/

/-- **The unamendable core of the brake is consistent** (`brake_unamendable`; `Lex.WeightedSupermajority`'s model: an
individual and an AI lineage of two copies vote, an individual of the next generation has no vote and loses 3 if the
repeal passes): "never" is justified, and every justified quota law never passes the repeal. -/
theorem brake_model :
    (WeightedSupermajority.Models.contract 2 1 3 0).Justified ((WeightedSupermajority.Models.vote 2 1 3 0).law 2) ∧
      ∀ θ, (WeightedSupermajority.Models.contract 2 1 3 0).Justified ((WeightedSupermajority.Models.vote 2 1 3 0).law θ)
        → ∀ s, ¬ (WeightedSupermajority.Models.vote 2 1 3 0).pass θ s :=
  WeightedSupermajority.Models.unamendable_model

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Shift := Contract.Shift
@[deprecated (since := "2026-12-11")] alias Shift.out := Contract.Shift.out
@[deprecated (since := "2026-12-11")] alias Shift.netGain_eq := Contract.Shift.netGain_eq
@[deprecated (since := "2026-12-11")] alias Shift.regressive := Contract.Shift.regressive
@[deprecated (since := "2026-12-11")] alias Shift.regressive_back := Contract.Shift.regressive_back
@[deprecated (since := "2026-12-11")] alias mass_pos := Contract.mass_pos

end Lex.PublicDebt
