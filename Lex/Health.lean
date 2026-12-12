/-
Lex.Health: health law derived from the veil. `threshold_optimal` is the core's `Lex.threshold_optimal`, and `weakest`, `bestShot` (with
`weakest_le`, `le_weakest`) the core's aggregation vocabulary `Lex.Aggregate`. Articles 006.33 (approval before sale), 006.38 (health
care), 006.45 (public health) and 008.14 (global health).

IMPORTS. `Lex.Insurance`, `Lex.CostBenefit`, `Lex.Accountability`, `Lex.Bottlenecks`, `Lex.Freedom`,
`Lex.EqualRights` and `Lex.MarketFailures`.

PREMISES. The veil (`Contract.Justified`, the one normative axiom); G1–G3 (every veil model is built with
`Worlds.Kinds.mk`: three actors, one bad in each state, so G3 holds, `Worlds.Kinds.mk_badMinority`); I1 and I2
(a seller tests, a provider recommends, an infected being reports, a polity notifies, exactly when it pays it); the
paternalism rules above the veil (`Contract.ExAnteFreedomStrict`; no hard paternalism over the competent, soft
measures first); the code's choices that suffering counts unweighted by standing (P5, step 0) and that a copy's claim is
diluted (A6); the transfers premise (`Contract.Transfers`) where a regime comparison is by total cost. Every result
holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise. "Clean
model" marks a statement about real numbers or real functions, proved for all values, without the veil.

WHAT IS DERIVED

(1) Approval before sale (006.33; Peltzman 1973). Approval is Shavell's ex ante regulation, with the office's costs
  counted in both directions: its administration `r`, the expected value lost by wrongly refusing good products
  (type I) `e`, the extra delay it imposes beyond the test itself (the drug lag) `lag`, and the residual harm of
  wrongly approving bad ones (type II, `p₁ h`). Exactly: approval has the lower social cost iff either liability
  cannot deter and `c + (r + e + lag) < (p₀ - p₁) h + p₀ k`, or liability deters and `r + e + lag < p₁ k`
  (`approval_iff`, from `CostBenefit.shavell`). Liability cannot deter where the harm exceeds what can be collected
  (`not_deters_of_assets`) or no suit can succeed (harm delayed beyond the seller's horizon, causation unprovable:
  `not_deters_of_no_suit`). Where liability deters approval adds only its own costs (`approval_not_better_of_deters`);
  where it does not, approval is better exactly while the lag is below a bound (`drug_lag_bound`). An office blamed
  only for the errors that are seen (harm from approved products) chooses a standard at least as strict, in forgone
  benefit, as the social optimum (`office_overstrict`): both errors must be counted. Behind the veil, given
  transfers, the costlier regime is rejected (`liability_rejected`, `approval_rejected_of_deters`, through
  `Contract.costlier_not_justified`).

(2) Arrow (1963) (006.38(a)). Illness is a risk: insurance against it at a fair price is preferred by every concave
  valuation (`Insurance.eu_fair_le`), and the insurance before birth is lost if types are known first
  (`Insurance.hirshleifer`); the mandatory community-rated basic policy is `Insurance.mandate_superior`.
  New here, the agency side: a provider who weighs the patient's net benefit (weight `α > 0`) and its own margin `m`
  recommends exactly the efficient treatments iff its margin is neutral (`neutral_aligns`); a positive margin
  (fee-for-service) induces treatments worth less than they cost (`induced_demand`), a negative one (capitation)
  withholds treatments worth more (`capitation_withholds`).

(3) The basic package (006.38(b)). With `k` the cost–benefit threshold of 006.05 (`Lex.CostBenefit`), the package of
  the treatments whose benefit is at least `k` times their cost maximizes the net benefit over every package
  (`threshold_optimal`, `package_optimal`); adding a treatment above the threshold raises it (`package_add`),
  dropping one below raises it (`package_drop`); behind the veil, given transfers, a package that omits a treatment
  above the threshold is rejected (`omission_not_justified`). Suffering relieved counts unweighted by standing:
  a treatment whose relief of suffering alone clears the threshold is in, whatever the being's standing
  (`inPackage_of_relief`), while weighting the relief by standing would exclude it (`weighting_relief_excludes`).

(4) Scarce treatments and organs (006.38(c)). Between two beings of equal chance who would be equally well off
  untreated, giving an indivisible treatment to the one who gains more is superior for every chooser (weakly, the
  utilitarian strictly) (`byBenefit_superior`, `byBenefit_not_justified`); where benefits are equal the veil cannot
  tell a fair draw from a fixed assignment and the equal-rights step picks the draw (`EqualRights.Worlds`, cited).
  Where the one who gains less is worse off untreated, the choosers split (`Models.urgency_split`): the utilitarian
  gives by benefit, the cautious chooser by urgency. A price paid to competent donors never lowers supply
  (`paidSupply_mono`), consistent with the rule allowing organ sales after the soft measures (Lex.ContractsII).

(5) Vaccination (006.45(a)). A subsidy equal to the external benefit makes the beings who vaccinate exactly the
  efficient ones (`subsidy_implements`; Brito, Sheshinski and Intriligator 1991) and the subsidized outcome maximizes
  the surplus over every set of vaccinated beings (`subsidy_optimal`); without it, coverage is too low
  (`unsubsidized_underprovides`). Where the private benefit falls with prevalence (at most `k π`), demand vanishes
  below the prevalence `c / k` (`demand_vanishes`) and nobody vaccinates in the disease-free state
  (`disease_free_unsustained`): private vaccination never eradicates (Geoffard and Philipson 1997). The mandate
  condition, exactly: a mandate beats the best subsidy iff the value only universal coverage brings exceeds what
  the compelled beings lose (`mandate_beats_subsidy_iff`). Under the paternalism rules a mandate stands where lifting it for
  one being leaves others below the protected level (`vaccineMandate_stands`, from `Contract.mandate_stands`), and
  breaks them where the vaccine protects only its holder (`selfProtecting_mandate_breaks_rule`, from
  `Contract.selfMandate_breaks_rule`): a mandate rests on harm to others only.

(6) Isolation before quarantine; compensation (006.45(b)). Quarantine of `n` exposed beings costs less than isolating
  those who test positive iff `(n - σ k) d < (1 - σ) k h` (`quarantine_better_iff`); with tests that separate the
  infected (`σ = 1`) it never does (`isolation_of_perfect_test`), strictly when some exposed are uninfected
  (`isolation_strict`). Behind the veil a measure that burdens beings it does not need to is rejected
  (`quarantine_not_justified`). Compensation from general revenue is insurance every concave valuation prefers
  (`compensation_preferred`), and it is what makes reporting pay: a self-interested infected being reports iff its
  uncompensated loss is at most the expected sanction (`reports_iff`, `full_compensation_reports`); without
  compensation it hides (`hides_of_uncompensated`, I1).

(7) Pandemic powers (006.45(c)). They lapse as every emergency power does: the optimal duration `A / K` beats every
  other, unlimited powers included (`pandemicPowers_sunset`, from `Accountability.sunset_strict`), and renewal by
  another office is worth it iff `c < p (1 - p) H` (`pandemicRenewal_by_other`).

(8) Global health (008.14). Surveillance is a weakest-link good: one polity that does not notify sets the common
  level to zero (`one_defector`), and raising any polity above the weakest adds nothing (`raise_nonweakest`). A
  polity whose loss from notifying (trade and travel measures) exceeds its own benefit does not notify
  (`defects`). Budget-balanced transfers that make notifying pay for every polity exist iff the total benefit covers
  the total loss (`reporting_compensable`, `compensable_needs_surplus`): notification is required and compensated.
  Vaccine development is best-shot: one project at the frontier gives the common value (`bestShot_one_suffices`), so
  funding is pooled. Scarce doses go by deaths averted per dose, with no regard to place (`threshold_optimal`, as for
  the package).

PREMISES INTRODUCED, each shown consistent and needed (section 9):
* Liability cannot deter (approval): consistent (`Models.approval_results`), needed (`Models.deterring_results`;
  clean: `approval_not_better_of_deters`).
* The lag bound (approval): needed (`Models.approval_results`, the lagged law; clean: `lag_needed_example`).
* Equal baselines (allocation by benefit): consistent (`Models.benefit_results`), needed (`Models.urgency_split`).
* Transmission (the mandate's lift harms others): consistent (`Models.mandate_results`), needed
  (`Insurance.Models.m5_results`, a mandate that protects only its holder).
* Tests that separate the infected (isolation): consistent (`Models.isolation_results`), needed
  (`Models.missed_results`: with a missed case quarantine is justified and isolation is not).
* Surplus for compensated notification: needed and sufficient (`reporting_compensable`,
  `compensable_needs_surplus`).

NOT DERIVABLE, AND THE SUGGESTED RANK
1. Benefit against urgency where the one who gains more is better off untreated: the choosers split
   (`Models.urgency_split`). Rank: DEFAULT below the veil: medical benefit (the expected gain over no treatment, the
   loss from waiting included), with suffering relieved counted unweighted (step 0); the alternative is priority to
   the worse off (the cautious chooser's choice).
2. Where the lag lies between the bounds, the veil's verdict depends on the numbers; the office decides by
   `approval_iff` on evidence, its errors counted both ways.
3. The coverage that eradication needs, and the value of reaching it: facts for the office, not derivable here; the
   mandate condition says how they are used.

CHOICES MADE
1. Approval only where liability cannot deter, by `approval_iff`, with type I errors and the lag counted; strict
   liability with compulsory insurance elsewhere and beside approval. 2. Provider payment neutral at the margin
   between treatments, or recommendation separated from supply. 3. The basic package by the cost–benefit threshold,
   suffering unweighted, kind-blind. 4. Scarce treatments by medical benefit (DEFAULT), ties by a fair draw,
   a copy's ticket diluted (A6); organs from paid competent donors allowed, public allocation by benefit;
   posthumous donation by an opt-out default. 5. Vaccination: subsidy first; a mandate only by
   `mandate_beats_subsidy_iff` and only for transmissible disease, enforced by fines or exclusion from shared
   settings, never by force; injury compensated. 6. Isolation first; quarantine only where tests cannot separate;
   every burden compensated from general revenue. 7. Pandemic powers declared by an independent declarer, lapsing,
   renewed only by another office. 8. Notification required and compensated; development pooled; doses by benefit.
-/
import Lex.Insurance
import Lex.CostBenefit
import Lex.Accountability
import Lex.Bottlenecks
import Lex.Freedom
import Lex.EqualRights
import Lex.MarketFailures

open Finset Filter

namespace Lex.Health

open Contract (not_superior_of_floor superior_of_floor not_superior_of_lt not_superior_of_le not_justified_of_better
  superior_of_paretoBetter superior_irrefl total Transfers)

/-! ## 1. Approval before sale (006.33) -/

section Approval

/-- **The social cost of approval before sale.** The efficient test costs `c` (its own time included); after
approval the harm `h` comes with chance `p₁` (the office's type II errors); the office costs `r`, its wrongful refusals
of good products cost `e` in expectation (type I errors), and the delay it adds beyond the test (the drug lag,
Peltzman 1973) costs `lag`. It is Shavell's regulation (`CostBenefit.costReg`) with the office's cost `r + e + lag`. -/
noncomputable def costApprove (c p₁ h r e lag : ℝ) : ℝ := CostBenefit.costReg c p₁ h (r + e + lag)

/-- **Approval before sale, exactly** (clean model). Approval has a lower social cost than liability alone iff either
liability cannot deter the seller from selling untested (`¬ Deters`) and the test with all of the office's costs is
below the harm it prevents plus the suits it avoids, or liability deters and the office costs less than the suits.
Both errors of the office count: `e` (good products refused) and `p₁ h` (bad products approved); so does the lag. -/
theorem approval_iff {c Δb q A h p₀ p₁ k r e lag : ℝ} :
    costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) ↔
      (¬ CostBenefit.Deters c Δb q A h ∧ c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) ∨
      (CostBenefit.Deters c Δb q A h ∧ r + e + lag < p₁ * k) :=
  CostBenefit.shavell

/-- **Liability cannot deter where the harm exceeds what can be collected** (clean model). If the seller's assets
`A`, times its chance of being sued and the cut in the chance of harm it judges, fall short of the test's cost, no
liability deters it, whatever the harm. -/
theorem not_deters_of_assets {c Δb q A h : ℝ} (hΔb : 0 ≤ Δb) (hq : 0 ≤ q) (hA : Δb * (q * A) < c) :
    ¬ CostBenefit.Deters c Δb q A h := by
  intro hD
  have hD' : c ≤ Δb * CostBenefit.liabPerHarm q A h := hD
  have h1 : CostBenefit.liabPerHarm q A h ≤ q * A := mul_le_mul_of_nonneg_left (min_le_right _ _) hq
  have h2 := mul_le_mul_of_nonneg_left h1 hΔb
  linarith

/-- **Liability cannot deter where no suit can succeed** (clean model): harm that appears beyond the seller's horizon,
or whose cause cannot be proved, leaves the chance of a successful suit at zero, and then no test that costs anything
is induced. -/
theorem not_deters_of_no_suit {c Δb A h : ℝ} (hc : 0 < c) : ¬ CostBenefit.Deters c Δb 0 A h := by
  intro hD
  have hD' : c ≤ Δb * CostBenefit.liabPerHarm 0 A h := hD
  rw [CostBenefit.liabPerHarm, zero_mul, mul_zero] at hD'
  linarith

/-- **Where liability deters, approval adds only its own costs** (clean model): unless the office costs less than the
suits it saves, approval is not cheaper. -/
theorem approval_not_better_of_deters {c Δb q A h p₀ p₁ k r e lag : ℝ} (hD : CostBenefit.Deters c Δb q A h)
    (hk : p₁ * k ≤ r + e + lag) :
    ¬ costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) := by
  rw [approval_iff]
  rintro (⟨hn, -⟩ | ⟨-, hlt⟩)
  · exact hn hD
  · linarith

/-- **The drug lag bound** (clean model; Peltzman). Where liability cannot deter, approval is cheaper exactly while the
lag it adds is below the harm prevented plus the suits avoided, less the test, the office and its type I errors. -/
theorem drug_lag_bound {c Δb q A h p₀ p₁ k r e lag : ℝ} (hD : ¬ CostBenefit.Deters c Δb q A h) :
    costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) ↔
      lag < (p₀ - p₁) * h + p₀ * k - c - r - e := by
  rw [approval_iff]
  constructor
  · rintro (⟨-, hlt⟩ | ⟨hd, -⟩)
    · linarith
    · exact absurd hd hD
  · intro hl
    exact Or.inl ⟨hD, by linarith⟩

/-- **The lag is a real cost** (clean model, the premise of `drug_lag_bound` needed): with no suit possible (so
liability cannot deter), a test costing `1` that cuts the chance of a harm `10` from `1/2` to `1/10`, approval with a
lag of `1` is cheaper than liability (`3 < 5`), and with a lag of `4` it is not (`6 > 5`). -/
theorem lag_needed_example :
    ¬ CostBenefit.Deters 1 (2 / 5) 0 0 10 ∧
    costApprove 1 (1 / 10) 10 0 0 1 < CostBenefit.costLiab 1 (1 / 2) (1 / 10) 10 0 (CostBenefit.liabCare 1 (2 / 5) 0 0 10) ∧
    ¬ costApprove 1 (1 / 10) 10 0 0 4 <
      CostBenefit.costLiab 1 (1 / 2) (1 / 10) 10 0 (CostBenefit.liabCare 1 (2 / 5) 0 0 10) := by
  have hD := not_deters_of_no_suit (c := 1) (Δb := 2 / 5) (A := 0) (h := 10) one_pos
  refine ⟨hD, (drug_lag_bound hD).2 (by norm_num), fun h => ?_⟩
  have := (drug_lag_bound hD).1 h
  norm_num at this

/-- **An office blamed only for the errors that are seen is too strict** (clean model). Let `f z` be the harm from
products approved under the standard `z` (seen, and blamed on the office) and `g z` the value lost by refusing or
delaying good ones (unseen). If the office's standard `zo` minimizes `f` and the social optimum `zs` minimizes
`f + g`, the office's standard loses at least as much from refusal and delay as the optimum does. Counting the errors
both ways is what removes the bias. -/
theorem office_overstrict {Z : Type*} {f g : Z → ℝ} {zo zs : Z} (ho : ∀ z, f zo ≤ f z)
    (hs : ∀ z, f zs + g zs ≤ f z + g z) : g zs ≤ g zo := by
  have h1 := ho zs
  have h2 := hs zo
  linarith

variable {W : World} {C : Contract W}

/-- **Behind the veil, liability alone is rejected where it cannot deter and approval costs less** (every chooser,
given transfers). The group `G` the regime affects has the total `κ s - p₀ (h + k)` under liability, where the
seller does not test, and `κ s - costApprove …` under approval; nobody outside `G` is worse off under approval. -/
theorem liability_rejected [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₀ p₁ h k r e lag : ℝ} (hT : Transfers C G) (hA : lA ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ s, total C G lL s = κ s - p₀ * (h + k)) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hcost : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) : ¬ C.Justified lL := by
  refine Contract.costlier_not_justified hT hA hout hL hAp ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

/-- **Behind the veil, approval is rejected where liability deters and the office costs more than the suits it saves**
(every chooser, given transfers). Under liability the seller tests itself (total `κ s - (c + p₁ (h + k))`). -/
theorem approval_rejected_of_deters [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₁ h k r e lag : ℝ} (hT : Transfers C G) (hL' : lL ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, total C G lL s = κ s - (c + p₁ * (h + k))) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hk : p₁ * k < r + e + lag) : ¬ C.Justified lA := by
  refine Contract.costlier_not_justified hT hL' hout hAp hL ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

end Approval

/-! ## 2. Arrow (1963): the agency side (006.38(a)) -/

section Agency

/-- A provider recommends a treatment of value `v` and cost `k` when its weight `α` on the patient's net benefit plus
its own margin `m` on the treatment is not negative. -/
def Recommends (α v k m : ℝ) : Prop := 0 ≤ α * (v - k) + m

/-- **Neutral payment aligns** (clean model): with no margin on the treatment, a provider who cares at all about the
patient (`α > 0`) recommends exactly the treatments worth their cost. -/
theorem neutral_aligns {α v k : ℝ} (hα : 0 < α) : Recommends α v k 0 ↔ k ≤ v := by
  unfold Recommends
  rw [add_zero]
  constructor
  · intro h
    have := (mul_nonneg_iff_of_pos_left hα).1 h
    linarith
  · intro h
    exact mul_nonneg hα.le (sub_nonneg.2 h)

/-- **Fee-for-service induces demand** (clean model; Arrow's information asymmetry): with a positive margin, a provider
recommends a treatment worth less than it costs (by `m / (2 α)`). -/
theorem induced_demand {α k m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    k - m / (2 * α) < k ∧ Recommends α (k - m / (2 * α)) k m := by
  refine ⟨by have := div_pos hm (mul_pos two_pos hα); linarith, ?_⟩
  unfold Recommends
  have e : α * (k - m / (2 * α) - k) = -(m / 2) := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Capitation withholds** (clean model): with a negative margin, a provider does not recommend a treatment worth
more than it costs (by `-m / (2 α)`). -/
theorem capitation_withholds {α k m : ℝ} (hα : 0 < α) (hm : m < 0) :
    k < k + -m / (2 * α) ∧ ¬ Recommends α (k + -m / (2 * α)) k m := by
  refine ⟨by have := div_pos (neg_pos.2 hm) (mul_pos two_pos hα); linarith, ?_⟩
  unfold Recommends
  have e : α * (k + -m / (2 * α) - k) = -(m / 2) := by
    field_simp
    ring
  rw [e]
  linarith

end Agency

/-! ## 3. The basic package (006.38(b)) -/

section Package

open Classical in
/-- **The basic package by the cost–benefit threshold** (clean model). With `g i` the benefit of treatment `i`, `c i`
its cost and `k` the threshold (the welfare value of a unit of public money, 006.05), the package of the treatments
with `k c i ≤ g i` has the largest net benefit `∑ (g i - k c i)` of all packages. -/
theorem package_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (g c : ι → ℝ) (k : ℝ) :
    ∑ i ∈ S, (g i - k * c i) ≤ ∑ i ∈ U.filter (fun i => 0 ≤ g i - k * c i), (g i - k * c i) :=
  Lex.threshold_optimal U S hS fun i => g i - k * c i

/-- **Adding a treatment above the threshold raises the package's net benefit** (clean model). -/
theorem package_add {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) {g c : ι → ℝ} {k : ℝ}
    (hpos : 0 < g i - k * c i) : ∑ j ∈ S, (g j - k * c j) < ∑ j ∈ insert i S, (g j - k * c j) := by
  rw [Finset.sum_insert hi]
  linarith

/-- **Dropping a treatment below the threshold raises the package's net benefit** (clean model). -/
theorem package_drop {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∈ S) {g c : ι → ℝ} {k : ℝ}
    (hneg : g i - k * c i < 0) : ∑ j ∈ S, (g j - k * c j) < ∑ j ∈ S.erase i, (g j - k * c j) := by
  rw [← Finset.add_sum_erase S _ hi]
  linarith

/-- **Suffering relieved counts unweighted** (clean model; P5, step 0). The benefit of a treatment is its
standing-weighted gain `σ a` (`σ` the standing weight, `a` the gain) plus the suffering it relieves `s`, counted at
full weight. If the relief alone clears the threshold, the treatment is in the package, whatever the standing. -/
theorem inPackage_of_relief {σ a s k c : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hs : k * c ≤ s) : 0 ≤ σ * a + s - k * c := by
  nlinarith [mul_nonneg hσ ha]

/-- **Weighting relief by standing would exclude it** (clean model): a being of half standing, a treatment that
relieves suffering `2` at cost `1`, threshold `3/2`. Unweighted it is in; weighted by standing it is out. -/
theorem weighting_relief_excludes :
    0 ≤ (1 / 2 : ℝ) * 0 + 2 - 3 / 2 * 1 ∧ ¬ (0 ≤ (1 / 2 : ℝ) * 0 + 1 / 2 * 2 - 3 / 2 * 1) := by
  norm_num

variable {W : World} {C : Contract W}

open Classical in
/-- **A package that omits a treatment above the threshold is rejected** (every chooser, given transfers). The group
`G` covered has the total `κ s` plus the package's net benefit; the threshold package is feasible; nobody outside `G`
is worse off under it. -/
theorem omission_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law} {κ : C.State → ℝ}
    {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {i : ι}
    (hT : Transfers C G) (hP : lP ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hS : S ⊆ U) (hiU : i ∈ U) (hiS : i ∉ S) (hpos : 0 < g i - k * c i)
    (hlS : ∀ s, total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) :
    ¬ C.Justified lS := by
  have h1 := package_add (S := S) (g := g) (c := c) (k := k) hiS hpos
  have h2 := package_optimal U (insert i S) (Finset.insert_subset hiU hS) g c k
  exact Contract.costlier_not_justified (κ := κ) (x := -∑ j ∈ S, (g j - k * c j))
    (y := -∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) hT hP hout
    (fun s => by rw [hlS s]; ring) (fun s => by rw [hlP s]; ring) (by linarith)

end Package

/-! ## 4. Scarce treatments and organs (006.38(c)) -/

section Allocation

variable {W : World} {C : Contract W}

/-- **By benefit** (every chooser weakly, the utilitarian strictly). Two beings `x`, `y` of equal chance behind the
veil would be equally well off untreated (`β s`). One indivisible treatment: under `lA` it goes to `x`, who gains `gA`;
under `lB` to `y`, who gains `gB < gA`; nobody else is better off under `lB`. Then `lA` is superior. -/
theorem byBenefit_superior [Nonempty C.State] {lA lB : C.Law} {x y : W.Being} {β : C.State → ℝ} {gA gB : ℝ}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hgB : 0 ≤ gB) (hg : gB < gA)
    (hAx : ∀ s, C.welfare lA s x = β s + gA) (hAy : ∀ s, C.welfare lA s y = β s)
    (hBx : ∀ s, C.welfare lB s x = β s) (hBy : ∀ s, C.welfare lB s y = β s + gB)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) : C.Superior lA lB := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  refine Contract.superior_of_pair hxy hch (fun s => Or.inr ⟨Or.inr ⟨?_, ?_⟩, ?_⟩) hrest ⟨s₀, ?_⟩
  · rw [hBx, hAx]
    linarith
  · exact le_of_eq ((hBx s).trans (hAy s).symm)
  · rw [hBx, hBy, hAx, hAy]
    linarith
  · rw [hBx, hBy, hAx, hAy]
    linarith

/-- **Allocation against benefit is not justified** where allocation by benefit is feasible (the premises of
`byBenefit_superior`). -/
theorem byBenefit_not_justified [Nonempty C.State] {lA lB : C.Law} {x y : W.Being} {β : C.State → ℝ} {gA gB : ℝ}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hgB : 0 ≤ gB) (hg : gB < gA)
    (hAx : ∀ s, C.welfare lA s x = β s + gA) (hAy : ∀ s, C.welfare lA s y = β s)
    (hBx : ∀ s, C.welfare lB s x = β s) (hBy : ∀ s, C.welfare lB s y = β s + gB)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) (hf : lA ∈ C.feasible) :
    ¬ C.Justified lB :=
  Contract.not_justified_of_superior hf (byBenefit_superior hxy hch hgB hg hAx hAy hBx hBy hrest)

open Classical in
/-- **A price paid to donors never lowers supply** (clean model). Donors give when the price is at least their
reservation value `r i` (I1); raising the price from `P` to `P'` keeps every donor and may add some. This is the supply
side of the rule on organ sales (sales by competent donors after the soft measures, Lex.ContractsII); allocation of the supply the public
scheme procures stays by benefit (`byBenefit_superior`). -/
theorem paidSupply_mono {ι : Type*} (U : Finset ι) (r : ι → ℝ) {P P' : ℝ} (h : P ≤ P') :
    U.filter (fun i => r i ≤ P) ⊆ U.filter (fun i => r i ≤ P') ∧
      (U.filter (fun i => r i ≤ P)).card ≤ (U.filter (fun i => r i ≤ P')).card := by
  have hsub : U.filter (fun i => r i ≤ P) ⊆ U.filter (fun i => r i ≤ P') := fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans h⟩
  exact ⟨hsub, Finset.card_le_card hsub⟩

end Allocation

/-! ## 5. Vaccination (006.45(a)) -/

section Vaccination

open Classical in
/-- **The subsidy that equals the external benefit implements the efficient coverage** (clean model; Brito,
Sheshinski and Intriligator 1991). Being `i` vaccinates when its private benefit `b i` plus the subsidy is at least
the cost `c` (I1); with the subsidy equal to the external benefit `e`, those who vaccinate are exactly those whose
social net benefit `b i + e - c` is not negative. -/
theorem subsidy_implements {ι : Type*} (U : Finset ι) (b : ι → ℝ) (c e : ℝ) :
    U.filter (fun i => c ≤ b i + e) = U.filter (fun i => 0 ≤ b i + e - c) := by
  ext i
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

open Classical in
/-- **The subsidized outcome maximizes the surplus** (clean model): no set of vaccinated beings has a larger social
net benefit than the set that vaccinates under the subsidy `e`. -/
theorem subsidy_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (b : ι → ℝ) (c e : ℝ) :
    ∑ i ∈ S, (b i + e - c) ≤ ∑ i ∈ U.filter (fun i => c ≤ b i + e), (b i + e - c) := by
  rw [subsidy_implements]
  exact Lex.threshold_optimal U S hS fun i => b i + e - c

open Classical in
/-- **Without the subsidy coverage is too low** (clean model). Every being that vaccinates unsubsidized
(`c ≤ b i`) is in the efficient set; and if some being's private benefit is below the cost but its social benefit is
above it, the unsubsidized outcome has strictly less surplus. -/
theorem unsubsidized_underprovides {ι : Type*} (U : Finset ι) (b : ι → ℝ) {c e : ℝ} {i : ι}
    (hi : i ∈ U) (hpriv : b i < c) (hsoc : c < b i + e) :
    U.filter (fun j => c ≤ b j) ⊆ U.filter (fun j => c ≤ b j + e) ∧
      ∑ j ∈ U.filter (fun j => c ≤ b j), (b j + e - c) < ∑ j ∈ U.filter (fun j => c ≤ b j + e), (b j + e - c) := by
  have hsub : U.filter (fun j => c ≤ b j) ⊆ U.filter (fun j => c ≤ b j + e) := fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  refine ⟨hsub, ?_⟩
  rw [← Finset.sum_sdiff hsub]
  have hmem : i ∈ U.filter (fun j => c ≤ b j + e) \ U.filter (fun j => c ≤ b j) := by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hi, hsoc.le⟩, fun h => absurd h.2 (not_le.2 hpriv)⟩
  have hnn : ∀ j ∈ U.filter (fun j => c ≤ b j + e) \ U.filter (fun j => c ≤ b j), 0 ≤ b j + e - c := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    linarith [hj.1.2]
  have := Finset.single_le_sum hnn hmem
  linarith

/-- **Private demand vanishes as the disease recedes** (clean model; Geoffard and Philipson 1997). If a being's
private benefit from vaccination at prevalence `π` is at most `k π`, then below the prevalence `c / k` no being's
benefit reaches the cost. -/
theorem demand_vanishes {ι : Type*} (b : ℝ → ι → ℝ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hb : ∀ π i, 0 ≤ π → b π i ≤ k * π) : 0 < c / k ∧ ∀ π, 0 ≤ π → π < c / k → ∀ i, b π i < c := by
  refine ⟨div_pos hc hk, fun π hπ hlt i => ?_⟩
  have h1 : k * π < c := by
    rw [lt_div_iff₀ hk, mul_comm] at hlt
    exact hlt
  exact (hb π i hπ).trans_lt h1

open Classical in
/-- **Private vaccination never eradicates** (clean model; Geoffard and Philipson). In the disease-free state nobody
vaccinates voluntarily, so whatever coverage is needed to keep the disease out is not kept. -/
theorem disease_free_unsustained {ι : Type*} (U : Finset ι) (b : ℝ → ι → ℝ) {k c : ℝ} (hc : 0 < c)
    (hb : ∀ π i, 0 ≤ π → b π i ≤ k * π) : U.filter (fun i => c ≤ b 0 i) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun i _ => not_le.2 ?_
  have := hb 0 i le_rfl
  rw [mul_zero] at this
  linarith

open Classical in
/-- **The mandate condition, exactly** (clean model). With `f i = b i + e - c` each being's social net benefit, the
best subsidy reaches the beings with `0 ≤ f i` (`subsidy_implements`) but not the coverage that brings the further
value `E` (eradication, or the protection of those who cannot be vaccinated). A universal mandate has the surplus
`∑ f + E`. It beats the subsidy iff `E` exceeds the net loss of the beings it compels. -/
theorem mandate_beats_subsidy_iff {ι : Type*} (U : Finset ι) (f : ι → ℝ) (E : ℝ) :
    ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i < ∑ i ∈ U, f i + E ↔
      ∑ i ∈ U.filter (fun i => ¬ 0 ≤ f i), (-f i) < E := by
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => 0 ≤ f i) f, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W}

/-- **A vaccination mandate stands under the paternalism rule where the disease is transmitted** (`Contract.mandate_stands`).
If the mandate `l` protects every being at the level `t` in every state, and freeing `b` to refuse leaves some other
being below `t` in some state (it infects others), the cautious chooser strictly prefers the mandate even with `b`'s
own welfare floored wherever `b` can judge its own good: the curtailment protects others. -/
theorem vaccineMandate_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Contract.mandate_stands hfl hlow

/-- **A mandate for a vaccine that protects only its holder breaks the paternalism rule** (`Contract.selfMandate_breaks_rule`):
if freeing a competent `b` to refuse leaves every other being's welfare unchanged (no transmission, as with tetanus),
the curtailment is hard paternalism. Information and defaults are the tools there. -/
theorem selfProtecting_mandate_breaks_rule {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hcompt : ∀ s, compt s b)
    (hothers : ∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) :
    ¬ C.ExAnteFreedomStrict compt lift l :=
  Contract.selfMandate_breaks_rule hx hf hcompt hothers

end Vaccination

/-! ## 6. Isolation before quarantine; compensation (006.45(b)) -/

section Isolation

/-- The cost of isolating those who test positive: `k` infected among the exposed, the test finds each with chance
`σ`; each isolated being bears `d`; each case missed causes the onward harm `h`. -/
noncomputable def costIsolate (σ k d h : ℝ) : ℝ := σ * k * d + (1 - σ) * k * h

/-- The cost of quarantining all `n` exposed beings, each bearing `d`, with no case missed. -/
noncomputable def costQuarantine (n d : ℝ) : ℝ := n * d

/-- **Quarantine against isolation, exactly** (clean model): quarantine costs less iff the burden on the exposed it
adds, `(n - σ k) d`, is below the harm from the cases the tests miss, `(1 - σ) k h`. -/
theorem quarantine_better_iff {σ k d h n : ℝ} :
    costQuarantine n d < costIsolate σ k d h ↔ (n - σ * k) * d < (1 - σ) * k * h := by
  unfold costQuarantine costIsolate
  have e : (n - σ * k) * d = n * d - σ * k * d := by ring
  constructor <;> intro H <;> linarith

/-- **Where tests separate the infected, isolation** (clean model): with `σ = 1` and at least as many exposed as
infected, quarantine never costs less. -/
theorem isolation_of_perfect_test {k d h n : ℝ} (hkn : k ≤ n) (hd : 0 ≤ d) :
    ¬ costQuarantine n d < costIsolate 1 k d h := by
  rw [quarantine_better_iff]
  intro H
  nlinarith [mul_nonneg (sub_nonneg.2 hkn) hd]

/-- **... strictly, where some exposed are uninfected** (clean model). -/
theorem isolation_strict {k d h n : ℝ} (hkn : k < n) (hd : 0 < d) : costIsolate 1 k d h < costQuarantine n d := by
  unfold costIsolate costQuarantine
  nlinarith [mul_pos (sub_pos.2 hkn) hd]

/-- **Compensation is insurance** (clean model; every concave valuation `u`). A quarantine that costs a being `d` with
chance `p`, compensated from general revenue at the levy `p d` on everyone, is preferred to the uncompensated risk. -/
theorem compensation_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * u w + p * u (w - d) ≤ u (w - p * d) := by
  have key := hu.2 (Set.mem_univ w) (Set.mem_univ (w - d)) (sub_nonneg.2 hp1) hp0 (by ring)
  simp only [smul_eq_mul] at key
  rwa [show (1 - p) * w + p * (w - d) = w - p * d by ring] at key

/-- **Reporting pays exactly when the uncompensated loss is at most the expected sanction** (clean model). An infected
being that reports bears the isolation loss `d` less the compensation `comp`; one that hides bears the expected
sanction `πF`. -/
theorem reports_iff {d comp πF : ℝ} : -πF ≤ -d + comp ↔ d - comp ≤ πF := by
  constructor <;> intro h <;> linarith

/-- **Full compensation makes reporting pay** (clean model) whatever the sanction, so no sanction on the sick is
needed. -/
theorem full_compensation_reports {d πF : ℝ} (hF : 0 ≤ πF) : -πF ≤ -d + d := by
  linarith

variable {W : World} {C : Contract W}

/-- **Without compensation a self-interested infected being hides** (I1): if the uncompensated loss exceeds the
expected sanction, it does not report. -/
theorem hides_of_uncompensated {l : C.Law} {s : C.State} {b : W.Being} {report hide : C.Action} {d comp πF : ℝ}
    (hb : W.actor b) (hs : C.selfish s b) (hr : C.payoffIf l s b report = -d + comp)
    (hh : C.payoffIf l s b hide = -πF) (hlt : πF < d - comp) : C.act l s b ≠ report :=
  Contract.act_ne_of_lt hb hs (a' := hide) (by rw [hr, hh]; linarith)

/-- **A measure that burdens beings it need not burden is rejected** (every chooser). If isolation `lI` leaves every
being at least as well off as quarantine `lQ` in every state, and some (an exposed, uninfected being) strictly
better, `lI` is superior and `lQ` is not justified. -/
theorem quarantine_not_justified {lI lQ : C.Law} (hI : lI ∈ C.feasible)
    (hle : ∀ s b, C.welfare lQ s b ≤ C.welfare lI s b) (hlt : ∃ s b, C.welfare lQ s b < C.welfare lI s b) :
    C.Superior lI lQ ∧ ¬ C.Justified lQ :=
  ⟨superior_of_paretoBetter ⟨hle, hlt⟩, not_justified_of_better hI hle hlt⟩

end Isolation

/-! ## 7. Pandemic powers (006.45(c)) -/

section Powers

/-- **Pandemic powers lapse** (`Accountability.sunset_strict`): with `A` the expected net use of the powers at the
start and `K > 0` the rate at which it falls (the emergency passes, abuse entrenches), every duration other than
`A / K`, unlimited powers included, is worth strictly less. -/
theorem pandemicPowers_sunset {A K D : ℝ} (hK : 0 < K) (hD : D ≠ A / K) :
    Accountability.emValue A K D < Accountability.emValue A K (A / K) :=
  Accountability.sunset_strict hK hD

/-- **Renewal by another office** (`Accountability.renew_by_other_iff`): a renewal the holder cannot grant itself is
worth its cost `c` iff `c < p (1 - p) H`. -/
theorem pandemicRenewal_by_other (p H c : ℝ) :
    Accountability.renewLoss p H c 1 < Accountability.renewLoss p H c 0 ↔ c < p * (1 - p) * H :=
  Accountability.renew_by_other_iff p H c

end Powers

/-! ## 8. Global health (008.14) -/

section Global

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Lex.Aggregate (weakest bestShot weakest_le le_weakest)

/-- **One polity that does not notify sets the common level to zero** (clean model; weakest link). -/
theorem one_defector {x : ι → ℝ} {i : ι} (hx : ∀ j, 0 ≤ x j) (hi : x i = 0) : weakest x = 0 :=
  le_antisymm (hi ▸ weakest_le x i) (le_weakest hx)

/-- **Raising a polity above the weakest adds nothing** (clean model): if `y` is at least `x` everywhere and equal to
it at the weakest polity, the common level is unchanged. -/
theorem raise_nonweakest {x y : ι → ℝ} {i₀ : ι} (hmin : weakest x = x i₀) (hxy : ∀ j, x j ≤ y j)
    (h0 : y i₀ = x i₀) : weakest y = weakest x :=
  le_antisymm (by rw [hmin, ← h0]; exact weakest_le y i₀) (le_weakest fun j => (weakest_le x j).trans (hxy j))

/-- The common level when every polity notifies. -/
theorem weakest_one : weakest (fun _ : ι => (1 : ℝ)) = 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact le_antisymm (weakest_le _ i) (le_weakest fun _ => le_rfl)

/-- **A polity whose loss from notifying exceeds its benefit does not notify** (clean model, I1). Polity `i` gets
`v i` times the common level, less `L i` (trade and travel measures against it) if it notifies. With every other
polity notifying, it does better by not notifying iff `v i < L i`. -/
theorem defects [DecidableEq ι] {v L : ι → ℝ} {i : ι} (hvL : v i < L i) :
    v i * weakest (fun _ : ι => (1 : ℝ)) - L i * 1 <
      v i * weakest (Function.update (fun _ : ι => (1 : ℝ)) i 0) - L i * 0 := by
  rw [weakest_one, one_defector (i := i) (fun j => ?_) (by simp)]
  · linarith
  · rw [Function.update_apply]
    split_ifs <;> norm_num

/-- **Notification can be compensated when the total benefit covers the total loss** (clean model). There are
budget-balanced transfers `t` (summing to zero) after which notifying pays every polity, `0 ≤ v i - L i + t i`. -/
theorem reporting_compensable (v L : ι → ℝ) (hsum : 0 ≤ ∑ i, (v i - L i)) :
    ∃ t : ι → ℝ, ∑ i, t i = 0 ∧ ∀ i, 0 ≤ v i - L i + t i := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨fun i => L i - v i + if i = i₀ then ∑ j, (v j - L j) else 0, ?_, fun i => ?_⟩
  · have h : ∑ i, (if i = i₀ then ∑ j, (v j - L j) else 0) = ∑ j, (v j - L j) := by simp
    rw [Finset.sum_add_distrib, h, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · dsimp only
    split_ifs <;> linarith

omit [Nonempty ι] in
/-- **... and only then** (clean model): if budget-balanced transfers make notifying pay every polity, the total
benefit covers the total loss. -/
theorem compensable_needs_surplus (v L t : ι → ℝ) (ht : ∑ i, t i = 0) (h : ∀ i, 0 ≤ v i - L i + t i) :
    0 ≤ ∑ i, (v i - L i) := by
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_add_distrib, ht, add_zero] at hs
  exact hs

/-- **Best shot: one project at the frontier gives the common value** (clean model): if project `i` is at least as
far as every other, the common level is its level; further projects below it add nothing, so development funding is
pooled rather than duplicated. -/
theorem bestShot_one_suffices {x : ι → ℝ} {i : ι} (hx : ∀ j, x j ≤ x i) : bestShot x = x i :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => hx j) (Finset.le_sup' x (Finset.mem_univ i))

end Global

/-! ## 9. Models: every premise consistent with the axioms and G3, and needed

Every model is a contract over `Worlds.Kinds.worldK` (an individual in a body, an AI in a robot, a merged being in
cyberspace; all actors and parties, each a lineage of one), built by `Worlds.Kinds.mk`: three equally likely
states, the being of the same index bad in each, so G1–G3 hold and every axiom of `Lex.Axioms` holds. -/

namespace Models

open Worlds.Kinds (mk worldK B mk_value mk_badMinority upto_univ)

/-! ### Model A: approval before sale -/

/-- The laws of model A. -/
inductive LA
  /-- Liability alone, where it cannot deter: the untested product harms the being of the state's index. -/
  | liab
  /-- Approval at a moderate lag: everyone bears the test and the lag, nobody is harmed. -/
  | appr
  /-- Approval with a long lag: the forgone benefit leaves everyone worse off than the worst case of liability. -/
  | lagged
  /-- Liability where it deters: the seller tests by itself, nobody is harmed, no office. -/
  | liabD

/-- Welfare in model A. -/
noncomputable def wA : LA → Fin 3 → B → ℝ
  | .liab, s, b => if s = b then 1 else 10
  | .appr, _, _ => 8
  | .lagged, _, _ => 1
  | .liabD, _, _ => 10

/-- **Model A** (liability cannot deter): liability, approval, and approval with a long lag are feasible. -/
noncomputable abbrev cA : Contract worldK := mk LA {LA.liab, LA.appr, LA.lagged} wA

/-- **Model D** (liability deters): liability that deters and approval are feasible. -/
noncomputable abbrev cD : Contract worldK := mk LA {LA.liabD, LA.appr} wA

/-- **Model A's verdicts: the premises of approval are consistent, and the lag bound is needed.** Where liability
cannot deter, approval at a moderate lag is justified and superior to liability, and liability is not justified;
approval with a long lag is not justified. G3 holds. -/
theorem approval_results : cA.Justified .appr ∧ cA.Superior .appr .liab ∧ ¬ cA.Justified .liab ∧
    ¬ cA.Justified .lagged ∧ BadMinority cA := by
  have hsup : cA.Superior .appr .liab :=
    superior_of_floor (t := 8) (fun _ _ => le_rfl) (Filter.Eventually.of_forall fun T => by
      rw [upto_univ]
      show ∑ s : Fin 3, ∑ b : B, (1 : ℝ) * 1 * (wA .liab s b - 8) < 0
      norm_num [Fin.sum_univ_three, wA])
  refine ⟨⟨Or.inr (Or.inl rfl), fun l' hl' => ?_⟩, hsup,
    Contract.not_justified_of_superior (Or.inr (Or.inl rfl)) hsup, ?_, mk_badMinority⟩
  · obtain rfl | rfl | rfl : l' = LA.liab ∨ l' = LA.appr ∨ l' = LA.lagged := hl'
    · exact not_superior_of_floor (t := 8) (fun _ _ => le_rfl) ⟨0, 0, by show wA .liab 0 0 < 8; norm_num [wA]⟩
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => by show wA .lagged s b ≤ wA .appr s b; norm_num [wA]
  · exact not_justified_of_better (Or.inr (Or.inl rfl)) (fun s b => by show wA .lagged s b ≤ wA .appr s b; norm_num [wA])
      ⟨0, 0, by show wA .lagged 0 0 < wA .appr 0 0; norm_num [wA]⟩

/-- **Model D's verdicts: "liability cannot deter" is needed.** Where liability deters, approval is not justified and
liability is. G3 holds. -/
theorem deterring_results : cD.Justified .liabD ∧ ¬ cD.Justified .appr ∧ BadMinority cD := by
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, ?_, mk_badMinority⟩
  · obtain rfl | rfl : l' = LA.liabD ∨ l' = LA.appr := hl'
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => by show wA .appr s b ≤ wA .liabD s b; norm_num [wA]
  · exact not_justified_of_better (Or.inl rfl) (fun s b => by show wA .appr s b ≤ wA .liabD s b; norm_num [wA])
      ⟨0, 0, by show wA .appr 0 0 < wA .liabD 0 0; norm_num [wA]⟩

/-! ### Model Q: isolation and quarantine

Being `0` is infected; beings `1` and `2` are exposed. -/

/-- The laws of model Q. -/
inductive LQ
  /-- Isolation of the infected being, the tests finding it. -/
  | iso
  /-- Isolation where the test misses the case: being `1` is infected by it. -/
  | isoMiss
  /-- Quarantine of every exposed being. -/
  | quar

/-- Welfare in model Q. -/
noncomputable def wQ : LQ → Fin 3 → B → ℝ
  | .iso, _, b => if b = 0 then 3 else 9
  | .isoMiss, _, b => if b = 0 then 3 else if b = 1 then 1 else 9
  | .quar, _, b => if b = 0 then 3 else 6

/-- **Model Q1**: tests separate the infected. -/
noncomputable abbrev cQ1 : Contract worldK := mk LQ {LQ.iso, LQ.quar} wQ

/-- **Model Q2**: the test misses a case. -/
noncomputable abbrev cQ2 : Contract worldK := mk LQ {LQ.isoMiss, LQ.quar} wQ

/-- **Model Q1's verdicts: the premise of isolation is consistent.** Where tests separate the infected, isolation is
superior to quarantine and justified, and quarantine is not justified. G3 holds. -/
theorem isolation_results : cQ1.Justified .iso ∧ cQ1.Superior .iso .quar ∧ ¬ cQ1.Justified .quar ∧
    BadMinority cQ1 := by
  have hle : ∀ s b, cQ1.welfare .quar s b ≤ cQ1.welfare .iso s b := fun s b => by
    show (if b = 0 then 3 else 6 : ℝ) ≤ (if b = 0 then 3 else 9)
    split_ifs <;> norm_num
  have hlt : ∃ s b, cQ1.welfare .quar s b < cQ1.welfare .iso s b := ⟨0, 1, by show wQ .quar 0 1 < wQ .iso 0 1; norm_num [wQ]⟩
  obtain ⟨hsup, hnj⟩ := quarantine_not_justified (C := cQ1) (Or.inl rfl) hle hlt
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, hsup, hnj, mk_badMinority⟩
  obtain rfl | rfl : l' = LQ.iso ∨ l' = LQ.quar := hl'
  · exact superior_irrefl _
  · exact not_superior_of_le hle

/-- **Model Q2's verdicts: "tests separate the infected" is needed.** Where the test misses a case, quarantine is
superior to isolation (the exposed pair is better off on the whole and the worse-off of them no worse) and justified,
and isolation is not justified. G3 holds. -/
theorem missed_results : cQ2.Justified .quar ∧ cQ2.Superior .quar .isoMiss ∧ ¬ cQ2.Justified .isoMiss ∧
    BadMinority cQ2 := by
  have hsup : cQ2.Superior .quar .isoMiss := by
    refine Contract.superior_of_pair (x := 1) (y := 2) (by decide) rfl (fun s => Or.inr ⟨Or.inr ⟨?_, ?_⟩, ?_⟩)
      (fun s b h1 h2 => ?_) ⟨0, ?_⟩
    · show wQ .isoMiss s 1 ≤ wQ .quar s 1
      norm_num [wQ]
    · show wQ .isoMiss s 1 ≤ wQ .quar s 2
      norm_num [wQ]
    · show wQ .isoMiss s 1 + wQ .isoMiss s 2 ≤ wQ .quar s 1 + wQ .quar s 2
      norm_num [wQ]
    · show wQ .isoMiss s b ≤ wQ .quar s b
      fin_cases b
      · norm_num [wQ]
      · exact absurd rfl h1
      · exact absurd rfl h2
    · show wQ .isoMiss 0 1 + wQ .isoMiss 0 2 < wQ .quar 0 1 + wQ .quar 0 2
      norm_num [wQ]
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, hsup, Contract.not_justified_of_superior (Or.inr rfl) hsup,
    mk_badMinority⟩
  obtain rfl | rfl : l' = LQ.isoMiss ∨ l' = LQ.quar := hl'
  · refine not_superior_of_floor (t := 3) (fun s b => ?_) ⟨0, 1, by show wQ .isoMiss 0 1 < 3; norm_num [wQ]⟩
    show (3 : ℝ) ≤ (if b = 0 then 3 else 6)
    split_ifs <;> norm_num
  · exact superior_irrefl _

/-! ### Model V: a vaccination mandate against a transmissible disease

Under the optional law being `1` refuses: it saves the cost (`8` instead of `6`) and infects being `0` in state `0`
and being `2` in state `2`. -/

/-- The laws of model V. -/
inductive LV
  /-- Everyone vaccinated. -/
  | mand
  /-- Being `1` may refuse, and does. -/
  | opt

/-- Welfare in model V. -/
noncomputable def wV : LV → Fin 3 → B → ℝ
  | .mand, _, _ => 6
  | .opt, s, b => if b = 1 then 8 else if s = b then 2 else 6

/-- **Model V.** -/
noncomputable abbrev cV : Contract worldK := mk LV Set.univ wV

/-- **Model V's verdicts: the transmission premise is consistent.** Whoever is judged competent, the mandate stands
under the paternalism rule (freeing being `1` leaves being `0` below the protected level `6` in state `0`); the mandate is superior
to the optional law and justified; the optional law is not justified. G3 holds. Its converse, a mandate that protects
only its holder, breaks the paternalism rule: `Insurance.Models.m5_results`. -/
theorem mandate_results (compt : cV.State → worldK.Being → Prop) :
    ¬ cV.PrefersP (cV.judged compt .mand .opt 1) (cV.welfare .mand) ∧ cV.Superior .mand .opt ∧
      cV.Justified .mand ∧ ¬ cV.Justified .opt ∧ BadMinority cV := by
  have hsup : cV.Superior .mand .opt :=
    superior_of_floor (t := 6) (fun _ _ => le_rfl) (Filter.Eventually.of_forall fun T => by
      rw [upto_univ]
      show ∑ s : Fin 3, ∑ b : B, (1 : ℝ) * 1 * (wV .opt s b - 6) < 0
      norm_num [Fin.sum_univ_three, wV])
  refine ⟨vaccineMandate_stands (t := 6) (fun _ _ => le_rfl)
      ⟨0, 0, by decide, by show wV .opt 0 0 < 6; norm_num [wV]⟩, hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup, mk_badMinority⟩
  cases l' with
  | mand => exact superior_irrefl _
  | opt => exact Contract.superior_asymm hsup

/-! ### Model B: allocation of one indivisible treatment

Beings `0` and `1` need the treatment; being `2` does not. -/

/-- The laws of model B. -/
inductive LB
  /-- The treatment goes to being `0`. -/
  | toA
  /-- The treatment goes to being `1`. -/
  | toB

/-- Welfare with equal baselines: untreated each is at `5`; being `0` gains `4`, being `1` gains `3`. -/
noncomputable def wE : LB → Fin 3 → B → ℝ
  | .toA, _, b => if b = 0 then 9 else 5
  | .toB, _, b => if b = 1 then 8 else 5

/-- Welfare with unequal baselines: untreated being `0` is at `5` and gains `4`; being `1` is at `1` and gains `3`. -/
noncomputable def wU : LB → Fin 3 → B → ℝ
  | .toA, _, b => if b = 0 then 9 else if b = 1 then 1 else 5
  | .toB, _, b => if b = 1 then 4 else 5

/-- **Model BE** (equal baselines). -/
noncomputable abbrev cBE : Contract worldK := mk LB Set.univ wE

/-- **Model BU** (unequal baselines). -/
noncomputable abbrev cBU : Contract worldK := mk LB Set.univ wU

/-- **Model BE's verdicts: the premise of allocation by benefit is consistent.** With equal baselines, giving the
treatment to the being that gains more is superior (`byBenefit_superior`) and the other allocation is not justified.
G3 holds. -/
theorem benefit_results : cBE.Superior .toA .toB ∧ ¬ cBE.Justified .toB ∧ cBE.Justified .toA ∧ BadMinority cBE := by
  have hsup : cBE.Superior .toA .toB := by
    refine byBenefit_superior (x := 0) (y := 1) (β := fun _ => 5) (gA := 4) (gB := 3) (by decide) rfl
      (by norm_num) (by norm_num) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_)
    · show wE .toA s 0 = 5 + 4
      norm_num [wE]
    · show wE .toA s 1 = 5
      norm_num [wE]
    · show wE .toB s 0 = 5
      norm_num [wE]
    · show wE .toB s 1 = 5 + 3
      norm_num [wE]
    · show wE .toB s b ≤ wE .toA s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wE]
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk_badMinority⟩
  cases l' with
  | toA => exact superior_irrefl _
  | toB => exact Contract.superior_asymm hsup

/-- **Model BU's verdicts: equal baselines are needed; the choosers split on urgency.** Where the being that gains
less is worse off untreated, both allocations are justified: the utilitarian gives by benefit (`15 > 14` in every
state), the cautious chooser `min (·, 4)` by urgency. G3 holds. -/
theorem urgency_split : cBU.Justified .toA ∧ cBU.Justified .toB ∧ BadMinority cBU := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | toA => exact superior_irrefl _
    | toB =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wU])
  · cases l' with
    | toA =>
      refine not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, by show wU .toA 0 1 < 4; norm_num [wU]⟩
      show (4 : ℝ) ≤ (if b = 1 then 4 else 5)
      split_ifs <;> norm_num
    | toB => exact superior_irrefl _

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias threshold_optimal := Lex.threshold_optimal
@[deprecated (since := "2026-12-11")] alias weakest := Lex.Aggregate.weakest
@[deprecated (since := "2026-12-11")] alias bestShot := Lex.Aggregate.bestShot
@[deprecated (since := "2026-12-11")] alias weakest_le := Lex.Aggregate.weakest_le
@[deprecated (since := "2026-12-11")] alias le_weakest := Lex.Aggregate.le_weakest

end Lex.Health
