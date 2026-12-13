/-
Lex.TaxBases: the design of the actual taxes. Imports `Lex.DoubleDistortion` (it brings `Lex.CostBenefit`, `Lex.ThreeActors`, `Lex.Tax`, `Lex.MarketFailures`, `Lex.Courts`, `Lex.Speech`,
`Lex.Freedom`) and `Lex.Lineages` (with `Lex.Criminal` and `Lex.Corporations`). `Lex.Tax` is not edited: its two-type
economies are reused (`Tax.TwoTypesS`, `Tax.atkinson_stiglitz`). The core unifies the hidden-ability premises
(`HiddenAbility`): `Tax.TwoTypes`, `Tax.TwoTypesS`, `DoubleDistortion.TaxRule` and this module's `TwoTypesX` and
`NTypes` are its instances (`toHidden`). Articles 007.02, 007.07, 007.10–007.19, 007.21, 007.23, 007.24.

"Every chooser": every increasing concave valuation (Rawls and Harsanyi at once). "Clean": an economic model without
the veil. "Given transfers": under the core's one transfers premise `Contract.Transfers`.

WHAT IS DERIVED
0. Two tools from the veil (`MarketFailures.not_justified_of_deadweight`, `Contract.RateLaws`,
   `Contract.Justified.not_past_peak`). `not_justified_of_deadweight` (every chooser, given transfers): a law whose
   group surplus a feasible law beats, differing only in how revenue is raised, is not justified. `RateLaws` and
   `Justified.not_past_peak` (every chooser; no transfers needed, the revenue is paid out): a rate beyond its base's
   revenue peak is rejected. This is Const. Art. 131(1) as a theorem for any base.
1. The order of many bases (007.02). `exchange_improves`, `equal_marginal_burden` (Ramsey's rule for any finite number
   of bases: at the least total burden the marginal excess burdens are equal); `quad_burden_ge`, `quad_burden_prop`
   (quadratic burdens: the least burden `R²/(2K)`, raised in proportion to each base's inelasticity);
   `zero_burden_first` (rents before distorting bases). Beside a FLAT earnings tax a charge for harm carries a revenue
   markup above the marginal harm (`sandmo_markup`, `pigou_exact_not_justified_flat`; Sandmo 1975). In the JOINT
   model with hidden ability (section 4) the markup vanishes: with the self-selecting schedule of Article X5 and
   separable tastes the charge is exactly the marginal harm and harmless goods bear one rate (`charge_exact_clean`,
   `charge_as_price`, `Justified.charge_exact`, `Justified.uniform_goods`; Kopczuk 2003, Atkinson–Stiglitz 1976).
2. Many abilities (007.07). `SingleCrossing`; `downward_local_global`, `upward_local_global`, `icn_of_adjacent`
   (Stiglitz 1982: the adjacent constraints suffice; `crossing_needed`); `top_undistorted_n` (any number of types:
   an under-earning top is moved to its first best with every type strictly better) and, behind the veil, `NTypes`,
   `Justified.top_not_below` (every chooser); the three-type maximin schedule
   `Models.s3_justified`, `Models.s3_shape` (marginal rates 1/2, 1/4, 0: distortion falls as ability rises and
   vanishes at the top). The top bracket: `top_choice`, `top_welfare_anti`, `dsRev_peak`, `diamond_saez_unit` (the
   revenue-maximizing top rate is `1/(1 + a e)` exactly, for `e = 1`), `diamond_saez_foc` (the first-order condition
   `τ = 1/(1 + a e)` for every elasticity), `Models.ds_not_justified`. Participation (Saez 2002): `partOwn_anti`,
   `partRev_example`, `Models.nit_not_justified` (a participation tax beyond its revenue peak is rejected, every
   chooser); `Models.saez_split` (below it the choosers split between an in-work credit and a negative income tax).
3. A price wedge costs surplus: `wedge_loss` (clean), `not_justified_of_wedge` (every chooser, given transfers);
   both in `Lex.MarketFailures`.
4. The joint model: `harm`, `shiftH`, `TwoTypesX`, `TwoTypesX.toS` (the economy with a harmful good at the market price
   is `Tax`'s economy at the social price), `Justified.charge_exact`, `Justified.uniform_goods` (every chooser).
5. VAT (007.13). `input_tax_loss` (Diamond–Mirrlees: no tax on intermediate inputs), `vat_telescopes` (the
   credit-invoice chain taxes the final price once), `turnover_cascades`, `turnover_excess_pos`, `exemption_cascades`,
   `destination_neutral`, `origin_distorts`, `threshold_optimal`, `threshold_form` (Keen–Mintz: register exactly the
   firms with value added at least `c/(μ t)`).
6. Excises (007.14). `excise_loss`, `excise_not_justified` (above the marginal harm on competent buyers: rejected, every
   chooser given transfers); `Models.excise_internality` (with a buyer in passing incapacity the veil can require a
   corrective tax, every chooser).
7. Incidence (007.15). `incidence_invariance`, `incidence_linear`, `harberger_closed` (a tax on one sector's capital
   lowers the return in both), `harberger_open` (with capital mobile abroad it falls on the immobile factor),
   `incidence_only` (the veil judges a tax by its effect on beings, never by its statutory payer).
8. Entities (007.16). `npv`, `cashflow_neutral`, `ace_eq_cashflow` (rent taxes, neutral), `income_tax_distorts`,
   `debt_bias`, `dbcftBase`, `originBase`, `dbcft_shift_proof`.
9. Capital gains (007.17). `lock_in_iff`, `lock_in`, `retrospective_neutral` (a charge with interest at the after-tax
   normal return removes lock-in), `stepup_forgives`, `nominal_gain_real_loss`.
10. Wealth (007.18) and beings that need not die (007.11). `wealth_as_return_tax`, `wealth_tax_heavier_on_low_return`,
    `immortal_equiv` (with `Lineages.annualRate_equiv`).
11. The unit of taxation (007.19, 007.11). `split_le`, `split_strictAnti`: under per-copy filing a lineage cuts its tax
    by forking; the lineage is one taxpayer.
12. Robots, AI, computation (007.21). `input_tax_loss`; `robot_choice`, `robot_effects`, `grt_short_run`,
    `grt_long_run` (Guerreiro–Rebelo–Teles: a temporary robot tax only for choosers who give routine workers
    priority, and none once occupations adjust or for the utilitarian).
13. Tax expenditures (007.23). `convex_incr`, `deduction_rises`, `deduction_wrong_rate`.
14. Transaction taxes (007.24). `saleSurplus`, `transfer_tax_blocks`, `land_value_tax_neutral`.
15. Gifts and generation-skipping (007.10). `gift_loophole`, `superadd_of_convex`, `split_gifts_le`, `cumulation`,
    `gst_equal`.

PREMISES (each shown consistent; needed where stated)
- `Contract.Transfers` (core), for `not_justified_of_deadweight` and its corollaries: consistent
  (`Worlds.Gen3.allocC_transfers`, G3); needed (`Tax.Models.tu_needed`, in Tax's two-state world).
- `RateLaws` (welfare identities of a rate on one base, revenue paid out): consistent (`Models.p_rateLaws`,
  `Models.ds_rateLaws`, G3). The hypothesis that the lower rate raises at least as much is needed: below the peak the
  choosers may split (`Models.saez_split`; `Tax.Models.R0q_justified` with `Tax.Models.Astar_justified`).
- `TwoTypesX` with separability: consistent and biting (`Models.x_twoTypes`, `Models.x_consistent`, G3); separability
  needed (`Tax.Models.separability_needed`, the case `e = 0`, in Tax's two-state world).
- `SingleCrossing`: consistent (`Models.crossing_consistent`, `Models.v3_crossing`); needed (`crossing_needed`).
- `NTypes` (types `0, …, n`, the schedule any self-selecting menu): consistent with single crossing and G3, and biting
  (`Models.s3_nTypes`, `Models.s3_top`, `Models.s3_justified`).
- Competent buyers (a buyer's own valuation is its welfare), for `excise_loss`: needed (`Models.excise_internality`).
- Occupations fixed in the present generation (Guerreiro–Rebelo–Teles): needed (`grt_long_run`).
Every model is a contract over `Worlds.Gen3.world` built with `Worlds.Gen3.econS` (three actors, one
bad in each of three states): every axiom of `Lex.Axioms` and G3 hold.

NOT DERIVABLE, AND THE SUGGESTED RANK (all below the veil; no rule is added above it)
1. The sign of the participation tax below its peak (an in-work credit or a negative income tax): the choosers split
   (`Models.saez_split`). DEFAULT: an in-work credit beside the guaranteed minimum of Article X6.
2. The top rate below the revenue peak: the legislature, within the bound of Const. Art. 131(1).
3. A robot tax while occupations are fixed: the choosers split (`grt_short_run`, `grt_long_run`). DEFAULT: none; a
   temporary one only on evidence, with a sunset.
4. A corrective excise where some buyers are in passing incapacity: the veil can require one
   (`Models.excise_internality`); whether it does is a question of fact. DEFAULT: soft measures first (Const. Art.
   13(7)); a corrective excise only where they fail and the gain to beings in incapacity exceeds the loss to competent
   buyers.
5. Over-earning at the top with more than two types is not covered here (two types: `Tax.top_undistorted`); the
   binding pattern of the n-type optimum is shown in the three-type model only.
6. The parameters of the derived rules (the marginal harm, the Pareto parameter and elasticity of the top tail, the
   compliance cost and the excess burden of public funds in the registration threshold) are facts the legislature
   estimates.

CHOICES MADE
TB1 the charge for harm is the marginal harm with no revenue markup (Article X3(2) kept; its ground is now the joint
model with the self-selecting schedule and separability); TB2 one VAT rate on all final consumption, destination-based,
credit-invoice, no exemptions except below the registration threshold or where value added cannot be measured at a
cost below what it raises; TB3 excises only for harm to others, corrective excises as in item 4 above; TB4 entity taxes
as cash-flow or ACE rent taxes, and as withholding of the owners' tax; TB5 capital gains above the normal return,
realized with an interest charge, indexed, deemed realized at death and on gift (no step-up); TB6 no general wealth tax
(Article X7's presumption), an annual tax on the inherited stock of beings that need not die; TB7 persons file
individually, a lineage files as one taxpayer with one schedule and one allowance; TB8 no tax on robots or computation
as inputs; TB9 deductions replaced by matching grants at a uniform rate equal to the external benefit; TB10 no
transaction taxes; TB11 gifts cumulated over the giver's life and taxed as inheritances, generation-skipping taxed per
skipped generation; TB12 the participation tax never beyond its peak, DEFAULT an in-work credit; TB13 no top rate
beyond `1/(1 + a e)`, the legislature below it; TB14 models with three actors, one bad in each state.
-/
import Lex.DoubleDistortion
import Lex.Lineages

open Finset Filter Topology

namespace Lex.TaxBases

open Contract

/-! ## 0. Two tools from the veil

`not_justified_of_deadweight` (a pure deadweight loss is rejected, every chooser, given transfers) moved to
`Lex.MarketFailures` beside `not_justified_of_total_lt`, and `RateLaws` with `Justified.not_past_peak` (Const. Art.
131(1) as a theorem for any base) to the core (`Contract.RateLaws`, `Contract.Justified.not_past_peak`);
the old names remain as deprecated aliases at the end of this module. -/

/-! ## 1. The order of many bases (007.02)

Each base `i` raises revenue `r i` at an excess burden `f i (r i)`: the loss of welfare beyond the revenue itself. A
charge for harm has a negative burden near the marginal harm (it adds to welfare), a rent a zero burden up to its
amount, a base that responds at the margin a positive one. -/

section ManyBases

/-- **Moving revenue between two bases with unequal marginal burdens lowers the total burden (clean).** If the burdens
`f` and `g` of two bases have derivatives `d₁ ≠ d₂` at the revenues `r₁`, `r₂` they raise, then some shift `ε` of
revenue from the second base to the first raises the same total and costs strictly less in burden. -/
theorem exchange_improves {f g : ℝ → ℝ} {r₁ r₂ d₁ d₂ : ℝ} (hf : HasDerivAt f d₁ r₁) (hg : HasDerivAt g d₂ r₂)
    (hne : d₁ ≠ d₂) : ∃ ε, f (r₁ + ε) + g (r₂ - ε) < f r₁ + g r₂ := by
  have h1 : HasDerivAt (fun ε => f (r₁ + ε)) d₁ 0 :=
    HasDerivAt.comp_const_add r₁ 0 (by simpa using hf)
  have h2 : HasDerivAt (fun ε => g (r₂ - ε)) (-d₂) 0 :=
    HasDerivAt.comp_const_sub r₂ 0 (by simpa using hg)
  have hk := h1.add h2
  by_contra hcon
  push Not at hcon
  have hmin : IsLocalMin (fun ε => f (r₁ + ε) + g (r₂ - ε)) 0 :=
    Filter.Eventually.of_forall fun ε => by simpa using hcon ε
  have := hmin.hasDerivAt_eq_zero hk
  exact hne (by linarith)

/-- **Equal marginal burdens (Ramsey's rule, clean; any finite number of bases).** If the revenues `r` minimize the
total excess burden among all ways of raising the same total, and each base's burden has a derivative `d i` at the
revenue it raises, then the marginal burdens are equal across all bases: revenue is raised where the next unit costs
least, until the costs are equal. -/
theorem equal_marginal_burden {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ → ℝ} {r d : ι → ℝ}
    (hd : ∀ i, HasDerivAt (f i) (d i) (r i))
    (hmin : ∀ r' : ι → ℝ, ∑ i, r' i = ∑ i, r i → ∑ i, f i (r i) ≤ ∑ i, f i (r' i)) (i j : ι) :
    d i = d j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  obtain ⟨ε, hε⟩ := exchange_improves (hd i) (hd j) hne
  set r' : ι → ℝ := fun k => r k + (if k = i then ε else 0) - (if k = j then ε else 0) with hr'
  have hsum : ∑ k, r' k = ∑ k, r k := by
    simp only [hr', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  have hri : r' i = r i + ε := by simp [hr', hij]
  have hrj : r' j = r j - ε := by simp [hr', Ne.symm hij]
  have hdiff : ∑ k, (f k (r' k) - f k (r k)) =
      (f i (r' i) - f i (r i)) + (f j (r' j) - f j (r j)) :=
    Fintype.sum_eq_add i j hij fun k hk => by simp [hr', hk.1, hk.2]
  have := hmin r' hsum
  rw [Finset.sum_sub_distrib, hri, hrj] at hdiff
  linarith

/-- **The least burden with quadratic burdens (clean).** If base `i` raising `r i` costs `(r i)²/(2 k i)` with
`k i > 0` (a larger `k i`: a base that responds less), then every way of raising a total `R` costs at least
`R²/(2 K)`, with `K` the sum of the `k i`. -/
theorem quad_burden_ge {ι : Type*} (s : Finset ι) (k r : ι → ℝ) (hk : ∀ i ∈ s, 0 < k i) :
    (∑ i ∈ s, r i) ^ 2 / (2 * ∑ i ∈ s, k i) ≤ ∑ i ∈ s, r i ^ 2 / (2 * k i) := by
  have h := Finset.sq_sum_div_le_sum_sq_div s r hk
  have e1 : (∑ i ∈ s, r i) ^ 2 / (2 * ∑ i ∈ s, k i) = ((∑ i ∈ s, r i) ^ 2 / ∑ i ∈ s, k i) / 2 := by
    rw [div_div, mul_comm]
  have e2 : ∑ i ∈ s, r i ^ 2 / (2 * k i) = (∑ i ∈ s, r i ^ 2 / k i) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_div, mul_comm]
  rw [e1, e2]
  linarith

/-- **The least burden is reached by raising in proportion to `k` (clean).** Raising `r i = k i R / K` from each base
costs exactly `R²/(2K)`, and every base then has the same marginal burden `r i / k i = R / K`. Bases that respond
less raise more. -/
theorem quad_burden_prop {ι : Type*} (s : Finset ι) (k : ι → ℝ) (hk : ∀ i ∈ s, 0 < k i) (R : ℝ) :
    ∑ i ∈ s, (k i * R / ∑ j ∈ s, k j) ^ 2 / (2 * k i) = R ^ 2 / (2 * ∑ j ∈ s, k j) ∧
      ∀ i ∈ s, (k i * R / ∑ j ∈ s, k j) / k i = R / ∑ j ∈ s, k j := by
  refine ⟨?_, fun i hi => by field_simp [(hk i hi).ne']⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hK : 0 < ∑ j ∈ s, k j := Finset.sum_pos hk hne
  have e : ∀ i ∈ s, (k i * R / ∑ j ∈ s, k j) ^ 2 / (2 * k i) = k i * (R ^ 2 / (2 * (∑ j ∈ s, k j) ^ 2)) :=
    fun i hi => by field_simp [(hk i hi).ne']
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  field_simp

/-- **A base without burden is used first (clean).** If one base costs nothing up to its capacity `ρ` (a rent) and
another's burden `f` rises strictly on `[0, ∞)`, an allocation that raises `r > 0` from the second
while the first has room left (`q < ρ`) is beaten at the same total: moving `δ = min r (ρ - q)` to the first costs
strictly less. -/
theorem zero_burden_first {f : ℝ → ℝ} (hmono : StrictMonoOn f (Set.Ici 0)) {q ρ r : ℝ} (hq : q < ρ) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ q + δ ≤ ρ ∧ 0 ≤ r - δ ∧ f (r - δ) < f r := by
  refine ⟨min r (ρ - q), lt_min hr (by linarith), by linarith [min_le_right r (ρ - q)],
    by linarith [min_le_left r (ρ - q)], hmono (by simp) (Set.mem_Ici.2 hr.le) ?_⟩
  linarith [lt_min hr (by linarith : 0 < ρ - q)]

/-! ### Charges for harm beside a linear earnings tax: Sandmo's markup

In `Lex.Tax`'s worked economy (environmental use harming others by `h` per unit, a rent `R`, effort taxed at a flat
rate `t`), the charge at the marginal harm has no burden at the margin, while effort taxed at `0 < t < 1/2` has a
positive one. Where revenue is needed beyond the charges and the rent, raising the charge a little above `h` and
lowering the effort tax keeps the revenue and raises the surplus (Sandmo 1975). The charge then carries a revenue
markup. Section 3 shows the markup vanishes when the earnings tax is the self-selecting schedule of Article X5. -/

/-- **Sandmo's markup (clean).** In `Tax`'s worked economy with `x > 0`, an effort tax `0 < t < 1/2` and `2h < β`,
some charge `tp' > h` and effort tax `t' < t` raise at least the revenue of the charge `h` with the effort tax `t`,
and give strictly more surplus. With a flat earnings tax in use, the best charge lies above the marginal harm. -/
theorem sandmo_markup {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β) :
    ∃ tp' t', h < tp' ∧ t' < t ∧ Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' ∧
      Tax.surplus β h R x h τ t < Tax.surplus β h R x tp' τ t' := by
  set a := β - 2 * h with ha
  set b := 1 - 2 * t with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set K := 4 * x * b ^ 2 / a ^ 2 + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 4 * x * b ^ 2 / a ^ 2 := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  set η := min b t / K with hη
  have hm0 : 0 < min b t := lt_min hb0 ht
  have hη0 : 0 < η := div_pos hm0 hK0
  have hηK : η * K = min b t := by rw [hη]; field_simp
  have hηb : η * K ≤ b := hηK ▸ min_le_left b t
  have hηt : η * K ≤ t := hηK ▸ min_le_right b t
  set δ := 2 * x * b * η / a with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδa : δ * a = 2 * x * b * η := by rw [hδ]; field_simp
  have hδsq : δ ^ 2 + x * η ^ 2 = x * η ^ 2 * K := by
    rw [hK, hδ]; field_simp; ring
  refine ⟨h + δ, t - η, by linarith, by linarith, ?_, ?_⟩
  · unfold Tax.revenue
    have e : (h + δ) * (β - (h + δ)) + τ * R + (t - η) * (1 - (t - η)) * x -
        (h * (β - h) + τ * R + t * (1 - t) * x) = δ * a - δ ^ 2 - x * η * b - x * η ^ 2 := by
      rw [ha, hb]; ring
    have : 0 ≤ δ * a - δ ^ 2 - x * η * b - x * η ^ 2 := by
      rw [hδa]
      have h1 : δ ^ 2 + x * η ^ 2 ≤ x * η * b := by
        rw [hδsq]
        have := mul_le_mul_of_nonneg_left hηb (by positivity : (0 : ℝ) ≤ x * η)
        nlinarith
      linarith
    linarith
  · unfold Tax.surplus
    have e : (β - h) * (β - (h + δ)) - (β - (h + δ)) ^ 2 / 2 + R + x * (1 - (t - η) ^ 2) / 2 -
        ((β - h) * (β - h) - (β - h) ^ 2 / 2 + R + x * (1 - t ^ 2) / 2) =
        x * t * η - (δ ^ 2 + x * η ^ 2) / 2 := by ring
    have : 0 < x * t * η - (δ ^ 2 + x * η ^ 2) / 2 := by
      rw [hδsq]
      have h2 : x * η * (η * K) ≤ x * η * t := mul_le_mul_of_nonneg_left hηt (by positivity)
      have h3 : 0 < x * η * t := by positivity
      nlinarith
    linarith

variable {W : World} {C : Contract W}

/-- **Sandmo's markup behind the veil (every chooser, given transfers).** In `Tax`'s worked economy with a flat
earnings tax `0 < t < 1/2` and `2h < β`: if for every charge and effort tax raising at least the revenue of `(h, t)`
some feasible law realizes it (the laws differ only in the tax mix, so the group's totals differ by the surplus, and
beings outside the group are no worse off), then the law that charges exactly the marginal harm while taxing effort is
not justified. Under a flat earnings tax the veil puts the charge above the marginal harm. -/
theorem pigou_exact_not_justified_flat [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {β h R x τ t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht2 : t < 1 / 2) (hβ : 2 * h < β) {l : C.Law}
    (hfeas : ∀ tp' t', Tax.revenue β R x h τ t ≤ Tax.revenue β R x tp' τ t' →
      ∃ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧
        ∀ s, total C G l s - Tax.surplus β h R x h τ t = total C G l' s - Tax.surplus β h R x tp' τ t') :
    ¬ C.Justified l := by
  obtain ⟨tp', t', -, -, hrev, hS⟩ := sandmo_markup (R := R) (τ := τ) hx ht ht2 hβ
  obtain ⟨l', hl', hout, hacc⟩ := hfeas tp' t' hrev
  exact MarketFailures.not_justified_of_deadweight hTr hS hl' hout hacc

end ManyBases

/-! ## 2. Many abilities, the top rate, and participation (007.07)

Types `0, 1, …, n` in order of ability; type `k` earning `y` bears the cost `v k y`. A schedule is described by the
bundle `(c k, y k)` (consumption, earnings) it gives each type. -/

section ManyTypes

/-- **Single crossing for many types.** For types `i ≤ j` and earnings `0 ≤ y ≤ y'`, earning `y'` rather than `y`
costs the more able type `j` no more than it costs the less able type `i`. -/
def SingleCrossing (v : ℕ → ℝ → ℝ) : Prop :=
  ∀ i j, i ≤ j → ∀ y y', 0 ≤ y → y ≤ y' → v j y' - v j y ≤ v i y' - v i y

/-- **Stiglitz (1982): the downward constraints that matter are the adjacent ones (clean).** Under single crossing,
with earnings rising with ability, if no type prefers the bundle of the type just below it, then no type prefers the
bundle of any type below it. -/
theorem downward_local_global {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hadj : ∀ k, c k - v (k + 1) (y k) ≤ c (k + 1) - v (k + 1) (y (k + 1))) {i j : ℕ}
    (hij : i ≤ j) : c i - v j (y i) ≤ c j - v j (y j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := hadj j
    have h2 := hsc j (j + 1) (Nat.le_succ j) (y i) (y j) (hy0 i) (hmono hij)
    linarith

/-- **The upward constraints that matter are the adjacent ones (clean).** Under single crossing, with earnings rising
with ability, if no type prefers the bundle of the type just above it, then no type prefers the bundle of any type
above it. -/
theorem upward_local_global {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hadj : ∀ k, c (k + 1) - v k (y (k + 1)) ≤ c k - v k (y k)) {i j : ℕ} (hij : i ≤ j) :
    c j - v i (y j) ≤ c i - v i (y i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := hadj j
    have h2 := hsc i j hij (y j) (y (j + 1)) (hy0 j) (hmono (Nat.le_succ j))
    linarith

/-- **Self-selection among the types `0, …, n`**: no type prefers another type's bundle. -/
def ICn (v : ℕ → ℝ → ℝ) (n : ℕ) (c y : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, c j - v i (y j) ≤ c i - v i (y i)

/-- **The budget among the types `0, …, n`**, with type masses `w` and public spending `E`. -/
def Budn (w : ℕ → ℝ) (n : ℕ) (E : ℝ) (c y : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.range (n + 1), w k * (c k - y k) + E ≤ 0

/-- **The adjacent constraints suffice (clean).** Under single crossing, with earnings rising with ability, the
adjacent downward and upward constraints give self-selection among all the types. -/
theorem icn_of_adjacent {v : ℕ → ℝ → ℝ} {c y : ℕ → ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hdown : ∀ k, c k - v (k + 1) (y k) ≤ c (k + 1) - v (k + 1) (y (k + 1)))
    (hup : ∀ k, c (k + 1) - v k (y (k + 1)) ≤ c k - v k (y k)) (n : ℕ) : ICn v n c y := by
  intro i _ j _
  rcases le_total j i with h | h
  · exact downward_local_global hsc hy0 hmono hdown h
  · exact upward_local_global hsc hy0 hmono hup h

/-- **Single crossing is needed for the local-to-global step.** With costs that violate single crossing, earnings
`0, 1, 2` and consumption `0, 0, 1`, both adjacent downward constraints hold, yet type 2 strictly prefers type 0's
bundle. -/
theorem crossing_needed :
    let v : ℕ → ℝ → ℝ := fun k y => if k = 2 then y - 1 else 0
    let c : ℕ → ℝ := fun k => if k = 2 then 1 else 0
    let y : ℕ → ℝ := fun k => k
    (c 0 - v 1 (y 0) ≤ c 1 - v 1 (y 1)) ∧ (c 1 - v 2 (y 1) ≤ c 2 - v 2 (y 2)) ∧ Monotone y ∧
      c 2 - v 2 (y 2) < c 0 - v 2 (y 0) ∧ ¬ SingleCrossing v := by
  intro v c y
  refine ⟨by norm_num [v, c, y], by norm_num [v, c, y], fun a b h => by simp [y]; exact_mod_cast h,
    by norm_num [v, c, y], fun h => ?_⟩
  have := h 1 2 (by norm_num) 0 1 le_rfl (by norm_num)
  norm_num [v] at this

/-- **No distortion at the top, with any number of types (clean; a Pareto improvement, so every chooser).** Under
single crossing, let the top type `n` earn `y n` below its first best `ys` (which strictly raises its surplus). Moving
it to `ys` with its consumption raised by its extra cost, and sharing the freed resources equally, keeps
self-selection among all types and the budget, and makes every type strictly better off. (Over-earning at the top
is excluded for two types by `Tax.top_undistorted`; for more types only the under-earning case is proved here.) -/
theorem top_undistorted_n {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ} {c y : ℕ → ℝ} {ys : ℝ}
    (hsc : SingleCrossing v) (hw : ∀ k ≤ n, 0 < w k) (hIC : ICn v n c y) (hB : Budn w n E c y)
    (hy0 : 0 ≤ y n) (hlow : y n < ys) (hgain : y n - v n (y n) < ys - v n ys) :
    ∃ c' y' : ℕ → ℝ, ICn v n c' y' ∧ Budn w n E c' y' ∧ y' n = ys ∧ (∀ k, k ≠ n → y' k = y k) ∧
      ∀ k ≤ n, c k - v k (y k) < c' k - v k (y' k) := by
  set Wt := ∑ k ∈ Finset.range (n + 1), w k with hWt
  have hW : 0 < Wt := Finset.sum_pos (fun k hk => hw k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n)⟩
  set g := (ys - v n ys) - (y n - v n (y n)) with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set δ := w n * g / Wt with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos (hw n le_rfl) hg0) hW
  have hWδ : Wt * δ = w n * g := by rw [hδ]; field_simp
  let y' : ℕ → ℝ := fun k => if k = n then ys else y k
  let c' : ℕ → ℝ := fun k => if k = n then c n + v n ys - v n (y n) + δ else c k + δ
  have hc'n : c' n = c n + v n ys - v n (y n) + δ := by simp [c']
  have hy'n : y' n = ys := by simp [y']
  have hc'k : ∀ k, k ≠ n → c' k = c k + δ := fun k hk => by simp [c', hk]
  have hy'k : ∀ k, k ≠ n → y' k = y k := fun k hk => by simp [y', hk]
  refine ⟨c', y', ?_, ?_, hy'n, hy'k, fun k hk => ?_⟩
  · intro i hi j hj
    have h0 := hIC i hi j hj
    by_cases hin : i = n
    · by_cases hjn : j = n
      · rw [hin, hjn]
      · rw [hc'k j hjn, hy'k j hjn, hin, hc'n, hy'n]
        rw [hin] at h0
        linarith
    · by_cases hjn : j = n
      · have h2 := hsc i n hi (y n) ys hy0 hlow.le
        rw [hjn] at h0
        rw [hjn, hc'n, hy'n, hc'k i hin, hy'k i hin]
        linarith
      · rw [hc'k j hjn, hy'k j hjn, hc'k i hin, hy'k i hin]
        linarith
  · unfold Budn at hB ⊢
    have e1 : ∀ k ∈ Finset.range (n + 1), w k * (c' k - y' k) =
        w k * (c k - y k) + w k * δ - (if k = n then w n * g else 0) := by
      intro k _
      by_cases hk : k = n
      · have hi : (if k = n then w n * g else 0) = w n * g := by simp [hk]
        rw [hi, hk, hc'n, hy'n, hg]
        ring
      · have hi : (if k = n then w n * g else 0) = 0 := by simp [hk]
        rw [hi, hc'k k hk, hy'k k hk]
        ring
    have e3 : ∑ k ∈ Finset.range (n + 1), (if k = n then w n * g else 0) = w n * g := by simp
    have e : ∑ k ∈ Finset.range (n + 1), w k * (c' k - y' k) =
        ∑ k ∈ Finset.range (n + 1), w k * (c k - y k) + Wt * δ - w n * g := by
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, e3]
    rw [e, hWδ]
    linarith
  · by_cases hkn : k = n
    · rw [hkn, hc'n, hy'n]
      linarith
    · rw [hc'k k hkn, hy'k k hkn]
      linarith

variable {W : World} {C : Contract W}

/-- **Premise NT (an income-tax economy with the types `0, …, n`).** The beings of `G` are of the types `ty b ≤ n`;
under each law `l` each gets its type's welfare in the schedule `sched l = (c, y)`; beings outside `G` are untouched;
the type masses `w k` are positive; and every self-selecting schedule within the budget is some feasible law's
schedule (the tax law can offer any self-selecting menu). -/
structure NTypes (C : Contract W) (G : Finset W.Being) (ty : W.Being → ℕ) (v : ℕ → ℝ → ℝ) (n : ℕ) (w : ℕ → ℝ)
    (E : ℝ) (sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)) : Prop where
  ty_le : ∀ b ∈ G, ty b ≤ n
  w_pos : ∀ k ≤ n, 0 < w k
  inside : ∀ l s b, b ∈ G → C.welfare l s b = (sched l).1 (ty b) - v (ty b) ((sched l).2 (ty b))
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ c y, ICn v n c y → Budn w n E c y → ∃ l ∈ C.feasible, sched l = (c, y)

/-- **NT is an instance of the one hidden-ability premise** (`HiddenAbility`): the types `0, …, n` are hidden,
each being of `G` gets its type's welfare in the law's schedule, and every self-selecting schedule within the budget is
some feasible law's. -/
theorem NTypes.toHidden {G : Finset W.Being} {ty : W.Being → ℕ} {v : ℕ → ℝ → ℝ} {n : ℕ} {w : ℕ → ℝ} {E : ℝ}
    {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)} (P : NTypes C G ty v n w E sched) :
    HiddenAbility C G ty (fun k A => A.1 k - v k (A.2 k)) {A | ICn v n A.1 A.2 ∧ Budn w n E A.1 A.2} sched := by
  refine ⟨P.inside, P.outside, fun A hA => ?_⟩
  obtain ⟨l, hl, h⟩ := P.rich A.1 A.2 hA.1 hA.2
  exact ⟨l, hl, h⟩

/-- **No under-earning at the top behind the veil, with any number of types (every chooser; premise NT and single
crossing).** If `ys` is the top type's only first best, no justified law whose schedule self-selects and keeps the
budget has the top type earn below `ys` (from `0` up): moving it to `ys` makes every being of the group strictly
better off. -/
theorem Justified.top_not_below [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → ℕ} {v : ℕ → ℝ → ℝ} {n : ℕ}
    {w : ℕ → ℝ} {E : ℝ} {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)} (P : NTypes C G ty v n w E sched) (hG : G.Nonempty)
    (hsc : SingleCrossing v) {ys : ℝ} (htop : ∀ y, y ≠ ys → y - v n y < ys - v n ys) {l : C.Law}
    (hl : C.Justified l) (hIC : ICn v n (sched l).1 (sched l).2) (hB : Budn w n E (sched l).1 (sched l).2)
    (hy0 : 0 ≤ (sched l).2 n) : ¬ (sched l).2 n < ys := by
  intro hlow
  obtain ⟨c', y', hIC', hB', -, -, hgain⟩ :=
    top_undistorted_n hsc P.w_pos hIC hB hy0 hlow (htop _ hlow.ne)
  obtain ⟨l', hl', hsl'⟩ := P.rich c' y' hIC' hB'
  obtain ⟨b₀, hb₀⟩ := hG
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hl' (fun s b => ?_) ⟨s₀, b₀, ?_⟩ hl
  · by_cases hb : b ∈ G
    · rw [P.inside l s b hb, P.inside l' s b hb, hsl']
      exact (hgain (ty b) (P.ty_le b hb)).le
    · exact le_of_eq (P.outside l l' s b hb)
  · rw [P.inside l s₀ b₀ hb₀, P.inside l' s₀ b₀ hb₀, hsl']
    exact hgain (ty b₀) (P.ty_le b₀ hb₀)

/-! ### The top bracket: Diamond and Saez

A top earner of ability `n > 0` pays the rate `τ` on income above the threshold `z̄`: it keeps `z - τ (z - z̄)` (less a
fixed tax on the income below `z̄`) and bears the effort cost `z²/(2n)`. Its income responds to the net-of-tax rate
`1 - τ` with elasticity 1. -/

/-- A top earner's welfare from income `z` at the top rate `τ` (the fixed tax below the threshold left out). -/
noncomputable def topU (n zb τ z : ℝ) : ℝ := z - τ * (z - zb) - z ^ 2 / (2 * n)

/-- **The top earner's best income (I1; clean).** It earns `n (1 - τ)`, and its welfare there is
`n (1 - τ)²/2 + τ z̄`. -/
theorem top_choice {n : ℝ} (hn : 0 < n) (zb τ z : ℝ) :
    topU n zb τ z ≤ topU n zb τ (n * (1 - τ)) ∧ topU n zb τ (n * (1 - τ)) = n * (1 - τ) ^ 2 / 2 + τ * zb := by
  constructor
  · have e : topU n zb τ (n * (1 - τ)) - topU n zb τ z = (z - n * (1 - τ)) ^ 2 / (2 * n) := by
      unfold topU; field_simp; ring
    have : 0 ≤ (z - n * (1 - τ)) ^ 2 / (2 * n) := by positivity
    linarith
  · unfold topU; field_simp; ring

/-- **A higher top rate never helps a top earner who stays in the bracket (clean).** If `τ' ≤ τ`, the ability is
`n ≥ 0`, and the earner's income at `τ` is still above the threshold, its best welfare at `τ'` is at least that at
`τ`. -/
theorem top_welfare_anti {n zb τ τ' : ℝ} (hn : 0 ≤ n) (hτ : τ' ≤ τ) (hin : zb ≤ n * (1 - τ)) :
    n * (1 - τ) ^ 2 / 2 + τ * zb ≤ n * (1 - τ') ^ 2 / 2 + τ' * zb := by
  have e : n * (1 - τ') ^ 2 / 2 + τ' * zb - (n * (1 - τ) ^ 2 / 2 + τ * zb) =
      (τ - τ') * ((n * (1 - τ) + n * (1 - τ')) / 2 - zb) := by ring
  have h2 : n * (1 - τ) ≤ n * (1 - τ') := mul_le_mul_of_nonneg_left (by linarith) hn
  have h3 : 0 ≤ (n * (1 - τ) + n * (1 - τ')) / 2 - zb := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hτ) h3]

/-- The top bracket's revenue per top earner, when the top earners' mean ability is `nb`: `τ (nb (1 - τ) - z̄)`. -/
noncomputable def dsRev (nb zb τ : ℝ) : ℝ := τ * (nb * (1 - τ) - zb)

/-- The revenue-maximizing top rate in the unit-elasticity model: `(nb - z̄)/(2 nb)`. -/
noncomputable def dsPeak (nb zb : ℝ) : ℝ := (nb - zb) / (2 * nb)

/-- **The top bracket's revenue curve (clean).** Revenue at any rate is the peak revenue less `nb (τ - τ*)²`: it rises
up to `τ* = dsPeak` and falls beyond it. -/
theorem dsRev_peak {nb : ℝ} (hnb : 0 < nb) (zb τ : ℝ) :
    dsRev nb zb τ = dsRev nb zb (dsPeak nb zb) - nb * (τ - dsPeak nb zb) ^ 2 := by
  unfold dsRev dsPeak; field_simp; ring

/-- **The Diamond–Saez formula (clean, unit elasticity).** With the top earners' mean income at the peak rate
`z_m = nb (1 - τ*)` above the threshold `z̄ > 0`, and `a = z_m/(z_m - z̄)` the Pareto parameter of the top tail, the
revenue-maximizing top rate is `τ* = 1/(1 + a · e)` with the elasticity `e = 1`. -/
theorem diamond_saez_unit {nb zb : ℝ} (hzb : 0 < zb) (hlt : zb < nb) :
    dsPeak nb zb = 1 / (1 + 1 * (nb * (1 - dsPeak nb zb) / (nb * (1 - dsPeak nb zb) - zb))) := by
  have hnb : 0 < nb := hzb.trans hlt
  have e1 : nb * (1 - dsPeak nb zb) = (nb + zb) / 2 := by unfold dsPeak; field_simp; ring
  rw [e1]
  have h2 : (nb + zb) / 2 - zb = (nb - zb) / 2 := by ring
  rw [h2]
  have h3 : nb - zb ≠ 0 := by linarith
  unfold dsPeak
  field_simp
  ring

/-- **The Diamond–Saez condition for any elasticity (clean).** Let the top earners' mean income respond to the
net-of-tax rate with constant elasticity `e > 0`, `z_m(τ) = Z (1 - τ)^e`, and let it lie above the threshold `z̄`.
The revenue per top earner `τ (z_m(τ) - z̄)` has the derivative `z_m - z̄ - τ e z_m/(1 - τ)` at `τ < 1`, and it is zero
exactly when `τ = 1/(1 + a e)`, with `a = z_m/(z_m - z̄)` (the Pareto parameter): the top rate that maximizes revenue,
the bound of Const. Art. 131(1). (That this stationary point is the maximum is shown for `e = 1` in `dsRev_peak`.) -/
theorem diamond_saez_foc {Z e zb τ : ℝ} (hZ : 0 < Z) (he : 0 < e) (hτ : τ < 1)
    (hgap : zb < Z * (1 - τ) ^ e) :
    HasDerivAt (fun τ => τ * (Z * (1 - τ) ^ e - zb))
        (Z * (1 - τ) ^ e - zb - τ * (e * (Z * (1 - τ) ^ e) / (1 - τ))) τ ∧
      (Z * (1 - τ) ^ e - zb - τ * (e * (Z * (1 - τ) ^ e) / (1 - τ)) = 0 ↔
        τ = 1 / (1 + (Z * (1 - τ) ^ e / (Z * (1 - τ) ^ e - zb)) * e)) := by
  have h1τ : 0 < 1 - τ := by linarith
  have hd1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have hd2 : HasDerivAt (fun τ : ℝ => (1 - τ) ^ e) (-1 * e * (1 - τ) ^ (e - 1)) τ :=
    hd1.rpow_const (Or.inl h1τ.ne')
  have hpow : (1 - τ) ^ (e - 1) = (1 - τ) ^ e / (1 - τ) := Real.rpow_sub_one h1τ.ne' e
  have hd3 : HasDerivAt (fun τ : ℝ => Z * (1 - τ) ^ e - zb) (Z * (-1 * e * (1 - τ) ^ (e - 1))) τ :=
    (hd2.const_mul Z).sub_const zb
  have hd4 := (hasDerivAt_id τ).mul hd3
  refine ⟨hd4.congr_deriv ?_, ?_⟩
  · simp only [id, one_mul]
    rw [hpow]
    ring
  · set zm := Z * (1 - τ) ^ e with hzm
    have hD : 0 < zm - zb := by linarith
    have hzm0 : 0 < zm := by rw [hzm]; positivity
    have e1 : zm - zb - τ * (e * zm / (1 - τ)) = ((zm - zb) * (1 - τ) - τ * e * zm) / (1 - τ) := by
      field_simp
    have e2 : 1 / (1 + zm / (zm - zb) * e) = (zm - zb) / ((zm - zb) + e * zm) := by
      field_simp
    have hden : 0 < (zm - zb) + e * zm := by positivity
    rw [e1, e2, div_eq_zero_iff, eq_div_iff hden.ne']
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h h1τ.ne'
    · intro h
      left
      linarith

/-! ### Participation: Saez (2002)

A low earner of work cost `q` earns `w` if it works. The schedule pays everyone the guaranteed income `T₀` and takes
the participation tax `p` from those who work (a negative income tax with a phase-out has `p > 0`; an in-work credit
`p < 0`). -/

/-- What a low earner gains from the chance to work under the participation tax `p`, at its best choice (I1): it works
exactly when `w - q - p ≥ 0`. -/
noncomputable def partOwn (w q p : ℝ) : ℝ := max (w - q - p) 0

/-- **The participation choice (I1; clean).** Working pays `w - q - p` over not working; the being's best is the larger
of that and nothing. A higher participation tax never helps it. -/
theorem partOwn_anti (w q : ℝ) : Antitone (partOwn w q) := fun _ _ h =>
  max_le_max (by linarith) le_rfl

/-- The revenue of the participation tax `p` from the beings `i` with work costs `q i`: `p` from each who works. -/
noncomputable def partRev {ι : Type*} [Fintype ι] (w : ℝ) (q : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ i, p * (if q i ≤ w - p then 1 else 0)

/-- **Lowering the participation tax can raise its revenue (clean).** Going from `pA` to `pB < pA` gains `pB` from each
new worker and loses `pA - pB` on each being that worked already: revenue rises exactly when
`pB · (new workers) ≥ (pA - pB) · (old workers)`. Here with `w = 1`, costs `0, 3/5, 3/5`: at `pA = 1/2` only the first
works and the revenue is `1/2`; at `pB = 2/5` all three work and it is `6/5`. -/
theorem partRev_example :
    partRev 1 (![0, 3 / 5, 3 / 5] : Fin 3 → ℝ) (1 / 2) = 1 / 2 ∧
      partRev 1 (![0, 3 / 5, 3 / 5] : Fin 3 → ℝ) (2 / 5) = 6 / 5 := by
  constructor <;> norm_num [partRev, Fin.sum_univ_three]

end ManyTypes

/-! ## 3. A price wedge costs surplus (the engine of sections 4–9)

`wedge_loss` (clean) and `not_justified_of_wedge` (every chooser, given transfers) moved to `Lex.MarketFailures`
(`MarketFailures.wedge_loss`, `MarketFailures.not_justified_of_wedge`); the old names remain as deprecated
aliases at the end of this module. -/

/-! ## 4. The joint model: the self-selecting earnings tax with a harmful good (007.02, 007.12)

The two-type economy of `Tax` (hidden ability, the self-selecting schedule of Article X5) with a second good `b`
bought at the market price `p`, valued alike by both types (`h`: separability), whose use harms every being of the
group by `e` per unit of the group's weighted use. The open item of Article X2 ("the order of bases with hidden
ability") is settled here: the harmful good is charged exactly its marginal harm (no revenue markup), a harmless good
is not taxed at all relative to the numeraire (one rate on all consumption), and the earnings schedule does the rest.
The proof moves the harm into the accounts: an allocation with the harm at the price `p` is an allocation without it at
the social price `p + e (wL + wH)`, and Atkinson–Stiglitz (`Tax.atkinson_stiglitz`) applies there. -/

section Joint

open Tax (SAlloc SUL SUH SIC SBudget SAdmissible)

variable {vL vH h : ℝ → ℝ} {e wL wH p E : ℝ}

/-- The harm the group's use of the good does to each being of the group: `e` per unit of weighted use. -/
noncomputable def harm (e wL wH : ℝ) (A : SAlloc) : ℝ := e * (wL * A.bL + wH * A.bH)

/-- The allocation with each type's consumption now lowered by the common harm. -/
noncomputable def shiftH (e wL wH : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL - harm e wL wH A, A.bL, A.yH, A.aH - harm e wL wH A, A.bH⟩

/-- The inverse move: consumption now raised by the common harm. -/
noncomputable def unshiftH (e wL wH : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL + harm e wL wH A, A.bL, A.yH, A.aH + harm e wL wH A, A.bH⟩

/-- Moving the harm into consumption does not change the use of the good, so not the harm. -/
theorem harm_shiftH (A : SAlloc) : harm e wL wH (shiftH e wL wH A) = harm e wL wH A := rfl

/-- Nor does moving it back. -/
theorem harm_unshiftH (A : SAlloc) : harm e wL wH (unshiftH e wL wH A) = harm e wL wH A := rfl

/-- Moving the harm back and forth returns the allocation. -/
theorem shiftH_unshiftH (A : SAlloc) : shiftH e wL wH (unshiftH e wL wH A) = A := by
  cases A; simp [shiftH, unshiftH, harm]

/-- The low type's welfare after the move is its welfare less the harm. -/
theorem sul_shiftH (A : SAlloc) : SUL vL h (shiftH e wL wH A) = SUL vL h A - harm e wL wH A := by
  simp only [SUL, shiftH]; ring

/-- The high type's welfare after the move is its welfare less the harm. -/
theorem suh_shiftH (A : SAlloc) : SUH vH h (shiftH e wL wH A) = SUH vH h A - harm e wL wH A := by
  simp only [SUH, shiftH]; ring

/-- **Self-selection does not see the common harm**: it falls alike on a being whatever bundle it picks. -/
theorem sic_shiftH (A : SAlloc) : SIC vL vH h h (shiftH e wL wH A) ↔ SIC vL vH h h A := by
  simp only [SIC, SUL, SUH, shiftH]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The budget at the market price with the harm is the budget at the social price without it.** -/
theorem sbudget_shiftH (A : SAlloc) :
    SBudget wL wH (p + e * (wL + wH)) E (shiftH e wL wH A) ↔ SBudget wL wH p E A := by
  have e1 : wL * ((shiftH e wL wH A).aL + (p + e * (wL + wH)) * (shiftH e wL wH A).bL - (shiftH e wL wH A).yL) +
      wH * ((shiftH e wL wH A).aH + (p + e * (wL + wH)) * (shiftH e wL wH A).bH - (shiftH e wL wH A).yH) + E =
      wL * (A.aL + p * A.bL - A.yL) + wH * (A.aH + p * A.bH - A.yH) + E := by
    simp only [shiftH, harm]; ring
  simp only [SBudget]
  rw [e1]

/-- **Admissible at the market price with the harm, exactly when admissible at the social price without it.** -/
theorem sadm_shiftH (A : SAlloc) :
    SAdmissible vL vH h h wL wH (p + e * (wL + wH)) E (shiftH e wL wH A) ↔ SAdmissible vL vH h h wL wH p E A := by
  simp only [SAdmissible]
  rw [sic_shiftH, sbudget_shiftH]
  simp [shiftH]

/-- **The charge on a harmful good is exactly its marginal harm, given the self-selecting earnings tax (clean;
Kopczuk 2003; both types strictly better).** Let both types value the good alike (`h`, separability), and let
`xo ≥ 0` be the only maximizer of `h x - (p + m) x` with `m = e (wL + wH)` the marginal harm of a unit to the group:
the use at which the marginal value equals the price plus the marginal harm. Every admissible allocation in which some
type's use differs from `xo` is beaten by an admissible allocation with the same earnings in which both types use
`xo`, both strictly better off, the harm counted. So the good carries the charge `m` and no more: no revenue markup,
whatever revenue the schedule raises. -/
theorem charge_exact_clean (hwL : 0 < wL) (hwH : 0 < wH) {xo : ℝ} (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (wL + wH)) * x < h xo - (p + e * (wL + wH)) * xo) {A : SAlloc}
    (hA : SAdmissible vL vH h h wL wH p E A) (hd : A.bL ≠ xo ∨ A.bH ≠ xo) :
    ∃ A', SAdmissible vL vH h h wL wH p E A' ∧ A'.bL = xo ∧ A'.bH = xo ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      SUL vL h A - harm e wL wH A < SUL vL h A' - harm e wL wH A' ∧
      SUH vH h A - harm e wL wH A < SUH vH h A' - harm e wL wH A' := by
  obtain ⟨A'', hA'', hbL, hbH, hyL, hyH, h1, h2⟩ :=
    Tax.atkinson_stiglitz hwL hwH hxo0 hxo ((sadm_shiftH A).2 hA) hd
  refine ⟨unshiftH e wL wH A'', (sadm_shiftH _).1 (by rwa [shiftH_unshiftH]), hbL, hbH, hyL, hyH, ?_, ?_⟩
  · have e1 := sul_shiftH (vL := vL) (h := h) (e := e) (wL := wL) (wH := wH) (unshiftH e wL wH A'')
    rw [shiftH_unshiftH] at e1
    rw [← sul_shiftH, ← e1]
    exact h1
  · have e1 := suh_shiftH (vH := vH) (h := h) (e := e) (wL := wL) (wH := wH) (unshiftH e wL wH A'')
    rw [shiftH_unshiftH] at e1
    rw [← suh_shiftH, ← e1]
    exact h2

/-- **The charge as a price (clean).** If `xo > 0` maximizes `h x - (p + m) x` over `x ≥ 0` and `h` has the derivative
`d` at `xo`, then `d = p + m`: at the use the veil requires, the marginal value of the good is its market price plus
the marginal harm, so the charge per unit is exactly `m`. -/
theorem charge_as_price {xo m d : ℝ} (hpos : 0 < xo) (hbest : ∀ x, 0 ≤ x → h x - (p + m) * x ≤ h xo - (p + m) * xo)
    (hd : HasDerivAt h d xo) : d = p + m := by
  have := Tax.saving_wedge_zero hpos hbest hd
  linarith

variable {W : World} {C : Contract W}

/-- **Premise TTX (two types, the self-selecting schedule, a good that harms the group).** As `Tax.TwoTypesS`: the
beings of `G` are of two types, both present; under each law each gets its type's welfare in the allocation
`alloc l`, less the common harm the group's use does (`harm`, with the types' veil weights); beings outside `G` are
untouched; and every allocation admissible at the market price `p` is some feasible law's allocation. -/
structure TwoTypesX (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH h : ℝ → ℝ) (p e E : ℝ)
    (alloc : C.Law → SAlloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b =
    (if ty b then SUH vH h (alloc l) else SUL vL h (alloc l)) - harm e (wt C G ty false) (wt C G ty true) (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E A → ∃ l ∈ C.feasible, alloc l = A

variable {G : Finset W.Being} {ty : W.Being → Bool} {alloc : C.Law → SAlloc}

/-- **TTX is an instance of the one hidden-ability premise** (`HiddenAbility`): each type's utility in the
allocation, less the common harm. -/
theorem TwoTypesX.toHidden (P : TwoTypesX C G ty vL vH h p e E alloc) :
    HiddenAbility C G ty
      (fun i A => (if i then SUH vH h A else SUL vL h A) - harm e (wt C G ty false) (wt C G ty true) A)
      {A | SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E A} alloc :=
  ⟨P.inside, P.outside, fun A hA => P.rich A hA⟩

/-- **TTX is TTS at the social price.** With the harm moved into the accounts, the economy with the harmful good at the
market price `p` is `Tax`'s economy with saving at the price `p + e (wL + wH)`. -/
theorem TwoTypesX.toS (P : TwoTypesX C G ty vL vH h p e E alloc) :
    Tax.TwoTypesS C G ty vL vH h h (p + e * (wt C G ty false + wt C G ty true)) E
      (fun l => shiftH e (wt C G ty false) (wt C G ty true) (alloc l)) where
  wL_pos := P.wL_pos
  wH_pos := P.wH_pos
  inside l s b hb := by
    rw [P.inside l s b hb]
    split_ifs
    · rw [suh_shiftH]
    · rw [sul_shiftH]
  outside := P.outside
  rich A hA := by
    obtain ⟨l, hl, hal⟩ := P.rich (unshiftH e (wt C G ty false) (wt C G ty true) A)
      ((sadm_shiftH _).1 (by rwa [shiftH_unshiftH]))
    exact ⟨l, hl, by simp only [hal, shiftH_unshiftH]⟩

/-- **The veil charges a harmful good exactly its marginal harm (every chooser; premise TTX with separability).**
Every justified law with an admissible allocation gives both types the use `xo` at which the marginal value equals the
market price plus the marginal harm `e (wL + wH)`. With the self-selecting earnings tax of Article X5 in place, the
charge for harm carries no revenue markup (compare `pigou_exact_not_justified_flat`, under a flat earnings tax). -/
theorem Justified.charge_exact [Nonempty C.State] (P : TwoTypesX C G ty vL vH h p e E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo)
    (hxo : ∀ x, x ≠ xo → h x - (p + e * (wt C G ty false + wt C G ty true)) * x <
      h xo - (p + e * (wt C G ty false + wt C G ty true)) * xo)
    {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  Tax.Justified.saving_undistorted P.toS hxo0 hxo hl ((sadm_shiftH _).2 hA)

/-- **One rate on all consumption (every chooser; Atkinson–Stiglitz for goods).** The case `e = 0` of
`Justified.charge_exact`: a good that harms no one, valued alike by both types, is not taxed differently from the
numeraire in any justified law. Reduced or raised rates on particular goods are rejected; their distributional aim is
met by the earnings schedule. -/
theorem Justified.uniform_goods [Nonempty C.State] (P : TwoTypesX C G ty vL vH h p 0 E alloc) {xo : ℝ}
    (hxo0 : 0 ≤ xo) (hxo : ∀ x, x ≠ xo → h x - p * x < h xo - p * xo) {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = xo ∧ (alloc l).bH = xo :=
  Justified.charge_exact P hxo0 (by simpa using hxo) hl hA

end Joint

/-! ## 5. Value added tax (007.13) -/

section VAT

/-- **Production efficiency: no tax on intermediate inputs (Diamond and Mirrlees 1971; clean).** A producer turns an
input `m`, bought at the price `p ≠ 0`, into output `F m`; the surplus `F m - p m` has the only maximizer `mo`. Under a
tax `t ≠ 0` on the input it picks `mt`, a maximizer of `F m - (1 + t) p m` at which `F` has a derivative. Then the
surplus is strictly lower: an input tax wastes output, which a tax on final consumption raising the same revenue does
not. The same holds for robots and computation used as inputs (section 11). -/
theorem input_tax_loss {F : ℝ → ℝ} {p t mt mo d : ℝ} (hp : p ≠ 0) (ht : t ≠ 0)
    (hmt : ∀ m, F m - (1 + t) * p * m ≤ F mt - (1 + t) * p * mt) (hd : HasDerivAt F d mt)
    (hmo : ∀ m, m ≠ mo → F m - p * m < F mo - p * mo) : F mt - p * mt < F mo - p * mo :=
  MarketFailures.wedge_loss (q := (1 + t) * p) hmt hd hmo (by
    intro h
    have : t * p = 0 := by linarith
    exact (mul_ne_zero ht hp) this)

/-- **The credit-invoice VAT taxes value added once (clean).** If stage `i` buys at `S i` and sells at `S (i + 1)`, and
remits `t` times its sales less its purchases, the VAT remitted along the chain adds up to `t (S n - S 0)`: `t` times
the final price (when the first stage buys nothing), however many stages there are. -/
theorem vat_telescopes (S : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, t * (S (i + 1) - S i) = t * (S n - S 0) := by
  rw [← Finset.mul_sum, Finset.sum_range_sub]

/-- **A turnover tax cascades (clean).** Two stages add values `v₁, v₂`; each pays the turnover tax `t` on its sales and
passes it on. The tax in the final price is `t (v₁ + v₂) + t v₁ (1 + t)`: more than the VAT `t (v₁ + v₂)` by the tax
on tax and on earlier value, which an integrated firm (one stage) would not pay. A turnover tax therefore rewards
integration for its own sake. -/
theorem turnover_cascades (v₁ v₂ t : ℝ) :
    (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧
      ((v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)) := by
  constructor <;> ring

/-- **The excess of the turnover tax is positive (clean)**: `t v₁ (1 + t) > 0` when `t > 0` and the first stage adds
value. -/
theorem turnover_excess_pos {v₁ t : ℝ} (hv : 0 < v₁) (ht : 0 < t) : 0 < t * v₁ * (1 + t) := by positivity

/-- **An exemption in the middle of the chain cascades (clean).** Three stages add `v₁, v₂, v₃`; the middle one is
exempt. It cannot reclaim the VAT on its purchase and charges none; the next stage gets no credit. The VAT collected is
`t (v₁ + v₂ + v₃) + t v₁ (1 + t)`: the earlier value is taxed twice, with tax on tax. An exemption at the last stage
instead leaves its value added untaxed: `t (v₁ + v₂)` is collected, a reduced rate in effect. -/
theorem exemption_cascades (v₁ v₂ v₃ t : ℝ) :
    t * v₁ + t * (v₁ * (1 + t) + v₂ + v₃) = t * (v₁ + v₂ + v₃) + t * v₁ * (1 + t) ∧
      t * v₁ + t * v₂ = t * (v₁ + v₂) := by
  constructor <;> ring

/-- **The destination principle leaves trade undistorted (clean).** Under the destination principle every seller's
good bears the consumer's rate `t`, so a consumer facing two sellers compares `pA (1 + t)` with `pB (1 + t)`: exactly
the producer prices. Under the origin principle the comparison is `pA (1 + tA)` against `pB (1 + tB)`, which can
reverse it: here the cheaper producer (`1` against `11/10`) loses the sale at rates `1/5` and `0`. -/
theorem destination_neutral {pA pB t : ℝ} (ht : 0 < 1 + t) : pA * (1 + t) ≤ pB * (1 + t) ↔ pA ≤ pB :=
  mul_le_mul_iff_of_pos_right ht

/-- The origin principle's reversal, in numbers. -/
theorem origin_distorts : (1 : ℝ) < 11 / 10 ∧ (11 / 10 : ℝ) * (1 + 0) < 1 * (1 + 1 / 5) := by
  constructor <;> norm_num

/-- **The registration threshold (Keen and Mintz 2004; clean).** Registering a firm with value added `v i` raises
`t v i`, worth `μ t v i` in welfare (`μ > 0`: the excess burden of the distorting taxes it replaces), at a compliance
and administration cost `c`. Among all sets of registered firms, the set of firms with `c ≤ μ t v i` (a threshold on
value added, `v i ≥ c/(μ t)`) gives the most welfare. -/
theorem threshold_optimal {ι : Type*} (S U : Finset ι) (hS : S ⊆ U) (g : ι → ℝ) :
    ∑ i ∈ S, g i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ g i), g i :=
  Lex.threshold_optimal U S hS g

/-- The threshold form: with `μ t > 0`, registering exactly when `c ≤ μ t v` is registering exactly when the value
added is at least `c/(μ t)`. -/
theorem threshold_form {μ t c v : ℝ} (hμt : 0 < μ * t) : 0 ≤ μ * t * v - c ↔ c / (μ * t) ≤ v := by
  rw [div_le_iff₀ hμt]
  constructor <;> intro h <;> linarith

end VAT

/-! ## 6. Excises: harm to others only (007.14) -/

section Excise

/-- **An excise above the marginal harm wastes surplus where buyers are competent (clean).** In `Tax`'s worked
economy a competent buyer's use responds to the charge `tp`; with the harm `h` to others, the surplus at `tp` falls
short of that at `h` by `(tp - h)²/2`, strictly when `tp ≠ h`. An excise levied to change a competent being's
self-regarding consumption (any part above `h`) only destroys surplus: a competent buyer's own choice is its good. -/
theorem excise_loss {β h R x tp τ t : ℝ} (hne : tp ≠ h) :
    Tax.surplus β h R x tp τ t < Tax.surplus β h R x h τ t := by
  have e := Tax.pigou_best β h R x tp τ t
  have : 0 < (tp - h) ^ 2 / 2 := by have := sub_ne_zero.2 hne; positivity
  linarith

variable {W : World} {C : Contract W}

/-- **The veil rejects excises above the marginal harm on competent buyers (every chooser, given transfers).** If a
feasible law charges the marginal harm `h` instead of `tp ≠ h`, the laws differ only in the charge (the group's
totals differ by `Tax`'s surplus), and beings outside the group are no worse off, the law charging `tp` is not
justified. -/
theorem excise_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x tp τ t = total C G l' s - Tax.surplus β h R x h τ t) :
    ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr (excise_loss hne) hl' hout hacc

end Excise

/-! ## 7. Incidence (007.15) -/

section Incidence

/-- **Statutory incidence does not matter (clean).** With demand `D` at the buyers' price and supply `S` at the
sellers' price, a tax `t` per unit levied on buyers (market price `P`: buyers pay `P + t`) and the same tax levied on
sellers (market price `P'`: sellers keep `P' - t`) have the same equilibria: `P` clears the first market exactly when
`P' = P + t` clears the second, and buyers pay, and sellers keep, the same in both. -/
theorem incidence_invariance (D S : ℝ → ℝ) (t P : ℝ) :
    D (P + t) = S P ↔ D (P + t) = S ((P + t) - t) := by
  rw [add_sub_cancel_right]

/-- **Who bears a tax: the ratio of slopes (clean).** With linear demand `a - b p` and supply `c + d p` (`b, d > 0`),
the tax `t` raises the buyers' price by `d t/(b + d)` and lowers the sellers' by `b t/(b + d)`: the side that
responds less bears more, whoever remits the tax. -/
theorem incidence_linear {a b c d t : ℝ} (hb : 0 < b) (hd : 0 < d) :
    let pb := (a - c + d * t) / (b + d)
    a - b * pb = c + d * (pb - t) ∧ pb - (a - c) / (b + d) = d * t / (b + d) ∧
      (a - c) / (b + d) - (pb - t) = b * t / (b + d) := by
  intro pb
  have hbd : b + d ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pb] <;> field_simp <;> ring

/-- **Harberger (1962), closed economy (clean).** Two sectors with marginal products of capital `a₁ - b₁ K₁` and
`a₂ - b₂ K₂` (`b₁, b₂ > 0`), a fixed total `K`, and a tax `τ` on capital's return in sector 1. Where capital moves until
its net return is equal, that return is `(a₂ b₁ + a₁ b₂ - b₁ b₂ K - b₂ τ)/(b₁ + b₂)`: it falls by `b₂ τ/(b₁ + b₂)` in
both sectors, the untaxed one included. A tax on one sector's capital (a corporate tax) is borne by all capital. -/
theorem harberger_closed {a₁ a₂ b₁ b₂ K K₁ τ : ℝ} (hb : 0 < b₁ + b₂)
    (heq : a₁ - b₁ * K₁ - τ = a₂ - b₂ * (K - K₁)) :
    a₂ - b₂ * (K - K₁) = (a₂ * b₁ + a₁ * b₂ - b₁ * b₂ * K - b₂ * τ) / (b₁ + b₂) := by
  rw [eq_div_iff hb.ne']
  have : K₁ * (b₁ + b₂) = a₁ - a₂ + b₂ * K - τ := by linarith
  linear_combination b₂ * this

/-- **Harberger, open economy (clean).** If capital earns the world return `r` whatever the tax, capital in the taxed
sector falls to `(a₁ - r - τ)/b₁`, and the income of the immobile factor there, the output `a₁ K₁ - b₁ K₁²/2` less
what capital is paid, `(r + τ) K₁`, is `b₁ K₁²/2`: it falls with the tax. The tax falls on the immobile factor, not on
capital. -/
theorem harberger_open {a₁ b₁ r τ τ' : ℝ} (hb : 0 < b₁) (hτ : τ < τ') (hpos : 0 ≤ a₁ - r - τ') :
    let K₁ := fun τ => (a₁ - r - τ) / b₁
    a₁ - b₁ * K₁ τ - τ = r ∧
      a₁ * K₁ τ - b₁ * K₁ τ ^ 2 / 2 - (r + τ) * K₁ τ = b₁ * K₁ τ ^ 2 / 2 ∧
      b₁ * K₁ τ' ^ 2 / 2 < b₁ * K₁ τ ^ 2 / 2 := by
  intro K₁
  refine ⟨by simp only [K₁]; field_simp; ring, by simp only [K₁]; field_simp; ring, ?_⟩
  have h1 : K₁ τ' < K₁ τ := by
    simp only [K₁]
    exact div_lt_div_of_pos_right (by linarith) hb
  have h0 : 0 ≤ K₁ τ' := by simp only [K₁]; positivity
  have : K₁ τ' ^ 2 < K₁ τ ^ 2 := by nlinarith
  nlinarith

variable {W : World} {C : Contract W}

/-- **The veil judges a tax by what it does to beings, never by who remits it (every chooser).** Two laws that give
every being the same welfare in every state are worth the same to every chooser over every horizon, whatever entity
the law names as taxpayer: legal entities hold no position (Const. Art. 5(3)), so statements about who "pays" a tax
must name the beings who bear it. -/
theorem incidence_only {l l' : C.Law} (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l' = C.value T φ l :=
  Contract.value_congr h T φ

end Incidence

/-! ## 8. Taxes on entities (007.16) -/

section Entities

/-- The net present value of investing `I` now for the return `R` next period, at the normal return `r`. -/
noncomputable def npv (r I R : ℝ) : ℝ := -I + R / (1 + r)

/-- **A cash-flow tax is neutral (Brown 1948; clean).** Under a cash-flow tax `τ` (investment deducted at once, the
return taxed), the investor's after-tax value is `(1 - τ)` times the untaxed value: for `τ < 1` it ranks every pair of
investments as the untaxed value does, and it takes the share `τ` of the rent. -/
theorem cashflow_neutral {r τ : ℝ} (hτ : τ < 1) (I R I' R' : ℝ) :
    -(1 - τ) * I + (1 - τ) * R / (1 + r) = (1 - τ) * npv r I R ∧
      ((1 - τ) * npv r I R ≤ (1 - τ) * npv r I' R' ↔ npv r I R ≤ npv r I' R') := by
  refine ⟨by unfold npv; ring, ?_⟩
  exact mul_le_mul_iff_of_pos_left (by linarith)

/-- **An allowance for corporate equity is a cash-flow tax in present value (clean).** Taxing the return less the
investment and less the normal return on it (`R - (1 + r) I`) at `τ` next period leaves the investor exactly
`(1 - τ)` times the untaxed value: neutral, a tax on rent only. -/
theorem ace_eq_cashflow {r τ I R : ℝ} (hr : 1 + r ≠ 0) :
    -I + (R - τ * (R - (1 + r) * I)) / (1 + r) = (1 - τ) * npv r I R := by
  unfold npv; field_simp; ring

/-- **The classical corporate tax distorts investment (clean).** Taxing the return less the investment only (no
allowance for the normal return) at `0 < τ < 1`, with `r > 0`: if the firm picks `It` maximizing its after-tax value
`-I + (R I - τ (R I - I))/(1 + r)`, `R` has a derivative there, and `Io` is the only maximizer of the untaxed value,
then `It` gives strictly less value: the normal return is taxed and investment falls short. -/
theorem income_tax_distorts {R : ℝ → ℝ} {r τ It Io d : ℝ} (hr : 0 < r) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hIt : ∀ I, -I + (R I - τ * (R I - I)) / (1 + r) ≤ -It + (R It - τ * (R It - It)) / (1 + r))
    (hd : HasDerivAt R d It) (hIo : ∀ I, I ≠ Io → npv r I (R I) < npv r Io (R Io)) :
    npv r It (R It) < npv r Io (R Io) := by
  have h1r : 0 < 1 + r := by linarith
  -- in the form of `wedge_loss`: maximize `R I - q I` with `q = (1 + r - τ)/(1 - τ)` against `q₀ = 1 + r`
  have hq : ∀ I, R I - (1 + r - τ) / (1 - τ) * I ≤ R It - (1 + r - τ) / (1 - τ) * It := by
    intro I
    have := hIt I
    have h1τ : 0 < 1 - τ := by linarith
    have e1 : -I + (R I - τ * (R I - I)) / (1 + r) = (1 - τ) / (1 + r) * (R I - (1 + r - τ) / (1 - τ) * I) := by
      field_simp; ring
    have e2 : -It + (R It - τ * (R It - It)) / (1 + r) =
        (1 - τ) / (1 + r) * (R It - (1 + r - τ) / (1 - τ) * It) := by
      field_simp; ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hIo' : ∀ I, I ≠ Io → R I - (1 + r) * I < R Io - (1 + r) * Io := by
    intro I hI
    have := hIo I hI
    unfold npv at this
    have e : ∀ J, -J + R J / (1 + r) = (R J - (1 + r) * J) / (1 + r) := fun J => by field_simp; ring
    rw [e, e] at this
    exact (div_lt_div_iff_of_pos_right h1r).1 this
  have hne : (1 + r - τ) / (1 - τ) ≠ 1 + r := by
    intro h
    have h1τ : (1 - τ) ≠ 0 := by linarith
    rw [div_eq_iff h1τ] at h
    nlinarith
  have := MarketFailures.wedge_loss hq hd hIo' hne
  unfold npv
  have e : ∀ J, -J + R J / (1 + r) = (R J - (1 + r) * J) / (1 + r) := fun J => by field_simp; ring
  rw [e, e]
  exact (div_lt_div_iff_of_pos_right h1r).2 this

/-- **Debt bias, and its removal (clean).** With interest deductible and equity returns not, financing a share `d` by
debt costs `r - d r τ`, falling in `d` when `r τ > 0`: the tax pushes firms toward debt, and with it toward insolvency,
whose cost falls on others (Chapter 5's logic for capital rules). Under an allowance for corporate equity at the normal
return the cost is `r (1 - τ)` whatever `d`: financing is left to the firm's own reasons. -/
theorem debt_bias {r τ d d' : ℝ} (hrτ : 0 < r * τ) (hd : d < d') :
    (1 - d') * r + d' * (r * (1 - τ)) < (1 - d) * r + d * (r * (1 - τ)) ∧
      (1 - d) * (r * (1 - τ)) + d * (r * (1 - τ)) = r * (1 - τ) := by
  constructor
  · nlinarith
  · ring

/-- The base of a destination-based cash-flow tax on a firm that sells `D` at home, exports `X`, buys `K` at home and
imports `M` units from an affiliate abroad at the transfer price `π`: exports are exempt and imports not deductible,
so the base is `D - K`. -/
def dbcftBase (D _X K _M _π : ℝ) : ℝ := D - K

/-- The base of an origin-based profit tax on the same firm: `D + X - K - π M`. -/
def originBase (D X K M π : ℝ) : ℝ := D + X - K - π * M

/-- **A destination-based cash-flow tax cannot be shifted by transfer prices (Auerbach et al. 2017; clean).** Changing
the transfer price from `π` to `π'` leaves the destination-based base unchanged, while it moves the origin-based base
by `-(π' - π) M`: a higher price paid to the affiliate abroad moves profit out of the jurisdiction. -/
theorem dbcft_shift_proof (D X K M π π' : ℝ) :
    dbcftBase D X K M π' = dbcftBase D X K M π ∧
      originBase D X K M π' - originBase D X K M π = -(π' - π) * M := by
  constructor
  · rfl
  · unfold originBase; ring

end Entities

/-! ## 9. Capital gains (007.17)

A being holds an asset worth `V` (bought for `B`) that will return `rA`; another asset returns `r`. Gains are taxed at
`τ` when realized; everything is realized at the end of the next period. -/

section Gains

/-- Keeping the asset and realizing at the end: `V (1 + rA)` less the tax on the whole gain. -/
noncomputable def keepVal (V B rA τ : ℝ) : ℝ := V * (1 + rA) - τ * (V * (1 + rA) - B)

/-- Switching now: the tax on the gain so far is paid now, the rest reinvested at `r` and its gain taxed later. -/
noncomputable def switchVal (V B r τ : ℝ) : ℝ := (V - τ * (V - B)) * (1 + r * (1 - τ))

/-- **Lock-in (clean).** With no basis (`B = 0`), `V > 0` and `τ < 1`, switching pays exactly when `r (1 - τ) > rA`.
So a being keeps an asset with `r (1 - τ) ≤ rA < r`, although the other asset returns more: taxing gains on realization
locks capital into worse uses. -/
theorem lock_in_iff {V rA r τ : ℝ} (hV : 0 < V) (hτ : τ < 1) :
    keepVal V 0 rA τ < switchVal V 0 r τ ↔ rA < r * (1 - τ) := by
  have e : switchVal V 0 r τ - keepVal V 0 rA τ = V * (1 - τ) * (r * (1 - τ) - rA) := by
    unfold switchVal keepVal; ring
  have hp : 0 < V * (1 - τ) := mul_pos hV (by linarith)
  constructor
  · intro h
    have : 0 < V * (1 - τ) * (r * (1 - τ) - rA) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 hp
    linarith
  · intro h
    have : 0 < V * (1 - τ) * (r * (1 - τ) - rA) := mul_pos hp (by linarith)
    linarith

/-- **Lock-in happens (clean).** With `V > 0`, `0 < τ < 1` and `r > 0`, the asset returning `rA = r (1 - τ/2) < r` is
kept: keeping it is worth strictly more after tax than switching to the better asset. -/
theorem lock_in {V r τ : ℝ} (hV : 0 < V) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) :
    r * (1 - τ / 2) < r ∧ switchVal V 0 r τ < keepVal V 0 (r * (1 - τ / 2)) τ := by
  constructor
  · nlinarith
  · have e : keepVal V 0 (r * (1 - τ / 2)) τ - switchVal V 0 r τ = V * (1 - τ) * (r * τ / 2) := by
      unfold switchVal keepVal; ring
    have : 0 < V * (1 - τ) * (r * τ / 2) := by
      have : 0 < 1 - τ := by linarith
      positivity
    linarith

/-- Keeping under a retrospective charge (Auerbach 1991): at realization the tax on the gain accrued before is paid
with interest at the after-tax normal return `r (1 - τ)`, and the gain of the period at `τ`. -/
noncomputable def retroKeep (V B rA r τ : ℝ) : ℝ := V * (1 + rA * (1 - τ)) - τ * (V - B) * (1 + r * (1 - τ))

/-- **A retrospective charge with interest removes lock-in (clean).** Switching less keeping is
`(1 - τ) V (r - rA)` whatever the basis: the being switches exactly when the other asset returns more before tax. The
deferral is no longer worth anything. -/
theorem retrospective_neutral (V B rA r τ : ℝ) :
    switchVal V B r τ - retroKeep V B rA r τ = (1 - τ) * V * (r - rA) := by
  unfold switchVal retroKeep; ring

/-- **Step-up at death forgives the tax and deepens lock-in (clean).** If an heir takes the asset at its value (step-up
of basis, IRC 1014), the holder's estate keeps `V (1 + rA)` untaxed: the tax `τ (V (1 + rA) - B)` that realization at
death would collect is forgiven, so the inheritance base loses an untaxed gain. And with no basis, `τ = 1/4`,
`r = 1/10`, an asset returning nothing is held rather than switched. -/
theorem stepup_forgives (V B rA τ : ℝ) :
    V * (1 + rA) - keepVal V B rA τ = τ * (V * (1 + rA) - B) ∧
      switchVal 1 0 (1 / 10) (1 / 4) < 1 * (1 + 0) := by
  constructor
  · unfold keepVal; ring
  · norm_num [switchVal]

/-- **Inflation gains are not income (clean).** If the price level rises by `π` and the asset's value `V` lies between
its basis `B` and `B (1 + π)`, the nominal gain `V - B` is positive while the real gain `V - B (1 + π)` is negative: a
tax on nominal gains taxes a real loss. Indexing the basis removes it. -/
theorem nominal_gain_real_loss {V B π : ℝ} (h1 : B < V) (h2 : V < B * (1 + π)) : 0 < V - B ∧ V - B * (1 + π) < 0 :=
  ⟨by linarith, by linarith⟩

end Gains

/-! ## 10. Wealth taxes, and beings that need not die (007.18, 007.11) -/

section Wealth

/-- **A wealth tax is a tax on the return (clean).** A tax at the rate `w` on wealth `A` that returns `r ≠ 0` is a tax
at the rate `w/r` on the return `r A`. On the normal return it falls under Article X7's presumption; on rents it repeats
Article X4. -/
theorem wealth_as_return_tax {r : ℝ} (hr : r ≠ 0) (w A : ℝ) : w * A = w / r * (r * A) := by
  field_simp

/-- **A wealth tax bears hardest on low returns (clean).** Its rate on the return, `w/r`, falls as the return rises: a
holder earning the normal return pays a higher rate on it than a holder earning a rent. -/
theorem wealth_tax_heavier_on_low_return {w r₁ r₂ : ℝ} (hw : 0 ≤ w) (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) :
    w / r₂ ≤ w / r₁ :=
  div_le_div_of_nonneg_left hw h1 h12

/-- **Beings that need not die: the annual tax on inherited wealth (clean).** With the inheritance rate `τ` per
generation interval `G` and the return `r`, the annual rate `Lineages.annualRate τ G` on the inherited stock leaves
after `G` years `(1 + r)^G (1 - τ)` per unit: exactly what an heir taxed at `τ` would hold. A being that never dies,
untaxed, would escape Article X8 forever; the annual tax applies to the inherited stock only, not to what the being
saves from its earnings (Article X7). -/
theorem immortal_equiv {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) (r : ℝ) :
    ((1 + r) * (1 - Lineages.annualRate τ G)) ^ G = (1 + r) ^ G * (1 - τ) := by
  rw [mul_pow, (Lineages.annualRate_equiv hτ0 hτ1 hG).1]

end Wealth

/-! ## 11. The unit of taxation: individuals, and lineages as one (007.19, 007.11) -/

section Filing

/-- **Splitting income lowers a convex schedule's tax (clean).** If the schedule `T` is convex on `[0, ∞)` with
`T 0 = 0`, then `k` filers each earning `y/k` pay together `k T (y/k) ≤ T y` (`k ≥ 1`). -/
theorem split_le {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {k y : ℝ} (hk : 1 ≤ k)
    (hy : 0 ≤ y) : k * T (y / k) ≤ T y := by
  have hk0 : 0 < k := by linarith
  have ha : (0 : ℝ) ≤ 1 / k := by positivity
  have hb : (0 : ℝ) ≤ 1 - 1 / k := by rw [sub_nonneg, div_le_one hk0]; exact hk
  have h := hT.2 (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (le_refl (0 : ℝ))) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  have e : 1 / k * y = y / k := by ring
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hk0.le
  have e2 : k * (1 / k * T y) = T y := by field_simp
  linarith

/-- **Forking cuts a lineage's tax under per-copy filing (clean).** If the schedule is strictly convex on `[0, ∞)`
with `T 0 = 0`, a lineage earning `y > 0` in all pays strictly less as `k'` copies than as `k < k'` copies
(`1 ≤ k`): `k' T (y/k') < k T (y/k)`. Under I1 a self-interested lineage copies itself to cut its tax, and under G a
bad one does so without limit; one schedule per lineage, applied to the lineage's whole income, is copy-invariant. -/
theorem split_strictAnti {T : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {k k' y : ℝ}
    (hk : 1 ≤ k) (hkk : k < k') (hy : 0 < y) : k' * T (y / k') < k * T (y / k) := by
  have hk0 : 0 < k := by linarith
  have hk'0 : 0 < k' := by linarith
  have hyk : 0 < y / k := div_pos hy hk0
  have ha : (0 : ℝ) < k / k' := div_pos hk0 hk'0
  have hb : (0 : ℝ) < 1 - k / k' := by rw [sub_pos, div_lt_one hk'0]; exact hkk
  have h := hT.2 (Set.mem_Ici.2 hyk.le) (Set.mem_Ici.2 (le_refl (0 : ℝ))) hyk.ne' ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  have e : k / k' * (y / k) = y / k' := by field_simp
  rw [e] at h
  have := mul_lt_mul_of_pos_left h hk'0
  have e2 : k' * (k / k' * T (y / k)) = k * T (y / k) := by field_simp
  linarith

end Filing

/-! ## 12. Robots, AI and computation (007.21)

Robots are an input: by production efficiency (`input_tax_loss`) they are not taxed as such. The exception of
Guerreiro, Rebelo and Teles (2022): robot owners use `k` robots at the price `p`, gross return `α k - β k²/2`; each
robot lowers the wage of workers in routine occupations by `γ`. While those workers cannot change occupation (the
present generation), a robot tax raises their wage, which no earnings tax can do for them alone. -/

section Robots

/-- **The owners' choice under a robot tax `τ` (I1; clean)**: `(α - p - τ)/β` robots. -/
theorem robot_choice {α p τ β : ℝ} (hβ : 0 < β) (k : ℝ) :
    (α - p - τ) * k - β * k ^ 2 / 2 ≤
      (α - p - τ) * ((α - p - τ) / β) - β * ((α - p - τ) / β) ^ 2 / 2 := by
  have e : (α - p - τ) * ((α - p - τ) / β) - β * ((α - p - τ) / β) ^ 2 / 2 -
      ((α - p - τ) * k - β * k ^ 2 / 2) = β * (k - (α - p - τ) / β) ^ 2 / 2 := by
    field_simp; ring
  have : 0 ≤ β * (k - (α - p - τ) / β) ^ 2 / 2 := by positivity
  linarith

/-- **The robot tax's cost and its transfer (clean).** At the owners' choice, the tax `τ` loses the surplus `τ²/(2β)`
and raises the routine wage by `γ τ/β`. -/
theorem robot_effects {α p τ β γ w₀ : ℝ} (hβ : 0 < β) :
    let k := fun τ => (α - p - τ) / β
    ((α - p) * k 0 - β * k 0 ^ 2 / 2) - ((α - p) * k τ - β * k τ ^ 2 / 2) = τ ^ 2 / (2 * β) ∧
      (w₀ - γ * k τ) - (w₀ - γ * k 0) = γ * τ / β := by
  intro k
  constructor <;> simp only [k] <;> field_simp <;> ring

/-- **Guerreiro–Rebelo–Teles, the short run (clean).** Weigh the routine workers' gain by `gR` and the owners' loss
(the transfer and the lost surplus) by `gO`, with `0 ≤ gO < gR` (the routine workers worse off, a chooser that gives
them priority): some robot tax `τ > 0` raises the weighted sum. -/
theorem grt_short_run {gR gO γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hg : gO < gR) (hgO : 0 ≤ gO) :
    ∃ τ, 0 < τ ∧ 0 < gR * (γ * τ / β) - gO * (γ * τ / β + τ ^ 2 / (2 * β)) := by
  set D := gR - gO with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  set τ := γ * D / (gO + 1) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have h1 : gO * τ ≤ γ * D := by
    rw [hτ, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hγ hD0]
  refine ⟨τ, hτ0, ?_⟩
  have e : gR * (γ * τ / β) - gO * (γ * τ / β + τ ^ 2 / (2 * β)) = τ / β * (γ * D - gO * τ / 2) := by
    rw [hD]; field_simp; ring
  rw [e]
  have : 0 < γ * D - gO * τ / 2 := by nlinarith [mul_pos hγ hD0]
  positivity

/-- **Guerreiro–Rebelo–Teles, the long run, and the utilitarian (clean).** Once occupations adjust, the routine wage
no longer moves with robots (`γ = 0`), and for equal weights (the utilitarian) the transfer nets out: in both cases
every robot tax `τ ≠ 0` lowers the weighted sum. The robot tax is temporary at most, and only for choosers who give
the routine workers priority. -/
theorem grt_long_run {g gR γ β τ : ℝ} (hβ : 0 < β) (hg : 0 < g) (hτ : τ ≠ 0) :
    gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) < 0 ∧
      g * (γ * τ / β) - g * (γ * τ / β + τ ^ 2 / (2 * β)) < 0 := by
  have : 0 < g * (τ ^ 2 / (2 * β)) := by have := pow_pos (abs_pos.2 hτ) 2; rw [sq_abs] at this; positivity
  have e1 : gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) = -(g * (τ ^ 2 / (2 * β))) := by ring
  have e2 : g * (γ * τ / β) - g * (γ * τ / β + τ ^ 2 / (2 * β)) = -(g * (τ ^ 2 / (2 * β))) := by ring
  constructor <;> linarith

end Robots

/-! ## 13. Tax expenditures (007.23) -/

section Expenditures

/-- **Increasing differences of a convex function (clean).** For a convex `T`, `a ≤ b` and `d ≥ 0`:
`T (a + d) + T b ≤ T a + T (b + d)`. -/
theorem convex_incr {T : ℝ → ℝ} (hT : ConvexOn ℝ Set.univ T) {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    T (a + d) + T b ≤ T a + T (b + d) := by
  rcases (add_nonneg (sub_nonneg.2 hab) hd).eq_or_lt with hL | hL
  · have hba : b = a := by linarith
    have hd0 : d = 0 := by linarith
    subst hba hd0
    simp
  have hL' : b - a + d ≠ 0 := hL.ne'
  have hlam : 0 ≤ (b - a) / (b - a + d) := div_nonneg (sub_nonneg.2 hab) hL.le
  have hmu : 0 ≤ d / (b - a + d) := div_nonneg hd hL.le
  have hsum : (b - a) / (b - a + d) + d / (b - a + d) = 1 := by rw [← add_div]; exact div_self hL'
  have hsum' : d / (b - a + d) + (b - a) / (b - a + d) = 1 := by linarith
  have h1 := hT.2 (Set.mem_univ a) (Set.mem_univ (b + d)) hlam hmu hsum
  have h2 := hT.2 (Set.mem_univ a) (Set.mem_univ (b + d)) hmu hlam hsum'
  simp only [smul_eq_mul] at h1 h2
  have e1 : (b - a) / (b - a + d) * a + d / (b - a + d) * (b + d) = a + d := by field_simp; ring
  have e2 : d / (b - a + d) * a + (b - a) / (b - a + d) * (b + d) = b := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : (b - a) / (b - a + d) * T a + d / (b - a + d) * T a = T a := by rw [← add_mul, hsum, one_mul]
  have e4 : d / (b - a + d) * T (b + d) + (b - a) / (b - a + d) * T (b + d) = T (b + d) := by
    rw [← add_mul, hsum', one_mul]
  linarith

/-- **A deduction is worth more to those with higher rates (clean).** Under a convex schedule `T`, deducting `d ≥ 0`
saves `T y - T (y - d)`, which rises with income `y`: a deduction is a subsidy at the giver's marginal rate. -/
theorem deduction_rises {T : ℝ → ℝ} (hT : ConvexOn ℝ Set.univ T) {y y' d : ℝ} (hd : 0 ≤ d) (hy : y ≤ y') :
    T y - T (y - d) ≤ T y' - T (y' - d) := by
  have := convex_incr hT (a := y - d) (b := y' - d) (by linarith) hd
  simp only [sub_add_cancel] at this
  linarith

/-- **A deduction at the wrong rate wastes the giving it subsidizes (clean).** A giver values giving `g` at `u g` and
pays `1 - m` per unit when its marginal rate is `m` (the deduction); each unit also benefits others by `e`. If it
gives `gm`, a best choice at the price `1 - m`, `u` has a derivative there, and `go` is the only maximizer of the
surplus `u g - (1 - e) g`, then `m ≠ e` loses surplus. A matching grant at the uniform rate `e` loses none; a deduction,
whose rate differs between givers, cannot be at `e` for all. Giving to a good of the giver's own (a religion's
services to its members) has `e = 0`: no subsidy. -/
theorem deduction_wrong_rate {u : ℝ → ℝ} {m e gm go d : ℝ} (hgm : ∀ g, u g - (1 - m) * g ≤ u gm - (1 - m) * gm)
    (hd : HasDerivAt u d gm) (hgo : ∀ g, g ≠ go → u g - (1 - e) * g < u go - (1 - e) * go) (hme : m ≠ e) :
    u gm - (1 - e) * gm < u go - (1 - e) * go :=
  MarketFailures.wedge_loss hgm hd hgo fun h => hme (by linarith)

end Expenditures

/-! ## 14. Transaction taxes (007.24) -/

section Transactions

/-- The surplus a sale realizes under a tax `t` on the transfer: the gain `vb - vs` if the parties trade (they trade
exactly when the gain covers the tax, I1), nothing otherwise. The tax itself is a transfer. -/
noncomputable def saleSurplus (vb vs t : ℝ) : ℝ := if t ≤ vb - vs then vb - vs else 0

/-- **A transfer tax blocks trades worth making (clean).** If the sale would gain `0 < vb - vs < t`, the tax `t` stops
it: the surplus is lost and the tax raises nothing. Without the tax the sale goes ahead. -/
theorem transfer_tax_blocks {vb vs t : ℝ} (h0 : 0 < vb - vs) (ht : vb - vs < t) :
    saleSurplus vb vs t = 0 ∧ saleSurplus vb vs 0 = vb - vs := by
  constructor
  · simp [saleSurplus, not_le.2 ht]
  · simp [saleSurplus, h0.le]

/-- **A tax on the land's value does not block its sale (clean).** A tax on land assessed on the land, whoever holds
it, lowers the buyer's and the seller's values alike, by its capitalized amount `L`: the gain from the sale is
unchanged. -/
theorem land_value_tax_neutral (vb vs L : ℝ) : (vb - L) - (vs - L) = vb - vs := by ring

end Transactions

/-! ## 15. Gifts and generation-skipping (007.10) -/

section Gifts

/-- **An untaxed gift is an inheritance moved forward, and escapes the tax (clean).** Giving `G > 0` now, invested at
`r`, gives the heir `G (1 + r)`; leaving it at death under the inheritance rate `τ > 0` gives `(1 - τ) G (1 + r)`.
Without a gift tax every giver gives early and the inheritance base is gone; a gift tax at the inheritance rate makes
the two equal. -/
theorem gift_loophole {G τ r : ℝ} (hG : 0 < G) (hτ : 0 < τ) (hr : 0 < 1 + r) :
    (1 - τ) * G * (1 + r) < G * (1 + r) ∧ (1 - τ) * G * (1 + r) = (1 - τ) * (G * (1 + r)) := by
  constructor
  · nlinarith [mul_pos (mul_pos hτ hG) hr]
  · ring

/-- **A progressive schedule rewards splitting gifts (clean).** If `T` is convex on `[0, ∞)` with `T 0 = 0`, then
`T a + T b ≤ T (a + b)` for `a, b ≥ 0`. -/
theorem superadd_of_convex {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : T a + T b ≤ T (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [h0]
  have hab := Set.mem_Ici.2 hs.le
  have z0 := Set.mem_Ici.2 (le_refl (0 : ℝ))
  have hpa : 0 ≤ a / (a + b) := div_nonneg ha hs.le
  have hpb : 0 ≤ b / (a + b) := div_nonneg hb hs.le
  have h1 := hT.2 hab z0 hpa hpb (by rw [← add_div]; exact div_self hs.ne')
  have h2 := hT.2 hab z0 hpb hpa (by rw [← add_div, add_comm]; exact div_self hs.ne')
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h1 h2
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : b / (a + b) * (a + b) = b := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by field_simp
  linarith

/-- **Splitting a transfer into gifts never raises a convex schedule's tax (clean).** For gifts `g i ≥ 0`,
`∑ T (g i) ≤ T (∑ g i)`. So gifts are cumulated over the giver's life. -/
theorem split_gifts_le {ι : Type*} {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) (s : Finset ι)
    (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, T (g i) ≤ T (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hga := hg a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have := superadd_of_convex hT h0 hga hs
    linarith

/-- **Cumulation (clean).** Taxing the `k`-th gift at `T (G (k + 1)) - T (G k)`, with `G k` the giver's gifts so far,
collects `T (G n) - T (G 0)` over `n` gifts: the tax of one transfer of the whole. -/
theorem cumulation (T : ℝ → ℝ) (Gc : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (T (Gc (k + 1)) - T (Gc k)) = T (Gc n) - T (Gc 0) :=
  Finset.sum_range_sub (fun k => T (Gc k)) n

/-- **Generation-skipping (clean).** Passing `X` through the middle generation leaves `(1 - τ)² X`; giving it to the
grandchild directly leaves `(1 - τ)(1 - τg) X`. The two are equal exactly when the generation-skipping tax `τg` equals
the inheritance rate `τ` (for `τ ≠ 1`). -/
theorem gst_equal {τ τg : ℝ} (hτ : τ ≠ 1) : (1 - τ) * (1 - τg) = (1 - τ) * (1 - τ) ↔ τg = τ := by
  have h : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  constructor
  · intro e
    have := mul_left_cancel₀ h e
    linarith
  · rintro rfl
    rfl

end Gifts

/-! ## 16. Models: every axiom of `Lex.Axioms` holds, G3 holds, and the premises bite

Every model is a contract over `Worlds.Gen3.world` (three individuals, being 1 of the next generation) built
with `Worlds.Gen3.econS`: three equally likely states, one bad actor in each, so G1, G2 and G3 hold
(`econS_badMinority`). -/

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)
open Tax (SAlloc SUL SUH SAdmissible)

/-! ### Single crossing is consistent -/

/-- **Single crossing holds for linear costs falling with ability** (`v k y = y/(k + 1)`). -/
theorem crossing_consistent : SingleCrossing fun k y => y / ((k : ℝ) + 1) := by
  intro i j hij y y' _ hy
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  have e1 : y' / ((j : ℝ) + 1) - y / ((j : ℝ) + 1) = (y' - y) / ((j : ℝ) + 1) := by ring
  have e2 : y' / ((i : ℝ) + 1) - y / ((i : ℝ) + 1) = (y' - y) / ((i : ℝ) + 1) := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (by linarith) hi hij'

/-! ### Stiglitz with three types: the maximin schedule

Types `0, 1, 2` with costs of earning `y²/2`, `y²/4`, `y²/6` (abilities 1, 2, 3; first-best earnings 1, 2, 3), equal
masses, no public spending. -/

/-- The costs of earning of the three types. -/
noncomputable def v3 (k : ℕ) (y : ℝ) : ℝ := y ^ 2 / (2 * ((k : ℝ) + 1))

/-- Type `k`'s marginal cost of earning at `y` is `y/(k + 1)`. -/
theorem v3_deriv (k : ℕ) (y : ℝ) : HasDerivAt (v3 k) (y / ((k : ℝ) + 1)) y := by
  have hk : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have := (hasDerivAt_pow 2 y).div_const (2 * ((k : ℝ) + 1))
  refine this.congr_deriv ?_
  field_simp
  ring

/-- The maximin schedule's consumption. -/
noncomputable def c3 (k : ℕ) : ℝ := if k = 0 then 23 / 24 else if k = 1 then 35 / 24 else 31 / 12

/-- The maximin schedule's earnings: `1/2, 3/2, 3`. -/
noncomputable def y3 (k : ℕ) : ℝ := if k = 0 then 1 / 2 else if k = 1 then 3 / 2 else 3

/-- **The maximin schedule self-selects and spends the budget.** -/
theorem s3_admissible : ICn v3 2 c3 y3 ∧ Budn (fun _ => 1) 2 0 c3 y3 := by
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · interval_cases i <;> interval_cases j <;> norm_num [v3, c3, y3]
  · norm_num [Budn, Finset.sum_range_succ, c3, y3]

/-- **The shape of the maximin schedule (Stiglitz 1982).** The types get `5/6`, `43/48`, `13/12`. The implicit marginal
rates `1 - v' (y)` are `1/2`, `1/4` and `0`: distortion is largest at the bottom, falls as ability rises, and vanishes
at the top, where type 2 earns its first best `3`. -/
theorem s3_shape :
    c3 0 - v3 0 (y3 0) = 5 / 6 ∧ c3 1 - v3 1 (y3 1) = 43 / 48 ∧ c3 2 - v3 2 (y3 2) = 13 / 12 ∧
      1 - y3 0 / ((0 : ℕ) + 1 : ℝ) = 1 / 2 ∧ 1 - y3 1 / ((1 : ℕ) + 1 : ℝ) = 1 / 4 ∧
      1 - y3 2 / ((2 : ℕ) + 1 : ℝ) = 0 := by
  norm_num [v3, c3, y3]

/-- The surplus identity behind the maximin bound: three times the lowest type's welfare, plus the slack in the two
adjacent downward constraints and in the budget, plus three squares, is `5/2`. -/
theorem s3_identity (c y : ℕ → ℝ) :
    3 * (c 0 - v3 0 (y 0)) + 2 * ((c 1 - v3 1 (y 1)) - (c 0 - v3 1 (y 0))) +
        ((c 2 - v3 2 (y 2)) - (c 1 - v3 2 (y 1))) + ((y 0 + y 1 + y 2) - (c 0 + c 1 + c 2)) +
        (y 0 - 1 / 2) ^ 2 + (y 1 - 3 / 2) ^ 2 / 3 + (y 2 - 3) ^ 2 / 6 = 5 / 2 := by
  simp only [v3]; norm_num; ring

/-- **The maximin bound.** In every self-selecting schedule within the budget the lowest type gets at most `5/6`. -/
theorem s3_bound {c y : ℕ → ℝ} (hIC : ICn v3 2 c y) (hB : Budn (fun _ => 1) 2 0 c y) :
    c 0 - v3 0 (y 0) ≤ 5 / 6 := by
  have h1 := hIC 1 (by norm_num) 0 (by norm_num)
  have h2 := hIC 2 le_rfl 1 (by norm_num)
  have hb : (y 0 + y 1 + y 2) - (c 0 + c 1 + c 2) ≥ 0 := by
    simp only [Budn, Finset.sum_range_succ, Finset.sum_range_zero] at hB
    linarith
  have := s3_identity c y
  nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]

/-- **The maximin schedule is the only one reaching the bound.** A self-selecting schedule within the budget that gives
the lowest type `5/6` gives every type what the maximin schedule gives. -/
theorem s3_unique {c y : ℕ → ℝ} (hIC : ICn v3 2 c y) (hB : Budn (fun _ => 1) 2 0 c y)
    (h : c 0 - v3 0 (y 0) = 5 / 6) : ∀ k ≤ 2, c k - v3 k (y k) = c3 k - v3 k (y3 k) := by
  have h1 := hIC 1 (by norm_num) 0 (by norm_num)
  have h2 := hIC 2 le_rfl 1 (by norm_num)
  have hb : (y 0 + y 1 + y 2) - (c 0 + c 1 + c 2) ≥ 0 := by
    simp only [Budn, Finset.sum_range_succ, Finset.sum_range_zero] at hB
    linarith
  have hid := s3_identity c y
  have q0 : (y 0 - 1 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have q1 : (y 1 - 3 / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have s1 : (c 1 - v3 1 (y 1)) - (c 0 - v3 1 (y 0)) = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have s2 : (c 2 - v3 2 (y 2)) - (c 1 - v3 2 (y 1)) = 0 := by
    nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 3 / 2), sq_nonneg (y 2 - 3)]
  have hy0 : y 0 = 1 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q0; linarith
  have hy1 : y 1 = 3 / 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 q1; linarith
  intro k hk
  interval_cases k
  · rw [h]; norm_num [v3, c3, y3]
  · have e : c 1 - v3 1 (y 1) = c 0 - v3 0 (y 0) + (v3 0 (y 0) - v3 1 (y 0)) := by linarith
    rw [e, h, hy0]; norm_num [v3, c3, y3]
  · have e : c 2 - v3 2 (y 2) = c 0 - v3 0 (y 0) + (v3 0 (y 0) - v3 1 (y 0)) + (v3 1 (y 1) - v3 2 (y 1)) := by
      linarith
    rw [e, h, hy0, hy1]; norm_num [v3, c3, y3]

/-- Welfare in the three-type contract: being `b` is of type `b`. -/
noncomputable def w3 (A : (ℕ → ℝ) × (ℕ → ℝ)) (_ : Fin 3) (b : B3) : ℝ := A.1 b.val - v3 b.val (A.2 b.val)

/-- **The three-type contract**: laws are schedules; the feasible ones self-select and keep the budget. G3 holds. -/
noncomputable abbrev s3C : Contract world :=
  econS ((ℕ → ℝ) × (ℕ → ℝ)) {A | ICn v3 2 A.1 A.2 ∧ Budn (fun _ => 1) 2 0 A.1 A.2} w3

/-- **The maximin schedule is justified (Stiglitz's three-type model behind the veil; G3).** No feasible schedule is
superior to it: the cautious chooser `min (·, 5/6)` would need the lowest type to reach `5/6`, which only the maximin
schedule's welfare profile does. Its top type is undistorted and its lower types are distorted, less as ability rises
(`s3_shape`). -/
theorem s3_justified : s3C.Justified (c3, y3) ∧ BadMinority s3C := by
  refine ⟨⟨s3_admissible, fun l' hl' hsup => ?_⟩, econS_badMinority⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref _ (chooser_min (5 / 6))).and (Filter.eventually_ge_atTop 1)).exists
  rw [econS_value hT1, econS_value hT1] at hT
  simp only [Fin.sum_univ_three, w3] at hT
  have hS := s3_shape
  have hval : ∀ k : ℕ, min (c3 k - v3 k (y3 k)) (5 / 6) = 5 / 6 ∨ k > 2 := by
    intro k
    rcases Nat.lt_or_ge 2 k with h | h
    · exact Or.inr h
    · left; interval_cases k <;> simp only [hS.1, hS.2.1, hS.2.2.1] <;> norm_num
  have m0 := min_le_left (l'.1 0 - v3 0 (l'.2 0)) (5 / 6)
  have m0' := min_le_right (l'.1 0 - v3 0 (l'.2 0)) (5 / 6)
  have m1 := min_le_right (l'.1 1 - v3 1 (l'.2 1)) (5 / 6)
  have m2 := min_le_right (l'.1 2 - v3 2 (l'.2 2)) (5 / 6)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hT
  rw [(hval 0).resolve_right (by norm_num), (hval 1).resolve_right (by norm_num),
    (hval 2).resolve_right (by norm_num)] at hT
  have hb := s3_bound hl'.1 hl'.2
  have h0 : l'.1 0 - v3 0 (l'.2 0) = 5 / 6 := by linarith
  have heq := s3_unique hl'.1 hl'.2 h0
  have hw : ∀ s b, s3C.welfare l' s b = s3C.welfare (c3, y3) s b := fun s b => by
    show w3 l' s b = w3 (c3, y3) s b
    simp only [w3]
    exact heq b.val (Nat.lt_succ_iff.1 b.isLt)
  obtain ⟨T', hT'⟩ := hlt.exists
  rw [Contract.value_congr hw] at hT'
  exact lt_irrefl _ hT'

/-- **Single crossing holds for the three types' costs** (on earnings from `0` up). -/
theorem v3_crossing : SingleCrossing v3 := by
  intro i j hij y y' hy hyy
  have hd : 0 ≤ y' ^ 2 - y ^ 2 := by nlinarith
  have hi : (0 : ℝ) < 2 * ((i : ℝ) + 1) := by positivity
  have hij' : 2 * ((i : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) := by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have e : ∀ k : ℕ, v3 k y' - v3 k y = (y' ^ 2 - y ^ 2) / (2 * ((k : ℝ) + 1)) := fun k => by
    simp only [v3]; ring
  rw [e, e]
  exact div_le_div_of_nonneg_left hd hi hij'

/-- **Premise NT holds in the three-type contract** (being `b` of type `b`, equal masses, no spending). -/
theorem s3_nTypes : NTypes s3C Finset.univ (fun b => b.val) v3 2 (fun _ => 1) 0 id where
  ty_le b _ := Nat.lt_succ_iff.1 b.isLt
  w_pos _ _ := one_pos
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  rich c y hIC hB := ⟨(c, y), ⟨hIC, hB⟩, rfl⟩

/-- **NT and single crossing are consistent together, with G3, and bite.** In the three-type contract no justified
schedule (with the top type's earnings from `0` up) has the top type earn below its first best `3`. -/
theorem s3_top (l : (ℕ → ℝ) × (ℕ → ℝ)) (hl : s3C.Justified l) (hy0 : 0 ≤ l.2 2) : ¬ l.2 2 < 3 := by
  have : Nonempty s3C.State := ⟨(0 : Fin 3)⟩
  refine Justified.top_not_below s3_nTypes ⟨0, Finset.mem_univ _⟩ v3_crossing (ys := 3) (fun y hy => ?_) hl
    hl.1.1 hl.1.2 hy0
  have : 0 < (y - 3) ^ 2 := by have := sub_ne_zero.2 hy; positivity
  simp only [v3]
  norm_num
  nlinarith

/-! ### The joint model: a harmful good beside the self-selecting schedule

`Tax`'s two-type economy (costs `y²/2`, `y²/4`; both value the good by `hq b = 2b - b²/2`; market price `1`; no
spending), with each unit of the group's use harming each of the two beings by `1/4`: the marginal harm of a unit to
the group is `1/2`. The use at which marginal value equals price plus marginal harm is `1/2`; the market use (no
charge) is `1`. -/

/-- Welfare in the harmful-good contract: being 0 of low ability, being 1 of high ability, being 2 outside. -/
noncomputable def wX (A : SAlloc) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then SUL Tax.Models.vLq Tax.Models.hq A - harm (1 / 4) 1 1 A
  else if b = 1 then SUH Tax.Models.vHq Tax.Models.hq A - harm (1 / 4) 1 1 A else 0

/-- The type of a being: being 1 high, the others low. -/
def tyX (b : B3) : Bool := decide (b = 1)

/-- **The harmful-good contract.** Laws are allocations; the feasible ones are admissible at the market price `1`. -/
noncomputable abbrev xC : Contract world :=
  econS SAlloc {A | SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A} wX

/-- In every `econS` contract the two types of `{0, 1}` have veil weight `1` each. -/
theorem wt_econS {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} (i : Bool) :
    wt (econS L F w) {0, 1} tyX i = 1 := by
  cases i <;> simp [wt, tyX, Finset.filter_insert, Finset.filter_singleton]

/-- **Premise TTX holds in the harmful-good contract.** -/
theorem x_twoTypes : TwoTypesX xC {0, 1} tyX Tax.Models.vLq Tax.Models.vHq Tax.Models.hq 1 (1 / 4) 0 id where
  wL_pos := by rw [wt_econS]; norm_num
  wH_pos := by rw [wt_econS]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [wt_econS, wt_econS]
    rcases hb with rfl | rfl <;> simp [wX, tyX]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wX]
  rich := fun A hA => ⟨A, by rw [wt_econS, wt_econS] at hA; exact hA, rfl⟩

/-- At the social price `1 + (1/4)(1 + 1) = 3/2`, the use `1/2` is the only maximizer of `hq x - (3/2) x`. -/
theorem xo_unique : ∀ x, x ≠ 1 / 2 →
    Tax.Models.hq x - (1 + 1 / 4 * (1 + 1)) * x < Tax.Models.hq (1 / 2) - (1 + 1 / 4 * (1 + 1)) * (1 / 2) := by
  intro x hx
  have : 0 < (x - 1 / 2) ^ 2 := by have := sub_ne_zero.2 hx; positivity
  simp only [Tax.Models.hq]
  nlinarith

/-- The market allocation: each type earns its first best and keeps it, and buys the good up to the market price
(`1` unit each), with no charge. -/
noncomputable def Amkt : SAlloc := ⟨1, 0, 1, 2, 1, 1⟩

/-- The market allocation is admissible at the market price. -/
theorem Amkt_admissible :
    SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 Amkt := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Amkt, Tax.SUL, Tax.SUH, Tax.SBudget, Tax.Models.vLq, Tax.Models.vHq, Tax.Models.hq]

/-- **TTX is consistent with the axioms and G3, and has bite.** The uncharged market allocation is not justified:
every justified law gives both types the use `1/2`, the use at the price plus the marginal harm
(`Justified.charge_exact`). -/
theorem x_consistent : ¬ xC.Justified Amkt ∧ BadMinority xC := by
  refine ⟨fun h => ?_, econS_badMinority⟩
  have : Nonempty xC.State := ⟨(0 : Fin 3)⟩
  have hx := Justified.charge_exact x_twoTypes (xo := 1 / 2) (by norm_num)
    (by rw [wt_econS, wt_econS]; exact xo_unique) h (by rw [wt_econS, wt_econS]; exact Amkt_admissible)
  norm_num [Amkt] at hx

/-! ### Participation: a negative income tax beyond the participation margin's peak

Three low earners with wage `1` and work costs `0, 3/5, 3/5`; the participation tax's revenue is paid out equally. -/

/-- The work costs. -/
noncomputable def qP : B3 → ℝ := ![0, 3 / 5, 3 / 5]

/-- Welfare under the participation tax `p`: what the being gains from the chance to work, and a third of the revenue.
(The guaranteed income is the same under every law and left out.) -/
noncomputable def wP (p : ℝ) (_ : Fin 3) (b : B3) : ℝ := partOwn 1 (qP b) p + 1 / 3 * partRev 1 qP p

/-- **The participation contract**: every rate is feasible. -/
noncomputable abbrev pC : Contract world := econS ℝ Set.univ wP

/-- **Premise `RateLaws` holds in the participation contract.** -/
theorem p_rateLaws : RateLaws pC Finset.univ id (fun b p => partOwn 1 (qP b) p) (partRev 1 qP) (fun _ => 1 / 3) where
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  sh_nonneg _ _ := by norm_num

/-- **Saez (2002) in the contract: a phase-out beyond the participation peak is rejected (every chooser; G3).** The
participation tax `1/2` (only the being with no work cost works; revenue `1/2`) is not justified when `2/5` is
feasible (all three work; revenue `6/5`): every being is at least as well off at `2/5`, and the first strictly. -/
theorem nit_not_justified : ¬ pC.Justified (1 / 2) ∧ BadMinority pC := by
  have : Nonempty pC.State := ⟨(0 : Fin 3)⟩
  refine ⟨Justified.not_past_peak p_rateLaws (τ' := 2 / 5) (Set.mem_univ _) ?_ ?_ ?_, econS_badMinority⟩
  · norm_num [partRev, Fin.sum_univ_three, qP]
  · exact fun b _ => partOwn_anti 1 (qP b) (by norm_num)
  · exact ⟨0, Finset.mem_univ _, by norm_num [partOwn, qP]⟩

/-! ### The top bracket: a rate beyond the Diamond–Saez peak

Three top earners of ability `2`, threshold `1/2`, unit elasticity; revenue paid out equally. The peak is `3/8`, which
is `1/(1 + a)` with the Pareto parameter `a = 5/3` (`diamond_saez_unit`). -/

/-- Welfare under the top rate `τ`: the earner's best welfare and a third of the bracket's revenue from all three. -/
noncomputable def wDS (τ : ℝ) (_ : Fin 3) (_ : B3) : ℝ :=
  (2 * (1 - τ) ^ 2 / 2 + τ * (1 / 2)) + 1 / 3 * (3 * dsRev 2 (1 / 2) τ)

/-- **The top-bracket contract**: every rate is feasible. -/
noncomputable abbrev dsC : Contract world := econS ℝ Set.univ wDS

/-- **Premise `RateLaws` holds in the top-bracket contract.** -/
theorem ds_rateLaws :
    RateLaws dsC Finset.univ id (fun _ τ => 2 * (1 - τ) ^ 2 / 2 + τ * (1 / 2)) (fun τ => 3 * dsRev 2 (1 / 2) τ)
      (fun _ => 1 / 3) where
  inside _ _ _ _ := rfl
  outside _ _ _ b hb := absurd (Finset.mem_univ b) hb
  sh_nonneg _ _ := by norm_num

/-- **Const. Art. 131(1) in the contract: a top rate beyond the peak is rejected (every chooser; G3).** The peak is
`dsPeak 2 (1/2) = 3/8`; the rate `3/4` raises nothing from the bracket, and the law at `3/4` is not justified when
`3/8` is feasible. -/
theorem ds_not_justified : dsPeak 2 (1 / 2) = 3 / 8 ∧ ¬ dsC.Justified (3 / 4) ∧ BadMinority dsC := by
  have : Nonempty dsC.State := ⟨(0 : Fin 3)⟩
  refine ⟨by norm_num [dsPeak], Justified.not_past_peak ds_rateLaws (τ' := 3 / 8) (Set.mem_univ _) ?_ ?_ ?_,
    econS_badMinority⟩
  · norm_num [dsRev]
  · exact fun _ _ => top_welfare_anti (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨0, Finset.mem_univ _, by norm_num⟩

/-! ### Excises with an internality: the veil can require a corrective tax

Two buyers of a good with benefit `2x - x²/2` (`Tax.user_best` with `β = 2`): at the tax `t` each buys `2 - t`, and
the revenue is paid back equally. Being 0 is competent: its welfare is `(4 - t²)/2`. Being 1 buys in passing
incapacity (an addiction) and loses `1` per unit beyond what it weighs when buying: `(4 - t²)/2 - (2 - t)`. -/

/-- Welfare under the tax `t ∈ {0, 1/2}`. -/
noncomputable def wE (t : ℝ) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then (4 - t ^ 2) / 2 else if b = 1 then (4 - t ^ 2) / 2 - (2 - t) else 0

/-- **The excise contract**: no tax, or the tax `1/2`. -/
noncomputable abbrev eC : Contract world := econS ℝ {0, 1 / 2} wE

/-- **The buyers' welfare (clean).** At the tax `t` a buyer of benefit `2x - x²/2` buys `2 - t` (`Tax.user_best`); with
its tax paid back, the competent buyer's welfare is `(4 - t²)/2`. -/
theorem internality_welfare (t : ℝ) : 2 * (2 - t) - (2 - t) ^ 2 / 2 - t * (2 - t) + t * (2 - t) = (4 - t ^ 2) / 2 := by
  ring

/-- **The veil can require a corrective excise where buyers are not all competent (every chooser; G3).** The tax
`1/2` costs the competent buyer `1/8` and gains the addicted buyer `3/8`, who stays worse off: every chooser weakly
prefers it, the utilitarian strictly, so no tax is not justified. Where every buyer is competent the same tax is a pure
loss (`excise_loss`). -/
theorem excise_internality : eC.Superior (1 / 2) 0 ∧ ¬ eC.Justified 0 ∧ BadMinority eC := by
  have hsup : eC.Superior (1 / 2) 0 := by
    refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, wE]
      norm_num
      have := Contract.two_contract hφ (p := 1) (q := 1) (c := 0) (a := 2) (x := 3 / 8) (y := 15 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this
      linarith
    · rw [econS_value hT, econS_value hT]
      simp only [Fin.sum_univ_three, wE, id]
      norm_num
  exact ⟨hsup, fun h => h.2 (1 / 2) (by simp) hsup, econS_badMinority⟩

/-! ### The bottom of the schedule: the choosers split between a credit and a negative income tax

Being 0 pays, being 1 works at a low wage, being 2 cannot work. Under the negative income tax (`false`) the phase-out
leads being 1 to stop working: output falls and all three get `6/5`. Under the in-work credit (`true`) being 1 keeps
working: output is higher (`4` against `18/5`), but being 2 gets only the safety net `1`. -/

/-- Welfare under the in-work credit (`true`) and the negative income tax (`false`). -/
noncomputable def wSz (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![3 / 2, 3 / 2, 1] b else ![6 / 5, 6 / 5, 6 / 5] b

/-- **Saez (2002): the sign of the bottom rate splits the choosers (G3).** Both laws are justified: the utilitarian
strictly prefers the in-work credit (more output), the chooser `min (·, 6/5)` the negative income tax (a higher
floor). -/
theorem saez_split :
    (econS Bool Set.univ wSz).Justified true ∧ (econS Bool Set.univ wSz).Justified false ∧
      BadMinority (econS Bool Set.univ wSz) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSz]
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (6 / 5)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wSz, min_def]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias not_justified_of_deadweight := MarketFailures.not_justified_of_deadweight
@[deprecated (since := "2026-12-11")] alias RateLaws := Contract.RateLaws
@[deprecated (since := "2026-12-11")] alias Justified.not_past_peak := Contract.Justified.not_past_peak
@[deprecated (since := "2026-12-11")] alias wedge_loss := MarketFailures.wedge_loss
@[deprecated (since := "2026-12-11")] alias not_justified_of_wedge := MarketFailures.not_justified_of_wedge

end Lex.TaxBases
