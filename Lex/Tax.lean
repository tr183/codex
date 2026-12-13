/-
Lex.Tax: tax law. Chapter 6.
Imports `Lex.MarketFailures` (it brings `Lex.Axioms`) for `mean`, `equalize_superior`, `avg`, `tstar` and its
model world; TU and `total` are the core's (`Contract.TU`, `Contract.total`).

G3 (`BadMinority`, bad actors are a minority) is not used. The general-system results below (`distorting_mix_*`,
`Justified.*`, `inheritance_*`, `race_not_justified`, `uniform_land_not_justified`) hold in every contract, with or
without G3. Every model of this module cannot carry G3: in `MarketFailures.Models.world` each actor is bad in one of
two equally likely states, so with chance exactly one half (`Models.econU_not_badMinority`,
`Models.econ_not_badMinority`).

Adopted premises used: a free market after a redistribution of starting endowments, the redistribution
being the correction of the missing insurance before birth; regulation only where markets fail; the safety net's size
set by the legislature within the bounds; the sustainability floor; later generations count equally (heirs and givers
are of different generations and sit behind the same veil). "Every chooser" below means every increasing concave
chooser weakly prefers the law named, and the chooser named prefers it strictly.

WHAT IS DERIVED

(a) Taxes on rents do not distort; the priority of tax bases.
  Clean models (no veil). `inelastic_no_distortion`, `inelastic_same_choice`: a tax on a base that does not respond
  (a land or resource rent) changes no choice and costs nothing beyond its revenue (Henry George).
  `responsive_distorts`: a base that responds at the margin (`B'(x₀) ≠ 0`, as earnings respond to effort) has a
  strictly positive deadweight loss under every tax `t ≠ 0` (Fermat). A worked economy with three bases
  (environmental use harming others by `h` per unit; a rent `R`; effort): `priority` (charge `h`, tax the whole rent,
  leave effort untaxed: the first best, strictly better than every mix that taxes effort or charges another rate; it
  raises `h (β - h) + R`), `distortion_needed` (beyond that revenue some distortion is unavoidable),
  `pigou_before_effort` (raising the charge toward `h` raises both surplus and revenue), `rent_before_effort`,
  `pigou_best`, `effort_dwl` (loss `x t²/2`).
  Veil. `distorting_mix_not_justified` (every chooser; the utilitarian strictly; premise TU;
  `distorting_mix_not_justified_of_transfers` from the one transfers premise): a law that taxes effort,
  or charges environmental use at another rate than the marginal harm, is not justified when the priority mix is
  feasible. The order of bases: environmental use up to the marginal harm (Pigou; a gain), then rents (no loss), then
  effort (a loss).

(b) Redistribution behind the veil with incentives (Mirrlees, two types).
  Clean models (any costs of earning `vL, vH` with single crossing; welfare `c - v y`). `top_undistorted` (no
  distortion of the highest type; every chooser; the utilitarian strictly), `ic_binds` (every chooser; a maximin-type chooser strictly), `budget_binds`,
  `pooling_improves`, `lower_to_first_best`, `raise_bottom` (both types strictly), `net_transfer`,
  `highest_type_undistorted` (no distortion of the highest type: the implicit marginal rate on its own margin,
  `1 - vH'(yH)`, is `0`; formerly `top_rate_zero`, kept as a deprecated alias; no zero rate for a top income bracket is
  derived), `costless_redistribution` (from laissez-faire, a
  lump-sum transfer to the incentive limit: every chooser weakly, every strictly concave chooser and a maximin-type
  chooser strictly; the utilitarian exactly indifferent, since welfare is linear in consumption),
  `concave_utility_redistribution` (with welfare `u c - v y`, `u` strictly concave: every chooser weakly and the
  utilitarian strictly prefer a small self-selecting transfer from high to low ability).
  Veil (premises TT and S; every chooser). `Justified.mirrlees`: every justified law leaves the highest type undistorted, makes
  the high type exactly indifferent to the low type's bundle, spends the budget, and does not pool the low type at the
  top income. `Justified.redistributes`: the low type is a strict net recipient, the high type a strict net payer.
  `Justified.not_laissezFaire`. `Justified.bottom_band`: the low type's income is at most its first best, and no
  income with at least the same incentive cost `D` adds more to the budget net of that cost; in the model this puts it
  between the maximin chooser's level and the first best (`Models.mir_band`).

(c) Consumption versus income.
  Clean models. `capital_bundle_affordable`, `consumption_tax_lumpSum`, `consumption_tax_better` (whatever the
  consumer's tastes, a consumption tax, or an income tax exempting saving, is at least as good as a capital-income tax
  raising the same present value), `saving_tax_loss` (worked case: the loss is exactly `(r τ)²/2`),
  `atkinson_stiglitz` (separable tastes: every self-selecting allocation that distorts saving is beaten, both types
  strictly), `saving_wedge_zero`.
  Veil. `Justified.saving_undistorted` (premise TTS with separability; every chooser): no justified law distorts
  saving. With a self-selecting income tax, the veil taxes earnings, not the return to saving.

(d) Inheritance across generations.
  Veil. `inheritance_equalize_superior`, `Justified.inheritance_full` (bequests that do not respond, heirs who differ
  only in what they inherit: the full tax with equal redistribution is superior; every chooser weakly, a maximin-type
  chooser strictly; via `MarketFailures.equalize_superior`). `Justified.inheritance_over_income` (premise HE: heirs
  who also earn, earnings and inheritances ordered alike; every chooser): every justified law taxes inheritances fully
  and earnings at no more than `1/2`. `inheritance_above_bound_not_justified` (every chooser; Pareto): with responsive
  bequests, rates above `tauMax = (Ā + k̄)/(2 k̄)` are rejected; with no accidental part (`Ā = 0`) this bounds the
  rate on the responsive part of bequests at `1/2` (`responsive_rate_le_half`).
  Clean models. `inheritance_contraction`, `earned_laffer`, `giver_best`, `inheritance_laffer`, `tauMax_bounds`
  (`tauMax ≥ 1/2`, the earnings bound; `> 1/2` when part of the estates is accidental; `≥ 1` when the accidental part
  is at least the responsive part).

(e) Tax competition between jurisdictions (subsidiarity).
  Clean model (n jurisdictions, mobile capital, an immobile factor; derived in `capital_market`, `immobile_income`).
  `deviation`, `fiscal_spillover` (raising one jurisdiction's capital tax raises every other's welfare: a positive
  spillover), `symmetric_nash` (the local equilibrium rate `tNash = κ (ν - 1)/(ν β (n - 1)/n)`, the only uniform one),
  `race_to_bottom` (`tNash → 0` as mobility `β` grows), `kcap_const` (at a uniform rate set for all, capital does not
  move: for the level that contains its mobility the base is a rent, as in (a)), `coordinated_beats_race` (every
  jurisdiction strictly), `land_local_beats_uniform` (an immobile base has no spillover; local choice, Oates).
  Veil. `race_not_justified`, `uniform_land_not_justified` (every chooser; Pareto). Immobile bases (land, resource
  rents) belong to the smallest level; mobile bases to the smallest level that contains their mobility.
  Subsidiarity's spillover result, restated (`Lex.Subsidiarity.spill_internalized`, not imported): a level that
  reaches only one jurisdiction ignores a spillover, and a level reaching all of them beats every local equilibrium for
  every resident. `fiscal_spillover` is that spillover for taxes; `coordinated_beats_race` is that result.
  (c) and (e) do not conflict: (c) concerns new saving (the normal return), (e) a stock of capital fixed in total, whose
  return at the joint level is a rent, and mobile rents (excess profits, resource rents) generally.

PREMISES INTRODUCED (hypotheses, or `structure … : Prop`)
  (a) TU (the core's `Contract.TU`, which follows from the one transfers premise `Contract.Transfers C G` by
      `Contract.Transfers.tu`) and `hacc` (the laws differ only in the tax mix): TU needed (`Models.tu_needed`),
      consistent (`Models.tu_instance`).
  (b) TT `TwoTypes` (two types, both present; each law gives each its type's welfare; others untouched; every admissible
      allocation implementable) and S `Screening` (single crossing; unique first-best incomes, the low one lower):
      consistent (`Models.mir_twoTypes`, `Models.screening_q`; justified laws `Models.Astar_justified`,
      `Models.R0q_justified`). Richness needed (`Models.mir_rich_needed`). S not shown needed.
  (c) TTS `TwoTypesS` with separability (`hL = hH`): consistent (`Models.as_twoTypes`). Separability needed
      (`Models.separability_needed`: where the high type is more patient, a justified law taxes the low type's saving).
  (d) HE `Heirs`: consistent (`Models.he_heirs`; justified law `Models.he_justified`, rates `(3/8, 1)`). The ordering
      `AL ≤ AH` is needed for the every-chooser contraction (`comonotone_needed`, a clean counterexample). The
      inline hypotheses of `inheritance_equalize_superior` and `inheritance_above_bound_not_justified` are welfare
      identities of the stated economies.
  (e) Inline welfare identities; consistent (`Models.race_model`, `Models.land_model`).
  Every model is a `Contract` over `MarketFailures.Models.world` built with `Models.econU` (unbounded welfare: share
  and suffering are its positive and negative parts) or `MarketFailures.Models.econ`, so every axiom of `Lex.Axioms`
  holds in it.

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULES
  1. How much to redistribute: how far the low type's income is pushed below its first best (the bottom marginal
     rate). The veil fixes the shape and a band; choosers disagree within it. In the model the bottom rate lies in
     `[0, 1/3]` (`Models.mir_band`) and both ends are justified (`Models.R0q_justified`, `Models.Astar_justified`).
     Rule: below the veil, the legislature chooses within the band (the safety net's size is the legislature's, within the bounds).
  2. The inheritance rate when bequests respond: the bound `tauMax` is derived, the rate below it is not (the
     utilitarian in this quasi-linear economy wants no tax on the responsive part). Rule: as 1, the legislature within
     `[0, min 1 tauMax]`, the full tax on the part that does not respond being derived.
  3. A tax on saving where tastes for saving differ with ability (`Models.separability_needed`): the veil may want one;
     whether it does is an empirical question. Rule: a presumption below the veil against taxing the normal return to
     saving, rebuttable by the legislature on evidence that separability fails.
  4. Without lump-sum compensation (TU) the priority of bases is not derived for every chooser (`Models.tu_needed`).
     No rule: TU is a premise about the world, and a rent tax with its revenue rebated is itself such a transfer.
-/
import Lex.MarketFailures

open Finset Filter Topology

namespace Lex.Tax

open Contract

/-! ## 0. Tools: comparing laws by what they give a group, and two-outcome contractions -/

section Bridge

variable {W : World} {C : Contract W}

/-! Moved to the core: `superior_of_group` is `Contract.superior_of_groupState`;
`wt`, `sum_by_type`, `two_contract`, `two_contract_strict` are `Contract.wt`, `Contract.sum_by_type`,
`Contract.two_contract`, `Contract.two_contract_strict`; `chance_eq_of_persons` is `Contract.chance_eq_of_single`
(persons who are not copied have equal chances behind the veil, so a group's type weights are a common chance times
the head counts, `wt_eq_card`). -/

/-- With a common chance `c` in `G`, the type weight is `c` times the head count of the type. -/
theorem wt_eq_card {G : Finset W.Being} {ty : W.Being → Bool} {c : ℝ} (hc : ∀ b ∈ G, C.chance b = c)
    (i : Bool) : wt C G ty i = c * (G.filter fun b => ty b = i).card := by
  unfold wt
  rw [Finset.sum_congr rfl fun b hb => hc b (Finset.mem_filter.1 hb).1, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Bridge
/-! ## 1. (a) Taxes on rents do not distort; the priority of tax bases

A tax base is what the tax is levied on. A taxpayer chooses `x` to maximize its own payoff `π x - t B x` (I1); the
total surplus is `π x`, since the tax itself is a transfer to the public budget. -/

section Rents

/-- **(a) A tax on an inelastic base does not distort (Henry George).** If the base `B` does not depend on what the
taxpayer does (a land or natural-resource rent), every choice the taxpayer makes under the tax `t` gives the full
untaxed surplus: the tax raises `t B` and costs nothing beyond what it raises (no deadweight loss). -/
theorem inelastic_no_distortion {X : Type*} {π B : X → ℝ} {x₀ xt : X} {t : ℝ}
    (hB : ∀ x y, B x = B y) (h0 : ∀ x, π x ≤ π x₀) (hbr : ∀ x, π x - t * B x ≤ π xt - t * B xt) :
    π xt = π x₀ := by
  have := hbr x₀
  rw [hB x₀ xt] at this
  exact le_antisymm (h0 xt) (by linarith)

/-- **(a) An inelastic base leaves behaviour unchanged.** The untaxed best choice stays a best choice under any tax
on an inelastic base. -/
theorem inelastic_same_choice {X : Type*} {π B : X → ℝ} {x₀ : X} (hB : ∀ x y, B x = B y)
    (h0 : ∀ x, π x ≤ π x₀) (t : ℝ) : ∀ x, π x - t * B x ≤ π x₀ - t * B x₀ := fun x => by
  rw [hB x x₀]; linarith [h0 x]

/-- **(a) A tax on a base that responds at the margin distorts.** Let the untaxed surplus `π` have its unique
maximum at `x₀`, differentiable there, and let the base respond at the margin (`B'(x₀) ≠ 0`, as earned income
responds to effort). Then under any tax `t ≠ 0`, every best choice of the taxpayer gives strictly less total
surplus than `π x₀`: a strictly positive deadweight loss (Fermat). -/
theorem responsive_distorts {π B : ℝ → ℝ} {x₀ xt t dπ dB : ℝ} (h0 : ∀ x, π x ≤ π x₀)
    (huniq : ∀ x, π x = π x₀ → x = x₀) (hπ : HasDerivAt π dπ x₀) (hB : HasDerivAt B dB x₀) (hdB : dB ≠ 0)
    (ht : t ≠ 0) (hbr : ∀ x, π x - t * B x ≤ π xt - t * B xt) : π xt < π x₀ := by
  rcases (h0 xt).lt_or_eq with h | h
  · exact h
  · exfalso
    have hx : xt = x₀ := huniq xt h
    subst hx
    have h1 : dπ = 0 := (MarketFailures.isLocalMax_of_forall h0).hasDerivAt_eq_zero hπ
    have h2 : dπ - t * dB = 0 :=
      (MarketFailures.isLocalMax_of_forall (f := fun x => π x - t * B x) hbr).hasDerivAt_eq_zero
        (hπ.sub (hB.const_mul t))
    exact mul_ne_zero ht hdB (by linarith)

/-! ### A worked economy with three bases

- **Environmental use** (Pigou). A user chooses its use `q`, with private benefit `β q - q²/2`, and each unit harms
  others by `h`. A charge `tp` per unit makes the user choose `q = β - tp`.
- **Rent** (George). A land or resource rent `R`, taxed at the rate `τ ∈ [0, 1]`.
- **Effort.** A worker of productivity squared `x` keeps `1 - t` of what it produces (`MarketFailures.effort_best`).

Total surplus (benefits less harm and effort costs; taxes are transfers) and revenue: -/

/-- Facing the charge `tp`, the user's best use is `β - tp` (I1). -/
theorem user_best (β tp q : ℝ) : β * q - q ^ 2 / 2 - tp * q ≤ β * (β - tp) - (β - tp) ^ 2 / 2 - tp * (β - tp) := by
  nlinarith [sq_nonneg (q - (β - tp))]

/-- Total surplus of the three bases at the rates `tp` (environmental use), `τ` (rent) and `t` (effort), at the
taxpayers' best responses: the user's benefit less the harm, the rent, and the worker's output less its effort cost.
The rent rate `τ` does not enter: that is (a). -/
noncomputable def surplus (β h R x tp _τ t : ℝ) : ℝ :=
  ((β - h) * (β - tp) - (β - tp) ^ 2 / 2) + R + x * (1 - t ^ 2) / 2

/-- Revenue of the three bases at the rates `tp`, `τ`, `t`. -/
noncomputable def revenue (β R x tp τ t : ℝ) : ℝ := tp * (β - tp) + τ * R + t * (1 - t) * x

/-- The worker's surplus at its best effort under the tax `t` is `x (1 - t²)/2`: output `(1 - t) x` less effort
cost `(1 - t)² x / 2`, with `x` the productivity squared. -/
theorem effort_surplus (a t : ℝ) :
    a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 = a ^ 2 * (1 - t ^ 2) / 2 := by ring

/-- **The rent rate does not enter the surplus.** -/
theorem surplus_rent_free (β h R x tp τ τ' t : ℝ) : surplus β h R x tp τ t = surplus β h R x tp τ' t := rfl

/-- **(a) The Pigouvian charge is the best charge on environmental use.** The use part of the surplus is highest at
`tp = h` and falls by `(tp - h)²/2` elsewhere. -/
theorem pigou_best (β h R x tp τ t : ℝ) :
    surplus β h R x h τ t - surplus β h R x tp τ t = (tp - h) ^ 2 / 2 := by
  unfold surplus; ring

/-- **(a) An effort tax has a deadweight loss** `x t²/2`, positive for `t ≠ 0` and `x > 0`. -/
theorem effort_dwl (β h R x tp τ t : ℝ) :
    surplus β h R x tp τ 0 - surplus β h R x tp τ t = x * t ^ 2 / 2 := by
  unfold surplus; ring

/-- **(a) The priority of tax bases (first best).** Charging environmental use at the marginal harm (`tp = h`),
taxing the whole rent (`τ = 1`) and leaving effort untaxed (`t = 0`) gives the highest total surplus of all tax
mixes, strictly higher than every mix that charges environmental use at another rate or taxes effort. It raises
`h (β - h) + R`: every revenue up to that is raised with no deadweight loss. -/
theorem priority (β h R x : ℝ) (hx : 0 < x) (tp τ t : ℝ) :
    surplus β h R x tp τ t ≤ surplus β h R x h 1 0 ∧
      ((tp ≠ h ∨ t ≠ 0) → surplus β h R x tp τ t < surplus β h R x h 1 0) ∧
      revenue β R x h 1 0 = h * (β - h) + R := by
  have e : surplus β h R x h 1 0 - surplus β h R x tp τ t = (tp - h) ^ 2 / 2 + x * t ^ 2 / 2 := by
    unfold surplus; ring
  refine ⟨by nlinarith [sq_nonneg (tp - h), sq_nonneg t], fun hne => ?_, by unfold revenue; ring⟩
  rcases hne with h1 | h1
  · have : 0 < (tp - h) ^ 2 := by have := sub_ne_zero.2 h1; positivity
    nlinarith [sq_nonneg t]
  · have : 0 < t ^ 2 := by positivity
    nlinarith [sq_nonneg (tp - h), mul_pos hx this]

/-- **(a) Beyond the undistorted revenue, distortion cannot be avoided.** A revenue above what the Pigouvian charge
and the whole rent raise, `h (β - h) + R`, cannot be raised (with the rent rate at most 1) at the first-best
surplus. -/
theorem distortion_needed {β h R x Rev tp τ t : ℝ} (hx : 0 < x) (hR : 0 ≤ R) (hτ : τ ≤ 1)
    (hRev : h * (β - h) + R < Rev) (hraise : Rev ≤ revenue β R x tp τ t) :
    surplus β h R x tp τ t < surplus β h R x h 1 0 := by
  by_contra hcon
  have hle := (priority β h R x hx tp τ t).1
  have heq : surplus β h R x tp τ t = surplus β h R x h 1 0 := le_antisymm hle (not_lt.1 hcon)
  have htp : tp = h := by
    by_contra hne; exact absurd heq ((priority β h R x hx tp τ t).2.1 (Or.inl hne)).ne
  have ht : t = 0 := by
    by_contra hne; exact absurd heq ((priority β h R x hx tp τ t).2.1 (Or.inr hne)).ne
  subst htp ht
  unfold revenue at hraise
  nlinarith [mul_le_mul_of_nonneg_right hτ hR]

/-- **(a) Rents before effort.** If effort is taxed (`0 < t`) while part of the rent is untaxed (`τ < 1`), taxing
the rest of the rent and lowering the effort tax raises at least as much revenue with strictly more surplus. -/
theorem rent_before_effort {β h R x tp τ t : ℝ} (hx : 0 < x) (hR : 0 < R) (hτ : τ < 1) (ht : 0 < t) :
    ∃ t', 0 ≤ t' ∧ t' < t ∧ revenue β R x tp τ t ≤ revenue β R x tp 1 t' ∧
      surplus β h R x tp τ t < surplus β h R x tp 1 t' := by
  set δ := min t ((1 - τ) * R / x) with hδ
  have hδt : δ ≤ t := min_le_left _ _
  have hδR : x * δ ≤ (1 - τ) * R := by
    have := min_le_right t ((1 - τ) * R / x)
    rw [← hδ, le_div_iff₀ hx] at this; linarith
  have hδ0 : 0 < δ := lt_min ht (div_pos (mul_pos (by linarith) hR) hx)
  refine ⟨t - δ, by linarith, by linarith, ?_, ?_⟩
  · unfold revenue
    nlinarith [mul_pos hx hδ0]
  · unfold surplus
    nlinarith [mul_pos hx hδ0, mul_pos (mul_pos hx hδ0) (by linarith : (0 : ℝ) < 2 * t - δ)]

/-- **(a) Environmental use before effort.** If the charge on environmental use is below the marginal harm
(`tp < h`, with `h + tp ≤ β`, so the use still yields revenue at the margin), raising it to `h` raises the surplus
strictly and the revenue weakly: the extra revenue lets the effort tax fall. -/
theorem pigou_before_effort {β h R x tp τ t : ℝ} (htp : tp < h) (hβ : h + tp ≤ β) :
    surplus β h R x tp τ t < surplus β h R x h τ t ∧ revenue β R x tp τ t ≤ revenue β R x h τ t := by
  constructor
  · have := pigou_best β h R x tp τ t
    have : 0 < (tp - h) ^ 2 := by have := sub_ne_zero.2 htp.ne; positivity
    linarith
  · unfold revenue
    nlinarith [mul_nonneg (sub_nonneg.2 htp.le) (sub_nonneg.2 hβ)]

/-! ### (a) in the contract -/

variable {W : World} {C : Contract W}

/-- **(a) The veil taxes environmental use and rents before effort (every chooser; premise TU).** Let the laws `l`
and `l'` differ only in their tax mix, so that the group's total welfare is the mix's total surplus plus the same
remainder (the revenue funds the same things). If `l` charges environmental use at another rate than the marginal
harm, or taxes effort, and `l'` uses the priority mix (charge `h`, the whole rent, no effort tax), then under TU
(gains in `G`'s total can be shared out by lump-sum transfers) `l` is not justified when `l'` is feasible. -/
theorem distorting_mix_not_justified [Nonempty C.State] {G : Finset W.Being} (hTU : TU C G)
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l := by
  have hlt := (priority β h R x hx tp τ t).2.1 hdist
  refine MarketFailures.not_justified_of_total_lt hTU hl' hout (fun s => ?_) ?_
  · linarith [hacc s]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, by linarith [hacc s]⟩

/-- **(a) The same from the one transfers premise (every chooser).** If every feasible law can be combined with any
budget-balanced scheme of lump-sum transfers within `G` (`Contract.Transfers`, which gives TU), a law that taxes effort
or charges environmental use at another rate than the marginal harm is not justified when the priority mix is
feasible. -/
theorem distorting_mix_not_justified_of_transfers [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {l l' : C.Law} {β h R x tp τ t : ℝ} (hx : 0 < x) (hdist : tp ≠ h ∨ t ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - surplus β h R x tp τ t =
      total C G l' s - surplus β h R x h 1 0) : ¬ C.Justified l :=
  distorting_mix_not_justified hTr.tu hx hdist hl' hout hacc

end Rents

/-! ## 2. (b) Redistribution behind the veil with incentives: Mirrlees with two types

Two abilities. A being of low ability (type `L`) bears the cost `vL y` of earning the income `y`, one of high
ability (type `H`) the cost `vH y`. Behind the veil nobody knows their type, and the tax authority sees incomes, not
abilities (premise G's spirit: types cannot be told apart ex ante). An income tax is then a menu of bundles
(consumption `c`, income `y`), one per type, and it is **self-selecting** (incentive compatible, I1) when each type
prefers its own bundle. Welfare is `c - v y`. The implicit marginal tax rate at income `y` is `1 - v'(y)`.

Premise of single crossing: the extra cost to the low type of earning more, `D y = vL y - vH y`, is not negative
and grows with `y` (`Screening`). -/

section Mirrlees

/-- An allocation of the two-type economy: consumption and income of the low type (`cL`, `yL`) and of the high
type (`cH`, `yH`). -/
structure Alloc where
  cL : ℝ
  yL : ℝ
  cH : ℝ
  yH : ℝ

variable (vL vH : ℝ → ℝ)

/-- The low type's welfare. -/
noncomputable def UL (A : Alloc) : ℝ := A.cL - vL A.yL

/-- The high type's welfare. -/
noncomputable def UH (A : Alloc) : ℝ := A.cH - vH A.yH

/-- **Self-selection** (incentive compatibility): the high type does not prefer the low type's bundle, nor the low
type the high type's. -/
def IC (A : Alloc) : Prop := A.cL - vH A.yL ≤ UH vH A ∧ A.cH - vL A.yH ≤ UL vL A

/-- **The budget**: with the types' weights `wL, wH` (behind the veil: their chances), what is consumed beyond what
is earned, plus public spending `E`, is not positive. -/
def Budget (wL wH E : ℝ) (A : Alloc) : Prop := wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E ≤ 0

/-- **Admissible**: self-selecting, within the budget, incomes not negative. -/
def Admissible (wL wH E : ℝ) (A : Alloc) : Prop := IC vL vH A ∧ Budget wL wH E A ∧ 0 ≤ A.yL ∧ 0 ≤ A.yH

/-- What the allocation is worth to the chooser `φ` behind the veil (types weighted `wL, wH`). -/
noncomputable def vval (φ : ℝ → ℝ) (wL wH : ℝ) (A : Alloc) : ℝ := wL * φ (UL vL A) + wH * φ (UH vH A)

/-- The single-crossing gap: the low type's extra cost of earning `y`. -/
noncomputable def D (y : ℝ) : ℝ := vL y - vH y

/-- The surplus of the incomes `yL, yH`: what is earned less its cost, weighted. -/
noncomputable def surp (wL wH yL yH : ℝ) : ℝ := wL * (yL - vL yL) + wH * (yH - vH yH)

/-- **Premise S (single crossing and first-best incomes).** `D` is not negative and grows on incomes `≥ 0`; the high
type's first-best income `yHs` uniquely maximizes its surplus `y - vH y`, the low type's `yLs` uniquely maximizes
`y - vL y`, `0 ≤ yLs ≤ yHs`, and the low type's surplus falls beyond `yHs`. -/
structure Screening (yLs yHs : ℝ) : Prop where
  cross_mono : ∀ y y', 0 ≤ y → y ≤ y' → D vL vH y ≤ D vL vH y'
  cross_nonneg : ∀ y, 0 ≤ y → 0 ≤ D vL vH y
  top_nonneg : 0 ≤ yHs
  top_unique : ∀ y, 0 ≤ y → y ≠ yHs → y - vH y < yHs - vH yHs
  low_nonneg : 0 ≤ yLs
  low_le : yLs ≤ yHs
  low_unique : ∀ y, 0 ≤ y → y ≠ yLs → y - vL y < yLs - vL yLs
  low_falls : ∀ y, yHs ≤ y → y - vL y ≤ yHs - vL yHs

/-- The allocation with incomes `yL, yH` that gives the types the welfare `uL, uH`. -/
noncomputable def mk (yL yH uL uH : ℝ) : Alloc := ⟨uL + vL yL, yL, uH + vH yH, yH⟩

/-- The budget slack an allocation leaves when the incomes change to `yL', yH'`, per unit of weight. -/
noncomputable def slack (wL wH E : ℝ) (A : Alloc) (yL' yH' : ℝ) : ℝ :=
  (surp vL vH wL wH yL' yH' - wL * UL vL A - wH * UH vH A - E) / (wL + wH)

/-- **The improvement step.** New incomes `yL', yH'`; the gap `UH - UL` narrowed to `g'` keeping the weighted mean
welfare; then the whole budget slack added to both types equally. -/
noncomputable def improve (wL wH E : ℝ) (A : Alloc) (yL' yH' g' : ℝ) : Alloc :=
  mk vL vH yL' yH'
    (UL vL A + wH * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH')
    (UH vH A - wL * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH')

/-- The laissez-faire allocation: each type earns its first-best income and keeps it, less an equal head tax for the
public spending `E`. No redistribution. -/
noncomputable def lf (wL wH E yLs yHs : ℝ) : Alloc :=
  ⟨yLs - E / (wL + wH), yLs, yHs - E / (wL + wH), yHs⟩

variable {vL vH}

/-- The allocation built by `mk` gives the low type the welfare asked for. -/
theorem UL_mk {yL yH uL uH : ℝ} : UL vL (mk vL vH yL yH uL uH) = uL := by simp [UL, mk]
/-- The allocation built by `mk` gives the high type the welfare asked for. -/
theorem UH_mk {yL yH uL uH : ℝ} : UH vH (mk vL vH yL yH uL uH) = uH := by simp [UH, mk]

/-- Self-selection in terms of welfare: `D yL ≤ UH - UL ≤ D yH`. -/
theorem ic_iff {A : Alloc} :
    IC vL vH A ↔ D vL vH A.yL ≤ UH vH A - UL vL A ∧ UH vH A - UL vL A ≤ D vL vH A.yH := by
  unfold IC UL UH D; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The budget in terms of welfare: weighted welfare plus spending is at most the surplus of the incomes. -/
theorem budget_iff {wL wH E : ℝ} {A : Alloc} :
    Budget wL wH E A ↔ wL * UL vL A + wH * UH vH A + E ≤ surp vL vH wL wH A.yL A.yH := by
  unfold Budget UL UH surp; constructor <;> intro h <;> linarith

section Improve

variable {wL wH E : ℝ} {A : Alloc} {yL' yH' g' : ℝ}

/-- The low type's welfare after the improvement step: its old welfare, plus its share of the narrowed gap, plus
the slack. -/
theorem improve_UL : UL vL (improve vL vH wL wH E A yL' yH' g') =
    UL vL A + wH * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH' := UL_mk

/-- The high type's welfare after the improvement step: its old welfare, less its share of the narrowed gap, plus
the slack. -/
theorem improve_UH : UH vH (improve vL vH wL wH E A yL' yH' g') =
    UH vH A - wL * (UH vH A - UL vL A - g') / (wL + wH) + slack vL vH wL wH E A yL' yH' := UH_mk

/-- After the improvement step the high type's welfare exceeds the low type's by exactly `g'`. -/
theorem improve_gap (hw : 0 < wL + wH) :
    UH vH (improve vL vH wL wH E A yL' yH' g') - UL vL (improve vL vH wL wH E A yL' yH' g') = g' := by
  rw [improve_UL, improve_UH]
  field_simp
  ring

/-- An allocation within the budget leaves a slack that is not negative when the new incomes do not lower the
surplus. -/
theorem slack_nonneg (hw : 0 < wL + wH) (hb : Budget wL wH E A)
    (hs : surp vL vH wL wH A.yL A.yH ≤ surp vL vH wL wH yL' yH') : 0 ≤ slack vL vH wL wH E A yL' yH' := by
  have := (budget_iff (vL := vL) (vH := vH)).1 hb
  exact div_nonneg (by linarith) hw.le

/-- The slack is positive when the new incomes raise the surplus. -/
theorem slack_pos (hw : 0 < wL + wH) (hb : Budget wL wH E A)
    (hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yL' yH') : 0 < slack vL vH wL wH E A yL' yH' := by
  have := (budget_iff (vL := vL) (vH := vH)).1 hb
  exact div_pos (by linarith) hw

/-- The improvement keeps the budget: it spends exactly the surplus of the new incomes. -/
theorem improve_budget (hw : 0 < wL + wH) :
    wL * UL vL (improve vL vH wL wH E A yL' yH' g') + wH * UH vH (improve vL vH wL wH E A yL' yH' g') + E =
      surp vL vH wL wH yL' yH' := by
  rw [improve_UL, improve_UH, slack]
  field_simp
  ring

/-- **The improvement is admissible** when the new gap respects self-selection at the new incomes. -/
theorem improve_admissible (hw : 0 < wL + wH) (hyL : 0 ≤ yL') (hyH : 0 ≤ yH') (h1 : D vL vH yL' ≤ g')
    (h2 : g' ≤ D vL vH yH') : Admissible vL vH wL wH E (improve vL vH wL wH E A yL' yH' g') := by
  refine ⟨ic_iff.2 ?_, budget_iff.2 (improve_budget hw).le, hyL, hyH⟩
  rw [improve_gap hw]
  exact ⟨h1, h2⟩

/-- **Every chooser weakly prefers the improvement** when it narrows the gap (`0 ≤ g' ≤ UH - UL`) and the new
incomes do not lower the surplus: a contraction toward the mean, then an equal gain. -/
theorem improve_prefers (hwL : 0 < wL) (hwH : 0 < wH) (hA : Admissible vL vH wL wH E A) (h0 : 0 ≤ g')
    (hg : g' ≤ UH vH A - UL vL A) (hs : surp vL vH wL wH A.yL A.yH ≤ surp vL vH wL wH yL' yH') {φ : ℝ → ℝ}
    (hφ : Chooser φ) : vval vL vH φ wL wH A ≤ vval vL vH φ wL wH (improve vL vH wL wH E A yL' yH' g') := by
  have hw : 0 < wL + wH := by linarith
  have hδ := slack_nonneg hw hA.2.1 hs
  set δ := slack vL vH wL wH E A yL' yH'
  set g := UH vH A - UL vL A with hgdef
  set x := UL vL A + wH * (g - g') / (wL + wH)
  set y := UH vH A - wL * (g - g') / (wL + wH)
  have hx1 : UL vL A ≤ x := by
    have : 0 ≤ wH * (g - g') / (wL + wH) := div_nonneg (mul_nonneg hwH.le (by linarith)) hw.le
    linarith
  have hy1 : y ≤ UH vH A := by
    have : 0 ≤ wL * (g - g') / (wL + wH) := div_nonneg (mul_nonneg hwL.le (by linarith)) hw.le
    linarith
  have hxy : y - x = g' := by
    simp only [x, y, g]; field_simp; ring
  have hm : wL * UL vL A + wH * UH vH A = wL * x + wH * y := by
    simp only [x, y]; field_simp; ring
  have key := two_contract hφ hwL.le hwH.le hx1 (by linarith) (by linarith) hy1 hm.le
  unfold vval
  rw [improve_UL, improve_UH]
  calc wL * φ (UL vL A) + wH * φ (UH vH A) ≤ wL * φ x + wH * φ y := key
    _ ≤ wL * φ (x + δ) + wH * φ (y + δ) := by
      have h1 := hφ.1 (show x ≤ x + δ by linarith)
      have h2 := hφ.1 (show y ≤ y + δ by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hwL.le, mul_le_mul_of_nonneg_left h2 hwH.le]

/-- The utilitarian value of the improvement: the old one plus the whole slack. -/
theorem improve_mean (hw : 0 < wL + wH) :
    vval vL vH id wL wH (improve vL vH wL wH E A yL' yH' g') =
      vval vL vH id wL wH A + (wL + wH) * slack vL vH wL wH E A yL' yH' := by
  unfold vval
  rw [improve_UL, improve_UH]
  simp only [id]
  field_simp
  ring

/-- The low type gains from the improvement when it narrows the gap and the slack is not negative. -/
theorem improve_UL_ge (hwL : 0 < wL) (hwH : 0 < wH) (hg : g' ≤ UH vH A - UL vL A)
    (hδ : 0 ≤ slack vL vH wL wH E A yL' yH') :
    UL vL A ≤ UL vL (improve vL vH wL wH E A yL' yH' g') := by
  rw [improve_UL]
  have : 0 ≤ wH * (UH vH A - UL vL A - g') / (wL + wH) :=
    div_nonneg (mul_nonneg hwH.le (by linarith)) (by linarith)
  linarith

end Improve

/-- **A maximin-type chooser strictly prefers raising the worst-off type.** If `A'` gives the low type strictly more
than `A` does, and the low type is not better off than the high type under `A'`, the chooser `min (·, UL A')`
strictly prefers `A'`. -/
theorem min_strict {wL wH : ℝ} (hwL : 0 < wL) (hwH : 0 ≤ wH) {A A' : Alloc} (hlt : UL vL A < UL vL A')
    (hord : UL vL A' ≤ UH vH A') :
    vval vL vH (fun z => min z (UL vL A')) wL wH A < vval vL vH (fun z => min z (UL vL A')) wL wH A' := by
  unfold vval
  show wL * min (UL vL A) (UL vL A') + wH * min (UH vH A) (UL vL A') <
    wL * min (UL vL A') (UL vL A') + wH * min (UH vH A') (UL vL A')
  rw [min_self, min_eq_right hord, min_eq_left hlt.le]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_right (UH vH A) (UL vL A')) hwH]

variable {yLs yHs : ℝ}

/-- **(b) No distortion of the highest type (every chooser; the utilitarian strictly).** Under single crossing, every
admissible allocation whose high type does not earn its first-best income `yHs` is beaten by an admissible
allocation in which it does: every chooser weakly prefers the latter and the utilitarian strictly. -/
theorem top_undistorted (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hy : A.yH ≠ yHs) :
    ∃ A', Admissible vL vH wL wH E A' ∧ A'.yH = yHs ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      vval vL vH id wL wH A < vval vL vH id wL wH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  set g := UH vH A - UL vL A
  set yL' := min A.yL yHs
  have hyL'0 : 0 ≤ yL' := le_min hyL0 hS.top_nonneg
  have hD1 : D vL vH yL' ≤ D vL vH A.yL := hS.cross_mono _ _ hyL'0 (min_le_left _ _)
  have hD2 : D vL vH yL' ≤ D vL vH yHs := hS.cross_mono _ _ hyL'0 (min_le_right _ _)
  have hsL : yL' - vL yL' ≥ A.yL - vL A.yL := by
    rcases le_total A.yL yHs with h | h
    · simp [yL', min_eq_left h]
    · rw [show yL' = yHs from min_eq_right h]; exact hS.low_falls _ h
  have hsH : A.yH - vH A.yH < yHs - vH yHs := hS.top_unique _ hyH0 hy
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yL' yHs := by
    unfold surp; nlinarith [mul_le_mul_of_nonneg_left hsL hwL.le, mul_lt_mul_of_pos_left hsH hwH]
  have hg0 : 0 ≤ min g (D vL vH yHs) :=
    le_min ((hS.cross_nonneg _ hyL0).trans hlo) (hS.cross_nonneg _ hS.top_nonneg)
  refine ⟨improve vL vH wL wH E A yL' yHs (min g (D vL vH yHs)),
    improve_admissible hw hyL'0 hS.top_nonneg (le_min (hD1.trans hlo) hD2) (min_le_right _ _), rfl,
    fun φ hφ => improve_prefers hwL hwH ⟨hic, hb, hyL0, hyH0⟩ hg0 (min_le_left _ _) hs.le hφ, ?_⟩
  rw [improve_mean hw]
  have := slack_pos hw hb hs
  nlinarith

/-- **(b) The veil pushes redistribution to the incentive limit (every chooser; a maximin-type chooser
strictly).** If the high type strictly prefers its own bundle to the low type's (`D yL < UH - UL`), narrowing the gap
to `D yL` at the same incomes is admissible, every chooser weakly prefers it, the low type gains strictly, and the
chooser `min (·, UL A')` strictly prefers it. -/
theorem ic_binds {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) (hS : ∀ y, 0 ≤ y → 0 ≤ D vL vH y) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hslack : D vL vH A.yL < UH vH A - UL vL A) :
    ∃ A', Admissible vL vH wL wH E A' ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      UH vH A' - UL vL A' = D vL vH A.yL ∧ UL vL A < UL vL A' ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      ∃ φ, Chooser φ ∧ vval vL vH φ wL wH A < vval vL vH φ wL wH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  set A' := improve vL vH wL wH E A A.yL A.yH (D vL vH A.yL)
  have hδ : 0 ≤ slack vL vH wL wH E A A.yL A.yH := slack_nonneg hw hb le_rfl
  have hgap : UH vH A' - UL vL A' = D vL vH A.yL := improve_gap hw
  have hlt : UL vL A < UL vL A' := by
    show UL vL A < UL vL (improve vL vH wL wH E A A.yL A.yH (D vL vH A.yL))
    rw [improve_UL]
    have : 0 < wH * (UH vH A - UL vL A - D vL vH A.yL) / (wL + wH) :=
      div_pos (mul_pos hwH (by linarith)) hw
    linarith
  refine ⟨A', improve_admissible hw hyL0 hyH0 le_rfl (hlo.trans hhi), rfl, rfl, hgap, hlt,
    fun φ hφ => improve_prefers hwL hwH ⟨hic, hb, hyL0, hyH0⟩ (hS _ hyL0) hslack.le le_rfl hφ,
    fun z => min z (UL vL A'), chooser_min _, min_strict hwL hwH.le hlt ?_⟩
  linarith [hS _ hyL0]

/-- **(b) The veil spends the whole budget (every chooser).** An admissible allocation that leaves budget slack is
beaten by one that gives the slack to both types equally: both strictly better off, self-selection kept. -/
theorem budget_binds {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc} (hA : Admissible vL vH wL wH E A)
    (hslack : wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E < 0) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hδ : 0 < slack vL vH wL wH E A A.yL A.yH := by
    unfold slack surp
    refine div_pos ?_ hw
    unfold UL UH; linarith
  refine ⟨improve vL vH wL wH E A A.yL A.yH (UH vH A - UL vL A),
    improve_admissible hw hyL0 hyH0 hlo hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

/-- **(b) The veil does not pool the low type at the top income (every chooser).** If the low type earns the high
type's first-best income while its own first best is lower, moving it to its own first best and sharing the gain
leaves both types strictly better off, self-selection kept. -/
theorem pooling_improves (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hpool : A.yL = yHs) (hne : yLs ≠ yHs) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hD : D vL vH yLs ≤ UH vH A - UL vL A :=
    (hS.cross_mono _ _ hS.low_nonneg hS.low_le).trans (hpool ▸ hlo)
  have hsL : A.yL - vL A.yL < yLs - vL yLs := hS.low_unique _ hyL0 (hpool ▸ hne.symm)
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yLs A.yH := by
    unfold surp; nlinarith [mul_lt_mul_of_pos_left hsL hwL]
  have hδ := slack_pos (E := E) (A := A) hw hb hs
  refine ⟨improve vL vH wL wH E A yLs A.yH (UH vH A - UL vL A),
    improve_admissible hw hS.low_nonneg hyH0 hD hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

/-- **(b) The net transfers at the incentive limit.** If the budget is spent and the high type is exactly
indifferent to the low type's bundle, the low type's net receipt `cL - yL` is fixed by the incomes:
`(wL + wH)(cL - yL) = wH ((yH - vH yH) - (yL - vH yL)) - E`. -/
theorem net_transfer {wL wH E : ℝ} {A : Alloc} (hb : wL * (A.cL - A.yL) + wH * (A.cH - A.yH) + E = 0)
    (hic : UH vH A - UL vL A = D vL vH A.yL) :
    (wL + wH) * (A.cL - A.yL) = wH * ((A.yH - vH A.yH) - (A.yL - vH A.yL)) - E := by
  unfold UL UH D at hic
  linear_combination hb - wH * hic

/-- **(b) The laissez-faire allocation is admissible**: each type earns and keeps its first best (less an equal head
tax for the spending `E`). -/
theorem lf_admissible (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hw : 0 < wL + wH) :
    Admissible vL vH wL wH E (lf wL wH E yLs yHs) := by
  have hb : ∀ y, 0 ≤ y → y - vH y ≤ yHs - vH yHs := fun y hy => by
    rcases eq_or_ne y yHs with rfl | h
    · exact le_rfl
    · exact (hS.top_unique y hy h).le
  have hl : ∀ y, 0 ≤ y → y - vL y ≤ yLs - vL yLs := fun y hy => by
    rcases eq_or_ne y yLs with rfl | h
    · exact le_rfl
    · exact (hS.low_unique y hy h).le
  refine ⟨ic_iff.2 ⟨?_, ?_⟩, ?_, hS.low_nonneg, hS.top_nonneg⟩
  · have := hb yLs hS.low_nonneg
    simp only [UL, UH, D, lf]; linarith
  · have := hl yHs hS.top_nonneg
    simp only [UL, UH, D, lf]; linarith
  · unfold Budget lf
    simp only
    field_simp
    ring_nf
    exact le_rfl

/-- **(b) Some redistribution costs nothing, and every chooser wants it.** Where the first-best incomes differ, the
high type strictly prefers its own laissez-faire bundle to the low type's, so a lump-sum transfer from the high to
the low type, up to the incentive limit, keeps self-selection and both first-best incomes. Every chooser weakly
prefers it to laissez-faire, every strictly concave chooser strictly, and a maximin-type chooser strictly; the
utilitarian is exactly indifferent (welfare is linear in consumption here). The low type becomes a net recipient. -/
theorem costless_redistribution (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {wL wH E : ℝ} (hwL : 0 < wL)
    (hwH : 0 < wH) :
    ∃ R, Admissible vL vH wL wH E R ∧ R.yL = yLs ∧ R.yH = yHs ∧
      UL vL (lf wL wH E yLs yHs) < UL vL R ∧ UH vH R < UH vH (lf wL wH E yLs yHs) ∧
      (lf wL wH E yLs yHs).cL - yLs < R.cL - R.yL ∧
      (∀ φ, Chooser φ → vval vL vH φ wL wH (lf wL wH E yLs yHs) ≤ vval vL vH φ wL wH R) ∧
      (∀ φ, Monotone φ → StrictConcaveOn ℝ Set.univ φ →
        vval vL vH φ wL wH (lf wL wH E yLs yHs) < vval vL vH φ wL wH R) ∧
      (∃ φ, Chooser φ ∧ vval vL vH φ wL wH (lf wL wH E yLs yHs) < vval vL vH φ wL wH R) ∧
      vval vL vH id wL wH R = vval vL vH id wL wH (lf wL wH E yLs yHs) := by
  have hw : 0 < wL + wH := by linarith
  set L := lf wL wH E yLs yHs with hL
  have hLA := lf_admissible hS (E := E) hw
  have hgap : UH vH L - UL vL L = (yHs - vH yHs) - (yLs - vL yLs) := by
    simp only [hL, UL, UH, lf]; ring
  have hslackIC : D vL vH yLs < UH vH L - UL vL L := by
    rw [hgap]; have := hS.top_unique yLs hS.low_nonneg hne; unfold D; linarith
  have hδ0 : slack vL vH wL wH E L yLs yHs = 0 := by
    unfold slack surp
    simp only [hL, UL, UH, lf]
    field_simp
    ring
  set R := improve vL vH wL wH E L yLs yHs (D vL vH yLs) with hR
  have hRL : UL vL R = UL vL L + wH * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := by
    rw [hR, improve_UL, hδ0, add_zero]
  have hRH : UH vH R = UH vH L - wL * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := by
    rw [hR, improve_UH, hδ0, add_zero]
  have hp1 : 0 < wH * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := div_pos (mul_pos hwH (by linarith)) hw
  have hp2 : 0 < wL * (UH vH L - UL vL L - D vL vH yLs) / (wL + wH) := div_pos (mul_pos hwL (by linarith)) hw
  have hlt : UL vL L < UL vL R := by linarith
  have hgt : UH vH R < UH vH L := by linarith
  have hgapR : UH vH R - UL vL R = D vL vH yLs := improve_gap hw
  have hD0 : 0 ≤ D vL vH yLs := hS.cross_nonneg _ hS.low_nonneg
  have hm : wL * UL vL L + wH * UH vH L = wL * UL vL R + wH * UH vH R := by
    rw [hRL, hRH]; field_simp; ring
  refine ⟨R, improve_admissible hw hS.low_nonneg hS.top_nonneg le_rfl
      (hS.cross_mono _ _ hS.low_nonneg hS.low_le), rfl, rfl, hlt, hgt, ?_,
    fun φ hφ => improve_prefers hwL hwH hLA hD0 hslackIC.le le_rfl hφ, fun φ hmono hsc => ?_,
    ⟨fun z => min z (UL vL R), chooser_min _, min_strict hwL hwH.le hlt (by linarith)⟩, ?_⟩
  · have hyR : R.yL = yLs := rfl
    have hyL : L.yL = yLs := by rw [hL]; rfl
    have e1 : R.cL - R.yL = UL vL R + vL yLs - yLs := by simp only [UL, hyR]; ring
    have e2 : L.cL - yLs = UL vL L + vL yLs - yLs := by simp only [UL, hyL]; ring
    rw [e1, e2]; linarith
  · unfold vval
    exact two_contract_strict hmono hsc hwL hwH hlt (by linarith) hgt hm.le
  · unfold vval; simp only [id]; linarith

/-- **(b) No distortion of the highest type.** If the high type's first-best income `yHs > 0` maximizes its surplus
`y - vH y` and `vH` has derivative `d` there, then `d = 1`: the implicit marginal tax rate on the highest type's own
margin, `1 - vH'(yHs)`, is zero, so its choice of income is not distorted. This is a statement about the highest
type's own margin only: no zero rate for a top income bracket is derived. -/
theorem highest_type_undistorted {v : ℝ → ℝ} {yHs d : ℝ} (hpos : 0 < yHs)
    (hbest : ∀ y, 0 ≤ y → y - v y ≤ yHs - v yHs) (hd : HasDerivAt v d yHs) : 1 - d = 0 :=
  (MarketFailures.isLocalMax_of_forall_ge (f := fun y => y - v y) hpos hbest).hasDerivAt_eq_zero
    ((hasDerivAt_id' yHs).sub hd)

/-- The former name of `highest_type_undistorted` (chapter 6 cites it): no distortion of the highest type's own
margin. It does not say that a top income bracket is taxed at `0`. -/
@[deprecated highest_type_undistorted (since := "2026-12-11")]
theorem top_rate_zero {v : ℝ → ℝ} {yHs d : ℝ} (hpos : 0 < yHs) (hbest : ∀ y, 0 ≤ y → y - v y ≤ yHs - v yHs)
    (hd : HasDerivAt v d yHs) : 1 - d = 0 :=
  highest_type_undistorted hpos hbest hd

/-- **(b) Raising the low type's income toward the maximin level helps both types.** Let the high type be exactly
indifferent to the low type's bundle (`UH - UL = D yL`). If an income `y' ≤ yHs` has at least the extra cost
`D y' ≥ D yL` and a higher value of `f y = wL (y - vL y) - wH D y` (what the low income adds to the budget, net of
what it costs in incentives), then the allocation with low income `y'`, top income `yHs`, the high type again exactly
indifferent and the budget spent, gives both types strictly more. -/
theorem raise_bottom (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A : Alloc}
    (hA : Admissible vL vH wL wH E A) (hic : UH vH A - UL vL A = D vL vH A.yL) {y' : ℝ} (hy0 : 0 ≤ y')
    (hyH : y' ≤ yHs) (hD : D vL vH A.yL ≤ D vL vH y')
    (hf : wL * (A.yL - vL A.yL) - wH * D vL vH A.yL < wL * (y' - vL y') - wH * D vL vH y') :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨-, hb, hyL0, hyH0⟩ := hA
  have hb' := (budget_iff (vL := vL) (vH := vH)).1 hb
  unfold surp at hb'
  have hsH : A.yH - vH A.yH ≤ yHs - vH yHs := by
    rcases eq_or_ne A.yH yHs with e | e
    · rw [e]
    · exact (hS.top_unique _ hyH0 e).le
  set u := (wL * (y' - vL y') + wH * (yHs - vH yHs) - wH * D vL vH y' - E) / (wL + wH) with hu
  have hWu : (wL + wH) * u = wL * (y' - vL y') + wH * (yHs - vH yHs) - wH * D vL vH y' - E := by
    rw [hu]; field_simp
  refine ⟨mk vL vH y' yHs u (u + D vL vH y'), ⟨ic_iff.2 ⟨?_, ?_⟩, ?_, hy0, hS.top_nonneg⟩, ?_, ?_⟩
  · rw [UL_mk, UH_mk]; simp [mk]
  · rw [UL_mk, UH_mk]; simp only [mk]
    have := hS.cross_mono _ _ hy0 hyH
    linarith
  · unfold Budget; simp only [mk]; unfold D at hWu ⊢; nlinarith
  · rw [UL_mk]
    have hUH : UH vH A = UL vL A + D vL vH A.yL := by linarith
    rw [hUH] at hb'
    nlinarith [mul_le_mul_of_nonneg_left hsH hwH.le]
  · rw [UH_mk]
    have hUH : UH vH A = UL vL A + D vL vH A.yL := by linarith
    rw [hUH] at hb'
    have : UL vL A < u := by nlinarith [mul_le_mul_of_nonneg_left hsH hwH.le]
    linarith

/-- **(b) The low type is never made to over-earn.** An admissible allocation in which the low type earns more than
its first best is beaten, for both types strictly, by moving it to its first best. -/
theorem lower_to_first_best (hS : Screening vL vH yLs yHs) {wL wH E : ℝ} (hwL : 0 < wL) (hwH : 0 < wH)
    {A : Alloc} (hA : Admissible vL vH wL wH E A) (hy : yLs < A.yL) :
    ∃ A', Admissible vL vH wL wH E A' ∧ UL vL A < UL vL A' ∧ UH vH A < UH vH A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨hic, hb, hyL0, hyH0⟩ := hA
  obtain ⟨hlo, hhi⟩ := ic_iff.1 hic
  have hD : D vL vH yLs ≤ UH vH A - UL vL A := (hS.cross_mono _ _ hS.low_nonneg hy.le).trans hlo
  have hsL : A.yL - vL A.yL < yLs - vL yLs := hS.low_unique _ hyL0 hy.ne'
  have hs : surp vL vH wL wH A.yL A.yH < surp vL vH wL wH yLs A.yH := by
    unfold surp; nlinarith [mul_lt_mul_of_pos_left hsL hwL]
  have hδ := slack_pos (E := E) (A := A) hw hb hs
  refine ⟨improve vL vH wL wH E A yLs A.yH (UH vH A - UL vL A),
    improve_admissible hw hS.low_nonneg hyH0 hD hhi, ?_, ?_⟩
  · rw [improve_UL]; simp only [sub_self, mul_zero, zero_div, add_zero]; linarith
  · rw [improve_UH]; simp only [sub_self, mul_zero, zero_div, sub_zero]; linarith

/-- If one allocation gives both types strictly more, every chooser weakly prefers it and the utilitarian strictly. -/
theorem vval_pareto {wL wH : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) {A A' : Alloc} (h1 : UL vL A < UL vL A')
    (h2 : UH vH A < UH vH A') :
    (∀ φ, Chooser φ → vval vL vH φ wL wH A ≤ vval vL vH φ wL wH A') ∧
      vval vL vH id wL wH A < vval vL vH id wL wH A' := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · unfold vval
    nlinarith [mul_le_mul_of_nonneg_left (hφ.1 h1.le) hwL.le, mul_le_mul_of_nonneg_left (hφ.1 h2.le) hwH.le]
  · unfold vval; simp only [id]; nlinarith [mul_lt_mul_of_pos_left h1 hwL, mul_lt_mul_of_pos_left h2 hwH]

end Mirrlees

/-- **(b) With welfare strictly concave in consumption, even the utilitarian wants some redistribution.** Let
welfare be `u c - v y` with `u` increasing, continuous and strictly concave. Start from laissez-faire, each type
consuming its income (`yL < yH`), where the high type strictly prefers its own bundle, the low type weakly prefers
its own, and the low type's extra cost of earning `yL` is not negative. Then a small transfer `ε > 0` from the high
to the low type that keeps the budget (`cL = yL + wH ε`, `cH = yH - wL ε`) keeps self-selection; every chooser weakly
prefers it, and the utilitarian strictly. -/
theorem concave_utility_redistribution {u vL vH : ℝ → ℝ} {yL yH wL wH : ℝ} (hmono : Monotone u)
    (hsc : StrictConcaveOn ℝ Set.univ u) (hcont : Continuous u) (hwL : 0 < wL) (hwH : 0 < wH) (hy : yL < yH)
    (hICH : u yL - vH yL < u yH - vH yH) (hICL : u yH - vL yH ≤ u yL - vL yL) (hD : 0 ≤ vL yL - vH yL) :
    ∃ ε > 0, u (yL + wH * ε) - vH yL ≤ u (yH - wL * ε) - vH yH ∧
      u (yH - wL * ε) - vL yH ≤ u (yL + wH * ε) - vL yL ∧
      wL * (yL + wH * ε) + wH * (yH - wL * ε) = wL * yL + wH * yH ∧
      (∀ φ, Chooser φ → wL * φ (u yL - vL yL) + wH * φ (u yH - vH yH) ≤
        wL * φ (u (yL + wH * ε) - vL yL) + wH * φ (u (yH - wL * ε) - vH yH)) ∧
      wL * (u yL - vL yL) + wH * (u yH - vH yH) <
        wL * (u (yL + wH * ε) - vL yL) + wH * (u (yH - wL * ε) - vH yH) := by
  have c1 : Continuous fun ε : ℝ => u (yH - wL * ε) - vH yH - (u (yL + wH * ε) - vH yL) := by fun_prop
  have c2 : Continuous fun ε : ℝ => u (yH - wL * ε) - vH yH - (u (yL + wH * ε) - vL yL) := by fun_prop
  have c3 : Continuous fun ε : ℝ => (yH - wL * ε) - (yL + wH * ε) := by fun_prop
  have h1 : (0 : ℝ) < u (yH - wL * 0) - vH yH - (u (yL + wH * 0) - vH yL) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have h2 : (0 : ℝ) < u (yH - wL * 0) - vH yH - (u (yL + wH * 0) - vL yL) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have h3 : (0 : ℝ) < (yH - wL * 0) - (yL + wH * 0) := by
    simp only [mul_zero, sub_zero, add_zero]; linarith
  have e1 := ((c1.tendsto 0).eventually (lt_mem_nhds h1)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e2 := ((c2.tendsto 0).eventually (lt_mem_nhds h2)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e3 := ((c3.tendsto 0).eventually (lt_mem_nhds h3)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, f1, f2, f3, hε⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hcL : yL < yL + wH * ε := by nlinarith [mul_pos hwH hε]
  have hcH : yH - wL * ε < yH := by nlinarith [mul_pos hwL hε]
  have hm : wL * (yL + wH * ε) + wH * (yH - wL * ε) = wL * yL + wH * yH := by ring
  have hstrict := two_contract_strict hmono hsc hwL hwH hcL (by linarith) hcH hm.ge
  have huL := hmono hcL.le
  have huH := hmono hcH.le
  refine ⟨ε, hε, by linarith, by linarith, hm, fun φ hφ => two_contract hφ hwL.le hwH.le (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith), by linarith⟩

/-! ### (b) in the contract -/

section MirrleesVeil

variable {W : World} {C : Contract W}

/-- **Premise TT (a two-type income-tax economy).** The beings of the group `G` are of two types (`ty b = false`:
low ability; `true`: high ability), both present; under each law `l` they get the welfare of their type in the
allocation `alloc l`, whatever the state; the beings outside `G` are untouched by the choice among these laws; and
every admissible allocation is the allocation of some feasible law (the tax law can offer any self-selecting menu
within the budget). The budget is written with the types' veil weights `wt`: for persons who are not copied these are
a common chance times the head counts (`chance_eq_of_single`, `wt_eq_card`), so it is the head-count budget,
scaled. -/
structure TwoTypes (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH : ℝ → ℝ) (E : ℝ)
    (alloc : C.Law → Alloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then UH vH (alloc l) else UL vL (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, Admissible vL vH (wt C G ty false) (wt C G ty true) E A → ∃ l ∈ C.feasible, alloc l = A

variable {G : Finset W.Being} {ty : W.Being → Bool} {vL vH : ℝ → ℝ} {E : ℝ} {alloc : C.Law → Alloc}

/-- **TT is an instance of the one hidden-ability premise** (`HiddenAbility`): two types, each type's utility
in the allocation, the admissible allocations those of `Admissible`. -/
theorem TwoTypes.toHidden (hT : TwoTypes C G ty vL vH E alloc) :
    HiddenAbility C G ty (fun i A => if i then UH vH A else UL vL A)
      {A | Admissible vL vH (wt C G ty false) (wt C G ty true) E A} alloc :=
  ⟨hT.inside, hT.outside, fun A hA => hT.rich A hA⟩

/-- **... and HA with both types present is TT.** -/
theorem TwoTypes.of_hidden (P : HiddenAbility C G ty (fun i A => if i then UH vH A else UL vL A)
      {A | Admissible vL vH (wt C G ty false) (wt C G ty true) E A} alloc)
    (hL : 0 < wt C G ty false) (hH : 0 < wt C G ty true) : TwoTypes C G ty vL vH E alloc :=
  ⟨hL, hH, P.inside, P.outside, fun A hA => P.rich A hA⟩

/-- The group's part of a state's value is the allocation's value to the chooser, with the types' veil weights. -/
theorem TwoTypes.group_value (hT : TwoTypes C G ty vL vH E alloc) (φ : ℝ → ℝ) (l : C.Law) (s : C.State) :
    ∑ b ∈ G, C.chance b * φ (C.welfare l s b) =
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) := by
  have e : ∀ b ∈ G, C.chance b * φ (C.welfare l s b) =
      C.chance b * (fun i => φ (if i then UH vH (alloc l) else UL vL (alloc l))) (ty b) := by
    intro b hb; rw [hT.inside l s b hb]
  rw [Finset.sum_congr rfl e, sum_by_type G ty (fun i => φ (if i then UH vH (alloc l) else UL vL (alloc l)))]
  simp [vval]

/-- Under TT, an allocation every chooser weakly prefers, and some chooser strictly, makes its law superior. -/
theorem TwoTypes.superior [Nonempty C.State] (hT : TwoTypes C G ty vL vH E alloc) {l l' : C.Law}
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l'))
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l')) : C.Superior l' l := by
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine superior_of_groupState (G := G) (fun s b hb => hT.outside l' l s b hb) (fun φ hφ s => ?_) ?_
  · rw [hT.group_value, hT.group_value]; exact hle φ hφ
  · obtain ⟨φ, hφ, h⟩ := hlt
    exact ⟨φ, hφ, s0, by rw [hT.group_value, hT.group_value]; exact h⟩

/-- Under TT, no admissible allocation beats a justified law's allocation in the veil's order. -/
theorem TwoTypes.unbeaten [Nonempty C.State] (hT : TwoTypes C G ty vL vH E alloc) {l : C.Law}
    (h : C.Justified l) {A' : Alloc} (hA' : Admissible vL vH (wt C G ty false) (wt C G ty true) E A')
    (hle : ∀ φ, Chooser φ → vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) ≤
      vval vL vH φ (wt C G ty false) (wt C G ty true) A')
    (hlt : ∃ φ, Chooser φ ∧ vval vL vH φ (wt C G ty false) (wt C G ty true) (alloc l) <
      vval vL vH φ (wt C G ty false) (wt C G ty true) A') : False := by
  obtain ⟨l', hl', rfl⟩ := hT.rich A' hA'
  exact h.2 l' hl' (hT.superior hle hlt)

/-- **(b) Mirrlees behind the veil (every chooser).** Under TT and single crossing (S), every justified law whose
allocation is admissible
1. leaves the highest type undistorted: the high type earns its first-best income `yHs`;
2. pushes redistribution to the incentive limit: the high type is exactly indifferent to the low type's bundle
   (`UH - UL = D yL`);
3. spends the whole budget;
4. does not pool the low type at the top income when the first bests differ. -/
theorem Justified.mirrlees [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yH = yHs ∧ UH vH (alloc l) - UL vL (alloc l) = D vL vH (alloc l).yL ∧
      wt C G ty false * ((alloc l).cL - (alloc l).yL) + wt C G ty true * ((alloc l).cH - (alloc l).yH) + E = 0 ∧
      (yLs ≠ yHs → (alloc l).yL ≠ yHs) := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hy
    obtain ⟨A', hA', -, hle, hlt⟩ := top_undistorted hS hwL hwH hA hy
    exact hT.unbeaten h hA' hle ⟨id, chooser_id, hlt⟩
  · obtain ⟨hlo, -⟩ := ic_iff.1 hA.1
    by_contra hne
    obtain ⟨A', hA', -, -, -, -, hle, hlt⟩ :=
      ic_binds hwL hwH hS.cross_nonneg hA (lt_of_le_of_ne hlo (Ne.symm hne))
    exact hT.unbeaten h hA' hle hlt
  · by_contra hne
    obtain ⟨A', hA', h1, h2⟩ := budget_binds hwL hwH hA (lt_of_le_of_ne hA.2.1 hne)
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩
  · intro hne hpool
    obtain ⟨A', hA', h1, h2⟩ := pooling_improves hS hwL hwH hA hpool hne
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩

/-- **(b) The veil redistributes from high to low ability, keeping self-selection (every chooser).** Under TT and
S, with no public spending and different first-best incomes, every justified law with an admissible allocation
makes the low type a strict net recipient (`cL > yL`) and the high type a strict net payer (`cH < yH`), while the
highest type stays undistorted. -/
theorem Justified.redistributes [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH 0 alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) 0 (alloc l)) :
    (alloc l).yL < (alloc l).cL ∧ (alloc l).cH < (alloc l).yH ∧ (alloc l).yH = yHs := by
  obtain ⟨htop, hic, hb, hpool⟩ := Justified.mirrlees hT hS h hA
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  have hnt := net_transfer hb hic
  rw [htop, sub_zero] at hnt
  have hgain := hS.top_unique _ hA.2.2.1 (hpool hne)
  have hpos : 0 < (wt C G ty false + wt C G ty true) * ((alloc l).cL - (alloc l).yL) := by
    rw [hnt]; exact mul_pos hwH (by linarith)
  have hcL : (alloc l).yL < (alloc l).cL := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ wt C G ty false + wt C G ty true)
      (by linarith : (0 : ℝ) ≤ (alloc l).yL - (alloc l).cL)]
  refine ⟨hcL, ?_, htop⟩
  by_contra hc; push Not at hc
  nlinarith [mul_pos hwL (sub_pos.2 hcL), mul_nonneg hwH.le (sub_nonneg.2 hc)]

/-- **(b) The veil wants some redistribution (every chooser; maximin-type strictly).** Under TT and S, when the
first-best incomes differ, the laissez-faire allocation (each keeps its first-best income, equal head tax) is not
the allocation of any justified law. -/
theorem Justified.not_laissezFaire [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) (hne : yLs ≠ yHs) {l : C.Law} (h : C.Justified l) :
    alloc l ≠ lf (wt C G ty false) (wt C G ty true) E yLs yHs := by
  intro heq
  obtain ⟨R, hR, -, -, -, -, -, hle, -, hlt, -⟩ := costless_redistribution hS hne (E := E) hT.wL_pos hT.wH_pos
  exact hT.unbeaten h hR (fun φ hφ => heq ▸ hle φ hφ) (heq ▸ hlt)

/-- **(b) The band the veil leaves for the bottom distortion (every chooser).** Under TT and S, in every justified
law with an admissible allocation the low type earns at most its first best, and no income `y' ≤ yHs` with at least
the extra cost `D y' ≥ D yL` has a higher `f y' = wL (y' - vL y') - wH D y'`: the low income lies between the level
that maximizes `f` (the maximin chooser's) and the first best. Within that band choosers disagree, and the
legislature decides (adopted: the safety net's size is set by the legislature within the bounds). -/
theorem Justified.bottom_band [Nonempty C.State] {yLs yHs : ℝ} (hT : TwoTypes C G ty vL vH E alloc)
    (hS : Screening vL vH yLs yHs) {l : C.Law} (h : C.Justified l)
    (hA : Admissible vL vH (wt C G ty false) (wt C G ty true) E (alloc l)) :
    (alloc l).yL ≤ yLs ∧ ∀ y', 0 ≤ y' → y' ≤ yHs → D vL vH (alloc l).yL ≤ D vL vH y' →
      wt C G ty false * (y' - vL y') - wt C G ty true * D vL vH y' ≤
        wt C G ty false * ((alloc l).yL - vL (alloc l).yL) - wt C G ty true * D vL vH (alloc l).yL := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  refine ⟨?_, fun y' hy0 hyH hD => ?_⟩
  · by_contra hy; push Not at hy
    obtain ⟨A', hA', h1, h2⟩ := lower_to_first_best hS hwL hwH hA hy
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩
  · by_contra hf; push Not at hf
    obtain ⟨-, hic, -, -⟩ := Justified.mirrlees hT hS h hA
    obtain ⟨A', hA', h1, h2⟩ := raise_bottom hS hwL hwH hA hic hy0 hyH hD hf
    exact hT.unbeaten h hA' (vval_pareto hwL hwH h1 h2).1 ⟨id, chooser_id, (vval_pareto hwL hwH h1 h2).2⟩

end MirrleesVeil

/-! ## 3. (c) Consumption versus income: taxing saving distorts

Two periods. A consumer with wealth `w` (the present value of its earnings) consumes `c1` now and saves the rest;
saving earns the interest `r`, so the market's price of consumption later, in consumption now, is `1/(1 + r)`. A tax
at the rate `τ` on interest (capital income) lowers the return to `r (1 - τ)`: consumption later becomes dearer than
the market makes it, a wedge between what saving yields and what the saver gets. A consumption tax at one rate now and
later, or an income tax that exempts saving (taxes earnings, not interest), leaves that price alone. -/

section Saving

/-- **(c) The bundle chosen under a capital-income tax is affordable under a consumption tax raising the same
present value.** If the consumer saves `w - c1` and gets back `(w - c1)(1 + r (1 - τ))` later, its bundle lies on the
budget line of a lump-sum tax `R = (w - c1) r τ / (1 + r)`, the present value of what the capital-income tax raised.
A uniform consumption tax is such a lump-sum tax (`consumption_tax_lumpSum`). -/
theorem capital_bundle_affordable {w r τ c1 : ℝ} (hr : 0 < 1 + r) :
    c1 + (w - c1) * (1 + r * (1 - τ)) / (1 + r) = w - (w - c1) * r * τ / (1 + r) := by
  field_simp; ring

/-- **(c) A uniform consumption tax is a lump-sum tax on wealth.** A consumption tax at the rate `τc` now and later
gives the budget line `c1 + c2/(1 + r) = w - w τc/(1 + τc)`: the price of consumption later is untouched, and the tax
raises `w τc/(1 + τc)` in present value. -/
theorem consumption_tax_lumpSum {w r τc c1 c2 : ℝ} (hτ : 0 < 1 + τc) (hb : (1 + τc) * (c1 + c2 / (1 + r)) = w) :
    c1 + c2 / (1 + r) = w - w * τc / (1 + τc) ∧ τc * (c1 + c2 / (1 + r)) = w * τc / (1 + τc) := by
  have h : c1 + c2 / (1 + r) = w / (1 + τc) := by
    rw [eq_div_iff hτ.ne']; linarith
  rw [h]
  exact ⟨by field_simp; ring, by ring⟩

/-- **(c) Whatever the consumer's tastes, a consumption tax is at least as good as a capital-income tax raising the
same present value.** If `(d1, d2)` is the consumer's best bundle on the lump-sum budget line, the bundle it chose
under the capital-income tax is no better (revealed preference). -/
theorem consumption_tax_better {U : ℝ → ℝ → ℝ} {w r τ c1 d1 d2 : ℝ} (hr : 0 < 1 + r)
    (hbest : ∀ e1 e2, e1 + e2 / (1 + r) = w - (w - c1) * r * τ / (1 + r) → U e1 e2 ≤ U d1 d2) :
    U c1 ((w - c1) * (1 + r * (1 - τ))) ≤ U d1 d2 :=
  hbest _ _ (capital_bundle_affordable hr)

/-- A worked utility: `a c1 - c1²/2 + c2` (consumption now has diminishing value; later consumption is the
numeraire). -/
noncomputable def Uq (a c1 c2 : ℝ) : ℝ := a * c1 - c1 ^ 2 / 2 + c2

/-- Under a gross return `ρ'` on saving the consumer's best consumption now is `a - ρ'` (I1). -/
theorem capital_choice (a w ρ' c1 : ℝ) : Uq a c1 ((w - c1) * ρ') ≤ Uq a (a - ρ') ((w - (a - ρ')) * ρ') := by
  unfold Uq; nlinarith [sq_nonneg (c1 - (a - ρ'))]

/-- On the budget line `c2 = ρ (W' - c1)` the consumer's best consumption now is `a - ρ`. -/
theorem lumpSum_choice (a ρ W' e1 : ℝ) : Uq a e1 (ρ * (W' - e1)) ≤ Uq a (a - ρ) (ρ * (W' - (a - ρ))) := by
  unfold Uq; nlinarith [sq_nonneg (e1 - (a - ρ))]

/-- **(c) The excess burden of taxing saving, exactly.** In the worked economy, a capital-income tax at rate `τ`
leaves the consumer worse off by `(r τ)²/2` than a consumption tax (a lump-sum tax) raising the same present value
from it: strictly worse whenever `r τ ≠ 0`. -/
theorem saving_tax_loss (a w r τ : ℝ) (hr : 0 < 1 + r) :
    Uq a (a - (1 + r)) ((1 + r) * ((w - (w - (a - (1 + r * (1 - τ)))) * r * τ / (1 + r)) - (a - (1 + r)))) -
      Uq a (a - (1 + r * (1 - τ))) ((w - (a - (1 + r * (1 - τ)))) * (1 + r * (1 - τ))) = (r * τ) ^ 2 / 2 := by
  unfold Uq
  field_simp
  ring

/-! ### Atkinson–Stiglitz: with a self-selecting income tax, saving need not be taxed

The two-type economy of (b), now with saving. Each type has income `y`, consumption now `a` and consumption later
`b`; later consumption costs `p` (the market price, `1/(1 + r)`). The low type values later consumption by `hL`, the
high type by `hH`: welfare `a + h b - v y`. **Separability** (Atkinson–Stiglitz's condition): the two types value
consumption now and later alike (`hL = hH`); they differ only in the cost of earning. Saving is **undistorted** when
`b` maximizes `h b - p b` (the marginal value of later consumption equals its price: no wedge). -/

/-- An allocation with saving. -/
structure SAlloc where
  yL : ℝ
  aL : ℝ
  bL : ℝ
  yH : ℝ
  aH : ℝ
  bH : ℝ

variable (vL vH hL hH : ℝ → ℝ)

/-- The low type's welfare. -/
noncomputable def SUL (A : SAlloc) : ℝ := A.aL + hL A.bL - vL A.yL

/-- The high type's welfare. -/
noncomputable def SUH (A : SAlloc) : ℝ := A.aH + hH A.bH - vH A.yH

/-- Self-selection with saving: each type, valuing bundles by its own tastes, prefers its own. -/
def SIC (A : SAlloc) : Prop :=
  A.aL + hH A.bL - vH A.yL ≤ SUH vH hH A ∧ A.aH + hL A.bH - vL A.yH ≤ SUL vL hL A

/-- The budget at the price `p` of later consumption, with public spending `E`. -/
def SBudget (wL wH p E : ℝ) (A : SAlloc) : Prop :=
  wL * (A.aL + p * A.bL - A.yL) + wH * (A.aH + p * A.bH - A.yH) + E ≤ 0

/-- Admissible: self-selecting, within the budget, incomes and later consumption not negative. -/
def SAdmissible (wL wH p E : ℝ) (A : SAlloc) : Prop :=
  SIC vL vH hL hH A ∧ SBudget wL wH p E A ∧ 0 ≤ A.yL ∧ 0 ≤ A.yH ∧ 0 ≤ A.bL ∧ 0 ≤ A.bH

/-- The Atkinson–Stiglitz replacement: each type's later consumption set to `bs`, its consumption now changed to keep
its welfare, and the resources this frees shared equally (in welfare) between the types. -/
noncomputable def asImprove (h : ℝ → ℝ) (wL wH p bs : ℝ) (A : SAlloc) : SAlloc :=
  ⟨A.yL, A.aL + h A.bL - h bs + (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) +
      wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) / (wL + wH), bs,
    A.yH, A.aH + h A.bH - h bs + (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) +
      wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) / (wL + wH), bs⟩

variable {vL vH}

/-- **(c) Atkinson–Stiglitz (every chooser: both types strictly better).** Let both types value consumption now and
later alike (`h`), and let `bs ≥ 0` uniquely maximize `h b - p b`. Every admissible allocation in which some type's
saving is distorted (`b ≠ bs`) is beaten by an admissible allocation with the same incomes in which no type's saving
is distorted, and both types are strictly better off. So, given a self-selecting income tax, taxing (or
subsidizing) saving only wastes resources. -/
theorem atkinson_stiglitz {h : ℝ → ℝ} {wL wH p E bs : ℝ} (hwL : 0 < wL) (hwH : 0 < wH) (hbs0 : 0 ≤ bs)
    (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs) {A : SAlloc}
    (hA : SAdmissible vL vH h h wL wH p E A) (hd : A.bL ≠ bs ∨ A.bH ≠ bs) :
    ∃ A', SAdmissible vL vH h h wL wH p E A' ∧ A'.bL = bs ∧ A'.bH = bs ∧ A'.yL = A.yL ∧ A'.yH = A.yH ∧
      SUL vL h A < SUL vL h A' ∧ SUH vH h A < SUH vH h A' := by
  have hw : 0 < wL + wH := by linarith
  obtain ⟨⟨h1, h2⟩, hb, hyL, hyH, -, -⟩ := hA
  have hkL : h A.bL - p * A.bL ≤ h bs - p * bs := by
    rcases eq_or_ne A.bL bs with e | e
    · rw [e]
    · exact (hbs _ e).le
  have hkH : h A.bH - p * A.bH ≤ h bs - p * bs := by
    rcases eq_or_ne A.bH bs with e | e
    · rw [e]
    · exact (hbs _ e).le
  set δ := (wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) + wH * ((h bs - p * bs) - (h A.bH - p * A.bH))) /
    (wL + wH) with hδ
  have hδpos : 0 < δ := by
    refine div_pos ?_ hw
    rcases hd with e | e
    · nlinarith [mul_lt_mul_of_pos_left (sub_pos.2 (hbs _ e)) hwL, mul_nonneg hwH.le (sub_nonneg.2 hkH)]
    · nlinarith [mul_lt_mul_of_pos_left (sub_pos.2 (hbs _ e)) hwH, mul_nonneg hwL.le (sub_nonneg.2 hkL)]
  have hWδ : (wL + wH) * δ =
      wL * ((h bs - p * bs) - (h A.bL - p * A.bL)) + wH * ((h bs - p * bs) - (h A.bH - p * A.bH)) := by
    rw [hδ]; field_simp
  refine ⟨asImprove h wL wH p bs A, ⟨⟨?_, ?_⟩, ?_, hyL, hyH, hbs0, hbs0⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [SUH, asImprove] at h1 ⊢; rw [← hδ]; linarith
  · simp only [SUL, asImprove] at h2 ⊢; rw [← hδ]; linarith
  · unfold SBudget at hb ⊢; simp only [asImprove]; rw [← hδ]; nlinarith [hWδ]
  · simp only [SUL, asImprove]; rw [← hδ]; linarith
  · simp only [SUH, asImprove]; rw [← hδ]; linarith

/-- **(c) Undistorted saving has no wedge.** If `bs > 0` maximizes `h b - p b` and `h` has derivative `d` at `bs`,
then `d = p`: the marginal value of later consumption equals its market price, so the implicit marginal tax on
saving is zero. -/
theorem saving_wedge_zero {h : ℝ → ℝ} {p bs d : ℝ} (hpos : 0 < bs) (hbest : ∀ b, 0 ≤ b → h b - p * b ≤ h bs - p * bs)
    (hd : HasDerivAt h d bs) : d - p = 0 :=
  (MarketFailures.isLocalMax_of_forall_ge (f := fun b => h b - p * b) hpos hbest).hasDerivAt_eq_zero
    (hd.sub ((hasDerivAt_id' bs).const_mul p) |>.congr_deriv (by ring))

/-! ### (c) in the contract -/

variable {W : World} {C : Contract W}

/-- **Premise TTS (a two-type tax economy with saving).** As TT (`TwoTypes`), for allocations with saving: the beings
of `G` are of two types, both present, get their type's welfare under each law, the beings outside `G` are untouched,
and every admissible allocation is the allocation of a feasible law. -/
structure TwoTypesS (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (vL vH hL hH : ℝ → ℝ) (p E : ℝ)
    (alloc : C.Law → SAlloc) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ l s b, b ∈ G → C.welfare l s b = if ty b then SUH vH hH (alloc l) else SUL vL hL (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ A, SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A → ∃ l ∈ C.feasible, alloc l = A

/-- **TTS is an instance of the one hidden-ability premise** (`HiddenAbility`). -/
theorem TwoTypesS.toHidden {G : Finset W.Being} {ty : W.Being → Bool} {vL vH hL hH : ℝ → ℝ} {p E : ℝ}
    {alloc : C.Law → SAlloc} (hT : TwoTypesS C G ty vL vH hL hH p E alloc) :
    HiddenAbility C G ty (fun i A => if i then SUH vH hH A else SUL vL hL A)
      {A | SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A} alloc :=
  ⟨hT.inside, hT.outside, fun A hA => hT.rich A hA⟩

/-- **... and HA with both types present is TTS.** -/
theorem TwoTypesS.of_hidden {G : Finset W.Being} {ty : W.Being → Bool} {vL vH hL hH : ℝ → ℝ} {p E : ℝ}
    {alloc : C.Law → SAlloc} (P : HiddenAbility C G ty (fun i A => if i then SUH vH hH A else SUL vL hL A)
      {A | SAdmissible vL vH hL hH (wt C G ty false) (wt C G ty true) p E A} alloc)
    (hwL : 0 < wt C G ty false) (hwH : 0 < wt C G ty true) : TwoTypesS C G ty vL vH hL hH p E alloc :=
  ⟨hwL, hwH, P.inside, P.outside, fun A hA => P.rich A hA⟩

/-- **(c) The veil does not tax saving (every chooser; premise TTS and separability).** If both types value
consumption now and later alike (`hL = hH = h`) and `bs ≥ 0` uniquely maximizes `h b - p b`, every justified law with
an admissible allocation leaves both types' saving undistorted: the tax law taxes earnings (self-selecting), not
saving. -/
theorem Justified.saving_undistorted [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {h : ℝ → ℝ} {p E bs : ℝ} {alloc : C.Law → SAlloc} (hT : TwoTypesS C G ty vL vH h h p E alloc) (hbs0 : 0 ≤ bs)
    (hbs : ∀ b, b ≠ bs → h b - p * b < h bs - p * bs) {l : C.Law} (hl : C.Justified l)
    (hA : SAdmissible vL vH h h (wt C G ty false) (wt C G ty true) p E (alloc l)) :
    (alloc l).bL = bs ∧ (alloc l).bH = bs := by
  by_contra hd
  rw [not_and_or] at hd
  obtain ⟨A', hA', -, -, -, -, h1, h2⟩ := atkinson_stiglitz hT.wL_pos hT.wH_pos hbs0 hbs hA hd
  obtain ⟨l', hl', rfl⟩ := hT.rich A' hA'
  obtain ⟨b0, hb0⟩ : ∃ b, b ∈ G.filter (fun b => ty b = false) := by
    have := hT.wL_pos
    unfold wt at this
    by_contra hne; push Not at hne
    rw [Finset.filter_eq_empty_iff.2 fun b hb hb' => hne b (Finset.mem_filter.2 ⟨hb, hb'⟩)] at this
    simp at this
  obtain ⟨hb0G, hb0t⟩ := Finset.mem_filter.1 hb0
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine hl.efficient ⟨l', hl', fun s b => ?_, s0, b0, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hT.inside l s b hbG, hT.inside l' s b hbG]
      split_ifs
      · exact h2.le
      · exact h1.le
    · exact (hT.outside l l' s b hbG).le
  · rw [hT.inside l s0 b0 hb0G, hT.inside l' s0 b0 hb0G, hb0t]
    simpa using h1

end Saving

/-! ## 4. (d) Inheritance across generations

Behind the veil one may be born the heir of a large estate or of none. Unequal inheritances are unequal starting
endowments: what the adopted redistribution corrects (redistributing starting endowments corrects the missing insurance before
birth; `MarketFailures.equalize_superior`). The heir does nothing to earn an inheritance, so taxing it does not blunt
the heir's effort; what it can blunt is the giver's motive to give, and that sets the bound. -/

section Inheritance

variable {W : World} {C : Contract W}

/-- **(d) Equalizing inheritances (every chooser weakly; a maximin-type chooser strictly).** Let the heirs in `G`
differ only in what they inherit, `A b`, and let bequests not respond to the tax (accidental bequests, or a giver's
motive that does not respond). Under the law `inh τ` each heir keeps `1 - τ` of its inheritance and receives the
chance-weighted mean of what the tax raises. When inheritances are unequal, the full tax with equal redistribution,
`inh 1`, is superior to every partial one. -/
theorem inheritance_equalize_superior [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ}
    {A : W.Being → ℝ} {τ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b) (hτ : τ ≠ 1)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) :
    C.Superior (inh 1) (inh τ) := by
  set Ab := (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c with hAb
  obtain ⟨b1, hb1, hne1⟩ := hne
  have hP : 0 < ∑ c ∈ G, C.chance c := Finset.sum_pos (fun c _ => C.chance_pos c) ⟨b1, hb1⟩
  have hmean : ∀ s, MarketFailures.mean C G (inh τ) s = e + Ab := by
    intro s
    unfold MarketFailures.mean
    have e0 : ∑ b ∈ G, C.chance b * C.welfare (inh τ) s b =
        ∑ b ∈ G, ((e + τ * Ab) * C.chance b + (1 - τ) * (C.chance b * A b)) :=
      Finset.sum_congr rfl fun b hb => by rw [hin τ s b hb]; ring
    rw [e0, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hQ : ∑ c ∈ G, C.chance c * A c = Ab * ∑ c ∈ G, C.chance c := by rw [hAb]; field_simp
    rw [hQ]; field_simp; ring
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine MarketFailures.equalize_superior (G := G) (fun s b hb => ?_) (fun s b hb => hout 1 τ s b hb)
    ⟨s0, b1, hb1, ?_⟩
  · rw [hin 1 s b hb, hmean]; ring
  · rw [hin τ s0 b1 hb1, hmean]
    intro heq
    apply hne1
    have h0 : (1 - τ) * (A b1 - Ab) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (by linarith : τ = 1) hτ
    · linarith

/-- **(d) The veil equalizes inelastic inheritances.** Under the hypotheses of
`inheritance_equalize_superior`, if the full tax is feasible, a justified law of the family taxes inheritances
fully. -/
theorem Justified.inheritance_full [Nonempty C.State] {G : Finset W.Being} {inh : ℝ → C.Law} {e : ℝ}
    {A : W.Being → ℝ} {τ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inh τ) s b =
      e + (1 - τ) * A b + τ * ((∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inh τ) s b = C.welfare (inh τ') s b)
    (hne : ∃ b ∈ G, A b ≠ (∑ c ∈ G, C.chance c * A c) / ∑ c ∈ G, C.chance c) (hfeas : inh 1 ∈ C.feasible)
    (h : C.Justified (inh τ)) : τ = 1 := by
  by_contra hτ
  exact h.2 _ hfeas (inheritance_equalize_superior hin hout hτ hne)

/-! ### Inheritances and earnings together

Two types of heir, weighted `p, q`: the low type has productivity squared `xL` and inherits `AL`, the high type `xH`
and `AH`, with `xL ≤ xH` and `AL ≤ AH` (those who earn more also inherit more). Earnings are taxed at the flat rate
`t` and inheritances at `τ`, each rebated per head; bequests do not respond. -/

/-- The weighted mean of two numbers. -/
noncomputable def wmean (p q xL xH : ℝ) : ℝ := (p * xL + q * xH) / (p + q)

/-- An heir's welfare: what it keeps of its earnings at its best effort, `(1 - t)² x / 2`, its share of the earnings
tax, `t (1 - t) X` (`X` the mean productivity squared), what it keeps of its inheritance, and its share of the
inheritance tax (`Ab` the mean inheritance). -/
noncomputable def heir (X Ab x A t τ : ℝ) : ℝ := (1 - t) ^ 2 * x / 2 + t * (1 - t) * X + ((1 - τ) * A + τ * Ab)

/-- **(d) Taxing inheritances is a contraction toward the mean (every chooser).** With `xL ≤ xH` and `AL ≤ AH`,
raising the inheritance tax from `τ` to `τ' ≤ 1`, whatever the earnings tax, is weakly preferred by every chooser;
when `AL < AH` and `τ < τ'` the low type gains strictly and stays no better off than the high type. -/
theorem inheritance_contraction {p q xL xH AL AH t τ τ' : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : xL ≤ xH)
    (hA : AL ≤ AH) (hττ' : τ ≤ τ') (hτ' : τ' ≤ 1) :
    (∀ φ, Chooser φ →
      p * φ (heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ) +
        q * φ (heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ) ≤
      p * φ (heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ') +
        q * φ (heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ')) ∧
    heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ' ≤ heir (wmean p q xL xH) (wmean p q AL AH) xH AH t τ' ∧
    (AL < AH → τ < τ' →
      heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ < heir (wmean p q xL xH) (wmean p q AL AH) xL AL t τ') := by
  have hpq : 0 < p + q := by linarith
  have hAbL : wmean p q AL AH - AL = q * (AH - AL) / (p + q) := by unfold wmean; field_simp; ring
  have hAbH : AH - wmean p q AL AH = p * (AH - AL) / (p + q) := by unfold wmean; field_simp; ring
  have h1 : 0 ≤ wmean p q AL AH - AL := by rw [hAbL]; exact div_nonneg (mul_nonneg hq.le (by linarith)) hpq.le
  have h2 : 0 ≤ AH - wmean p q AL AH := by rw [hAbH]; exact div_nonneg (mul_nonneg hp.le (by linarith)) hpq.le
  set X := wmean p q xL xH
  set Ab := wmean p q AL AH
  have hord : heir X Ab xL AL t τ' ≤ heir X Ab xH AH t τ' := by
    unfold heir
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (1 - t)), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ')
      (by linarith : (0 : ℝ) ≤ AH - AL)]
  refine ⟨fun φ hφ => two_contract hφ hp.le hq.le ?_ ?_ ?_ ?_ ?_, hord, fun hlt hτlt => ?_⟩
  · unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h1]
  · exact hord.trans (by unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h2])
  · exact (by unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h1] :
      heir X Ab xL AL t τ ≤ heir X Ab xL AL t τ').trans hord
  · unfold heir; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ' - τ) h2]
  · have e : p * ((1 - τ) * AL + τ * Ab) + q * ((1 - τ) * AH + τ * Ab) = p * AL + q * AH := by
      simp only [Ab, wmean]; field_simp; ring
    have e' : p * ((1 - τ') * AL + τ' * Ab) + q * ((1 - τ') * AH + τ' * Ab) = p * AL + q * AH := by
      simp only [Ab, wmean]; field_simp; ring
    unfold heir; nlinarith [e, e']
  · have hpos : 0 < wmean p q AL AH - AL := by
      rw [hAbL]; exact div_pos (mul_pos hq (by linarith)) hpq
    unfold heir; nlinarith [mul_pos (by linarith : (0 : ℝ) < τ' - τ) hpos]

/-- **Comonotonicity is needed for (d).** If the low earner inherits more (productivity squared `1` and `4`,
inheritances `2` and `0`, equal weights, no earnings tax), the full inheritance tax widens the gap instead of
narrowing it: the chooser `min (·, 2)` strictly prefers no inheritance tax (welfare `5/2` and `2`) to the full tax
(`3/2` and `3`). So `inheritance_contraction` fails without `AL ≤ AH`. -/
theorem comonotone_needed :
    min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 1 2 0 1) 2 + min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 4 0 0 1) 2 <
      min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 1 2 0 0) 2 + min (heir (wmean 1 1 1 4) (wmean 1 1 2 0) 4 0 0 0) 2 := by
  norm_num [heir, wmean, min_def]

/-- **(d) Earnings taxes above `1/2` leave every heir worse off** (`MarketFailures.laffer`, two types weighted). -/
theorem earned_laffer {X Ab x A t τ : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (ht : 1 / 2 < t) (ht1 : t ≤ 1) :
    heir X Ab x A t τ < heir X Ab x A (1 / 2) τ := by
  unfold heir
  have h1 : (1 - t) ^ 2 ≤ (1 - 1 / 2) ^ 2 := by nlinarith
  have h2 : t * (1 - t) < 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_pos_of_pos (sub_pos.2 ht)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hx, mul_lt_mul_of_pos_right h2 hX]

/-- **Premise HE (heirs who earn and inherit).** The beings of `G` are of two types, both present; under the law
`law t τ` (earnings taxed at `t`, inheritances at `τ`, both rebated per head) each gets its type's `heir` welfare,
with the means taken with the types' veil weights; the beings outside `G` are untouched; every law with rates in
`[0, 1]` is feasible; productivity and inheritance are ordered alike (`xL ≤ xH`, `AL ≤ AH`). -/
structure Heirs (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (xL xH AL AH : ℝ)
    (law : ℝ → ℝ → C.Law) : Prop where
  wL_pos : 0 < wt C G ty false
  wH_pos : 0 < wt C G ty true
  inside : ∀ t τ s b, b ∈ G → C.welfare (law t τ) s b =
    heir (wmean (wt C G ty false) (wt C G ty true) xL xH) (wmean (wt C G ty false) (wt C G ty true) AL AH)
      (if ty b then xH else xL) (if ty b then AH else AL) t τ
  outside : ∀ t τ t' τ' s b, b ∉ G → C.welfare (law t τ) s b = C.welfare (law t' τ') s b
  feasible : ∀ t τ, 0 ≤ t → t ≤ 1 → 0 ≤ τ → τ ≤ 1 → law t τ ∈ C.feasible
  x_nonneg : 0 ≤ xL
  x_le : xL ≤ xH
  A_le : AL ≤ AH

/-- **(d) The veil taxes inheritances more than earnings (every chooser).** Under HE, with unequal inheritances
and positive mean productivity, every justified law with rates in `[0, 1]` taxes inheritances fully (`τ = 1`) and
earnings at no more than `1/2`. (For a maximin chooser, `MarketFailures.maximin_interior` puts the earnings rate
strictly inside `(0, 1/2)`.) -/
theorem Justified.inheritance_over_income [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → Bool}
    {xL xH AL AH : ℝ} {law : ℝ → ℝ → C.Law} (hT : Heirs C G ty xL xH AL AH law) (hA : AL < AH)
    (hX : 0 < wmean (wt C G ty false) (wt C G ty true) xL xH) {t τ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (h : C.Justified (law t τ)) : τ = 1 ∧ t ≤ 1 / 2 := by
  have hwL := hT.wL_pos
  have hwH := hT.wH_pos
  set p := wt C G ty false
  set q := wt C G ty true
  set X := wmean p q xL xH
  set Ab := wmean p q AL AH
  have hgv : ∀ (φ : ℝ → ℝ) (t τ : ℝ) (s : C.State), ∑ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
      p * φ (heir X Ab xL AL t τ) + q * φ (heir X Ab xH AH t τ) := by
    intro φ t τ s
    have e : ∀ b ∈ G, C.chance b * φ (C.welfare (law t τ) s b) =
        C.chance b * (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ)) (ty b) := by
      intro b hb; rw [hT.inside t τ s b hb]
    rw [Finset.sum_congr rfl e,
      sum_by_type G ty (fun i => φ (heir X Ab (if i then xH else xL) (if i then AH else AL) t τ))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : τ < 1 := lt_of_le_of_ne hτ1 hne
    obtain ⟨hc, hord, hstrict⟩ := inheritance_contraction (t := t) hwL hwH hT.x_le hT.A_le hlt.le le_rfl
    refine h.2 _ (hT.feasible t 1 ht0 ht1 zero_le_one le_rfl) (superior_of_groupState (G := G)
      (fun s b hb => hT.outside t 1 t τ s b hb) (fun φ hφ s => ?_) ?_)
    · rw [hgv, hgv]; exact hc φ hφ
    · refine ⟨fun z => min z (heir X Ab xL AL t 1), chooser_min _, s0, ?_⟩
      rw [hgv (fun z => min z (heir X Ab xL AL t 1)), hgv (fun z => min z (heir X Ab xL AL t 1))]
      have hs := hstrict hA hlt
      rw [min_self, min_eq_right hord, min_eq_left hs.le]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (heir X Ab xH AH t τ) (heir X Ab xL AL t 1)) hwH.le]
  · by_contra hgt
    push Not at hgt
    obtain ⟨b0, hb0⟩ : ∃ b, b ∈ G.filter (fun b => ty b = false) := by
      have := hwL
      simp only [p, wt] at this
      by_contra hn; push Not at hn
      rw [Finset.filter_eq_empty_iff.2 fun b hb hb' => hn b (Finset.mem_filter.2 ⟨hb, hb'⟩)] at this
      simp at this
    obtain ⟨hb0G, -⟩ := Finset.mem_filter.1 hb0
    have hlt : ∀ s b, b ∈ G → C.welfare (law t τ) s b < C.welfare (law (1 / 2) τ) s b := by
      intro s b hb
      rw [hT.inside t τ s b hb, hT.inside (1 / 2) τ s b hb]
      exact earned_laffer (by split_ifs <;> linarith [hT.x_nonneg, hT.x_le]) hX hgt ht1
    refine h.efficient ⟨law (1 / 2) τ, hT.feasible _ _ (by norm_num) (by norm_num) hτ0 hτ1,
      fun s b => ?_, s0, b0, hlt s0 b0 hb0G⟩
    by_cases hb : b ∈ G
    · exact (hlt s b hb).le
    · exact (hT.outside t τ (1 / 2) τ s b hb).le

/-! ### The giver's incentive bounds the inheritance tax

A giver who cares about what its heir receives net of tax, `(1 - τ) b`, and bears the cost `b²/(2k)` of building
the bequest `b` gives `(1 - τ) k`; on top of that the estate holds an accidental part `A` that does not respond.
The heir receives `(1 - τ)(A + (1 - τ) k)` and its share of the tax, `τ (Ā + (1 - τ) k̄)` (means over families). -/

/-- **The giver's choice (I1).** The bequest `(1 - τ) k` is the giver's best, and gives it `(1 - τ)² k / 2`. -/
theorem giver_best {k τ b : ℝ} (hk : 0 < k) :
    (1 - τ) * b - b ^ 2 / (2 * k) ≤ (1 - τ) ^ 2 * k / 2 ∧
      (1 - τ) * ((1 - τ) * k) - ((1 - τ) * k) ^ 2 / (2 * k) = (1 - τ) ^ 2 * k / 2 := by
  constructor
  · rw [← sub_nonneg]
    have e : (1 - τ) ^ 2 * k / 2 - ((1 - τ) * b - b ^ 2 / (2 * k)) = (b - (1 - τ) * k) ^ 2 / (2 * k) := by
      field_simp; ring
    rw [e]; positivity
  · field_simp; ring

/-- The giver's welfare under the inheritance tax `τ`. -/
noncomputable def giverW (k τ : ℝ) : ℝ := (1 - τ) ^ 2 * k / 2

/-- The heir's receipts under the inheritance tax `τ`: what it keeps, and its share of the revenue. -/
noncomputable def heirE (A k Ab kb τ : ℝ) : ℝ := (1 - τ) * (A + (1 - τ) * k) + τ * (Ab + (1 - τ) * kb)

/-- The top of the inheritance-tax revenue curve: `(Ā + k̄)/(2 k̄)`. -/
noncomputable def tauMax (Ab kb : ℝ) : ℝ := (Ab + kb) / (2 * kb)

/-- **(d) The inheritance bound lies at or above the earnings bound.** `tauMax ≥ 1/2` (the top of the earnings
revenue curve, `MarketFailures.laffer`), strictly when part of the estates is accidental (`Ā > 0`), and it reaches
`1` exactly when the accidental part is at least the responsive part (`k̄ ≤ Ā`). -/
theorem tauMax_bounds {Ab kb : ℝ} (hA : 0 ≤ Ab) (hk : 0 < kb) :
    1 / 2 ≤ tauMax Ab kb ∧ (0 < Ab → 1 / 2 < tauMax Ab kb) ∧ (kb ≤ Ab ↔ 1 ≤ tauMax Ab kb) := by
  unfold tauMax
  refine ⟨?_, fun hA' => ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- **(d) The giver's incentive bounds the inheritance tax (every chooser).** Above `tauMax` (and up to `1`), every
heir receives strictly less than at `tauMax`, and every giver is no better off: the revenue falls, and so does what
the heir keeps. -/
theorem inheritance_laffer {A k Ab kb τ : ℝ} (hk : 0 < kb) (hA0 : 0 ≤ A) (hk0 : 0 ≤ k)
    (h1 : tauMax Ab kb < τ) (h2 : τ ≤ 1) :
    heirE A k Ab kb τ < heirE A k Ab kb (tauMax Ab kb) ∧ giverW k τ ≤ giverW k (tauMax Ab kb) := by
  set m := tauMax Ab kb with hm
  have hm2 : 2 * kb * m = Ab + kb := by rw [hm, tauMax]; field_simp
  have hrev : (m * (Ab + (1 - m) * kb)) - τ * (Ab + (1 - τ) * kb) = kb * (τ - m) ^ 2 := by
    linear_combination (τ - m) * hm2
  have hτm : 0 < τ - m := by linarith
  constructor
  · unfold heirE
    nlinarith [mul_pos hk (pow_pos hτm 2), mul_nonneg hA0 hτm.le,
      mul_nonneg hk0 (mul_nonneg hτm.le (by linarith : (0 : ℝ) ≤ 2 - m - τ))]
  · unfold giverW
    have : (1 - τ) ^ 2 ≤ (1 - m) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hk0]

/-- **(d) The veil rejects inheritance taxes above the bound (every chooser).** Let the laws `inhL τ` give each
giver in `G` its `giverW` and each heir its `heirE` (families `ι`, means over families), on top of what else it has
(`base`), and leave everyone else alike. Then for `tauMax < τ ≤ 1`, `inhL τ` is not justified when `inhL tauMax` is
feasible. -/
theorem inheritance_above_bound_not_justified {ι : Type*} [Fintype ι] [Nonempty C.State] {G : Finset W.Being}
    {inhL : ℝ → C.Law} {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE (A (pos b).2) (k (pos b).2) (MarketFailures.avg A) (MarketFailures.avg k) τ
      else giverW (k (pos b).2) τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hA : ∀ i, 0 ≤ A i) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < MarketFailures.avg k)
    (hheir : ∃ b ∈ G, (pos b).1 = true)
    (hfeas : inhL (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) ∈ C.feasible) {τ : ℝ}
    (h1 : tauMax (MarketFailures.avg A) (MarketFailures.avg k) < τ) (h2 : τ ≤ 1) : ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0, hr0⟩ := hheir
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have key : ∀ i, heirE (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) τ <
      heirE (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k)
        (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) ∧
      giverW (k i) τ ≤ giverW (k i) (tauMax (MarketFailures.avg A) (MarketFailures.avg k)) :=
    fun i => inheritance_laffer hkb (hA i) (hk i) h1 h2
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hin _ s b hb, hin _ s b hb]
      split_ifs
      · linarith [(key (pos b).2).1]
      · linarith [(key (pos b).2).2]
    · exact (hout _ _ s b hb).le
  · rw [hin _ s0 b0 hb0, hin _ s0 b0 hb0]
    simp only [hr0, ↓reduceIte]
    linarith [(key (pos b0).2).1]

/-- **(d) With no accidental part, the responsive part of bequests is taxed at no more than `1/2` (every chooser).**
The case `Ā = 0` of `inheritance_above_bound_not_justified`: when no part of the estates is accidental (`A = 0`), every
bequest responds to the tax, the bound `tauMax` is `1/2`, and so in the family `inhL` every justified rate up to `1` is
at most `1/2` when the rate `1/2` is feasible. -/
theorem responsive_rate_le_half {ι : Type*} [Fintype ι] [Nonempty C.State] {G : Finset W.Being}
    {inhL : ℝ → C.Law} {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {k : ι → ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE 0 (k (pos b).2) 0 (MarketFailures.avg k) τ else giverW (k (pos b).2) τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hk : ∀ i, 0 ≤ k i) (hkb : 0 < MarketFailures.avg k) (hheir : ∃ b ∈ G, (pos b).1 = true)
    (hfeas : inhL (1 / 2) ∈ C.feasible) {τ : ℝ} (hτ : τ ≤ 1) (h : C.Justified (inhL τ)) : τ ≤ 1 / 2 := by
  have h0 : MarketFailures.avg (fun _ : ι => (0 : ℝ)) = 0 := by simp [MarketFailures.avg]
  have hk0 : MarketFailures.avg k ≠ 0 := hkb.ne'
  have hm : tauMax (MarketFailures.avg (fun _ : ι => (0 : ℝ))) (MarketFailures.avg k) = 1 / 2 := by
    rw [h0, tauMax, zero_add]
    field_simp
  by_contra hlt
  push Not at hlt
  exact inheritance_above_bound_not_justified (A := fun _ => 0) (k := k) (inhL := inhL) (pos := pos)
    (base := base) (fun τ s b hb => by rw [hin τ s b hb, h0]) hout (fun _ => le_rfl) hk hkb hheir
    (by rw [hm]; exact hfeas) (by rw [hm]; exact hlt) hτ h

end Inheritance

/-! ## 5. (e) Tax competition between jurisdictions (subsidiarity)

`n ≥ 2` jurisdictions. Each holds `κ` of a mobile base (capital), owned by its residents, and an immobile factor
(land, labour) that earns what capital does not: production `a k - k²/(2β)`, so capital earns its marginal product.
Capital moves until its return net of tax is the same everywhere (`β` measures how readily it moves), so a
jurisdiction that taxes capital at `t i` holds `kcap i = κ + β (t̄ - t i)`. Residents get the immobile factor's
income `kcap²/(2β)`, the net return `ρ κ` on their own capital, and public goods worth `ν > 1` per unit of revenue
(public funds are worth more than private income, since the alternative is a distorting tax). A jurisdiction's
government sets its own rate for its own residents (I1).

**Subsidiarity's spillover result, restated** (`Lex.Subsidiarity.spill_internalized`, not imported): a level that
reaches only one jurisdiction ignores the effect of its choice on the others; where that effect (a spillover) is not
zero, a level reaching all of them beats every equilibrium of local choices, for the residents of every
jurisdiction. Here the spillover is fiscal: raising one jurisdiction's rate drives capital to the others and raises
their revenue (`fiscal_spillover`). -/

section Competition

variable {J : Type*} [Fintype J]

/-- The mean capital-tax rate. -/
noncomputable def tbar (t : J → ℝ) : ℝ := (∑ j, t j) / Fintype.card J

/-- The capital jurisdiction `i` holds when capital's net return is equalized. -/
noncomputable def kcap (κ β : ℝ) (t : J → ℝ) (i : J) : ℝ := κ + β * (tbar t - t i)

/-- Capital's return net of tax. -/
noncomputable def rho (a κ β : ℝ) (t : J → ℝ) : ℝ := a - tbar t - κ / β

/-- The welfare of jurisdiction `i`'s residents. -/
noncomputable def Wj (a κ β ν : ℝ) (t : J → ℝ) (i : J) : ℝ :=
  kcap κ β t i ^ 2 / (2 * β) + rho a κ β t * κ + ν * (t i * kcap κ β t i)

/-- **The capital market.** Capital earns its marginal product less tax, `ρ`, in every jurisdiction, and the
jurisdictions hold all of it. -/
theorem capital_market [Nonempty J] {a κ β : ℝ} (hβ : 0 < β) (t : J → ℝ) (i : J) :
    a - kcap κ β t i / β - t i = rho a κ β t ∧ ∑ j, kcap κ β t j = Fintype.card J * κ := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · unfold kcap rho; field_simp; ring
  · unfold kcap tbar
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

/-- The immobile factor's income: output less what capital earns, `k²/(2β)`. -/
theorem immobile_income {a β k : ℝ} (hβ : 0 < β) : a * k - k ^ 2 / (2 * β) - (a - k / β) * k = k ^ 2 / (2 * β) := by
  field_simp; ring

/-- Changing one jurisdiction's rate from `c` to `x` in a uniform profile gives the total `x + (n - 1) c`. -/
theorem sum_update_const [DecidableEq J] (c x : ℝ) (i : J) :
    ∑ j, Function.update (fun _ : J => c) i x j = x + ((Fintype.card J : ℝ) - 1) * c := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩)]
  simp

/-- The mean of a uniform profile of rates is that rate. -/
theorem tbar_const [Nonempty J] (c : ℝ) : tbar (fun _ : J => c) = c := by
  unfold tbar; simp

/-- **At a uniform rate set for all, capital does not move**: each jurisdiction holds `κ`, whatever the rate. The
level that reaches every jurisdiction faces the mobile base as an immobile one: for it the base is a rent. -/
theorem kcap_const [Nonempty J] (κ β c : ℝ) (i : J) : kcap κ β (fun _ : J => c) i = κ := by
  unfold kcap; rw [tbar_const]; ring

/-- Welfare under a uniform rate `c`. -/
theorem Wj_const [Nonempty J] (a κ β ν c : ℝ) (i : J) :
    Wj a κ β ν (fun _ : J => c) i = κ ^ 2 / (2 * β) + (a - c - κ / β) * κ + ν * (c * κ) := by
  unfold Wj rho; rw [kcap_const, tbar_const]

/-- The share `(n - 1)/n` of a jurisdiction's own capital that leaves when it alone raises its rate (per unit of
`β`). -/
noncomputable def mfrac (J : Type*) [Fintype J] : ℝ := ((Fintype.card J : ℝ) - 1) / Fintype.card J

/-- **One jurisdiction deviates.** From the uniform rate `c`, jurisdiction `i` alone moving to `c + d` changes its
residents' welfare by `d (κ (ν - 1) - ν β m c) - β m (ν - m/2) d²`, with `m = (n - 1)/n`. -/
theorem deviation [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (c d : ℝ) (i : J) :
    Wj a κ β ν (Function.update (fun _ => c) i (c + d)) i - Wj a κ β ν (fun _ => c) i =
      d * (κ * (ν - 1) - ν * β * mfrac J * c) - β * mfrac J * (ν - mfrac J / 2) * d ^ 2 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have : Nonempty J := ⟨i⟩
  rw [Wj_const]
  unfold Wj kcap rho tbar mfrac
  rw [sum_update_const]
  simp only [Function.update_self]
  field_simp
  ring

/-- **The fiscal spillover.** From the uniform rate `c ≥ 0`, jurisdiction `i` alone raising its rate by `d > 0`
raises the welfare of every other jurisdiction's residents, by `ν β c d / n + β d²/(2 n²)`: capital flows to them
and their revenue rises. -/
theorem fiscal_spillover [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (c d : ℝ) {i j : J} (hij : j ≠ i) :
    Wj a κ β ν (Function.update (fun _ => c) i (c + d)) j - Wj a κ β ν (fun _ => c) j =
      ν * β * c * d / Fintype.card J + β * d ^ 2 / (2 * (Fintype.card J : ℝ) ^ 2) := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  have : Nonempty J := ⟨i⟩
  rw [Wj_const]
  unfold Wj kcap rho tbar
  rw [sum_update_const]
  simp only [Function.update_of_ne hij]
  field_simp
  ring

/-- The race's rate: `κ (ν - 1) / (ν β m)`. -/
noncomputable def tNash (J : Type*) [Fintype J] (κ β ν : ℝ) : ℝ := κ * (ν - 1) / (ν * β * mfrac J)

/-- With at least two jurisdictions, `0 < (n - 1)/n < 1`. -/
theorem mfrac_pos (hn : 2 ≤ Fintype.card J) : 0 < mfrac J ∧ mfrac J < 1 := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  unfold mfrac
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

/-- **(e) The race: the local equilibrium.** With `n ≥ 2` jurisdictions, `ν > 1`, `β > 0`, the uniform rate `tNash`
is an equilibrium of local choices (no jurisdiction can do better for its residents by deviating alone), and it is
the only uniform equilibrium. -/
theorem symmetric_nash [DecidableEq J] {a κ β ν : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J) :
    (∀ i x, Wj a κ β ν (Function.update (fun _ : J => tNash J κ β ν) i x) i ≤
      Wj a κ β ν (fun _ : J => tNash J κ β ν) i) ∧
    ∀ c, (∀ i x, Wj a κ β ν (Function.update (fun _ : J => c) i x) i ≤ Wj a κ β ν (fun _ : J => c) i) →
      c = tNash J κ β ν := by
  obtain ⟨hm0, hm1⟩ := mfrac_pos hn
  have hQ : 0 < β * mfrac J * (ν - mfrac J / 2) := mul_pos (mul_pos hβ hm0) (by linarith)
  have hL : κ * (ν - 1) - ν * β * mfrac J * tNash J κ β ν = 0 := by
    unfold tNash; field_simp; ring
  refine ⟨fun i x => ?_, fun c hc => ?_⟩
  · have e := deviation (a := a) (κ := κ) (ν := ν) hβ (tNash J κ β ν) (x - tNash J κ β ν) i
    rw [add_sub_cancel] at e
    rw [hL] at e
    nlinarith [mul_nonneg hQ.le (sq_nonneg (x - tNash J κ β ν))]
  · obtain ⟨i⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
    by_contra hne
    set L := κ * (ν - 1) - ν * β * mfrac J * c with hLdef
    have hL0 : L ≠ 0 := by
      intro h0
      apply hne
      unfold tNash
      rw [eq_div_iff (by positivity)]
      linarith
    have e := deviation (a := a) (κ := κ) (ν := ν) hβ c (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) i
    have hdev := hc i (c + L / (2 * (β * mfrac J * (ν - mfrac J / 2))))
    rw [← hLdef] at e
    have hval : L * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) -
        β * mfrac J * (ν - mfrac J / 2) * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) ^ 2 =
        L ^ 2 / (4 * (β * mfrac J * (ν - mfrac J / 2))) := by
      field_simp; ring
    have hpos : 0 < L ^ 2 / (4 * (β * mfrac J * (ν - mfrac J / 2))) := by
      have : 0 < L ^ 2 := by positivity
      positivity
    have : (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) * L = L * (L / (2 * (β * mfrac J * (ν - mfrac J / 2)))) :=
      mul_comm _ _
    nlinarith

/-- **(e) The race to the bottom.** The local rate falls to zero as capital becomes more mobile: below any `ε > 0`
once `β > κ (ν - 1)/(ν m ε)`. -/
theorem race_to_bottom {κ β ν ε : ℝ} (hκ : 0 ≤ κ) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J) (hε : 0 < ε)
    (hβ : κ * (ν - 1) / (ν * mfrac J * ε) < β) : tNash J κ β ν < ε := by
  obtain ⟨hm0, -⟩ := mfrac_pos hn
  have hβ0 : 0 < β := lt_of_le_of_lt (div_nonneg (mul_nonneg hκ (by linarith)) (by positivity)) hβ
  unfold tNash
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hβ
  nlinarith

/-- **(e) The level that internalizes mobility beats the race (every jurisdiction strictly).** Any uniform rate
`tC` above the race's rate gives the residents of every jurisdiction strictly more: `(ν - 1) κ (tC - tNash)`. -/
theorem coordinated_beats_race [Nonempty J] {a κ β ν tC : ℝ} (hκ : 0 < κ) (hν : 1 < ν)
    (htC : tNash J κ β ν < tC) (i : J) :
    Wj a κ β ν (fun _ => tNash J κ β ν) i < Wj a κ β ν (fun _ => tC) i := by
  rw [Wj_const, Wj_const]
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < ν - 1) hκ) (sub_pos.2 htC)]

/-- A jurisdiction's residents' welfare from its land rent `L` under its land tax `τ`, the revenue worth `ν` per
unit: `(1 - τ) L + ν τ L`. It depends on no other jurisdiction's rate: land does not move, so there is no spillover. -/
noncomputable def landW (ν L τ : ℝ) : ℝ := (1 - τ) * L + ν * τ * L

/-- **(e) Immobile bases belong to the smallest level.** A land tax touches no other jurisdiction (`landW`), so each
jurisdiction's own best rate is the best rate for all; where jurisdictions value public funds differently
(`ν₁ > 1 > ν₂`), every uniform rate in `[0, 1]` leaves neither better off than its own choice (`1` and `0`) and one
strictly worse off (Oates, as in `Lex.Subsidiarity`). -/

theorem land_local_beats_uniform {ν₁ ν₂ L₁ L₂ τ : ℝ} (h1 : 1 < ν₁) (h2 : ν₂ < 1) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    landW ν₁ L₁ τ ≤ landW ν₁ L₁ 1 ∧ landW ν₂ L₂ τ ≤ landW ν₂ L₂ 0 ∧
      (landW ν₁ L₁ τ < landW ν₁ L₁ 1 ∨ landW ν₂ L₂ τ < landW ν₂ L₂ 0) := by
  unfold landW
  refine ⟨by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ν₁ - 1) hL₁.le) (by linarith : (0 : ℝ) ≤ 1 - τ)],
    by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ν₂) hL₂.le) hτ0], ?_⟩
  rcases lt_or_eq_of_le hτ1 with h | h
  · left; nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < ν₁ - 1) hL₁) (by linarith : (0 : ℝ) < 1 - τ)]
  · right; subst h; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - ν₂) hL₂]

/-! ### (e) in the contract -/

variable {W : World} {C : Contract W}

/-- **(e) The veil rejects the race to the bottom (every chooser).** If under `lrace` every being gets its
jurisdiction's welfare at the local equilibrium rate and under `lco` at a uniform rate `tC > tNash` set by a level
reaching all jurisdictions, `lco` is better for every being: `lrace` is not justified when `lco` is feasible. Mobile
bases belong at the level that contains their mobility. -/
theorem race_not_justified [Nonempty J] {home : W.Being → J} {a κ β ν tC : ℝ} {lrace lco : C.Law}
    (hrace : ∀ s b, C.welfare lrace s b = Wj a κ β ν (fun _ => tNash J κ β ν) (home b))
    (hco : ∀ s b, C.welfare lco s b = Wj a κ β ν (fun _ => tC) (home b)) (hfeas : lco ∈ C.feasible)
    (hκ : 0 < κ) (hν : 1 < ν) (htC : tNash J κ β ν < tC) (s₀ : C.State) (b₀ : W.Being) :
    ¬ C.Justified lrace := fun h =>
  h.efficient ⟨lco, hfeas, fun s b => by rw [hrace, hco]; exact (coordinated_beats_race hκ hν htC _).le,
    s₀, b₀, by rw [hrace, hco]; exact coordinated_beats_race hκ hν htC _⟩

/-- **(e) The veil rejects a uniform land tax where local valuations differ (every chooser).** Two jurisdictions
(`home b`), the first valuing public funds above private income, the second below. If under `lloc` each sets its own
land tax (`1` and `0`) and under `luni` both pay a uniform rate `τ ∈ [0, 1]`, the local law is better for some being
and worse for none: `luni` is not justified when `lloc` is feasible, provided each jurisdiction has a resident. -/
theorem uniform_land_not_justified {home : W.Being → Bool} {ν₁ ν₂ L₁ L₂ τ : ℝ} {lloc luni : C.Law}
    (hloc : ∀ s b, C.welfare lloc s b = if home b then landW ν₁ L₁ 1 else landW ν₂ L₂ 0)
    (huni : ∀ s b, C.welfare luni s b = if home b then landW ν₁ L₁ τ else landW ν₂ L₂ τ)
    (hfeas : lloc ∈ C.feasible) (h1 : 1 < ν₁) (h2 : ν₂ < 1) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (s₀ : C.State) (b₁ b₂ : W.Being) (hb₁ : home b₁ = true) (hb₂ : home b₂ = false) :
    ¬ C.Justified luni := fun h => by
  obtain ⟨e1, e2, e3⟩ := land_local_beats_uniform (τ := τ) h1 h2 hL₁ hL₂ hτ0 hτ1
  refine h.efficient ⟨lloc, hfeas, fun s b => ?_, ?_⟩
  · rw [hloc, huni]; split_ifs <;> assumption
  · rcases e3 with e | e
    · exact ⟨s₀, b₁, by rw [hloc, huni, hb₁]; simpa using e⟩
    · exact ⟨s₀, b₂, by rw [hloc, huni, hb₂]; simpa using e⟩

end Competition


/-! ## Models: every axiom of `Lex.Axioms` holds -/

namespace Models

open MarketFailures.Models (badM)
open Worlds.Gen3 (world B3)

/-- **A contract over the models' world for any economy, welfare unbounded.** The laws are `L`, the feasible ones
`F`, and `w` gives each being's welfare under each law in each state. A being's share is the positive part of its
welfare and its suffering the negative part; the environment holds what is given out and regrows it (`2x`). Two
states, equally likely, which differ in who is bad (G1, G2); every actor is self-interested and nobody acts (I1, I2).
Every axiom of `Lex.Axioms` holds. (`MarketFailures.Models.econ` is the bounded version with actions.) -/
noncomputable abbrev econU (L : Type) (F : Set L) (w : L → Fin 2 → B3 → ℝ) : Contract world where
  Law := L
  feasible := F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨2, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badM]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare := w
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ b, max (w l s b) 0
  use l s _ _ := ∑ b, max (w l s b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_max_neg_zero_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun l s _ _ g _ => Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by simp
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-- The veil's value in an `econU` contract, from the horizon `1` on. -/
theorem econU_value {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econU L F w).value T φ l = ∑ s : Fin 2, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, Worlds.Gen3.upto_univ hT]
  simp

/-- **G3 fails in every `econU` model.** The official (being `2`) is bad in one of the two equally likely states, so
its chance of being bad is exactly one half of the total weight, not less: bad actors are not a minority here
(`BadMinority`). No result of this module uses G3. -/
theorem econU_not_badMinority {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} : ¬ BadMinority (econU L F w) := by
  intro h
  have h2 := h.lt_half 2 trivial
  simp [Contract.pBad, badM] at h2

/-- **G3 fails in every `MarketFailures.Models.econ` model** (the bounded version, used through
`MarketFailures.Models.extC` in `tu_instance` and `tu_needed`), for the same reason: each actor is bad with chance one
half. -/
theorem econ_not_badMinority {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 2 → B3 → ℝ} {pay : L → Fin 2 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    ¬ BadMinority (MarketFailures.Models.econ L F w hw act pay hpay hbr) := by
  intro h
  have h2 := h.lt_half 2 trivial
  simp [Contract.pBad, badM] at h2

/-! ### The Mirrlees model: costs `y²/2` (low ability) and `y²/4` (high ability) -/

/-- The low type's cost of earning `y`. -/
noncomputable def vLq (y : ℝ) : ℝ := y ^ 2 / 2
/-- The high type's cost of earning `y`. -/
noncomputable def vHq (y : ℝ) : ℝ := y ^ 2 / 4

/-- **Premise S holds in the model**, with first-best incomes `1` (low) and `2` (high). -/
theorem screening_q : Screening vLq vHq 1 2 where
  cross_mono := fun y y' hy hyy' => by
    unfold D vLq vHq; nlinarith [mul_le_mul hyy' hyy' hy (hy.trans hyy')]
  cross_nonneg := fun y _ => by unfold D vLq vHq; nlinarith [sq_nonneg y]
  top_nonneg := by norm_num
  top_unique := fun y _ hne => by
    unfold vHq
    have : 0 < (y - 2) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    nlinarith
  low_nonneg := by norm_num
  low_le := by norm_num
  low_unique := fun y _ hne => by
    unfold vLq
    have : 0 < (y - 1) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    nlinarith
  low_falls := fun y hy => by unfold vLq; nlinarith

/-- Welfare in the model: being 0 is of low ability, being 1 of high ability (of the next generation), being 2 is
outside the tax economy. -/
noncomputable def wM (A : Alloc) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then UL vLq A else if b = 1 then UH vHq A else 0

/-- The model's types: being 1 is of high ability. -/
def tyM (b : B3) : Bool := decide (b = 1)

/-- **The Mirrlees contract**: the laws are all allocations, the feasible ones the admissible ones (no spending). -/
noncomputable abbrev mirC : Contract world := econU Alloc {A | Admissible vLq vHq 1 1 0 A} wM

/-- In the Mirrlees contract each type has veil weight `1`. -/
theorem wt_mir (i : Bool) : wt mirC {0, 1} tyM i = 1 := by
  cases i <;> simp [wt, tyM, Finset.filter_insert, Finset.filter_singleton]

/-- **Premise TT holds in the Mirrlees contract.** -/
theorem mir_twoTypes : TwoTypes mirC {0, 1} tyM vLq vHq 0 id where
  wL_pos := by rw [wt_mir]; norm_num
  wH_pos := by rw [wt_mir]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wM, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wM]
  rich := fun A hA => ⟨A, by rw [wt_mir, wt_mir] at hA; exact hA, rfl⟩

/-- The maximin chooser's optimum: the low type earns `2/3` and consumes `8/9`, the high type earns `2` and
consumes `16/9`. -/
noncomputable def Astar : Alloc := ⟨8 / 9, 2 / 3, 16 / 9, 2⟩

/-- The maximin optimum is admissible: self-selecting (the high type exactly indifferent), within the budget. -/
theorem Astar_admissible : Admissible vLq vHq 1 1 0 Astar := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [Astar, UL, UH, vLq, vHq, Budget]

/-- **The maximin optimum, exactly.** Every admissible allocation gives the low type at most `2/3`, and only
`Astar` gives it `2/3`. -/
theorem maximin_bound {A : Alloc} (hA : Admissible vLq vHq 1 1 0 A) :
    UL vLq A ≤ 2 / 3 ∧ (UL vLq A = 2 / 3 → A = Astar) := by
  obtain ⟨⟨h1, -⟩, hb, -, -⟩ := hA
  obtain ⟨cL, yL, cH, yH⟩ := A
  simp only [UL, UH, vLq, vHq, Budget] at h1 hb ⊢
  have key : 2 * (cL - yL ^ 2 / 2) ≤ 4 / 3 - 3 / 4 * (yL - 2 / 3) ^ 2 - (yH - 2) ^ 2 / 4 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)], fun heq => ?_⟩
  have hyL : (yL - 2 / 3) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)]
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (yH - 2)]
  have e1 : yL = 2 / 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2
  have e3 : cL = 8 / 9 := by linarith
  have e4 : cH = 16 / 9 := by nlinarith
  subst e3 e4
  rfl

/-- The veil's value of an allocation in the Mirrlees contract, from the horizon `1` on. -/
theorem mir_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : Alloc) :
    mirC.value T φ A = 2 * (φ (UL vLq A) + φ (UH vHq A) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wM]
  ring

/-- **A justified law exists in the Mirrlees contract: the maximin optimum.** -/
theorem Astar_justified : mirC.Justified Astar := by
  refine ⟨Astar_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (2 / 3)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT1, mir_value hT1] at hT
  have hUL : UL vLq Astar = 2 / 3 := by norm_num [UL, Astar, vLq]
  have hUH : UH vHq Astar = 7 / 9 := by norm_num [UH, Astar, vHq]
  rw [hUL, hUH] at hT
  have hb := (maximin_bound hA').1
  have hge : 2 / 3 ≤ UL vLq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (UH vHq A') (2 / 3)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Astar := (maximin_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **What the veil's optimum looks like in the model.** At the maximin optimum there is no distortion of the highest
type (it earns its first best `2`; the implicit marginal rate on its own margin, `1 - vHq'(2)`, is `0`), the bottom is distorted (the low type earns
`2/3 < 1`, marginal tax rate `1 - vLq'(2/3) = 1/3`), the low type receives `2/9` net and the high type pays `2/9`
net, and the high type is exactly indifferent to the low type's bundle. -/
theorem Astar_shape :
    Astar.yH = 2 ∧ Astar.yL < 1 ∧ Astar.cL - Astar.yL = 2 / 9 ∧ Astar.cH - Astar.yH = -(2 / 9) ∧
      UH vHq Astar - UL vLq Astar = D vLq vHq Astar.yL ∧ 1 - Astar.yH / 2 = 0 ∧ 1 - Astar.yL = 1 / 3 := by
  norm_num [Astar, UL, UH, D, vLq, vHq]

/-- **In the model the veil rejects laissez-faire** (each type keeps its first best, `(1, 1)` and `(2, 2)`), as
`Justified.not_laissezFaire` says. -/
theorem mir_lf_not_justified : ¬ mirC.Justified (lf 1 1 0 1 2) := fun h => by
  have := Justified.not_laissezFaire mir_twoTypes screening_q (by norm_num) h
  rw [wt_mir, wt_mir] at this
  exact this rfl

/-- **The band in the Mirrlees model: the low income lies in `[2/3, 1]`** for every justified law (every chooser):
the bottom marginal tax rate `1 - yL` lies in `[0, 1/3]`, and there is no distortion of the highest type (it earns its
first best `2`). -/
theorem mir_band {A : Alloc} (h : mirC.Justified A) : 2 / 3 ≤ A.yL ∧ A.yL ≤ 1 ∧ A.yH = 2 := by
  have hA : Admissible vLq vHq (wt mirC {0, 1} tyM false) (wt mirC {0, 1} tyM true) 0 A := by
    rw [wt_mir, wt_mir]; exact h.1
  obtain ⟨hle, hband⟩ := Justified.bottom_band (alloc := id) mir_twoTypes screening_q h hA
  obtain ⟨htop, -⟩ := Justified.mirrlees (alloc := id) mir_twoTypes screening_q h hA
  refine ⟨?_, hle, htop⟩
  by_contra hlt; push Not at hlt
  have hy0 : 0 ≤ A.yL := h.1.2.2.1
  have := hband (2 / 3) (by norm_num) (by norm_num) (by
    simp only [id, D, vLq, vHq]; nlinarith)
  rw [wt_mir, wt_mir] at this
  simp only [id, D, vLq, vHq] at this
  nlinarith [sq_nonneg (A.yL - 2 / 3)]

/-- The other end of the band: the costless redistribution. Both types earn their first best (`1` and `2`), the
high type is exactly indifferent to the low type's bundle, the budget is spent: welfare `5/8` and `7/8`. -/
noncomputable def R0q : Alloc := ⟨9 / 8, 1, 15 / 8, 2⟩

/-- **Both ends of the band are justified.** The costless redistribution `R0q` (bottom rate `0`) is justified, as is
the maximin optimum `Astar` (bottom rate `1/3`; `Astar_justified`). -/
theorem R0q_justified : mirC.Justified R0q := by
  refine ⟨by refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [R0q, UL, UH, vLq, vHq, Budget], fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := (((hpref.apply id chooser_id).and (hpref.apply (fun z => min z (5 / 8)) (chooser_min _))).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [mir_value hT3, mir_value hT3] at hT1 hT2
  have hUL : UL vLq R0q = 5 / 8 := by norm_num [UL, R0q, vLq]
  have hUH : UH vHq R0q = 7 / 8 := by norm_num [UH, R0q, vHq]
  rw [hUL, hUH] at hT1 hT2
  obtain ⟨⟨h1, -⟩, hb, hy0, hy1⟩ := hA'
  obtain ⟨cL, yL, cH, yH⟩ := A'
  simp only [UL, UH, vLq, vHq, Budget, id] at hT1 hT2 h1 hb hy0 hy1 ⊢
  -- the utilitarian: the total is at most `3/2`, reached only at the first-best incomes
  have htot : (cL - yL ^ 2 / 2) + (cH - yH ^ 2 / 4) = 3 / 2 := by
    nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyL : (yL - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have hyH : (yH - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (yL - 1), sq_nonneg (yH - 2)]
  have e1 : yL = 1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2
  -- self-selection caps the low type at `5/8`; the chooser `min (·, 5/8)` then forces it
  have hcap : cL - 1 / 2 ≤ 5 / 8 := by nlinarith
  have hge : 5 / 8 ≤ cL - 1 / 2 := by
    by_contra hc; push Not at hc
    have hm2 := min_le_right (cH - 2 ^ 2 / 4) (5 / 8)
    rw [min_eq_left (show cL - 1 ^ 2 / 2 ≤ 5 / 8 by nlinarith)] at hT2
    norm_num at hT2
    nlinarith
  have ecL : cL = 9 / 8 := by norm_num at hcap hge ⊢; linarith
  have ecH : cH = 15 / 8 := by norm_num at htot; linarith
  subst ecL ecH
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **Richness is needed.** If the only feasible law is laissez-faire, it is justified (the veil judges a law only
against the feasible alternatives), and it redistributes nothing. -/
theorem mir_rich_needed :
    (econU Alloc {lf 1 1 0 1 2} wM).Justified (lf 1 1 0 1 2) ∧ (lf 1 1 0 1 2).cL = (lf 1 1 0 1 2).yL :=
  ⟨Contract.justified_of_feasible_eq_singleton rfl, by norm_num [lf]⟩

/-- In every `econU` contract the two types of `{0, 1}` (by `tyM`) have veil weight `1` each. -/
theorem wt_econU {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} (i : Bool) : wt (econU L F w) {0, 1} tyM i = 1 := by
  cases i <;> simp [wt, tyM, Finset.filter_insert, Finset.filter_singleton]

/-! ### (a) Models: TU is needed, and the premises of `distorting_mix_not_justified` are consistent -/

/-- Welfare in the tax-mix model. Being 0 works (productivity squared `4`), being 1 owns land with rent `1`, being 2
receives the public spending `1`. Law `false` raises the `1` by an effort tax at `t = 1/2`: the worker keeps
`(1 - 1/2)² · 4/2 = 1/2`, and the landowner keeps its rent. Law `true` raises it by taxing the whole rent: the worker
keeps `4/2 = 2`, the landowner `0`. -/
noncomputable def wTax (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then (if b = 0 then 2 else if b = 1 then 0 else 1) else (if b = 0 then 1 / 2 else if b = 1 then 1 else 1)

/-- The tax-mix contract: both laws feasible. -/
noncomputable abbrev taxC : Contract world := econU Bool Set.univ wTax

/-- **TU is needed for (a).** Without lump-sum transfers that could compensate the landowner, the effort-tax law is
justified although the rent-tax law is feasible and gives the group a strictly larger total in every state (the
chooser `min (·, 1/2)` prefers the effort tax). -/
theorem tu_needed : taxC.Justified false ∧ true ∈ taxC.feasible ∧
    ∀ s, total taxC Finset.univ false s < total taxC Finset.univ true s := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Set.mem_univ _, fun s => ?_⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (1 / 2))
        (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econU_value hT, econU_value hT]
      simp [Fin.sum_univ_three, wTax]
      norm_num
  · simp [total, Fin.sum_univ_three, wTax]
    norm_num

/-- The split `(0, 0)` of Model A of `Lex.MarketFailures`. -/
noncomputable def zeroA : MarketFailures.Models.Split := ⟨(0, 0), by norm_num⟩

/-- **The premises of (a) are consistent.** In Model A of `Lex.MarketFailures` (TU holds there,
`MarketFailures.Models.modelA_TU`), read the split `(0, 0)` as a law that taxes effort fully (`t = 1`, productivity
squared `1`, nothing else) and the equal split of `1/2` as the priority law: every hypothesis of
`distorting_mix_not_justified` holds, and the effort-tax law is not justified. -/
theorem tu_instance : ¬ (MarketFailures.Models.extC MarketFailures.Models.FA 0 (-2)).Justified zeroA := by
  have : Nonempty (MarketFailures.Models.extC MarketFailures.Models.FA 0 (-2)).State := ⟨(0 : Fin 2)⟩
  refine distorting_mix_not_justified (G := {0, 1}) (l' := MarketFailures.Models.eqA) (β := 0) (h := 0) (R := 0)
    (x := 1) (tp := 0) (τ := 0) (t := 1) MarketFailures.Models.modelA_TU one_pos (Or.inr one_ne_zero)
    (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num) (fun s b hb => ?_) (fun s => ?_)
  · fin_cases b <;> simp_all [MarketFailures.Models.wA]
  · rw [MarketFailures.Models.extC_total, MarketFailures.Models.extC_total]
    simp [zeroA, MarketFailures.Models.eqA, surplus]
    norm_num

/-! ### (c) Models: separable and non-separable tastes for saving -/

/-- Valuation of later consumption `2b - b²/2`: undistorted saving is `b = 1` at the price `1`. -/
noncomputable def hq (b : ℝ) : ℝ := 2 * b - b ^ 2 / 2

/-- A more patient valuation, `4b - b²/2` (undistorted saving `3`). -/
noncomputable def hq' (b : ℝ) : ℝ := 4 * b - b ^ 2 / 2

/-- At the price `1`, later consumption `1` uniquely maximizes `hq b - b`: undistorted saving is `1`. -/
theorem hq_unique : ∀ b, b ≠ 1 → hq b - 1 * b < hq 1 - 1 * 1 := fun b hb => by
  unfold hq
  have : 0 < (b - 1) ^ 2 := by have := sub_ne_zero.2 hb; positivity
  nlinarith

/-- Welfare in the saving models: being 0 is of low ability (valuing later consumption by `hq`), being 1 of high
ability (valuing it by `hH`), being 2 outside. -/
noncomputable def wS (hH : ℝ → ℝ) (A : SAlloc) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then SUL vLq hq A else if b = 1 then SUH vHq hH A else 0

/-- **The separable saving contract** (both types value later consumption by `hq`; price `1`; no spending). -/
noncomputable abbrev asC : Contract world := econU SAlloc {A | SAdmissible vLq vHq hq hq 1 1 1 0 A} (wS hq)

/-- **Premise TTS with separability holds in the separable contract.** -/
theorem as_twoTypes : TwoTypesS asC {0, 1} tyM vLq vHq hq hq 1 0 id where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wS, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wS]
  rich := fun A hA => ⟨A, by rw [wt_econU, wt_econU] at hA; exact hA, rfl⟩

/-- In the separable contract every justified law with an admissible allocation leaves saving undistorted
(`Justified.saving_undistorted`). -/
theorem as_result {A : SAlloc} (h : asC.Justified A) (hA : SAdmissible vLq vHq hq hq 1 1 1 0 A) :
    A.bL = 1 ∧ A.bH = 1 :=
  Justified.saving_undistorted as_twoTypes zero_le_one hq_unique h (by rw [wt_econU, wt_econU]; exact hA)

/-- **The non-separable saving contract**: the high type is more patient (`hq'`); each type holds an endowment of
`10` (spending `-20`). -/
noncomputable abbrev nsC : Contract world := econU SAlloc {A | SAdmissible vLq vHq hq hq' 1 1 1 (-20) A} (wS hq')

/-- Every premise of `Justified.saving_undistorted` but separability holds in the non-separable contract. -/
theorem ns_twoTypes : TwoTypesS nsC {0, 1} tyM vLq vHq hq hq' 1 (-20) id where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wS, tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [wS]
  rich := fun A hA => ⟨A, by rw [wt_econU, wt_econU] at hA; exact hA, rfl⟩

/-- The maximin optimum of the non-separable contract: the low type earns `2/3`, consumes `473/36` now and nothing
later; the high type earns `2`, consumes `235/36` now and `3` later. -/
noncomputable def Ans : SAlloc := ⟨2 / 3, 473 / 36, 0, 2, 235 / 36, 3⟩

/-- The non-separable maximin optimum is admissible. -/
theorem Ans_admissible : SAdmissible vLq vHq hq hq' 1 1 1 (-20) Ans := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Ans, SUL, SUH, vLq, vHq, hq, hq', SBudget]

/-- **The non-separable maximin optimum, exactly.** Every admissible allocation gives the low type at most `155/12`,
and only `Ans` gives it that. -/
theorem ns_bound {A : SAlloc} (hA : SAdmissible vLq vHq hq hq' 1 1 1 (-20) A) :
    SUL vLq hq A ≤ 155 / 12 ∧ (SUL vLq hq A = 155 / 12 → A = Ans) := by
  obtain ⟨⟨h1, -⟩, hb, -, -, hbL, -⟩ := hA
  obtain ⟨yL, aL, bL, yH, aH, bH⟩ := A
  simp only [SUL, SUH, vLq, vHq, hq, hq', SBudget] at h1 hb hbL ⊢
  have key : 2 * (aL + (2 * bL - bL ^ 2 / 2) - yL ^ 2 / 2) ≤
      155 / 6 - 3 / 4 * (yL - 2 / 3) ^ 2 - (bL + bL ^ 2 / 2) - (bH - 3) ^ 2 / 2 - (yH - 2) ^ 2 / 4 := by
    nlinarith
  refine ⟨by nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL],
    fun heq => ?_⟩
  have hyL : (yL - 2 / 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hbH : (bH - 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hyH : (yH - 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have hbL0 : bL = 0 := by
    nlinarith [sq_nonneg (yL - 2 / 3), sq_nonneg (bH - 3), sq_nonneg (yH - 2), mul_nonneg hbL hbL]
  have e1 : yL = 2 / 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyL; linarith
  have e2 : bH = 3 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hbH; linarith
  have e3 : yH = 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hyH; linarith
  subst e1 e2 e3 hbL0
  have e4 : aL = 473 / 36 := by linarith
  have e5 : aH = 235 / 36 := by nlinarith
  subst e4 e5
  rfl

/-- The veil's value of an allocation in the non-separable contract, from the horizon `1` on. -/
theorem ns_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (A : SAlloc) :
    nsC.value T φ A = 2 * (φ (SUL vLq hq A) + φ (SUH vHq hq' A) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wS]
  ring

/-- **A justified law of the non-separable contract taxes the low type's saving.** -/
theorem Ans_justified : nsC.Justified Ans := by
  refine ⟨Ans_admissible, fun A' hA' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (155 / 12)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [ns_value hT1, ns_value hT1] at hT
  have hUL : SUL vLq hq Ans = 155 / 12 := by norm_num [SUL, Ans, vLq, hq]
  have hUH : SUH vHq hq' Ans = 469 / 36 := by norm_num [SUH, Ans, vHq, hq']
  rw [hUL, hUH] at hT
  have hb := (ns_bound hA').1
  have hge : 155 / 12 ≤ SUL vLq hq A' := by
    by_contra hc; push Not at hc
    have := min_le_right (SUH vHq hq' A') (155 / 12)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hA'eq : A' = Ans := (ns_bound hA').2 (le_antisymm hb hge)
  subst hA'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **Separability is needed for (c).** In the non-separable contract every premise of
`Justified.saving_undistorted` holds except that the types value later consumption differently (the high type is
more patient), and the justified law `Ans` distorts the low type's saving (`bL = 0`, its undistorted level being
`1`): it taxes the low type's saving at the margin (`hq'(0) = 2 > 1`), which keeps the patient high type from
mimicking it. -/
theorem separability_needed :
    nsC.Justified Ans ∧ Ans.bL ≠ 1 ∧ (∀ b, b ≠ 1 → hq b - 1 * b < hq 1 - 1 * 1) ∧ hq 1 ≠ hq' 1 :=
  ⟨Ans_justified, by norm_num [Ans], hq_unique, by norm_num [hq, hq']⟩

/-! ### (d) Model: heirs who earn and inherit -/

/-- Welfare in the heirs model: being 0 has productivity squared `1` and inherits nothing, being 1 has `4` and
inherits `2`; law `(t, τ)`. -/
noncomputable def wHe (p : ℝ × ℝ) (_ : Fin 2) (b : B3) : ℝ :=
  if b = 0 then heir (wmean 1 1 1 4) (wmean 1 1 0 2) 1 0 p.1 p.2
  else if b = 1 then heir (wmean 1 1 1 4) (wmean 1 1 0 2) 4 2 p.1 p.2 else 0

/-- **The heirs contract**: every pair of rates in `[0, 1]` is feasible. -/
noncomputable abbrev heC : Contract world :=
  econU (ℝ × ℝ) {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} wHe

/-- **Premise HE holds in the heirs contract.** -/
theorem he_heirs : Heirs heC {0, 1} tyM 1 4 0 2 (fun t τ => (t, τ)) where
  wL_pos := by rw [wt_econU]; norm_num
  wH_pos := by rw [wt_econU]; norm_num
  inside := fun t τ s b hb => by
    rw [wt_econU, wt_econU]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wHe, tyM]
  outside := fun t τ t' τ' s b hb => by
    fin_cases b <;> simp_all [wHe]
  feasible := fun t τ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  x_nonneg := by norm_num
  x_le := by norm_num
  A_le := by norm_num

/-- The veil's value of a pair of rates in the heirs contract, from the horizon `1` on. -/
theorem he_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    heC.value T φ p = 2 * (φ (wHe p 0 0) + φ (wHe p 0 1) + φ 0) := by
  rw [econU_value hT]
  simp [Fin.sum_univ_three, wHe]
  ring

/-- The low heir's welfare is `1/2 + 3t/2 - 2t² + τ`: at most `57/32`, reached only at `(3/8, 1)`. -/
theorem he_bound {p : ℝ × ℝ} (h : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    wHe p 0 0 ≤ 57 / 32 ∧ (wHe p 0 0 = 57 / 32 → p = (3 / 8, 1)) := by
  obtain ⟨t, τ⟩ := p
  obtain ⟨-, -, -, h4⟩ := h
  have e : wHe (t, τ) 0 0 = 25 / 32 - 2 * (t - 3 / 8) ^ 2 + τ := by
    simp [wHe, heir, wmean]; ring
  rw [e]
  refine ⟨by nlinarith [sq_nonneg (t - 3 / 8)], fun heq => ?_⟩
  have hτ : τ = 1 := by nlinarith [sq_nonneg (t - 3 / 8)]
  have ht : (t - 3 / 8) ^ 2 = 0 := by nlinarith [sq_nonneg (t - 3 / 8)]
  have ht' : t = 3 / 8 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ht; linarith
  rw [hτ, ht']

/-- **A justified law exists in the heirs contract, and it taxes inheritances more than earnings:** inheritances at
`100%`, earnings at `3/8 < 1/2` (the maximin chooser's rate, `MarketFailures.tstar (5/2) 1 = 3/8`). -/
theorem he_justified : heC.Justified (3 / 8, 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, fun p' hp' hsup => ?_⟩
  obtain ⟨hpref, φ, hφ, hlt⟩ := hsup
  obtain ⟨T, hT, hT1⟩ := ((hpref.apply (fun z => min z (57 / 32)) (chooser_min _)).and
    (Filter.eventually_ge_atTop 1)).exists
  rw [he_value hT1, he_value hT1] at hT
  have hL : wHe (3 / 8, 1) 0 0 = 57 / 32 := by norm_num [wHe, heir, wmean]
  have hH : wHe (3 / 8, 1) 0 1 = 303 / 128 := by norm_num [wHe, heir, wmean]
  rw [hL, hH] at hT
  have hb := (he_bound hp').1
  have hge : 57 / 32 ≤ wHe p' 0 0 := by
    by_contra hc; push Not at hc
    have := min_le_right (wHe p' 0 1) (57 / 32)
    rw [min_eq_left hc.le] at hT
    norm_num at hT
    linarith
  have hp'eq : p' = (3 / 8, 1) := (he_bound hp').2 (le_antisymm hb hge)
  subst hp'eq
  obtain ⟨T', hT'⟩ := hlt.exists
  exact lt_irrefl _ hT'

/-- **The maximin earnings rate of the heirs model is `MarketFailures.tstar`.** -/
theorem he_tstar : MarketFailures.tstar (wmean 1 1 1 4) 1 = 3 / 8 := by
  norm_num [MarketFailures.tstar, wmean]

/-! ### (e) Models: the race to the bottom, and local land taxes -/

/-- The jurisdictions of the beings: beings 0 and 2 live in jurisdiction 0, being 1 in jurisdiction 1. -/
def homeM : B3 → Fin 2 := ![0, 1, 0]

/-- Welfare in the competition model (`a = 10`, `κ = 1`, `β = 1`, `ν = 2`): law `false` is the race (local rates,
`tNash = 1`), law `true` a uniform rate `9` set by a level reaching both jurisdictions. -/
noncomputable def wRace (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then Wj 10 1 1 2 (fun _ : Fin 2 => 9) (homeM b) else Wj 10 1 1 2 (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) (homeM b)

/-- The competition contract. -/
noncomputable abbrev raceC : Contract world := econU Bool Set.univ wRace

/-- In the competition model the race's rate is `1`. -/
theorem tNash_model : tNash (Fin 2) 1 1 2 = 1 := by norm_num [tNash, mfrac]

/-- **The premises of (e) are consistent, and the race is rejected.** In the competition model the local rate
`tNash = 1` is the uniform equilibrium of local choices, and the race law is not justified. -/
theorem race_model :
    (∀ i x, Wj 10 1 1 2 (Function.update (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) i x) i ≤
      Wj 10 1 1 2 (fun _ : Fin 2 => tNash (Fin 2) 1 1 2) i) ∧ ¬ raceC.Justified false :=
  ⟨(symmetric_nash (by norm_num) (by norm_num) (by simp)).1,
    race_not_justified (home := homeM) (tC := 9) (lco := true) (fun s b => rfl) (fun s b => rfl)
      (Set.mem_univ _) one_pos (by norm_num) (by rw [tNash_model]; norm_num) (0 : Fin 2) (0 : B3)⟩

/-- Welfare in the land model: jurisdiction `true` (being 1) values public funds at `2`, jurisdiction `false`
(beings 0, 2) at `1/2`; land rent `1` in each. Law `true`: local rates (`1` and `0`); law `false`: a uniform `1/2`. -/
noncomputable def wLand (l : Bool) (_ : Fin 2) (b : B3) : ℝ :=
  if l then (if decide (b = 1) then landW 2 1 1 else landW (1 / 2) 1 0)
  else (if decide (b = 1) then landW 2 1 (1 / 2) else landW (1 / 2) 1 (1 / 2))

/-- **A uniform land tax is rejected in the land model** (`uniform_land_not_justified`). -/
theorem land_model : ¬ (econU Bool Set.univ wLand).Justified false :=
  uniform_land_not_justified (home := fun b => decide (b = 1)) (fun s b => rfl) (fun s b => rfl)
    (Set.mem_univ true) (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (0 : Fin 2)
    (1 : B3) (0 : B3) (by decide) (by decide)

end Models

end Lex.Tax
