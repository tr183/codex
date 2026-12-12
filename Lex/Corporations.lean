/-
Lex.Corporations: legal entities and corporations, the civil-law chapter.

The starting point: legal entities are not beings and hold no position behind the veil; their standing derives from
the beings behind them (core W2, `World.members`). Premises used: the veil (`Contract.Justified`), G (bad actors, an
equal chance for every actor, not identifiable ex ante), I (self-interest, I1 and I2), and core power per domain (P3:
holders under common control count as one). Imports only `Lex.Axioms`. Results from `Lex.Torts` are
restated, not imported.

**Derived** (for every chooser unless said):
* (a) **Why entities exist.**
  - Pooling is insurance among investors: behind the veil every chooser prefers the law that lets investors pool their
    projects in an entity (`Pool.prefers`), strictly when their luck differs (`Pool.superior`, `Pool.not_justified`;
    a cautious chooser strictly). Investors who know who they are all gain when the projects are alike in risk
    (`pool_every_investor`, `pool_every_investor_of_equiv`). With idiosyncratic risks, pooling turns projects that a
    cautious being refuses alone into a sure gain (`pooling_lets_risky_go`).
  - Limited liability raises every investor's prospect state by state (`ll_dominates`) and lets more projects go ahead
    (`ll_participation`), but only by shifting the shortfall onto the entity's creditors (`max_eq_add_shortfall`);
    unpriced, it can make a bad project go ahead (`ll_example`).
  - Toward voluntary creditors who price the shortfall and diversify (premise V), limited liability is fair insurance of
    the investors' worst outcomes (`cut_le`, `priced_every_chooser`): the veil prefers it to unlimited liability
    (`Priced.prefers`), strictly when the entity can fail beyond its capital (`Priced.superior`, `Priced.not_justified`),
    and at the fair price only projects with a nonnegative social mean go ahead (`priced_only_good`, strictly
    increasing choosers). So the veil prefers allowing limited-liability entities when investors' luck differs, the
    entity can fail beyond its capital, its voluntary creditors can price and spread that risk, and its torts are
    covered (b).
* (b) **The cost of limited liability, and the corrections.** A judgment-proof entity is under-deterred
  (`judgmentProof_more_risk`), also by asset partitioning (`assetless_subsidiary`); minimum capital or mandatory
  insurance rated on care restores efficient care (`minimumCapital_iff`, `mandatoryInsurance_iff`). The veil rejects
  the shield against tort victims beyond the entity's assets and insurance (`tortShield_not_justified`; premise R;
  the utilitarian strictly). Together: `limited_liability_rule`. **Piercing:** when piercing a bad controller's vehicle
  deters (premise D), it is better for every being (`Vehicle.paretoBetter`, `Vehicle.superior`; strictness from G2);
  I1 derives the deterrence and the escape (`selfish_refrains`, `selfish_uses`, `shield_escape_pierce_deters`). If it
  deters only in some states, the utilitarian still prefers it (`PartialVehicle.util_prefers`, utilitarian only);
  where it does not deter it is a transfer from a bad controller, whose welfare counts, which every concave chooser
  weakly disfavours (`transfer_not_favoured`): piercing is justified by deterrence, not as retribution.
* (c) **Entities have no standing of their own.** A right for an entity that leaves every being no better off and some
  worse is rejected whatever it does for the entity (`entityRight_rejected`), as is one that every chooser finds worse
  for the beings it affects (`entityRight_rejected_group`); a right that serves beings is required
  (`entityRight_instrument`); and laws equal for every being are judged alike, however they treat entities
  (`entity_interest_irrelevant`).
* (d) **Governance.** Owners rank actions by the residual, so they are unanimous (`owner_ranks_by_residual`), and with
  the other claims fixed by contract owners' control maximizes the entity's total value (`owner_control_efficient`).
  Fiduciary duties enforced by courts, with disclosure, deter a self-interested manager's diversion exactly when the
  expected sanction covers the gain (`divert_deterred_iff`); without them it diverts all it can
  (`no_governance_diverts`); a bad manager needs more (`bad_manager_threshold`). Behind the veil, governance that costs
  less than the agency cost it removes is better for every being (`Agency.superior`; premise M). **Concentration:** a
  cap on each controller caps every holder (`cap_of_ctrlCap`), a cap on each holder alone is evaded by splitting
  (`split_evades`), and when harm runs through power in bad hands (premise B), only controllers' aggregates matter to
  the veil (`badPower_eq`, `BadHands.welfare_eq`, `BadHands.commonControl_justified_iff`).
* (e) **AI-run entities.** No rule above mentions the controller's kind; by G2 the victims of an AI-controlled vehicle
  can expect what those of a human-controlled one can (`kind_irrelevant`). A lineage whose copies act under one control
  (premise L) is one controller: only lineage aggregates matter (`lineage_justified_iff`). An AI-run entity without
  assets is judgment-proof and falls under (b) (`assetless_subsidiary`).

**Premises introduced** (structures over a `Contract`): P `Pool`; V `Priced`; R `Reciprocal` with `Insured` (restated
from `Lex.Torts`); D `Vehicle`; D' `PartialVehicle`; M `Agency`; B `BadHands`; L `LineageControl`. Each holds in a model
of every axiom of `Lex.Axioms`, non-vacuously (`Models.pool_consistent`, `priced_consistent`, `tort_consistent`,
`vehicle_consistent`, `agency_consistent`; B and L trivially, `badHands_lineage_consistent`). Shown needed: projects
alike for unanimity among investors (`pool_needs_alike`), diversified creditors for V's every-chooser result
(`undiversified_creditor_worse`), deterrence for D (`transfer_not_favoured`).

**Not derivable, and the suggested priority rules.**
1. Piercing where it does not deter: the veil does not require it for every chooser (only the utilitarian prefers
   it). Suggested: a tie-break below the veil at the cascade's equal-rights step, "the entity form does not change the
   liability for the same conduct": an actor answers for what it does through an entity as it would for doing it
   directly. Reason: it keeps the law general in conduct, and the veil never rejects it where it deters.
2. Mandatory insurance against minimum capital: they give the same outcome in the model, so the veil does not choose.
   Suggested: the freedom step, by leaving the choice to the entity (either suffices).
3. How owners decide when they want more than the residual: not derived (unanimity holds for pure residual
   claimants); left to the residual majority step. The level of each domain's cap is `Lex.Concentration`'s; here only
   that it binds controllers' and lineages' aggregates.

**Moved to the core.** The lotteries (`lot`, `cut_le`, `share_le`, ...), the group bridge (`gsum`,
`prefers_of_gsum`, `superior_of_gsum`, `superior_of_expect'`, `gsum_equal`; the module's `value_sub_eq` is the core's
`value_sub_eq_gsum`), `not_justified_of_superior`, and the controllers' aggregates (`ctrlPower`, `power_le_ctrlPower`,
`cap_of_ctrlCap`) moved to the core unchanged; the module's copies were deleted. The core's control map (`Control`)
came from here; `BadHands.control_justified_iff` and `LineageControl.same_bad` tie premises B and L to it (copies of one
lineage, or beings with one controller, are bad together, which is why the core's `CheckedC` counts them as one).
-/
import Lex.Axioms

open Finset Filter

namespace Lex.Corporations

open Contract (lot lot_mono lot_id_lt cut_le cut_lt_min jensen_pool share_le share_lt_min exists_lt_avg lot_comp_equiv
  gsum expect_eq_lot value_sub_eq_gsum prefers_of_gsum superior_of_gsum superior_of_expect' gsum_equal
  not_justified_of_superior ctrlPower power_le_ctrlPower cap_of_ctrlCap)

/-! ## 1. Lotteries over states

A prospect gives an outcome `X s` in each state `s` of a finite set `S`, with weight `π s ≥ 0`. `lot S π φ X` is what it
is worth to the chooser `φ`. The core's `Contract.expect C φ l b` is `lot C.states C.prob φ (C.welfare l · b)`.

This section moved to the core unchanged, and the module's copies were deleted. It uses
the core's `Contract.lot`, `lot_mono`, `lot_id_lt`, `cut_le` (insuring the tail at a fair price, every chooser),
`cut_lt_min`, `jensen_pool`, `share_le` (sharing, every chooser), `share_lt_min`, `exists_lt_avg` and
`lot_comp_equiv`. -/

/-! ## 2. The bridge to the veil

`gsum C G φ l` is what a finite group `G` of beings can expect under `l`, chance-weighted. If two laws treat every being
outside `G` alike, the veil ranks them as the group sums do.

The bridge moved to the core unchanged, and the module's copies were deleted. It uses the
core's `Contract.gsum`, `expect_eq_lot`, `value_sub_eq_gsum` (the module's `value_sub_eq`, renamed in the core),
`prefers_of_gsum`, `superior_of_gsum`, `superior_of_expect'`, `gsum_equal` and `not_justified_of_superior`. -/

section Bridge

variable {W : World} {C : Contract W}

/-- The weights of the states are not negative. -/
theorem prob_nonneg' : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le

end Bridge

/-! ## 3. (a) Why entities exist: pooling, and limited liability

**Pooling.** Investors alike in wealth each could run a risky project alone; an entity lets them pool the projects and
share the result. Pooling is insurance among the investors: every chooser prefers it (Jensen), every investor when the
projects are alike in risk, and when the projects' risks are their own (idiosyncratic), pooling turns projects that a
cautious being would never run alone into a sure gain.

**Limited liability.** An investor in an entity whose debts can exceed its assets is exposed, under unlimited
liability, to the whole shortfall; under limited liability it loses at most its stake `c`. Limited liability raises
every investor's prospect state by state, but only by shifting the shortfall onto the entity's creditors
(`max_eq_add_shortfall`). Creditors who can price it (voluntary creditors) charge the expected shortfall `k`; with that
price, the investors' mean is the project's social mean, and every chooser still prefers limited liability: it is fair
insurance of the investors' worst outcomes (`cut_le`). -/

section WhyEntities

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

/-- **Pooling raises every investor's value when the projects are alike in risk (every chooser).** Investor `j0` would
have `x j0` running its project alone; every project is worth the same to the chooser `φ` (as when the projects are
identically distributed, `pool_every_investor_of_equiv`). Then `φ` values the pooled share (the average of the
outcomes) at least as much as running the project alone. -/
theorem pool_every_investor {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {x : ι → σ → ℝ} {j0 : ι} (hj0 : j0 ∈ J) (hid : ∀ j ∈ J, lot S π φ (x j) = lot S π φ (x j0)) :
    lot S π φ (x j0) ≤ lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) := by
  have hn : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 ⟨j0, hj0⟩
  have h := share_le hπ hφ (J := J) (x := x) (y := fun s => (∑ j ∈ J, x j s) / J.card) (fun s _ => le_rfl)
  rw [Finset.sum_congr rfl hid, Finset.sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h hn

/-- **Pooling identically distributed projects raises every investor's value, for every chooser.** If each project's
outcome is investor `j0`'s relabelled by a bijection of the states that keeps their weights, every chooser values the
pooled share at least as much as `j0`'s project alone. -/
theorem pool_every_investor_of_equiv {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {x : ι → σ → ℝ}
    {j0 : ι} (hj0 : j0 ∈ J)
    (hid : ∀ j ∈ J, ∃ e : σ ≃ σ, (∀ s, s ∈ S ↔ e s ∈ S) ∧ (∀ s, π (e s) = π s) ∧ x j = x j0 ∘ e)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    lot S π φ (x j0) ≤ lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) := by
  refine pool_every_investor hπ hφ hj0 fun j hj => ?_
  obtain ⟨e, hS, hπe, hx⟩ := hid j hj
  rw [hx]
  exact lot_comp_equiv e hS hπe φ (x j0)

/-- **Full diversification makes the pooled share sure.** If the projects' losses are their own, so that the average
outcome is the same `m` in every state, the pooled share is worth `(∑ π) φ m` to every chooser: it carries no risk. -/
theorem diversified_sure {ι : Type*} {J : Finset ι} {x : ι → σ → ℝ} {m : ℝ}
    (hd : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card = m) (φ : ℝ → ℝ) :
    lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) = (∑ s ∈ S, π s) * φ m := by
  unfold lot
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs => by
    show π s * φ ((∑ j ∈ J, x j s) / J.card) = π s * φ m
    rw [hd s hs]

/-- **(a) Pooling lets projects too risky for one being go ahead (every chooser; the refusal alone holds for a cautious
chooser).** Investors with wealth `w` could each run a project alone, with outcome `w + X j s`. Each project loses in
some state of positive weight, but the losses are idiosyncratic: the average return is `m ≥ 0` in every state. Then
1. the cautious chooser `min (·, w)` refuses every project alone (it prefers keeping `w`);
2. every chooser values the pooled share at least as much as keeping `w`, and every strictly increasing chooser
   strictly, when `m > 0` and the states have positive weight. -/
theorem pooling_lets_risky_go {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {X : ι → σ → ℝ} {w m : ℝ}
    (hrisky : ∀ j ∈ J, ∃ s ∈ S, 0 < π s ∧ X j s < 0)
    (hd : ∀ s ∈ S, (∑ j ∈ J, (w + X j s)) / J.card = w + m) :
    (∀ j ∈ J, lot S π (fun z => min z w) (fun s => w + X j s) < lot S π (fun z => min z w) (fun _ => w)) ∧
    (0 ≤ m → ∀ φ, Chooser φ →
      lot S π φ (fun _ => w) ≤ lot S π φ (fun s => (∑ j ∈ J, (w + X j s)) / J.card)) ∧
    (0 < m → 0 < ∑ s ∈ S, π s → ∀ φ, StrictMono φ →
      lot S π φ (fun _ => w) < lot S π φ (fun s => (∑ j ∈ J, (w + X j s)) / J.card)) := by
  have hconst : ∀ φ : ℝ → ℝ, lot S π φ (fun _ => w) = (∑ s ∈ S, π s) * φ w := fun φ => by
    unfold lot; rw [Finset.sum_mul]
  have hpool := diversified_sure (π := π) (J := J) (x := fun j s => w + X j s) hd
  refine ⟨fun j hj => ?_, fun hm φ hφ => ?_, fun hm hS φ hφ => ?_⟩
  · obtain ⟨s, hs, hπs, hX⟩ := hrisky j hj
    exact cut_lt_min hπ (fun _ _ => le_rfl) ⟨s, hs, hπs, by linarith⟩
  · rw [hconst, hpool]
    exact mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (Finset.sum_nonneg hπ)
  · rw [hconst, hpool]
    exact mul_lt_mul_of_pos_left (hφ (by linarith)) hS

/-- **The shortfall** an entity's creditors bear under limited liability: an investor whose stake is `c` and whose
share of the entity's net result is `r` would owe `-c - r` beyond its stake when that is positive. -/
def shortfall (c r : ℝ) : ℝ := max (-c - r) 0

/-- The shortfall is never negative. -/
theorem shortfall_nonneg (c r : ℝ) : 0 ≤ shortfall c r := le_max_right _ _

/-- **(b) Limited liability is a transfer of the shortfall.** An investor's outcome under limited liability,
`max r (-c)`, is its outcome under unlimited liability, `r`, plus the shortfall that the creditors then bear, state by
state. -/
theorem max_eq_add_shortfall (r c : ℝ) : max r (-c) = r + shortfall c r := by
  unfold shortfall
  rcases le_total r (-c) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **(a) Limited liability raises every investor's prospect (every increasing chooser).** An investor with wealth `w`
gets `w + r s` under unlimited liability and `w + max (r s) (-c)` under limited liability, which is at least as much in
every state. -/
theorem ll_dominates (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) (w c : ℝ) (r : σ → ℝ) :
    lot S π φ (fun s => w + r s) ≤ lot S π φ (fun s => w + max (r s) (-c)) :=
  lot_mono hπ hφ fun s _ => by linarith [le_max_left (r s) (-c)]

/-- **(a) Limited liability lets more projects go ahead.** Every increasing chooser that would invest under unlimited
liability (values the investment at least as much as keeping `w`) invests under limited liability. -/
theorem ll_participation (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) {w c : ℝ} {r : σ → ℝ}
    (h : lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + r s)) :
    lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + max (r s) (-c)) :=
  h.trans (ll_dominates hπ hφ w c r)

/-- The venture of the worked example: per investor, a result of `3` if it succeeds and `-10` (debts beyond its
assets) if it fails, each with chance `1/2`. -/
def exR : Bool → ℝ := fun s => if s then 3 else -10

/-- **(b) Unpriced limited liability can make a bad project go ahead; a fair price restores the right choice.** In the
worked example (stake `c = 1`) the project loses `3.5` per investor on average, so it should not go ahead:
1. a utilitarian investor declines it under unlimited liability (mean `-3.5`);
2. it accepts it under unpriced limited liability (mean `+1`): the creditors bear a shortfall of `9` when it fails;
3. if the creditors charge the fair price of that shortfall, `k = 4.5`, the investor's mean is `-3.5` again, and it
   declines. -/
theorem ll_example :
    lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + exR s) < 0 ∧
    0 < lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + max (exR s) (-1)) ∧
    lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + max (exR s) (-1) - 9 / 2) < 0 ∧
    (9 / 2 : ℝ) * ∑ _s : Bool, (1 : ℝ) / 2 = ∑ s : Bool, (1 : ℝ) / 2 * shortfall 1 (exR s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [lot, exR, shortfall, Fintype.sum_bool]

/-- **The fair price keeps the mean.** If the creditors charge `k`, the expected shortfall (`k ∑ π = ∑ π · shortfall`),
the investor's mean outcome under limited liability at that price equals its mean under unlimited liability: the
project's mean per investor. -/
theorem priced_mean {w c k : ℝ} {r : σ → ℝ}
    (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s)) :
    ∑ s ∈ S, π s * (w + max (r s) (-c) - k) = ∑ s ∈ S, π s * (w + r s) := by
  have e : ∀ s, π s * (w + max (r s) (-c) - k) = π s * (w + r s) + π s * shortfall c (r s) - k * π s :=
    fun s => by rw [max_eq_add_shortfall]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hk]
  ring

/-- **(a, b) Limited liability toward creditors who price it is preferred by every chooser.** Under unlimited liability
the investor gets `w + r s`; under limited liability, with creditors charging the fair price `k ≥ 0` of the shortfall,
it gets `w + max (r s) (-c) - k`. That is fair insurance of its worst outcomes (`cut_le`), which every increasing
concave chooser weakly prefers. -/
theorem priced_every_chooser (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ) {w c k : ℝ} (hk0 : 0 ≤ k)
    {r : σ → ℝ} (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s)) :
    lot S π φ (fun s => w + r s) ≤ lot S π φ (fun s => w + max (r s) (-c) - k) := by
  refine cut_le hπ hφ (t := w - c - k) (fun s _ => by linarith [le_max_right (r s) (-c)])
    (fun s _ hlt => ?_) (priced_mean hk).ge
  rcases le_total (r s) (-c) with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h] at hlt ⊢; linarith

/-- **The preference is strict for a cautious chooser** when the shortfall exceeds its price in some state of positive
weight: the chooser `min (·, w - c - k)` strictly prefers limited liability at the fair price. -/
theorem priced_strict (hπ : ∀ s ∈ S, 0 ≤ π s) {w c k : ℝ} (hk0 : 0 ≤ k) {r : σ → ℝ}
    (hs : ∃ s ∈ S, 0 < π s ∧ k < shortfall c (r s)) :
    lot S π (fun z => min z (w - c - k)) (fun s => w + r s) <
      lot S π (fun z => min z (w - c - k)) (fun s => w + max (r s) (-c) - k) := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  refine cut_lt_min hπ (fun s _ => by linarith [le_max_right (r s) (-c)]) ⟨s0, hs0, hπ0, ?_⟩
  have hpos : 0 < shortfall c (r s0) := lt_of_le_of_lt hk0 hlt
  have e : shortfall c (r s0) = -c - r s0 := by
    unfold shortfall at hpos ⊢
    rcases le_total (-c - r s0) 0 with h | h
    · rw [max_eq_right h] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact max_eq_left h
  linarith

/-- **Jensen over the states.** A prospect is worth at most its mean, held for sure, to every chooser. -/
theorem jensen_lot (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (X : σ → ℝ) : lot S π φ X ≤ (∑ s ∈ S, π s) * φ ((∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) := by
  have h := cut_le hπ hφ (Y := X) (Z := fun _ => (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s)
    (t := (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) (fun _ _ => le_rfl) (fun _ _ _ => rfl) (le_of_eq (by
      have hS2 := hS.ne'
      rw [← Finset.sum_mul]
      field_simp))
  refine h.trans (le_of_eq ?_)
  unfold lot
  rw [Finset.sum_mul]

/-- **(a) At the fair price, only good projects go ahead (every strictly increasing chooser).** An investor with a
strictly increasing concave valuation that invests under limited liability at the fair price (values it at least as
much as keeping `w`) invests only in projects whose mean result per investor is not negative: the project's social
mean, since the price returns the shortfall to the investors. With `ll_example`, unpriced limited liability lacks
this. -/
theorem priced_only_good (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hφs : StrictMono φ) {w c k : ℝ} {r : σ → ℝ} (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s))
    (hinv : lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + max (r s) (-c) - k)) :
    0 ≤ ∑ s ∈ S, π s * r s := by
  have h1 := jensen_lot hπ hS hφ (fun s => w + max (r s) (-c) - k)
  have hconst : lot S π φ (fun _ => w) = (∑ s ∈ S, π s) * φ w := by unfold lot; rw [Finset.sum_mul]
  rw [hconst] at hinv
  rw [priced_mean hk] at h1
  have h2 := le_of_mul_le_mul_left (hinv.trans h1) hS
  have h3 := hφs.le_iff_le.1 h2
  rw [le_div_iff₀ hS] at h3
  have e : ∑ s ∈ S, π s * (w + r s) = w * ∑ s ∈ S, π s + ∑ s ∈ S, π s * r s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  linarith

end WhyEntities

/-! ### (a) behind the veil -/

section WhyEntitiesVeil

variable {W : World} {C : Contract W}

/-- **Premise P (pooling).** A group `G` of investors with equal chances behind the veil: under `lA` (no entities)
each runs its own project and has `x b s`; under `lP` (entities allowed) they pool and each has the average
`(∑ x c s) / |G|`. No other being is affected. (Investors alike in wealth: `x b s` is that wealth plus `b`'s project's
result.) -/
structure Pool (C : Contract W) (G : Finset W.Being) (lA lP : C.Law) (x : W.Being → C.State → ℝ) : Prop where
  equal : ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b'
  alone : ∀ s, ∀ b ∈ G, C.welfare lA s b = x b s
  pooled : ∀ s, ∀ b ∈ G, C.welfare lP s b = (∑ c ∈ G, x c s) / G.card
  others : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lA s b

variable {G : Finset W.Being} {lA lP : C.Law} {x : W.Being → C.State → ℝ}

/-- Under premise P the investors' expectations without entities are the worth of their own projects. -/
theorem Pool.sum_alone (hP : Pool C G lA lP x) (φ : ℝ → ℝ) :
    ∑ b ∈ G, C.expect φ lA b = ∑ b ∈ G, lot C.states C.prob φ (x b) :=
  Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hP.alone s b hb]

/-- Under premise P the investors' expectations with pooling are `|G|` times the worth of the pooled share. -/
theorem Pool.sum_pooled (hP : Pool C G lA lP x) (φ : ℝ → ℝ) :
    ∑ b ∈ G, C.expect φ lP b = G.card * lot C.states C.prob φ (fun s => (∑ c ∈ G, x c s) / G.card) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hP.pooled s b hb]

/-- **(a) Behind the veil, pooling is preferred by every chooser.** Under premise P every chooser weakly prefers the law
that allows investors to pool their projects in an entity: behind the veil one does not know which investor one will
be, and pooling insures each against the others' luck. -/
theorem Pool.prefers (hP : Pool C G lA lP x) : C.Prefers lP lA := by
  refine prefers_of_gsum G (fun s b hb => (hP.others s b hb).symm) fun φ hφ => ?_
  rcases G.eq_empty_or_nonempty with he | ⟨b0, hb0⟩
  · simp [gsum, he]
  have hc : ∀ b ∈ G, C.chance b = C.chance b0 := fun b hb => hP.equal b hb b0 hb0
  rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
  exact mul_le_mul_of_nonneg_left (share_le prob_nonneg' hφ fun s _ => le_rfl) (C.chance_pos b0).le

/-- **(a) Pooling is superior when the investors' luck differs.** If in some state two investors' projects do
differently, the law allowing pooling is superior (every chooser weakly, a cautious chooser strictly), so the law
without entities is not justified when the pooling law is feasible. -/
theorem Pool.superior (hP : Pool C G lA lP x) {s0 : C.State} {b1 b2 : W.Being} (hb1 : b1 ∈ G) (hb2 : b2 ∈ G)
    (hne : x b1 s0 ≠ x b2 s0) : C.Superior lP lA := by
  obtain ⟨j, hj, hlt⟩ := exists_lt_avg (x := fun b => x b s0) hb1 hb2 hne
  have hc : ∀ b ∈ G, C.chance b = C.chance b1 := fun b hb => hP.equal b hb b1 hb1
  refine superior_of_gsum G (fun s b hb => (hP.others s b hb).symm) (fun φ hφ => ?_) (chooser_min ((∑ c ∈ G, x c s0) / G.card)) ?_
  · rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
    exact mul_le_mul_of_nonneg_left (share_le prob_nonneg' hφ fun s _ => le_rfl) (C.chance_pos b1).le
  · rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
    exact mul_lt_mul_of_pos_left (share_lt_min prob_nonneg' (fun s _ => le_rfl) (C.mem_states s0)
      (C.prob_pos s0) hj hlt) (C.chance_pos b1)

/-- **(a) The law without entities is rejected** when pooling is feasible and the investors' luck differs. -/
theorem Pool.not_justified (hP : Pool C G lA lP x) (hf : lP ∈ C.feasible) {s0 : C.State} {b1 b2 : W.Being}
    (hb1 : b1 ∈ G) (hb2 : b2 ∈ G) (hne : x b1 s0 ≠ x b2 s0) : ¬ C.Justified lA :=
  not_justified_of_superior hf (hP.superior hb1 hb2 hne)

/-- **Premise V (voluntary creditors price the risk, and diversify).** A group `I` of investors in an entity, each with
wealth `w`, stake `c` and share `r s` of its net result in the state `s`. Under `lU` (unlimited liability) each gets
`w + r s`; under `lL` (limited liability toward the entity's voluntary creditors) each gets `w + max (r s) (-c) - k`,
where `k ≥ 0` is the fair price of the shortfall, which the creditors charge in advance. Every other being is as under
`lU`: in particular the creditors, whose loans are spread over many entities, so that the price they charge equals the
shortfall their portfolio bears in every state. -/
structure Priced (C : Contract W) (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ) : Prop where
  price_nonneg : 0 ≤ k
  fair : k * ∑ s ∈ C.states, C.prob s = ∑ s ∈ C.states, C.prob s * shortfall c (r s)
  unlimited : ∀ s, ∀ b ∈ I, C.welfare lU s b = w + r s
  limited : ∀ s, ∀ b ∈ I, C.welfare lL s b = w + max (r s) (-c) - k
  others : ∀ s b, b ∉ I → C.welfare lL s b = C.welfare lU s b

variable {I : Finset W.Being} {lU lL : C.Law} {w c k : ℝ} {r : C.State → ℝ}

/-- Under premise V every chooser finds every being no worse off under limited liability at the fair price. -/
theorem Priced.expect_le (hV : Priced C I lU lL w c k r) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ lU b ≤ C.expect φ lL b := by
  by_cases hb : b ∈ I
  · rw [expect_eq_lot, expect_eq_lot]
    have e1 : (fun s => C.welfare lU s b) = fun s => w + r s := funext fun s => hV.unlimited s b hb
    have e2 : (fun s => C.welfare lL s b) = fun s => w + max (r s) (-c) - k := funext fun s => hV.limited s b hb
    rw [e1, e2]
    exact priced_every_chooser prob_nonneg' hφ hV.price_nonneg hV.fair
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hV.others s b hb])

/-- **(a, b) Behind the veil, limited liability toward voluntary creditors is preferred by every chooser** to unlimited
liability, under premise V. -/
theorem Priced.prefers (hV : Priced C I lU lL w c k r) : C.Prefers lL lU :=
  Contract.prefers_of_expect fun _ hφ b => hV.expect_le hφ b

/-- **(a, b) Limited liability toward voluntary creditors is superior to unlimited liability** when, in some state, an
investor's shortfall would exceed its price (the entity can fail beyond its capital): every chooser weakly prefers it
and a cautious chooser strictly. So unlimited liability is not justified when limited liability is feasible. -/
theorem Priced.superior (hV : Priced C I lU lL w c k r) {b0 : W.Being} (hb0 : b0 ∈ I) {s0 : C.State}
    (hs0 : k < shortfall c (r s0)) : C.Superior lL lU := by
  refine superior_of_expect' (fun _ hφ b => hV.expect_le hφ b) (chooser_min (w - c - k)) (b0 := b0) ?_
  rw [expect_eq_lot, expect_eq_lot]
  have e1 : (fun s => C.welfare lU s b0) = fun s => w + r s := funext fun s => hV.unlimited s b0 hb0
  have e2 : (fun s => C.welfare lL s b0) = fun s => w + max (r s) (-c) - k :=
    funext fun s => hV.limited s b0 hb0
  rw [e1, e2]
  exact priced_strict prob_nonneg' hV.price_nonneg ⟨s0, C.mem_states s0, C.prob_pos s0, hs0⟩

/-- **(a, b) Unlimited liability is not justified** when limited liability toward voluntary creditors is feasible and
the entity can fail beyond its capital. -/
theorem Priced.not_justified (hV : Priced C I lU lL w c k r) (hf : lL ∈ C.feasible) {b0 : W.Being}
    (hb0 : b0 ∈ I) {s0 : C.State} (hs0 : k < shortfall c (r s0)) : ¬ C.Justified lU :=
  not_justified_of_superior hf (hV.superior hb0 hs0)

end WhyEntitiesVeil

/-! ## 4. (b) The cost of limited liability, and its corrections

Limited liability shifts the shortfall to the entity's creditors (`max_eq_add_shortfall`). Voluntary creditors can
price it (premise V, section 3). Involuntary creditors, the victims of the entity's torts, cannot: and an entity whose
assets are below the harm it can do is judgment-proof, so its owners take too little care (restated from `Lex.Torts`,
not imported). The corrections: mandatory insurance, or minimum capital, for harmful activities; and piercing the veil
when the entity is a bad controller's vehicle. -/

section JudgmentProof

variable {X : Type*}

/-- **The social cost of care `x`**: the cost of care `c x` plus the expected harm, the chance of an accident `q x`
times the harm `h` (restated from `Lex.Torts`). -/
def socialCost (c q : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + q x * h

/-- **Efficient care** minimizes the social cost. -/
def EfficientCare (c q : X → ℝ) (h : ℝ) (x : X) : Prop := Minimizes (socialCost c q h) x

/-- **What the owners of an entity bear** for care `x` when their liability is limited to the entity's assets `A`: the
cost of care and, in an accident, `min h A`. -/
def cappedCost (c q : X → ℝ) (h A : ℝ) (x : X) : ℝ := c x + q x * min h A

/-- **(b) A judgment-proof entity is under-deterred** (restated from `Lex.Torts`). If the entity's assets are below
the harm (`A < h`), the care its owners choose leaves at least the chance of an accident that efficient care leaves. -/
theorem judgmentProof_more_risk {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Minimizes (cappedCost c q h A) xA) (hs : EfficientCare c q h xs) : q xs ≤ q xA := by
  have h1 := hxA xs
  have h2 := hs xA
  unfold cappedCost at h1
  unfold socialCost at h2
  rw [min_eq_right hA.le] at h1
  nlinarith

/-- **(b) Minimum capital restores deterrence.** If the entity's assets cover the harm (`h ≤ A`), its owners bear the
social cost and choose efficient care. -/
theorem minimumCapital_iff {c q : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Minimizes (cappedCost c q h A) x ↔ EfficientCare c q h x := by
  simp only [EfficientCare, Minimizes, cappedCost, socialCost, min_eq_left hA]

/-- **(b) Mandatory insurance restores deterrence whatever the assets.** If the entity must hold cover for the full harm
at a premium rated on its care (`q x * h`), its owners bear `c x + q x h` and choose efficient care; the victims are
paid in full. -/
theorem mandatoryInsurance_iff {c q : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + q y * h) x ↔ EfficientCare c q h x := Iff.rfl

/-- **(b) Asset partitioning.** Owners who put a harmful activity into a subsidiary without assets bear only the cost
of care: they choose care as if there were no liability at all. (Equally, an entity run by an AI without assets.) -/
theorem assetless_subsidiary {c q : X → ℝ} {h : ℝ} (h0 : 0 ≤ h) : cappedCost c q h 0 = c := by
  funext x
  simp only [cappedCost, min_eq_right h0, mul_zero, add_zero]

/-- Efficient care costs society no more than any other care. -/
theorem socialCost_le_of_efficient {c q : X → ℝ} {h : ℝ} {xs : X} (hs : EfficientCare c q h xs) (x : X) :
    socialCost c q h xs ≤ socialCost c q h x := hs x

/-- The cost of care in the worked case: care (`true`) costs `1`, no care nothing. -/
def exCare : Bool → ℝ := fun x => if x then 1 else 0

/-- The chance of an accident in the worked case: `1/2` without care, `0` with care. -/
noncomputable def exProb : Bool → ℝ := fun x => if x then 0 else 1 / 2

/-- **(b) A worked case** (restated from `Lex.Torts`). Care costs `1` and prevents a harm of `10` that otherwise happens
with chance `1/2`. Care is efficient (social cost `1` against `5`). An entity with capital `1` takes no care, which is
not efficient; with capital of at least `10` it takes care. -/
theorem judgmentProof_example :
    EfficientCare exCare exProb 10 true ∧ ¬ EfficientCare exCare exProb 10 false ∧
      Minimizes (cappedCost exCare exProb 10 1) false ∧
      Minimizes (cappedCost exCare exProb 10 10) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, exCare, exProb]
  · have := he true
    norm_num [socialCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]
  · cases y <;> norm_num [cappedCost, exCare, exProb]

end JudgmentProof

section TortsVeil

variable {W : World} {C : Contract W}

/-- **Premise R (reciprocal exposure)**, restated from `Lex.Torts`. Under `l`, every being of the group `G` can expect,
on average over the states, its `base` less the per-being cost `K`: behind the veil it may be an owner of a harmful
entity or one of its victims, and on average bears the social cost of the care taken. -/
structure Reciprocal (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (K : ℝ) : Prop where
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (base b - K)

/-- **Insured, for a law and a group**: every being of `G` gets, in every state, its `base` less the per-being cost
`K`. Owners pay for care and a premium; victims are paid in full. -/
structure Insured (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (K : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare l s b = base b - K

variable {G : Finset W.Being} {l l' : C.Law} {base : W.Being → ℝ} {K K' : ℝ}

/-- Under premise R for `l` and insurance under `l'` at a cost no higher, every chooser finds every being no worse off
under `l'`: Jensen over the states, then monotonicity. -/
theorem insured_expect_le (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' ≤ K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ l b ≤ C.expect φ l' b := by
  by_cases hb : b ∈ G
  · rw [expect_eq_lot, expect_eq_lot]
    have e2 : (fun s => C.welfare l' s b) = fun _ => base b - K' := funext fun s => hI.sure s b hb
    rw [e2]
    refine cut_le prob_nonneg' hφ (t := base b - K') (fun _ _ => le_rfl) (fun _ _ _ => rfl) ?_
    show ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * (base b - K')
    rw [hR.mean b hb]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith) (C.prob_pos s).le
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])

/-- **Insurance behind the veil (every chooser).** Under premise R for `l`, a law `l'` that gives every being of `G` its
base less a per-being cost `K' ≤ K` for sure, and leaves every other being as it was, is weakly preferred by every
chooser. -/
theorem insured_prefers (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' ≤ K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l :=
  Contract.prefers_of_expect fun _ hφ b => insured_expect_le hR hI hK hout hφ b

/-- **Insurance that saves cost is superior** (every chooser weakly, the utilitarian strictly). -/
theorem insured_superior (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' < K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) : C.Superior l' l := by
  refine superior_of_expect' (fun _ hφ b => insured_expect_le hR hI hK.le hout hφ b) chooser_id (b0 := b0) ?_
  show ∑ s ∈ C.states, C.prob s * C.welfare l s b0 < ∑ s ∈ C.states, C.prob s * C.welfare l' s b0
  have e : ∑ s ∈ C.states, C.prob s * C.welfare l' s b0 = ∑ s ∈ C.states, C.prob s * (base b0 - K') :=
    Finset.sum_congr rfl fun s _ => by rw [hI.sure s b0 hb0]
  rw [hR.mean b0 hb0, e]
  exact Finset.sum_lt_sum_of_nonempty hst fun s _ => mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s)

/-- **(b) The entity shield against tort victims is rejected; mandatory insurance or minimum capital is superior (every
chooser weakly, the utilitarian strictly).** An entity whose activity can harm others: care levels `X`, cost of care
`c`, chance of an accident `q`, harm `h`. Under `lL` (limited liability against tort victims too) its owners choose the
care `xA` that minimizes what they bear when their liability stops at the entity's assets (`cappedCost`; with assets
below the harm it is under-deterred, `judgmentProof_more_risk`), and premise R holds with the social cost of `xA`.
Under `lM` (mandatory insurance rated on care, or minimum capital covering the harm) they choose efficient care `xs`
(`mandatoryInsurance_iff`, `minimumCapital_iff`) and every being of the group bears the social cost of `xs` for sure.
If `xA` is not efficient, `lM` is superior and `lL` is not justified. -/
theorem tortShield_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare c q h xs) (hne : ¬ EfficientCare c q h xA) {lL lM : C.Law}
    (hR : Reciprocal C G lL base (socialCost c q h xA)) (hI : Insured C G lM base (socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lM ∈ C.feasible) : C.Superior lM lL ∧ ¬ C.Justified lL := by
  have hlt : socialCost c q h xs < socialCost c q h xA := by
    obtain ⟨y, hy⟩ := not_forall.1 hne
    exact lt_of_le_of_lt (hs y) (not_le.1 hy)
  have hsup := insured_superior hR hI hlt hout hb0 hst
  exact ⟨hsup, not_justified_of_superior hf hsup⟩

/-! ### Piercing the veil: the entity as a bad controller's vehicle -/

/-- **Premise D (a vehicle, and piercing deters).** `k` controls an entity; `V` are the beings it can harm through it.
In a state where `k` is bad (G), under the shield (`lS`) it uses the entity to harm each victim by `h`; the entity's
assets pay each `a`, and `k` loses them; what `k` gains from the harm is malice, which the veil does not count.
Where `k` is good, nothing happens. Under piercing (`lP`: `k` is personally liable for what it does through the entity)
`k` is deterred: nothing happens in any state (`selfish_refrains` derives this from I1 in each state where `k` is
self-interested and its malice is below its full liability). No other being is affected. -/
structure Vehicle (C : Contract W) (k : W.Being) (V : Finset W.Being) (lS lP : C.Law) (base : W.Being → ℝ)
    (h a : ℝ) : Prop where
  controller_not_victim : k ∉ V
  shield_bad : ∀ s, C.bad s k →
    (∀ v ∈ V, C.welfare lS s v = base v - h + a) ∧ C.welfare lS s k = base k - V.card * a
  shield_good : ∀ s, ¬ C.bad s k → (∀ v ∈ V, C.welfare lS s v = base v) ∧ C.welfare lS s k = base k
  pierced : ∀ s, (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k
  others : ∀ s b, b ∉ V → b ≠ k → C.welfare lP s b = C.welfare lS s b

variable {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {h a : ℝ}

/-- **(b) Piercing a bad controller's vehicle is better for every being** (when it deters): no being is worse off in
any state, and since the controller is an actor, it is bad in some state (G2), where its victims, not fully paid by the
entity's assets (`a < h`), are strictly better off. -/
theorem Vehicle.paretoBetter (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) : C.ParetoBetter lP lS := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbk : b = k
    · subst hbk
      by_cases hs : C.bad s b
      · rw [(hD.shield_bad s hs).2, (hD.pierced s).2]
        have : 0 ≤ (V.card : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
        linarith
      · rw [(hD.shield_good s hs).2, (hD.pierced s).2]
    · by_cases hbV : b ∈ V
      · rw [(hD.pierced s).1 b hbV]
        by_cases hs : C.bad s k
        · rw [(hD.shield_bad s hs).1 b hbV]; linarith
        · rw [(hD.shield_good s hs).1 b hbV]
      · rw [hD.others s b hbV hbk]
  · obtain ⟨s, hs⟩ := (C.bad_possible k hk).1
    obtain ⟨v, hv⟩ := hV
    refine ⟨s, v, ?_⟩
    rw [(hD.shield_bad s hs).1 v hv, (hD.pierced s).1 v hv]
    linarith

/-- **(b) Piercing is superior to the shield** (every chooser weakly, the utilitarian strictly), so a law that lets a
bad controller hide behind its entity is not justified when piercing is feasible. -/
theorem Vehicle.superior (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) : C.Superior lP lS :=
  Contract.superior_of_paretoBetter (hD.paretoBetter hk ha hah hV)

/-- **(b) The shield is not justified** when piercing is feasible and deters (premise D). -/
theorem Vehicle.not_justified (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) (hf : lP ∈ C.feasible) : ¬ C.Justified lS :=
  not_justified_of_superior hf (hD.superior hk ha hah hV)

/-- **I1 at work: a self-interested actor refrains from what does not pay.** Under `l` in the state `s` the actor `k`'s
payoff from an action is `r`, plus `g` if the action uses the entity for the harm (`uses`). If some action does not use
it and `g < 0` (under piercing, `g = m - D`: malice less the full liability), the self-interested `k` does not use it. -/
theorem selfish_refrains {l : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a0 : C.Action} (ha0 : uses a0 = false) {r g : ℝ}
    (hpay : ∀ a, C.payoffIf l s k a = r + if uses a = true then g else 0) (hg : g < 0) :
    uses (C.act l s k) = false := by
  by_contra hu
  have hu' : uses (C.act l s k) = true := by simpa using hu
  have h1 := C.self_interest l s k hk hs a0
  rw [hpay, hpay, ha0, hu'] at h1
  simp at h1
  linarith

/-- **I1 at work: under the shield a bad controller uses the entity.** If some action uses the entity and that pays
(`g > 0`; under the shield `g = m - min D A`: malice less what the entity's assets can be made to pay), the
self-interested `k` uses it. The entity form then lets a bad actor escape liability. -/
theorem selfish_uses {l : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a1 : C.Action} (ha1 : uses a1 = true) {r g : ℝ}
    (hpay : ∀ a, C.payoffIf l s k a = r + if uses a = true then g else 0) (hg : 0 < g) :
    uses (C.act l s k) = true := by
  by_contra hu
  have hu' : uses (C.act l s k) = false := by simpa using hu
  have h1 := C.self_interest l s k hk hs a1
  rw [hpay, hpay, ha1, hu'] at h1
  simp at h1
  linarith

/-- **(b) The shield lets a bad controller escape; piercing does not** (I1, G). In a state where the controller `k` is
self-interested, with malice `m` from the harm, damages `D` and entity assets `A`: under the shield (payoff `m - min D A`
from using the entity) it uses it whenever `min D A < m`; under piercing (payoff `m - D`) it refrains whenever
`m < D`. So when the entity's assets are below the malice it can satisfy, only piercing deters. -/
theorem shield_escape_pierce_deters {lS' lP' : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a0 a1 : C.Action} (ha0 : uses a0 = false) (ha1 : uses a1 = true) {r m D A : ℝ}
    (hpS : ∀ a, C.payoffIf lS' s k a = r + if uses a = true then m - min D A else 0)
    (hpP : ∀ a, C.payoffIf lP' s k a = r + if uses a = true then m - D else 0)
    (hesc : min D A < m) (hdet : m < D) :
    uses (C.act lS' s k) = true ∧ uses (C.act lP' s k) = false :=
  ⟨selfish_uses hk hs ha1 hpS (by linarith), selfish_refrains hk hs ha0 hpP (by linarith)⟩

open Classical in
/-- **Premise D' (piercing deters in some states only).** As premise D, except that under piercing the bad controller
is deterred only in the states `det` (where, say, it is self-interested: `selfish_refrains`); in a state where it is
bad and not deterred, it does the harm and, personally liable, pays the victims in full (`h` each). The controller and
its victims have equal chances behind the veil (persons who are not copies). -/
structure PartialVehicle (C : Contract W) (k : W.Being) (V : Finset W.Being) (lS lP : C.Law)
    (base : W.Being → ℝ) (h a : ℝ) (det : C.State → Prop) : Prop where
  controller_not_victim : k ∉ V
  equal : ∀ b ∈ insert k V, C.chance b = C.chance k
  shield_bad : ∀ s, C.bad s k →
    (∀ v ∈ V, C.welfare lS s v = base v - h + a) ∧ C.welfare lS s k = base k - V.card * a
  shield_good : ∀ s, ¬ C.bad s k → (∀ v ∈ V, C.welfare lS s v = base v) ∧ C.welfare lS s k = base k
  pierced_quiet : ∀ s, (¬ C.bad s k ∨ det s) →
    (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k
  pierced_paid : ∀ s, C.bad s k → ¬ det s →
    (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k - V.card * h
  others : ∀ s b, b ∉ insert k V → C.welfare lP s b = C.welfare lS s b

/-- **(b) Piercing is preferred by the utilitarian whenever it deters at all (utilitarian only).** Under premise D',
in every state the controller's and victims' welfare adds up to at least as much under piercing as under the shield:
where piercing deters, the harm is not done; where it does not, the payment is a transfer. If in some state the
controller is bad and deterred (and the harm is real, `0 < h`, with victims), the utilitarian chooser strictly prefers
piercing over every long enough horizon. With deterrence in every bad state this is premise D, and then every chooser
prefers piercing (`Vehicle.superior`); where it does not deter, a concave chooser may not (`transfer_not_favoured`). -/
theorem PartialVehicle.util_prefers {det : C.State → Prop} (hD : PartialVehicle C k V lS lP base h a det)
    (hh : 0 < h) (hV : V.Nonempty) {s0 : C.State} (hs0 : C.bad s0 k) (hd0 : det s0) :
    ∀ᶠ T in Filter.atTop, C.value T id lS < C.value T id lP := by
  classical
  set G := insert k V with hG
  have hsum : ∀ (l : C.Law), gsum C G id l =
      C.chance k * ∑ s ∈ C.states, C.prob s * (C.welfare l s k + ∑ v ∈ V, C.welfare l s v) := by
    intro l
    rw [gsum_equal hD.equal]
    congr 1
    unfold Contract.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_insert hD.controller_not_victim]
    rfl
  have esum : ∑ v ∈ V, (base v - h + a) = ∑ v ∈ V, base v - V.card * h + V.card * a := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
  have hstate : ∀ s, C.welfare lS s k + ∑ v ∈ V, C.welfare lS s v ≤
      C.welfare lP s k + ∑ v ∈ V, C.welfare lP s v := by
    intro s
    by_cases hb : C.bad s k
    · obtain ⟨h1, h2⟩ := hD.shield_bad s hb
      rw [h2, Finset.sum_congr rfl h1]
      by_cases hd : det s
      · obtain ⟨h3, h4⟩ := hD.pierced_quiet s (Or.inr hd)
        rw [h4, Finset.sum_congr rfl h3, esum]
        have : 0 ≤ (V.card : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith
      · obtain ⟨h3, h4⟩ := hD.pierced_paid s hb hd
        rw [h4, Finset.sum_congr rfl h3, esum]
        linarith
    · obtain ⟨h1, h2⟩ := hD.shield_good s hb
      obtain ⟨h3, h4⟩ := hD.pierced_quiet s (Or.inl hb)
      rw [h2, h4, Finset.sum_congr rfl h1, Finset.sum_congr rfl h3]
  have hstrict : C.welfare lS s0 k + ∑ v ∈ V, C.welfare lS s0 v <
      C.welfare lP s0 k + ∑ v ∈ V, C.welfare lP s0 v := by
    obtain ⟨h1, h2⟩ := hD.shield_bad s0 hs0
    obtain ⟨h3, h4⟩ := hD.pierced_quiet s0 (Or.inr hd0)
    rw [h2, h4, Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, esum]
    have : 0 < (V.card : ℝ) * h := mul_pos (by exact_mod_cast hV.card_pos) hh
    linarith
  have hgs : gsum C G id lS < gsum C G id lP := by
    rw [hsum, hsum]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hstate s)
      (C.prob_pos s).le) ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left hstrict (C.prob_pos s0)⟩) (C.chance_pos k)
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have := value_sub_eq_gsum G (fun s b hb => (hD.others s b hb).symm) hT id
  linarith

end TortsVeil

section Rule

variable {W : World} {C : Contract W}

/-- **(a, b) The limited-liability rule.** One law `lR`: an entity's members answer to its voluntary creditors only up
to their stakes, the creditors pricing the shortfall (premise V, against unlimited liability `lU`), while the entity
must carry insurance rated on its care, or capital covering the harm, for what its activity can do to others (premise R,
against `lL`, under which its owners, shielded from tort victims beyond the entity's assets, take the inefficient care
`xA`). If the entity can fail beyond its capital (`k < shortfall` in some state) and `xA` is not efficient, `lR` is
superior to both alternatives (every chooser weakly; a cautious chooser, and the utilitarian, strictly), and neither
alternative is justified. -/
theorem limited_liability_rule {I G : Finset W.Being} {lU lL lR : C.Law} {w c k : ℝ} {r : C.State → ℝ}
    (hV : Priced C I lU lR w c k r) {b0 : W.Being} (hb0 : b0 ∈ I) {s0 : C.State}
    (hs0 : k < shortfall c (r s0)) {X : Type*} {cc q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare cc q h xs) (hne : ¬ EfficientCare cc q h xA) {base : W.Being → ℝ}
    (hR : Reciprocal C G lL base (socialCost cc q h xA)) (hI : Insured C G lR base (socialCost cc q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lL s b) {g0 : W.Being} (hg0 : g0 ∈ G)
    (hf : lR ∈ C.feasible) :
    C.Superior lR lU ∧ C.Superior lR lL ∧ ¬ C.Justified lU ∧ ¬ C.Justified lL := by
  have h1 := hV.superior hb0 hs0
  have h2 := tortShield_not_justified hs hne hR hI hout hg0 ⟨s0, C.mem_states s0⟩ hf
  exact ⟨h1, h2.1, not_justified_of_superior hf h1, h2.2⟩

end Rule

/-- **(b) Piercing is justified by deterrence, not as a transfer.** Where piercing does not deter, it only moves the
part of the harm the entity's assets do not pay (`h - a`) from the victim to the bad controller, whose welfare the
veil counts. With equal bases `w`, the shield leaves the pair `(w - a, w - h + a)` and piercing `(w - h, w)`; the
first is a mean-preserving contraction of the second, so every concave chooser weakly prefers the shield there. -/
theorem transfer_not_favoured {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w h a : ℝ} (ha : 0 ≤ a)
    (hah : a ≤ h) : φ (w - h) + φ w ≤ φ (w - a) + φ (w - h + a) := by
  rcases (ha.trans hah).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := le_antisymm (h0 ▸ hah) ha
    subst ha0
    rw [← h0]
    simp
  set θ := a / h with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ha hpos.le
  have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, hθ, div_le_one hpos]; exact hah
  have c1 := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hθ0 hθ1 (by ring)
  have c2 := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul] at c1 c2
  have e1 : θ * (w - h) + (1 - θ) * w = w - a := by rw [hθ]; field_simp; ring
  have e2 : (1 - θ) * (w - h) + θ * w = w - h + a := by rw [hθ]; field_simp; ring
  rw [e1] at c1
  rw [e2] at c2
  linarith

/-! ## 5. (c) Entities have no standing of their own

Legal entities are not beings and hold no position behind the veil (W2): `Contract.value` sums over beings only. So the
veil judges an entity's rights solely by what they do for beings, the members behind the entity and everyone else. -/

section NoStanding

variable {W : World} {C : Contract W}

/-- **(c) A right for an entity that leaves every being no better off, and some worse, is rejected.** If granting an
entity a right (the law `l'`) leaves every being, those behind the entity and all others, no better off in every state
and some being worse off in some state, compared with the feasible law `l` without it, then `l'` is not justified,
whatever the right does for the entity: the veil does not count the entity. -/
theorem entityRight_rejected {l l' : C.Law} (hl : l ∈ C.feasible) (hP : C.ParetoBetter l l') :
    ¬ C.Justified l' :=
  fun hj => hj.efficient ⟨l, hl, hP⟩

/-- **(c) A right for an entity that lowers the beings' lot behind the veil is rejected, even if some beings gain.**
`G` is a finite group of beings (the entity's members and those its right affects), the law `l'` grants the right and
`l` does not, and no other being is affected. If every chooser finds the group no better off under `l'`, and some
chooser strictly worse off, then `l'` is not justified when `l` is feasible: an entity's right counts only through the
beings it affects. -/
theorem entityRight_rejected_group {l l' : C.Law} (G : Finset W.Being) (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0)
    (h0 : gsum C G φ0 l' < gsum C G φ0 l) : ¬ C.Justified l' :=
  not_justified_of_superior hl (superior_of_gsum G hout hG hφ0 h0)

/-- **(c) An entity's right is justified as an instrument.** If granting the right (the feasible law `l'`) leaves every
being no worse off and some better off, the law without it is not justified: the veil grants entities the rights that
serve beings. -/
theorem entityRight_instrument {l l' : C.Law} (hl' : l' ∈ C.feasible) (hP : C.ParetoBetter l' l) :
    ¬ C.Justified l :=
  fun hj => hj.efficient ⟨l', hl', hP⟩

/-- **(c) An entity's own interest never decides.** Two feasible laws that give every being the same welfare in every
state are both justified or neither, however differently they treat entities. -/
theorem entity_interest_irrelevant {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  ⟨fun hj => Contract.justified_congr hj hf' h, fun hj => Contract.justified_congr hj hf fun s b => (h s b).symm⟩

end NoStanding

/-! ## 6. (d) Governance

Managers are actors: self-interested (I) and possibly bad (G). The owners are the residual claimants. -/

section Governance

variable {A : Type*}

/-- **(d) Every owner ranks the entity's actions by the residual.** An owner with a share `θ > 0` of the residual `R`
and other wealth `w` prefers one action to another exactly when the residual is larger. So owners with any shares are
unanimous. -/
theorem owner_ranks_by_residual (R : A → ℝ) {θ w : ℝ} (hθ : 0 < θ) (a a' : A) :
    w + θ * R a ≤ w + θ * R a' ↔ R a ≤ R a' := by
  rw [add_le_add_iff_left]
  exact mul_le_mul_iff_of_pos_left hθ

/-- **(d) Control by the residual claimants is efficient.** If the other claims on the entity (creditors, employees,
the manager's pay) are fixed by contract at `F`, the entity's total value is `F + R`, and an owner with any share
`θ > 0` maximizes its own payoff exactly at the actions that maximize the total. -/
theorem owner_control_efficient (F : ℝ) (R : A → ℝ) {θ w : ℝ} (hθ : 0 < θ) (a : A) :
    Maximizes (fun b => w + θ * R b) a ↔ Maximizes (fun b => F + R b) a := by
  unfold Maximizes
  refine forall_congr' fun b => ?_
  rw [owner_ranks_by_residual R hθ, add_le_add_iff_left]

/-- **What a manager gets from diverting `d`** from the entity: `g` per unit (its private gain; `g = 1 - λ` for a
diversion that wastes the share `λ`, plus its malice per unit if it is bad), less, with the chance `q` that the
diversion is found and proven (disclosure, audit, a court), restitution plus a fine, `(1 + f)` per unit. -/
def divert (g q f d : ℝ) : ℝ := g * d - q * (1 + f) * d

/-- **(d) Fiduciary duty enforced by courts, with disclosure, deters diversion exactly when the expected sanction
covers the gain.** For a self-interested manager who can divert up to `D > 0`, diverting nothing is a best choice iff
`g ≤ q (1 + f)`. -/
theorem divert_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → divert g q f d ≤ divert g q f 0) ↔ g ≤ q * (1 + f) := by
  unfold divert
  constructor
  · intro h
    have := h D hD.le le_rfl
    nlinarith
  · intro h d hd _
    nlinarith

/-- **(d) Without governance the manager diverts all it can.** With no chance of being found out (`q = 0`) and a
positive gain, every smaller diversion pays less than diverting `D`. -/
theorem no_governance_diverts {g f D : ℝ} (hg : 0 < g) {d : ℝ} (hd : d < D) : divert g 0 f d < divert g 0 f D := by
  unfold divert
  nlinarith

/-- **(d) A bad manager needs stronger governance.** A bad manager's gain per unit includes its malice `μ ≥ 0` (G), so
the deterrence threshold rises from `g` to `g + μ`; governance that deters a bad manager deters a good one. -/
theorem bad_manager_threshold {g μ q f : ℝ} (hμ : 0 ≤ μ) (h : g + μ ≤ q * (1 + f)) : g ≤ q * (1 + f) := by
  linarith

end Governance

section GovernanceVeil

variable {W : World} {C : Contract W}

/-- **Premise M (a competitive market for managers).** Owners `O` (with equal claims) and a manager `M`. The manager
earns its outside option `u0` under either law: without governance (`lN`) its pay `sN` plus what it diverts, `(1 - λ) D`,
is `u0`; with governance (`lG`: owners' control rights, disclosure, fiduciary duties enforced by courts, at cost `κ`)
it diverts nothing (`divert_deterred_iff`) and its pay `sG` is `u0`. Each owner gets its share of the entity's value `V`
less the diversion `D` (or `κ`) and the pay. No other being is affected. -/
structure Agency (C : Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ)
    (u0 V lam D κ sN sG : ℝ) : Prop where
  manager_not_owner : M ∉ O
  payN : sN + (1 - lam) * D = u0
  payG : sG = u0
  managerN : ∀ s, C.welfare lN s M = sN + (1 - lam) * D
  managerG : ∀ s, C.welfare lG s M = sG
  ownersN : ∀ s, ∀ b ∈ O, C.welfare lN s b = base b + (V - D - sN) / O.card
  ownersG : ∀ s, ∀ b ∈ O, C.welfare lG s b = base b + (V - κ - sG) / O.card
  others : ∀ s b, b ∉ O → b ≠ M → C.welfare lG s b = C.welfare lN s b

variable {O : Finset W.Being} {M : W.Being} {lN lG : C.Law} {base : W.Being → ℝ} {u0 V lam D κ sN sG : ℝ}

/-- **The owners bear the agency cost.** Under premise M the owners' total without governance is `V - u0 - λ D`, and
with it `V - u0 - κ`. -/
theorem Agency.owners_totals (hA : Agency C O M lN lG base u0 V lam D κ sN sG) :
    V - D - sN = V - u0 - lam * D ∧ V - κ - sG = V - u0 - κ := by
  constructor
  · have := hA.payN; linarith
  · rw [hA.payG]; ring

/-- **(d) Governance that costs less than the agency cost it removes is better for every being** (every chooser
weakly, the utilitarian strictly): under premise M, if `κ < λ D` and there are owners, the law with owners' control
rights, disclosure and enforced fiduciary duties is superior, and the law without them is not justified when it is
feasible. -/
theorem Agency.superior (hA : Agency C O M lN lG base u0 V lam D κ sN sG) (hκ : κ < lam * D) (hO : O.Nonempty)
    (hst : Nonempty C.State) : C.Superior lG lN := by
  obtain ⟨e1, e2⟩ := hA.owners_totals
  have hn : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hown : (V - D - sN) / O.card < (V - κ - sG) / O.card := by
    rw [e1, e2]; exact div_lt_div_of_pos_right (by linarith) hn
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hbM : b = M
    · subst hbM
      rw [hA.managerN, hA.managerG, hA.payN, hA.payG]
    · by_cases hbO : b ∈ O
      · rw [hA.ownersN s b hbO, hA.ownersG s b hbO]; linarith
      · rw [hA.others s b hbO hbM]
  · obtain ⟨s⟩ := hst
    obtain ⟨b, hb⟩ := hO
    exact ⟨s, b, by rw [hA.ownersN s b hb, hA.ownersG s b hb]; linarith⟩

end GovernanceVeil

/-! ### (d, e) Common control: entities under one controller count as one holder -/

section CommonControl

variable {W : World} {C : Contract W} {K : Type*} [DecidableEq K]

/-! The power of domain `d` that a controller holds through all the holders of `H` it controls (`ctrlPower`), that a
holder's own power is part of its controller's (`power_le_ctrlPower`), and **(d) that a cap on what each controller
holds caps every holder** (`cap_of_ctrlCap`) are the core's (the module's copies were deleted). -/

/-- **(d) A cap on each holder alone is evaded by splitting.** Whatever the per-holder cap `κ`, a controller can hold
any share `σ ≤ m κ` through `m` entities, each holding `σ / m ≤ κ`. -/
theorem split_evades {κ σ : ℝ} {m : ℕ} (hm : 0 < m) (hcap : σ ≤ m * κ) :
    σ / m ≤ κ ∧ ∑ _i ∈ Finset.range m, σ / m = σ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by rw [div_le_iff₀ hm']; linarith, ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **The power in bad hands is the power of the bad controllers.** If a holder is bad exactly when its controller is
(`badK`), the power that bad holders have in a domain is the sum of the bad controllers' aggregates. -/
theorem badPower_eq (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (badK : K → Prop)
    [DecidablePred badK] (l : C.Law) (s : C.State) (d : Domain) :
    ∑ h ∈ H with badK (ctrl h), C.power l s d h =
      ∑ c ∈ (H.image ctrl) with badK c, ctrlPower C ctrl H l s d c := by
  have hmaps : ∀ h ∈ H.filter (fun h => badK (ctrl h)), ctrl h ∈ (H.image ctrl).filter badK := by
    intro h hh
    obtain ⟨hh, hb⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem ctrl hh, hb⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hbc := (Finset.mem_filter.1 hc).2
  unfold ctrlPower
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext h
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hh, -, he⟩; exact ⟨hh, he⟩
  · rintro ⟨hh, he⟩; exact ⟨hh, he ▸ hbc, he⟩

open Classical in
/-- **Premise B (harm runs through power in bad hands).** Every holder (a being, or an entity) acts for a controlling
being, `owner h`; an entity is not an actor and is bad only through its controller (G). What every being gets depends
on the power of each domain that bad holders have, in each state, through a function `F` (and on nothing else that the
laws compared change). -/
structure BadHands (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
    (F : C.State → W.Being → (Domain → ℝ) → ℝ) : Prop where
  welfare : ∀ l s b, C.welfare l s b = F s b (fun d => ∑ h ∈ H with C.bad s (owner h), C.power l s d h)

variable {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
  {F : C.State → W.Being → (Domain → ℝ) → ℝ}

open Classical in
/-- **Only the aggregates matter.** Under premise B, if holders are grouped by `ctrlK` so that a holder is bad exactly
when its group is (`badK`), two laws that give every group the same aggregate power, in every state and domain, give
every being the same welfare: however the power is split among the group's entities. -/
theorem BadHands.welfare_eq (hB : BadHands C owner H F) (ctrlK : W.Being ⊕ W.Entity → K)
    (badK : C.State → K → Prop) (hfac : ∀ s h, C.bad s (owner h) ↔ badK s (ctrlK h)) {l l' : C.Law}
    (hagg : ∀ s d c, ctrlPower C ctrlK H l' s d c = ctrlPower C ctrlK H l s d c) (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b := by
  rw [hB.welfare, hB.welfare]
  congr 1
  funext d
  have e : ∀ L : C.Law, ∑ h ∈ H with C.bad s (owner h), C.power L s d h =
      ∑ h ∈ H with badK s (ctrlK h), C.power L s d h := fun L => by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_filter, hfac]
  rw [e, e, badPower_eq ctrlK H (badK s) l' s d, badPower_eq ctrlK H (badK s) l s d]
  exact Finset.sum_congr rfl fun c _ => hagg s d c

open Classical in
/-- **(d) Entities under common control count as one holder.** Under premise B, group the holders by their controlling
being (`owner`): two feasible laws that give every controller the same aggregate power in every state and domain are
both justified or neither. So splitting a controller's power among entities changes nothing the veil sees, a
per-holder cap that splitting meets (`split_evades`) removes none of the risk, and the caps the veil derives
(`Lex.Concentration`) bind each controller's aggregate. -/
theorem BadHands.commonControl_justified_iff (hB : BadHands C owner H F) {l l' : C.Law} (hf : l ∈ C.feasible)
    (hf' : l' ∈ C.feasible) (hagg : ∀ s d c, ctrlPower C owner H l' s d c = ctrlPower C owner H l s d c) :
    C.Justified l ↔ C.Justified l' :=
  let hw := hB.welfare_eq owner (fun s c => C.bad s c) (fun _ _ => Iff.rfl) hagg
  ⟨fun hj => Contract.justified_congr hj hf' hw, fun hj => Contract.justified_congr hj hf fun s b => (hw s b).symm⟩

end CommonControl

/-! ## 7. (e) AI-run entities

The rules above never mention the kind of the controller: kind is never the ground. G2 makes kind carry no
information about badness: every actor, an individual, an AI or a merged being, has the same chance of being bad. An AI
lineage whose copies act under one control is one controller: its copies' entities aggregate. -/

section AIRun

variable {W : World} {C : Contract W}

open Classical in
/-- What a victim of a vehicle can expect, by the utilitarian's lights, under the shield: its base, less the
uncompensated harm in the states where the controller is bad. -/
theorem Vehicle.expect_victim {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {base : W.Being → ℝ} {h a : ℝ}
    (hD : Vehicle C k V lS lP base h a) {v : W.Being} (hv : v ∈ V) :
    C.expect id lS v = ∑ s ∈ C.states, C.prob s * (if C.bad s k then base v - h + a else base v) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : C.bad s k
  · rw [ite_eq_left hs, ← (hD.shield_bad s hs).1 v hv]; rfl
  · rw [ite_eq_right hs, ← (hD.shield_good s hs).1 v hv]; rfl

/-- **(e) Kind is never the ground.** For two vehicles that differ only in their controller, one an AI (or an AI
lineage's copy, or a merged being) and one an individual, both actors, the victims can expect the same under the
shield: G2 gives every actor the same chance of being bad. So the case for piercing (`Vehicle.superior`), for
insurance and for capital is the same whoever controls the entity. -/
theorem kind_irrelevant {k k' : W.Being} (hk : W.actor k) (hk' : W.actor k') {V : Finset W.Being}
    {lS lP lS' lP' : C.Law} {base : W.Being → ℝ} {h a : ℝ} (hD : Vehicle C k V lS lP base h a)
    (hD' : Vehicle C k' V lS' lP' base h a) {v : W.Being} (hv : v ∈ V) :
    C.expect id lS v = C.expect id lS' v := by
  rw [hD.expect_victim hv, hD'.expect_victim hv]
  exact Contract.same_chance hk hk' _ _

/-- **Premise L (a lineage under one control).** The copies of a lineage act under one control: in every state they are
all bad or all good. -/
structure LineageControl (C : Contract W) : Prop where
  together : ∀ s b b', W.lineage b = W.lineage b' → (C.bad s b ↔ C.bad s b')

open Classical in
/-- **(e) A lineage's copies count as one holder.** Under premises B and L, group the holders by the lineage of their
controller: two feasible laws that give every lineage the same aggregate power, in every state and domain, are both
justified or neither. Copying an AI, like splitting a company, changes nothing the veil sees, so the caps bind the
lineage's aggregate. -/
theorem lineage_justified_iff {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
    {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : BadHands C owner H F) (hL : LineageControl C)
    {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hagg : ∀ s d L, ctrlPower C (fun h => W.lineage (owner h)) H l' s d L =
      ctrlPower C (fun h => W.lineage (owner h)) H l s d L) :
    C.Justified l ↔ C.Justified l' := by
  have hfac : ∀ s h, C.bad s (owner h) ↔ ∃ b, W.lineage b = W.lineage (owner h) ∧ C.bad s b :=
    fun s h => ⟨fun hb => ⟨owner h, rfl, hb⟩, fun ⟨b, hbL, hb⟩ => (hL.together s b (owner h) hbL).1 hb⟩
  have hw := hB.welfare_eq (fun h => W.lineage (owner h)) (fun s L => ∃ b, W.lineage b = L ∧ C.bad s b) hfac hagg
  exact ⟨fun hj => Contract.justified_congr hj hf' hw, fun hj => Contract.justified_congr hj hf fun s b => (hw s b).symm⟩

end AIRun

/-! ### (d, e) The core's control map

The core now carries the control map (`Control`, part of `Institutions`): every holder acts for a controlling being,
`K.owner`, and two beings are under common control (`Control.Same`) when they are copies of one lineage or have one
controller. P3 with common control (`Contract.CheckedC`) asks for checks by holders under different control, and its
caps count each controller's aggregate (`LessConcentratedC`, `DeconcentratedC`, through `ctrlPower C K.owner`). The
two results below tie premises B and L to that map. -/

section CoreControl

variable {W : World} {C : Contract W} {H : Finset (W.Being ⊕ W.Entity)} {F : C.State → W.Being → (Domain → ℝ) → ℝ}

open Classical in
/-- **(d) Premise B with the core's control map.** If harm runs through power in bad hands with the core's controllers
(`BadHands C K.owner H F`, for `K : Control C`), two feasible laws that give every controller the same aggregate power
(`ctrlPower C K.owner H`, the aggregates the core's `LessConcentratedC` and `DeconcentratedC` count), in every state
and domain, are both justified or neither: `BadHands.commonControl_justified_iff` with `owner := K.owner`. -/
theorem BadHands.control_justified_iff (K : Control C) (hB : BadHands C K.owner H F) {l l' : C.Law}
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hagg : ∀ s d c, ctrlPower C K.owner H l' s d c = ctrlPower C K.owner H l s d c) :
    C.Justified l ↔ C.Justified l' :=
  hB.commonControl_justified_iff hf hf' hagg

/-- **(e) Beings under common control are bad together.** Under premise L (the copies of a lineage are bad together),
if every being is bad exactly when its controller is (`hown`: a being acts for its controller), two beings under
common control in the core's sense (`Control.Same`: copies of one lineage, or one controller) are bad in the same
states. So a check, or a concurrence, between them guards against no bad actor that one of them alone does not: this
is why the core's P3 with common control (`Contract.CheckedC`) counts them as one holder. -/
theorem LineageControl.same_bad (hL : LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) {b b' : W.Being} (h : K.Same b b') (s : C.State) :
    C.bad s b ↔ C.bad s b' :=
  h.elim (fun hl => hL.together s b b' hl) fun ho => by rw [hown s b, hown s b', ho]

end CoreControl

/-! ## 8. Which premises are needed -/

section Needed

/-- **"Every investor" needs projects alike in risk.** Investor `true` has a sure `2` alone and investor `false` a sure
`0`; pooling gives each `1`, which investor `true` values less (even the utilitarian). Behind the veil pooling is still
preferred (`Pool.prefers`): it is the unanimity among investors who know who they are that needs `hid`. -/
theorem pool_needs_alike :
    lot (univ : Finset Unit) (fun _ => (1 : ℝ)) id
        (fun s => (∑ j : Bool, (fun (j : Bool) (_ : Unit) => if j then (2 : ℝ) else 0) j s) /
          (univ : Finset Bool).card) <
      lot (univ : Finset Unit) (fun _ => (1 : ℝ)) id (fun _ => if true then (2 : ℝ) else 0) := by
  norm_num [lot, Fintype.sum_bool]

/-- **Premise V needs diversified creditors for the every-chooser result.** A creditor with a single loan, at the fair
price `k`, gets `v + k - shortfall` in place of `v`: the investors' risk moves onto it, and the cautious chooser
`min (·, v)` strictly prefers being repaid in full whenever, in a state of positive weight, the shortfall exceeds the
price. -/
theorem undiversified_creditor_worse {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) {v k : ℝ}
    {sf : σ → ℝ} (hs : ∃ s ∈ S, 0 < π s ∧ k < sf s) :
    lot S π (fun z => min z v) (fun s => v + k - sf s) < lot S π (fun z => min z v) (fun _ => v) := by
  obtain ⟨s, hsS, hπs, hlt⟩ := hs
  exact cut_lt_min hπ (fun _ _ => le_rfl) ⟨s, hsS, hπs, by linarith⟩

end Needed

/-! ## 9. Consistency: the premises hold, non-vacuously, in models of the axioms

One world: two individuals on Earth, both actors, with one entity behind which the first stands. Each contract over it
has two laws (`false`, `true`), two states of equal weight (in state `i` person `i` is bad), and a table of welfare,
which is all that differs between the models. Every axiom of `Lex.Axioms` holds in each. -/

namespace Models

/-- Two individuals on Earth in the present generation, both actors; one entity, behind which person `0` stands. -/
abbrev world2 : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- A contract over `world2` with the welfare table `wf` (values in `[0, 50]`): two laws, two states of weight `1`; in
state `i` person `i` is bad; every person is self-interested; standing `1` each. -/
noncomputable abbrev mk (wf : Bool → Fin 2 → Fin 2 → ℝ) (h0 : ∀ l s b, 0 ≤ wf l s b)
    (h50 : ∀ l s b, wf l s b ≤ 50) : Contract world2 where
  Law := Bool
  feasible := Set.univ
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := s = b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, ⟨if b = 0 then 1 else 0, by fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by fin_cases b <;> fin_cases b' <;> simp <;> decide
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by simp at h
  welfare l s b := wf l s b
  suffering _ _ _ := 0
  share l s b := wf l s b
  good _ x _ := x
  env _ _ _ _ := 0
  use _ _ _ _ := 100
  regen _ x := x + 100
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ := fun _ _ h => h
  good_mono_env _ _ := monotone_const
  use_nonneg _ _ _ _ := by norm_num
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by norm_num
  regen_mono _ := fun _ _ h => by simpa using h
  share_nonneg := h0
  budget l s _ _ g _ := by
    calc ∑ b ∈ g, wf l s b ≤ ∑ b : Fin 2, wf l s b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => h0 l s b
      _ ≤ 100 := by rw [Fin.sum_univ_two]; linarith [h50 l s 0, h50 l s 1]
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := wf l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ := id
  able_scope _ _ _ := Set.empty_subset _

/-! ### Premise D (a vehicle) -/

/-- Shield (`false`) and piercing (`true`). In state `0` the controller, person `0`, is bad: under the shield it harms
person `1` by `4`, the entity's assets pay `1`, and it loses them. -/
noncomputable def wfV : Bool → Fin 2 → Fin 2 → ℝ := fun l s b =>
  if l = false ∧ s = 0 then (if b = 0 then 9 else 7) else 10

noncomputable abbrev cV : Contract world2 :=
  mk wfV (fun l s b => by unfold wfV; split_ifs <;> norm_num) (fun l s b => by unfold wfV; split_ifs <;> norm_num)

/-- **Premise D is consistent with the axioms and not vacuous**: it holds in a model, piercing is superior there, and
the piercing law is justified while the shield is not. -/
theorem vehicle_consistent :
    Vehicle cV 0 {1} false true (fun _ => 10) 4 1 ∧ cV.Superior true false ∧ cV.Justified true ∧
      ¬ cV.Justified false := by
  have hD : Vehicle cV 0 {1} false true (fun _ => 10) 4 1 := by
    refine ⟨by decide, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s b h1 h2 => ?_⟩
    · have hs' : s = 0 := hs
      subst hs'
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hv
        subst hv
        norm_num [wfV]
      · norm_num [wfV]
    · have hs' : s ≠ 0 := hs
      exact ⟨fun v _ => by simp [wfV, hs'], by simp [wfV, hs']⟩
    · exact ⟨fun v _ => by simp [wfV], by simp [wfV]⟩
    · fin_cases b <;> simp_all
  have hle : ∀ l s b, cV.welfare l s b ≤ cV.welfare true s b := fun l s b => by
    show wfV l s b ≤ wfV true s b
    cases l <;> fin_cases s <;> fin_cases b <;> norm_num [wfV]
  exact ⟨hD, hD.superior trivial (by norm_num) (by norm_num) ⟨1, by simp⟩,
    ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (hle l)⟩,
    hD.not_justified trivial (by norm_num) (by norm_num) ⟨1, by simp⟩ (Set.mem_univ _)⟩

/-! ### Premise V (priced limited liability) -/

/-- Unlimited (`false`) and limited liability at the fair price (`true`). Person `0` invests (wealth `10`, stake `1`,
result `-5` in state `0` and `3` in state `1`); person `1` is a diversified creditor. -/
noncomputable def wfP : Bool → Fin 2 → Fin 2 → ℝ := fun l s b =>
  if b = 1 then 10 else if l then (if s = 0 then 7 else 11) else (if s = 0 then 5 else 13)

noncomputable abbrev cP : Contract world2 :=
  mk wfP (fun l s b => by unfold wfP; split_ifs <;> norm_num) (fun l s b => by unfold wfP; split_ifs <;> norm_num)

/-- The investor's share of the entity's result in the priced model. -/
noncomputable def rP : Fin 2 → ℝ := fun s => if s = 0 then -5 else 3

/-- **Premise V is consistent with the axioms and not vacuous**: it holds in a model with fair price `2`, and limited
liability is superior there. -/
theorem priced_consistent : Priced cP {0} false true 10 1 2 rP ∧ cP.Superior true false := by
  have hV : Priced cP {0} false true 10 1 2 rP := by
    refine ⟨by norm_num, ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show (2 : ℝ) * ∑ _s : Fin 2, (1 : ℝ) = ∑ s : Fin 2, (1 : ℝ) * shortfall 1 (rP s)
      norm_num [Fin.sum_univ_two, shortfall, rP]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfP false s 0 = 10 + rP s
      fin_cases s <;> norm_num [wfP, rP]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfP true s 0 = 10 + max (rP s) (-1) - 2
      fin_cases s <;> norm_num [wfP, rP]
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      show wfP true s 1 = wfP false s 1
      simp [wfP]
  exact ⟨hV, hV.superior (b0 := 0) (by simp) (s0 := 0) (by norm_num [shortfall, rP])⟩

/-! ### Premise P (pooling) -/

/-- No entities (`false`): each person runs its own project, `4` in the state where it is bad and `12` otherwise.
Pooling (`true`): each gets the average, `8`. -/
noncomputable def wfPool : Bool → Fin 2 → Fin 2 → ℝ := fun l s b => if l then 8 else if s = b then 4 else 12

noncomputable abbrev cPool : Contract world2 :=
  mk wfPool (fun l s b => by unfold wfPool; split_ifs <;> norm_num)
    (fun l s b => by unfold wfPool; split_ifs <;> norm_num)

/-- **Premise P is consistent with the axioms and not vacuous**: it holds in a model (with projects alike in risk), and
pooling is superior there. -/
theorem pool_consistent :
    Pool cPool univ false true (fun b s => if s = b then 4 else 12) ∧ cPool.Superior true false := by
  have hP : Pool cPool univ false true (fun b s => if s = b then 4 else 12) := by
    refine ⟨fun _ _ _ _ => rfl, fun s b _ => rfl, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    show wfPool true s b = (∑ c : Fin 2, if s = c then (4 : ℝ) else 12) / (univ : Finset (Fin 2)).card
    fin_cases s <;> norm_num [wfPool, Fin.sum_univ_two]
  exact ⟨hP, hP.superior (s0 := 0) (Finset.mem_univ 0) (Finset.mem_univ 1) (by norm_num)⟩

/-! ### Premise M (agency) -/

/-- No governance (`false`) and governance (`true`). Person `0` owns the entity (value `20`); person `1` manages it, with
outside option `5`. Without governance it diverts `4`, wasting half, and is paid `3`; with governance, at cost `1`, it
diverts nothing and is paid `5`. -/
noncomputable def wfA : Bool → Fin 2 → Fin 2 → ℝ := fun l _ b => if b = 1 then 5 else if l then 14 else 13

noncomputable abbrev cA : Contract world2 :=
  mk wfA (fun l s b => by unfold wfA; split_ifs <;> norm_num) (fun l s b => by unfold wfA; split_ifs <;> norm_num)

/-- **Premise M is consistent with the axioms and not vacuous**: it holds in a model where governance costs `1` and
removes an agency cost of `2`, and governance is superior there. -/
theorem agency_consistent :
    Agency cA {0} 1 false true (fun _ => 0) 5 20 (1 / 2) 4 1 3 5 ∧ cA.Superior true false := by
  have hA : Agency cA {0} 1 false true (fun _ => 0) 5 20 (1 / 2) 4 1 3 5 := by
    refine ⟨by decide, by norm_num, rfl, fun s => ?_, fun s => ?_, fun s b hb => ?_, fun s b hb => ?_,
      fun s b h1 h2 => ?_⟩
    · show wfA false s 1 = 3 + (1 - 1 / 2) * 4
      norm_num [wfA]
    · show wfA true s 1 = 5
      simp [wfA]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfA false s 0 = 0 + (20 - 4 - 3) / ({0} : Finset (Fin 2)).card
      norm_num [wfA]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfA true s 0 = 0 + (20 - 1 - 5) / ({0} : Finset (Fin 2)).card
      norm_num [wfA]
    · fin_cases b <;> simp_all
  exact ⟨hA, hA.superior (by norm_num) ⟨0, by simp⟩ ⟨0⟩⟩

/-! ### Premise R (reciprocal exposure to a judgment-proof entity) -/

/-- Limited liability against tort victims (`false`): the accident costs `10`, falling in each state on one person;
mandatory insurance (`true`): each bears the social cost of efficient care, `1`, for sure. -/
noncomputable def wfT : Bool → Fin 2 → Fin 2 → ℝ := fun l s b => if l then 9 else if s = b then 0 else 10

noncomputable abbrev cT : Contract world2 :=
  mk wfT (fun l s b => by unfold wfT; split_ifs <;> norm_num) (fun l s b => by unfold wfT; split_ifs <;> norm_num)

/-- **Premise R is consistent with the axioms and not vacuous**: in the worked case (`judgmentProof_example`) the
judgment-proof entity takes no care (social cost `5`), insurance brings efficient care (social cost `1`), and the
shield against tort victims is not justified. -/
theorem tort_consistent :
    Reciprocal cT univ false (fun _ => 10) (socialCost exCare exProb 10 false) ∧
      Insured cT univ true (fun _ => 10) (socialCost exCare exProb 10 true) ∧ ¬ cT.Justified false := by
  have hR : Reciprocal cT univ false (fun _ => 10) (socialCost exCare exProb 10 false) := by
    refine ⟨fun b _ => ?_⟩
    show ∑ s : Fin 2, (1 : ℝ) * wfT false s b = ∑ _s : Fin 2, (1 : ℝ) * (10 - socialCost exCare exProb 10 false)
    fin_cases b <;> norm_num [wfT, Fin.sum_univ_two, socialCost, exCare, exProb]
  have hI : Insured cT univ true (fun _ => 10) (socialCost exCare exProb 10 true) := by
    refine ⟨fun s b _ => ?_⟩
    show wfT true s b = 10 - socialCost exCare exProb 10 true
    norm_num [wfT, socialCost, exCare, exProb]
  obtain ⟨hs, hne, -, -⟩ := judgmentProof_example
  exact ⟨hR, hI, (tortShield_not_justified hs hne hR hI (fun s b hb => absurd (Finset.mem_univ b) hb)
    (Finset.mem_univ 0) ⟨0, Finset.mem_univ 0⟩ (Set.mem_univ _)).2⟩

/-! ### Premises B and L (harm through bad hands; a lineage under one control) -/

/-- A contract in which nothing the laws change matters. -/
noncomputable abbrev c0 : Contract world2 :=
  mk (fun _ _ _ => 10) (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num)

/-- **Premises B and L are consistent with the axioms** (here trivially: power is spread nowhere and every law gives
the same). -/
theorem badHands_lineage_consistent :
    BadHands c0 (fun h => Sum.elim id (fun _ => 0) h) univ (fun _ _ _ => 10) ∧ LineageControl c0 :=
  ⟨⟨fun _ _ _ => rfl⟩, ⟨fun s b b' h => by
    have : b = b' := h
    subst this
    exact Iff.rfl⟩⟩

end Models

/-! ## Premise C: common control (from `Lex.Adjudication`) -/

section ControlTogether

variable {W : World} {C : Contract W}

/-- **Premise C: beings under common control are bad together** (from `Lex.Adjudication`). Copies of one lineage (premise L,
`LineageControl`), and beings with one controller (`Control.Same`), turn bad in the same states: the controller
decides for all of them (premise I applied to the controller, `Lineages.liability_follows_decider`). -/
def ControlTogether (C : Contract W) (K : Control C) : Prop :=
  ∀ s b b', K.Same b b' → (C.bad s b ↔ C.bad s b')

/-- Premise C contains premise L: copies of one lineage are bad together. -/
theorem ControlTogether.lineageControl {K : Control C} (h : ControlTogether C K) :
    LineageControl C :=
  ⟨fun s b b' hl => h s b b' (Or.inl hl)⟩

end ControlTogether

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Minimizes := Lex.Minimizes
@[deprecated (since := "2026-12-11")] alias Maximizes := Lex.Maximizes

/-! ## The disinterested vote (from `Lex.CorporationsIII`) -/

/-- **Disinterested holders adopt exactly the value-raising proposals, under any quota.** Voters `J` with positive
votes `x` and positive residual shares `θ`, and no other stake; a proposal changing the residual by `Δ` passes when
the votes of those it gains exceed the share `q ∈ [0, 1)` of all votes. It passes iff `Δ > 0`. This is the majority
of the disinterested ("of the minority") as a sorting test. -/
theorem disinterested_adopts_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x θ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hθ : ∀ i ∈ J, 0 < θ i) {q Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ := by
  have htot : 0 < ∑ i ∈ J, x i := Finset.sum_pos hx hJ
  by_cases hΔ : 0 < Δ
  · have hall : J.filter (fun i => 0 < θ i * Δ) = J :=
      Finset.filter_true_of_mem fun i hi => mul_pos (hθ i hi) hΔ
    rw [hall]
    simp only [hΔ, iff_true]
    nlinarith
  · have hnone : J.filter (fun i => 0 < θ i * Δ) = ∅ := by
      refine Finset.filter_false_of_mem fun i hi h => hΔ ?_
      by_contra h'
      rw [not_lt] at h'
      nlinarith [hθ i hi]
    rw [hnone, Finset.sum_empty]
    simp only [hΔ, iff_false, not_lt]
    exact mul_nonneg hq0 htot.le

end Lex.Corporations
