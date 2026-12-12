/-
Lex.CorporationsII: partnerships; distributions and fraudulent transfers; non-profits and cooperatives; entities with
no beings behind them; owners beyond the residual and codetermination.
Articles 004.26, 004.54, 004.56 and 004.57. Moved to the core: the tool of
section 1, now `Contract.Sorting` (the old names are deprecated aliases at the end); premise ST (`Stripping`) is now an
abbreviation of the core's `Contract.RegressiveTransfer`.

Imports `Lex.Securities` (its models; `Alloc`, `gated`, `InsiderTrades`, `netGain_nonpos` are now the core's
`Contract.Alloc`, `Contract.gated`, `Contract.RegressiveTransfer`, `Contract.netGain_nonpos`), which brings in
`Lex.Insolvency` (the model builders `mk3u`, `mkT`; `Waste` and `Choice` are now `Contract.Waste`,
`Contract.Choice`), `Lex.Corporations`
and `Lex.Contracts`; and `Lex.Lineages` (`ownership_rejected`). Premises: the veil (`Contract.Justified`, the one
normative axiom); W2 (`World.entity_backed`: every legal entity has beings behind it); G and G3 (every model has three
actors and one bad actor per state); I (I1, I2); the core's one transfers premise (`Contract.Transfers`), read here as
prices, terms, side payments and buy-outs moving value among partners, owners, creditors, donors and workers. Every
result holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise.

**Tool** (section 1; now in the core). A *sorting* (`Contract.Sorting v ok`): a test `ok` that every item of
no negative value passes and every item of no positive value fails. The rule that applies the test corrects every
other rule (`Sorting.waste`): every chooser rejects a rule that errs against it, given transfers
(`Sorting.not_justified`), the utilitarian without them (`Sorting.not_superior`). Each section below derives which
test sorts, and the veil then picks the test: the solvency test, the avoidance test, Hansmann's test, the patrons'
test, the codetermination test.

**Derived.**
* (a) **Partnerships** (004.26). Unlimited liability toward voluntary creditors is a term they price: at the fair price
  the partners' mean is the same under both liabilities (`form_price_neutral`, the core's `Corporations.priced_mean`),
  and the cautious partner prefers the limited one (`Corporations.Priced.prefers`): so the veil does not choose a form,
  it lets the founders choose (premise MN, `Menu`: `Menu.prefers_left`, `Menu.not_justified_left`). The defaults are
  majoritarian: the default that most firms would choose minimizes the cost of opting out (`optOut_eq`,
  `majoritarian_default_iff`); with partners not identifiable ex ante the default split is the same per unit of
  agreed contribution: proportional (`proportional_split`), equal where contributions are equal or none are agreed
  (`symmetric_split`); unanimity with side payments adopts exactly the changes that raise the partners' total
  (`unanimity_adopts_iff`, `side_payments`), majority may adopt a loss (`majority_can_waste`), and majority for
  fundamental changes is rejected given transfers (`majorityFundamental_not_justified`). Ordinary business, ranked by
  the residual, is unanimous anyway (`Corporations.owner_ranks_by_residual`): majority there loses nothing.
* (b) **Distributions** (004.54). A distribution is a transfer: the total is unchanged (`distribution_total`); it
  harms creditors exactly when it leaves the entity unable to pay (`creditors_harmed_iff`), and is harmless exactly
  under the solvency test (`harmless_iff`): the test is the least restrictive rule that never lowers creditors'
  recovery. Legal capital blocks harmless distributions (`capital_blocks_harmless`). With the solvency test as the
  sorting, the law without a test and the legal-capital rule are both rejected (`noTest_not_justified`,
  `capitalRule_not_justified`; every chooser given transfers). Where the creditors who lose are involuntary and worse
  off than the owners (premise ST, `Stripping`), the law without a test is rejected even with no deadweight loss
  (`Stripping.not_justified`). Under I1 an owner near insolvency strips (`selfish_strips`); a director liable for
  repayment and a fine is deterred exactly when the expected sanction covers the gain (`director_deterred_iff`).
* (c) **Fraudulent transfers** (004.54). A transfer to an insider harms creditors exactly when it is for less than
  equivalent value and leaves the transferor unable to pay (`transfer_harm_iff`, UVTA's constructive-fraud test
  derived); one at equivalent value never harms (`equivalent_value_harmless`); avoiding the excess restores the
  creditors (`avoidance_restores`), so a good-faith transferee keeps what it gave. Without avoidance, or with avoidance
  of every insider transfer, the law is rejected (`noAvoidance_not_justified`, `overAvoidance_not_justified`).
* (d) **Non-profits** (004.56(a); Hansmann 1980). Where buyers or donors cannot verify quality, a residual claimant
  delivers none (`fp_shirks`, `selfish_shirks`) and the market fails; under the non-distribution constraint the revenue
  goes into the output (`np_spends`), which adds value iff `c < v (1 - σ)` (`np_gain_iff`); where quality is
  verifiable, the for-profit form beats the non-profit whenever the non-profit has slack (`fp_beats_np`). The
  non-profit form is justified there and only there (`nonprofitBan_not_justified`, `nonprofitMandate_not_justified`),
  and the constraint must be enforced, or the form collapses to a residual claimant (`fp_shirks` again).
* (e) **Cooperatives** (004.56(b); Hansmann 1996). Giving ownership to the patron class `i` costs the contracting
  costs of the others plus its own ownership costs (`ownCost_eq`); the cheapest owner is the class with the highest
  contracting cost net of ownership cost (`ownership_efficient_iff`), with equal ownership costs the class whose
  contracting costs are highest (`coop_of_highest`). A law that confines ownership to investors is rejected where
  another class is cheaper (`investorOnly_not_justified`).
* (f) **Entities with no beings behind them** (004.56(c)). W2 gives every entity beings who answer for it
  (`attachment_exists`, `no_memberless`). A program holding assets with no being answering for it is an assetless
  vehicle for whoever sets it running: they take no more care than if no harm were possible (`unattached_more_risk`),
  while full liability of the founders or controllers restores efficient care (`attached_efficient_iff`). Recognizing
  it as a shield is the tort shield the veil rejects (`unattachedProgram_not_justified`, under premise R of
  `Lex.Corporations`). A program with standing is a being, and no founder owns it (`founder_not_owner`, from
  `Lex.Lineages`).
* (g) **Owners beyond the residual; codetermination** (004.57). With other claims fixed, owners' control is efficient
  (`contract_protection_efficient`); where workers hold a residual stake too, owner control may destroy value
  (`owner_control_can_waste`), and a board weighting each class's stake is efficient for every decision iff the
  weights per unit of stake are equal (`equal_weights_efficient`, `weights_efficient_iff`): voice in proportion to the
  risk borne. With the codetermination test as the sorting (`ok`: the voice avoids more loss than it costs), both a
  mandate everywhere and a ban everywhere are rejected (`codeterminationMandate_not_justified`,
  `codeterminationBan_not_justified`); the legislature's general rule is then the majoritarian default
  (`majoritarian_default_iff`). Owners who want more than the residual disagree (`owners_disagree`): no unanimity.

**Premises introduced**, each consistent with every axiom and G3 in a model of section 9, and needed where shown:
* `Contract.Sorting` with `Contract.Alloc`: consistent, with an erring rule rejected (`Models.sorting_lets_through`,
  `Models.sorting_stops`); the error is needed (`Securities.Models.alloc_needed`); transfers are needed for the
  every-chooser form (`Insolvency.Models.transfers_needed`).
* MN `Menu`: consistent (`Models.menu_consistent`); needed (`Models.menu_needed`: when one group's choice of form
  takes from a being who cannot price it, the single-form law is justified).
* ST `Stripping` (the core's `Contract.RegressiveTransfer`, was `Securities.InsiderTrades`): consistent
  (`Securities.Models.insider_consistent`); the zero-sum clause needed (`Securities.Models.insider_split`).
* Reused: `Corporations.Reciprocal`, `Corporations.Insured` (`Corporations.Models.tort_consistent`);
  `Contract.HarmInBadHands` (`Lineages.Models.harm_consistent`); `Contract.Choice`
  (`Insolvency.Models.choice_consistent`).

**Not derivable, and the rank suggested** (all below the veil; no rule above the veil is added).
1. Without transfers, every sorting result holds for the utilitarian only (`Sorting.not_superior`). DEFAULT: the
   tests (solvency, avoidance, Hansmann, patrons, codetermination).
2. Where distributions are pure transfers to owners from voluntary creditors who price them (no deadweight, no
   involuntary creditor), the veil is indifferent: the solvency test is then the DEFAULT, by the cascade's simplicity
   step (one test for every entity).
3. The look-back period for avoidance, the solvency margin, the codetermination threshold (firm size, share of seats):
   DEFAULTs for the legislature within the derived tests.
4. How owners decide when they want more than the residual: no unanimity (`owners_disagree`). DEFAULT: one share,
   one vote (the residual majority step), with exit and fair exit.

**Choices made**: the solvency test with directors'
liability replaces legal capital; avoidance of insider transfers for less than equivalent value when insolvent, with
the good-faith transferee protected to the value it gave; partnership defaults: shares in proportion to agreed
contributions (equal where none are agreed), unanimity for fundamental changes, majority for ordinary business; the
non-profit form open to every purpose, never mandated, its constraint enforced by a public supervisor; free choice of
form and of owner class (cooperatives, mutuals, partnerships, employee ownership); every entity and every program
holding assets attached to beings who answer for it (founders until registration names controllers); codetermination
as an opt-out DEFAULT where workers hold uncovered firm-specific stakes, never a mandate. Departures from existing law: AktG § 57/GmbHG § 30
legal capital is not adopted; nor is MitbestG's mandatory parity (an opt-out default instead).
-/

import Lex.Securities
import Lex.Lineages

open Finset Filter

namespace Lex.CorporationsII

open Contract (Alloc gated Waste Choice Sorting)
open Corporations (EfficientCare cappedCost)

/-! ## 1. The tool: a sorting

A test `ok` *sorts* the items when every item that passes is of no negative value and every item that fails is of no
positive value. Applied as a rule (an item goes ahead exactly when it passes), it corrects every other rule in the
sense of `Contract.Alloc.waste_of`: the veil rejects any rule that errs against it somewhere.

The tool, first written here, is now in the core: `Contract.Sorting`, with
`Sorting.waste`, `Sorting.not_justified`, `Sorting.not_superior`, `Sorting.all_not_justified` and
`Sorting.none_not_justified`. The old names are deprecated aliases (end of the module). -/

/-! ## 2. (004.26) Partnerships

**The form.** A general partnership is an entity whose members answer for its debts without limit. Toward voluntary
creditors, the liability is a term of the loan: at the fair price, the partners' mean is the same under either
liability (`form_price_neutral`), so the choice between them is the partners' (risk-sharing, Corporations (a)); toward
involuntary creditors, Corporations (b) already makes every entity answer with its assets and insurance. The veil
therefore does not choose a form; it lets the founders choose: a law offering both forms (`Menu`) is weakly preferred
to a law offering either alone, strictly where some founders do better with the form the other law forbids.

**The defaults.** A default term binds those who do not contract around it; contracting around costs `κ` per firm. The
default that the largest number of firms would choose minimizes the total cost (`majoritarian_default_iff`: Ayres and
Gertner 1989; Goetz and Scott 1985). Behind the veil no partner is identifiable, so the default split is the same for
every partner, or for every unit of agreed contribution: shares in proportion to agreed contributions
(`proportional_split`), equal shares where none are agreed (`symmetric_split`). Fundamental changes (new partners, a
change of purpose, a sale of the business) move value between partners; unanimity with side payments adopts exactly
the changes that raise the partners' total (`unanimity_adopts_iff`), majority may adopt a loss (`majority_can_waste`),
and majority for fundamental changes is rejected given transfers (`majorityFundamental_not_justified`). Ordinary
business is ranked by the residual by every partner alike (`Corporations.owner_ranks_by_residual`), so majority (or any
single managing partner) decides it without loss. -/

section PartnershipsClean

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

/-- **The form is price-neutral toward voluntary creditors.** If creditors charge the fair price `k` of the shortfall
that limited liability shifts to them, an investor's mean outcome with limited liability equals its mean with
unlimited liability (a partner's): the choice of form changes who bears the tail, not the mean (`Corporations.
priced_mean`). -/
theorem form_price_neutral {w c k : ℝ} {r : σ → ℝ}
    (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * Corporations.shortfall c (r s)) :
    ∑ s ∈ S, π s * (w + max (r s) (-c) - k) = ∑ s ∈ S, π s * (w + r s) :=
  Corporations.priced_mean hk

/-- The cost of opting out of the default `d`: every firm of type `j ≠ d` (there are `n j` of them) pays `κ` to
contract around it. -/
def optOut {ι : Type*} [DecidableEq ι] (J : Finset ι) (n : ι → ℝ) (κ : ℝ) (d : ι) : ℝ :=
  ∑ j ∈ J, if j = d then 0 else κ * n j

/-- **The cost of a default** is `κ` times the number of firms that want something else. -/
theorem optOut_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {n : ι → ℝ} {κ : ℝ} {d : ι} (hd : d ∈ J) :
    optOut J n κ d = κ * (∑ j ∈ J, n j - n d) := by
  have e : ∀ j, (if j = d then (0 : ℝ) else κ * n j) = κ * n j - (if j = d then κ * n j else 0) := by
    intro j
    split_ifs <;> ring
  unfold optOut
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_ite_eq' J d, ← Finset.mul_sum]
  simp only [hd, ↓reduceIte]
  ring

/-- **Majoritarian defaults (Ayres–Gertner).** With a positive cost of contracting around, a default `d` costs no more
than `d'` exactly when at least as many firms want `d` as want `d'`: the default the most firms would choose is the
cheapest. -/
theorem majoritarian_default_iff {ι : Type*} [DecidableEq ι] {J : Finset ι} {n : ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {d d' : ι} (hd : d ∈ J) (hd' : d' ∈ J) : optOut J n κ d ≤ optOut J n κ d' ↔ n d' ≤ n d := by
  rw [optOut_eq hd, optOut_eq hd', mul_le_mul_iff_of_pos_left hκ, sub_le_sub_iff_left]

/-- **The default split is equal.** A default that cannot tell the partners apart (behind the veil no partner is
identifiable, and equal rights) gives each the same share; shares adding up to one are then `1 / n` each. -/
theorem symmetric_split {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hsum : ∑ i, α i = 1) (hsym : ∀ i j, α i = α j)
    (i : Fin n) : α i = 1 / n := by
  have h : (n : ℝ) * α i = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun j _ => hsym j i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  linarith

/-- **Where agreed contributions differ, the symmetric default is proportional.** If the default gives the same share
per unit of agreed contribution (behind the veil no unit of contribution can be told from another), and the shares
add up to one, each partner's share is its contribution over the total. With equal contributions this is
`symmetric_split`. -/
theorem proportional_split {n : ℕ} {c α : Fin n → ℝ} {k : ℝ} (hpos : 0 < ∑ i, c i) (hsum : ∑ i, α i = 1)
    (hk : ∀ i, α i = k * c i) (i : Fin n) : α i = c i / ∑ j, c j := by
  have h : k * ∑ j, c j = 1 := by
    rw [Finset.mul_sum, ← hsum]
    exact Finset.sum_congr rfl fun j _ => (hk j).symm
  rw [hk i, eq_div_iff hpos.ne']
  calc k * c i * ∑ j, c j = c i * (k * ∑ j, c j) := by ring
    _ = c i := by rw [h, mul_one]

/-- **Side payments make every partner gain from a change that raises the total.** If the partners' gains from a
change add up to something positive, a budget-balanced set of side payments gives every partner a positive gain. -/
theorem side_payments {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {g : ι → ℝ} (hg : 0 < ∑ j ∈ J, g j) :
    ∃ τ : ι → ℝ, ∑ j ∈ J, τ j = 0 ∧ ∀ j ∈ J, 0 < g j + τ j := by
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  refine ⟨fun j => (∑ k ∈ J, g k) / J.card - g j, ?_, fun j _ => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : (J.card : ℝ) * ((∑ k ∈ J, g k) / J.card) = ∑ k ∈ J, g k := by
      field_simp
    linarith
  · have e : g j + ((∑ k ∈ J, g k) / J.card - g j) = (∑ k ∈ J, g k) / J.card := by ring
    show 0 < g j + ((∑ k ∈ J, g k) / J.card - g j)
    rw [e]
    exact div_pos hg hc

/-- **Unanimity with side payments adopts exactly the changes that raise the partners' total (Coase).** Every partner
consents (strictly gains, I1) under some budget-balanced side payments iff the gains add up to something positive. -/
theorem unanimity_adopts_iff {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {g : ι → ℝ} :
    (∃ τ : ι → ℝ, ∑ j ∈ J, τ j = 0 ∧ ∀ j ∈ J, 0 < g j + τ j) ↔ 0 < ∑ j ∈ J, g j := by
  constructor
  · rintro ⟨τ, hτ, hpos⟩
    have h := Finset.sum_pos (fun j hj => hpos j hj) hJ
    rw [Finset.sum_add_distrib, hτ, add_zero] at h
    exact h
  · exact side_payments hJ

/-- **Majority may adopt a loss.** Two of three partners gain one each, the third loses five: a majority gains, and
the partners' total falls. -/
theorem majority_can_waste : ∃ g : Fin 3 → ℝ, 0 < g 0 ∧ 0 < g 1 ∧ ∑ j, g j < 0 :=
  ⟨fun j => if j = 2 then -5 else 1, by norm_num, by norm_num, by simp [Fin.sum_univ_three]; norm_num⟩

end PartnershipsClean

section PartnershipsVeil

variable {W : World} {C : Contract W}

/-- **Premise MN: a menu of forms.** Under `lM` the founders may choose either form; under `lA` and `lB` only one is
allowed. Each group chooses the form that serves it (I1), and the form chosen takes nothing from a being who cannot
price it (voluntary creditors price it; involuntary creditors are protected whatever the form, Corporations (b)): no
being is worse off under the menu than under either single-form law. -/
structure Menu (C : Contract W) (lA lB lM : C.Law) : Prop where
  geA : ∀ s b, C.welfare lA s b ≤ C.welfare lM s b
  geB : ∀ s b, C.welfare lB s b ≤ C.welfare lM s b

/-- **The menu is weakly preferred to the first single form (every chooser).** -/
theorem Menu.prefers_left {lA lB lM : C.Law} (h : Menu C lA lB lM) : C.Prefers lM lA :=
  Contract.prefers_of_le h.geA

/-- **The menu is weakly preferred to the second single form (every chooser).** -/
theorem Menu.prefers_right {lA lB lM : C.Law} (h : Menu C lA lB lM) : C.Prefers lM lB :=
  Contract.prefers_of_le h.geB

/-- **A law allowing one form only is not justified** where the menu is feasible and some founders do better, in
some state, with the form it forbids (every chooser; the utilitarian strictly). -/
theorem Menu.not_justified_left {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lA s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lA :=
  Contract.not_justified_of_superior hf (Contract.superior_of_paretoBetter ⟨h.geA, hlt⟩)

/-- **The same for the other single form.** -/
theorem Menu.not_justified_right {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lB s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lB :=
  Contract.not_justified_of_superior hf (Contract.superior_of_paretoBetter ⟨h.geB, hlt⟩)

variable {G : Finset W.Being} {lU lM : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {g : C.State → ι → ℝ} {maj : C.State → ι → Prop}

/-- **Majority for fundamental changes is rejected (every chooser, given transfers).** The items are the fundamental
changes proposed; `g s i` is the partners' total gain from change `i`. Under unanimity with side payments a change is
made exactly when it raises the total (`unanimity_adopts_iff`), so that law is the efficient allocation; a majority
rule that makes some change lowering the total is then not justified. -/
theorem majorityFundamental_not_justified (hM : Alloc C G lM I base g maj)
    (hU : Alloc C G lU I base g fun s i => 0 < g s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b)
    (herr : ∃ s, ∃ i ∈ I, maj s i ∧ g s i < 0) (hT : Contract.Transfers C G) (hf : lU ∈ C.feasible) :
    ¬ C.Justified lM := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Contract.Alloc.not_justified hM hU hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩ hT hf

end PartnershipsVeil

/-! ## 3. (004.54) Distributions, capital maintenance, fraudulent transfers

An entity holds assets `A` and owes `D`. A distribution `d ≥ 0` to the owners leaves the creditors `min (A - d) D`
and the owners `d + max (A - d - D) 0`; the two add up to `A` whatever `d` is (`distribution_total`): a distribution
moves value, it does not make it. It lowers the creditors' recovery exactly when it is positive and leaves the entity
unable to pay (`creditors_harmed_iff`), and leaves it unchanged exactly when it passes the solvency test `d ≤ A - D`
(`harmless_iff`). So the solvency test is the least restrictive rule that never lowers the creditors' recovery; legal
capital (a test `d ≤ A - D - K` with `K > 0`) blocks harmless distributions (`capital_blocks_harmless`).

Why the veil cares, beyond the transfer: a distribution that strips an insolvent entity destroys value (the going
concern is broken up, assets are sold at fire-sale prices, the gamble for resurrection of `Lex.Insolvency` (d)
follows), and one within the solvency limit lets owners put idle funds to better use (Jensen 1986). The solvency test
then *sorts* the distributions, and both the law without a test and the legal-capital rule err against it
(`noTest_not_justified`, `capitalRule_not_justified`). Where the losers are involuntary creditors, worse off than the
owners who gain, stripping is a regressive transfer (premise ST): it is rejected with no loss of value at all.

A transfer `t` to an insider for a consideration `v` changes the transferor's assets by `v - t`. It harms the
creditors exactly when `v < t` and the transferor cannot pay afterwards (`transfer_harm_iff`): UVTA § 5(a)'s
constructive fraud ("without receiving a reasonably equivalent value", "insolvent at that time or became insolvent as
a result"), derived. Avoiding the excess `t - v` restores the creditors (`avoidance_restores`); the transferee keeps
the value it gave. -/

section DistributionsClean

/-- **A distribution moves value; it does not make it.** Creditors' recovery plus owners' take is the assets. -/
theorem distribution_total (A D d : ℝ) : min (A - d) D + (d + max (A - d - D) 0) = A := by
  rcases le_total D (A - d) with h | h
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring

/-- **A distribution harms the creditors exactly when it leaves the entity unable to pay.** For `d ≥ 0`, the
creditors' recovery falls iff `d > 0` and the assets left are below the debts. -/
theorem creditors_harmed_iff {A D d : ℝ} (hd : 0 ≤ d) : min (A - d) D < min A D ↔ 0 < d ∧ A - d < D := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h0
      have : d = 0 := le_antisymm (not_lt.1 h0) hd
      subst this
      simp at h
    · by_contra h1
      rw [min_eq_right (not_lt.1 h1), min_eq_right (by linarith [not_lt.1 h1])] at h
      exact lt_irrefl _ h
  · rintro ⟨hd0, hlt⟩
    rw [min_eq_left hlt.le]
    exact lt_min (by linarith) hlt

/-- **The solvency test is exactly the harmless distributions.** For `d ≥ 0`, the creditors' recovery is unchanged
iff `d = 0` or `d ≤ A - D`: the least restrictive rule that never lowers the creditors' recovery allows every
distribution that leaves the debts covered, and no other. -/
theorem harmless_iff {A D d : ℝ} (hd : 0 ≤ d) : min (A - d) D = min A D ↔ d = 0 ∨ d ≤ A - D := by
  have hle : min (A - d) D ≤ min A D := min_le_min (by linarith) le_rfl
  constructor
  · intro h
    by_cases h0 : d = 0
    · exact Or.inl h0
    · right
      by_contra h1
      have := (creditors_harmed_iff (A := A) (D := D) hd).2
        ⟨lt_of_le_of_ne hd (Ne.symm h0), by linarith [not_le.1 h1]⟩
      rw [h] at this
      exact lt_irrefl _ this
  · rintro (h0 | h1)
    · subst h0
      simp
    · exact le_antisymm hle (not_lt.1 fun h => by linarith [((creditors_harmed_iff hd).1 h).2])

/-- **Legal capital blocks harmless distributions.** If the entity can pay its debts with something to spare, a
capital rule with stated capital `K > 0` forbids a positive distribution that leaves the creditors' recovery
unchanged. -/
theorem capital_blocks_harmless {A D K : ℝ} (hK : 0 < K) (hs : D < A) :
    ∃ d, 0 < d ∧ min (A - d) D = min A D ∧ A - D - K < d :=
  ⟨A - D, by linarith, (harmless_iff (by linarith)).2 (Or.inr le_rfl), by linarith⟩

/-- **A transfer harms the creditors exactly when it is for less than equivalent value and leaves the transferor
unable to pay** (UVTA § 5(a), derived). The transferor gives `t` and receives `v`. -/
theorem transfer_harm_iff {A D t v : ℝ} : min (A - t + v) D < min A D ↔ v < t ∧ A - t + v < D := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h1
      have := min_le_min (show A ≤ A - t + v by linarith [not_lt.1 h1]) (le_refl D)
      linarith
    · by_contra h2
      rw [min_eq_right (not_lt.1 h2)] at h
      linarith [min_le_right A D]
  · rintro ⟨hv, hlt⟩
    rw [min_eq_left hlt.le]
    exact lt_min (by linarith) hlt

/-- **A transfer for equivalent value never harms the creditors.** -/
theorem equivalent_value_harmless {A D t v : ℝ} (h : t ≤ v) : ¬ min (A - t + v) D < min A D :=
  fun hh => absurd (transfer_harm_iff.1 hh).1 (not_lt.2 h)

/-- **Avoiding the excess restores the creditors**: recovering `t - v` from the transferee puts the creditors where
they were, and leaves the transferee the value it gave. -/
theorem avoidance_restores (A D t v : ℝ) : min (A - t + v + (t - v)) D = min A D := by
  rw [show A - t + v + (t - v) = A by ring]

/-- **Directors' liability deters an unlawful distribution exactly when the expected sanction covers the gain**
(`Corporations.divert_deterred_iff`): a director gaining `g` per unit distributed, liable with chance `q` to repay
with a fine `f` per unit, distributes nothing beyond the limit iff `g ≤ q (1 + f)`. -/
theorem director_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

end DistributionsClean

section DistributionsVeil

variable {W : World} {C : Contract W}

/-- **Under I1 an owner near insolvency strips** (`Contract.Choice`): if distributing (`a`) pays it `d > 0` more than
keeping the funds in the entity (`a'`), as when the creditors bear the shortfall, a self-interested owner does not
keep them. -/
theorem selfish_strips {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p d : ℝ}
    (h : Choice C l s b a a' p d) (hb : W.actor b) (hs : C.selfish s b) (hd : 0 < d) : C.act l s b ≠ a' :=
  h.takes hb hs hd

/-- **Under I1 a liable director refrains** when approving the distribution costs it more in expected liability than
it gains (`g < 0`). -/
theorem liable_director_refrains {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}
    (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) : C.act l s b ≠ a :=
  h.declines hb hs hg

variable {G : Finset W.Being} {lN lK lS : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {d : C.State → ι → ℝ} {slack : C.State → ℝ}

/-- **The law without a solvency test is rejected (every chooser, given transfers).** The items are the
distributions proposed; distribution `i` in state `s` is `d s i`, and the entity's slack (assets less debts) is
`slack s`. The solvency test sorts: distributions within the slack are of no negative value (the owners' better use of
funds), those beyond it of no positive value (stripping). If some distribution beyond the slack destroys value, the
law that lets every distribution through is not justified where the test is feasible. -/
theorem noTest_not_justified (hS : Sorting v fun s i => d s i ≤ slack s)
    (hN : Alloc C G lN I base v fun _ _ => True) (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) :
    ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified hN hE hout ⟨s, i, hi, not_le.2 h1, h2⟩ hT hf

/-- **The legal-capital rule is rejected (every chooser, given transfers).** It allows a distribution only within the
slack less the stated capital `K`. If some distribution within the slack but beyond `slack - K` is of positive
value, the capital rule errs against the solvency test and is not justified where the test is feasible. -/
theorem capitalRule_not_justified {K : ℝ} (hS : Sorting v fun s i => d s i ≤ slack s)
    (hX : Alloc C G lK I base v fun s i => d s i ≤ slack s - K)
    (hE : Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i) (hT : Contract.Transfers C G)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lK := by
  obtain ⟨s, i, hi, h1, h2, h3⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr ⟨h2, not_le.2 h1, h3⟩⟩ hT hf

/-- **Premise ST: stripping as a regressive transfer.** The core's `Contract.RegressiveTransfer` (written in
`Lex.Securities` as `InsiderTrades`, now in the core), read here as a distribution (or
transfer to insiders) that takes from involuntary creditors at or below `m` and gives to owners at or above `m`,
gaining at most what it takes, someone losing somewhere. -/
abbrev Stripping (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop :=
  Contract.RegressiveTransfer C G lA lB m

/-- **Stripping from involuntary creditors is rejected with no loss of value at all (every chooser).** Under premise
ST the law with the solvency test (or avoidance) is superior, and the law without it is not justified. -/
theorem Stripping.not_justified {lA lB : C.Law} {m : ℝ} (h : Stripping C G lA lB m) (hB : lB ∈ C.feasible) :
    ¬ C.Justified lA :=
  Contract.RegressiveTransfer.not_justified h hB

variable {t val debt assets : C.State → ι → ℝ}

/-- **The law without avoidance of fraudulent transfers is rejected (every chooser, given transfers).** The items are
transfers to insiders: `t` given, `val` received, `assets` and `debt` of the transferor. The avoidance test (a transfer
stands unless it is for less than equivalent value and leaves the transferor unable to pay: `transfer_harm_iff`)
sorts; if some transfer that fails it destroys value, the law that lets every transfer stand is not justified. -/
theorem noAvoidance_not_justified
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hN : Alloc C G lN I base v fun _ _ => True)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ v s i < 0)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lN := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.all_not_justified hN hE hout ⟨s, i, hi, not_not.2 h1, h2⟩ hT hf

/-- **Avoiding every insider transfer is rejected too (every chooser, given transfers)**: a rule that avoids every
transfer to an insider errs where an insider transfer that passes the test is of positive value (a loan, a sale at
value, a rescue). -/
theorem overAvoidance_not_justified
    (hS : Sorting v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hX : Alloc C G lK I base v fun _ _ => False)
    (hE : Alloc C G lS I base v fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ 0 < v s i)
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) : ¬ C.Justified lK :=
  hS.none_not_justified hX hE hout herr hT hf

end DistributionsVeil

/-! ## 4. (004.56(a), (b)) Non-profits and cooperatives

**Hansmann (1980).** A provider receives `P > 0` (a price, a donation) to produce quality `q` at unit cost `c > 0`;
buyers value quality at `v` a unit. Where quality cannot be verified, a residual claimant's take `P - c q` is highest
at `q = 0` (`fp_shirks`; under I1, `selfish_shirks`): buyers who foresee this pay nothing, and the market fails. Under
the non-distribution constraint the controller cannot take the residual, so what is not lost in slack (a share `σ`:
perquisites, inefficiency) goes into the output: `q = (1 - σ) P / c` (`np_spends`). The non-profit then adds value iff
`c < v (1 - σ)` (`np_gain_iff`). Where quality is verifiable, a for-profit delivers `P / c` and beats the non-profit
whenever `σ > 0` (`fp_beats_np`). The non-profit form is justified where quality is unverifiable (and the slack
small), and only there; and an unenforced constraint returns the controller to `fp_shirks`.

**Cooperatives (Hansmann 1996).** Patron classes `j` (investors, buyers, sellers, workers) each deal with the firm
either by contract, at contracting cost `m j` (market power, lock-in, asymmetric information), or as its owners, at
ownership cost `o j` (monitoring, collective decision). Ownership by `i` costs the others' contracting plus `i`'s
ownership (`ownCost_eq`); the cheapest owner is the class with the largest `m i - o i` (`ownership_efficient_iff`). -/

section NonprofitsClean

/-- The quality a non-profit delivers: what is not lost in slack, spent on output. -/
noncomputable def npQuality (c σ P : ℝ) : ℝ := (1 - σ) * P / c

/-- What the buyers (donors) get from a non-profit, net of what they pay. -/
noncomputable def npSurplus (v c σ P : ℝ) : ℝ := v * npQuality c σ P - P

/-- What the buyers get from a for-profit whose quality is verifiable (it delivers what is paid for). -/
noncomputable def fpSurplus (v c P : ℝ) : ℝ := v * (P / c) - P

/-- **A residual claimant delivers no unverifiable quality.** Its take `P - c q` is highest at `q = 0`. -/
theorem fp_shirks {P c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) : P - c * q ≤ P - c * 0 := by
  nlinarith

/-- **Under the constraint the revenue goes into the output**: the cost of the quality delivered is the revenue less
the slack. -/
theorem np_spends {c σ P : ℝ} (hc : c ≠ 0) : c * npQuality c σ P = (1 - σ) * P := by
  unfold npQuality
  field_simp

/-- **The non-profit adds value iff the value of quality net of slack exceeds its cost** (`P, c > 0`). -/
theorem np_gain_iff {v c σ P : ℝ} (hP : 0 < P) (hc : 0 < c) : 0 < npSurplus v c σ P ↔ c < v * (1 - σ) := by
  have e : npSurplus v c σ P = P / c * (v * (1 - σ) - c) := by
    unfold npSurplus npQuality
    field_simp
  rw [e, mul_pos_iff_of_pos_left (div_pos hP hc), sub_pos]

/-- **Where quality is verifiable, the for-profit beats the non-profit with any slack** (`P, c, v, σ > 0`). -/
theorem fp_beats_np {v c σ P : ℝ} (hP : 0 < P) (hc : 0 < c) (hv : 0 < v) (hσ : 0 < σ) :
    npSurplus v c σ P < fpSurplus v c P := by
  unfold npSurplus fpSurplus npQuality
  have e : v * ((1 - σ) * P / c) = v * (P / c) - σ * (v * (P / c)) := by ring
  have hpos : 0 < σ * (v * (P / c)) := by positivity
  linarith

/-- The cost of giving ownership to the class `i`: the others contract, `i` owns. -/
def ownCost {ι : Type*} [DecidableEq ι] (J : Finset ι) (m o : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ J, if j = i then o j else m j

/-- **The cost of ownership by `i`** is every class's contracting cost, less `i`'s, plus `i`'s ownership cost. -/
theorem ownCost_eq {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i : ι} (hi : i ∈ J) :
    ownCost J m o i = ∑ j ∈ J, m j - m i + o i := by
  have e : ∀ j, (if j = i then o j else m j) = m j + (if j = i then o j - m j else 0) := by
    intro j
    split_ifs <;> ring
  unfold ownCost
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq' J i]
  simp only [hi, ↓reduceIte]
  ring

/-- **The cheapest owner (Hansmann).** Ownership by `i` costs no more than by `i'` iff `i`'s contracting cost net of
its ownership cost is at least `i'`'s. -/
theorem ownership_efficient_iff {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i i' : ι} (hi : i ∈ J)
    (hi' : i' ∈ J) : ownCost J m o i ≤ ownCost J m o i' ↔ m i' - o i' ≤ m i - o i := by
  rw [ownCost_eq hi, ownCost_eq hi']
  constructor <;> intro h <;> linarith

/-- **With equal ownership costs, the patrons whose contracting costs are highest should own** (cooperatives where
buyers or sellers face lock-in or market power, mutuals where policyholders face the insurer's hazard, employee
ownership where workers' specific investment is at stake). -/
theorem coop_of_highest {ι : Type*} [DecidableEq ι] {J : Finset ι} {m o : ι → ℝ} {i i' : ι} (hi : i ∈ J)
    (hi' : i' ∈ J) (ho : o i = o i') (hm : m i' ≤ m i) : ownCost J m o i ≤ ownCost J m o i' :=
  (ownership_efficient_iff hi hi').2 (by rw [ho]; linarith)

/-- **Hansmann in numbers.** With price `10`, unit cost `1`, value `2` a unit and slack `1/4`: the non-profit leaves
the donors `5`, which a for-profit cannot match where quality is unverifiable (it delivers nothing, and is not paid);
where quality is verifiable the for-profit leaves them `10`. -/
theorem hansmann_example : npSurplus 2 1 (1 / 4) 10 = 5 ∧ fpSurplus 2 1 10 = 10 := by
  unfold npSurplus fpSurplus npQuality
  norm_num

end NonprofitsClean

section NonprofitsVeil

variable {W : World} {C : Contract W}

/-- **Under I1 a residual claimant shirks on unverifiable quality** (`Contract.Choice`): if delivering nothing
(`a`) pays it `c q > 0` more than delivering `q` (`a'`), a self-interested controller does not deliver. -/
theorem selfish_shirks {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p c q : ℝ}
    (h : Choice C l s b a a' p (c * q)) (hb : W.actor b) (hs : C.selfish s b) (hcq : 0 < c * q) :
    C.act l s b ≠ a' :=
  h.takes hb hs hcq

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {unver : C.State → ι → Prop}

/-- **A ban on the non-profit form is rejected (every chooser, given transfers).** The items are the activities
(sectors, causes); `v s i` is what the non-profit form adds over the best for-profit form, and `unver s i` says that
quality there cannot be verified and the slack is small. Hansmann's test sorts (`np_gain_iff`, `fp_beats_np`): where it
passes the non-profit adds value, elsewhere it does not. If some activity passes and the form adds value, the ban is
not justified where Hansmann's rule is feasible. -/
theorem nonprofitBan_not_justified (hS : Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified hX hE hout herr hT hf

/-- **A mandate of the non-profit form is rejected too (every chooser, given transfers)**: it errs where quality is
verifiable and the non-profit's slack loses value (`fp_beats_np`). So the non-profit form, and any privilege it
carries, is justified where quality cannot be verified, and only there. -/
theorem nonprofitMandate_not_justified (hS : Sorting v unver) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v unver) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.all_not_justified hX hE hout herr hT hf

variable {cheaper : C.State → ι → Prop}

/-- **A law that confines ownership to investors is rejected (every chooser, given transfers).** The items are firms;
`v s i` is what ownership by the cheapest patron class saves over investor ownership (`ownership_efficient_iff`), and
`cheaper s i` says that some other class is the cheaper owner there. If in some firm another class is cheaper and
saves something, the investor-only law is not justified where free choice of the owner class is feasible. -/
theorem investorOnly_not_justified (hS : Sorting v cheaper) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v cheaper) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified hX hE hout herr hT hf

end NonprofitsVeil

/-! ## 5. (004.56(c)) Entities with no beings behind them

The starting point, axiomatized as W2 (`World.entity_backed`): every legal entity has beings behind it. A program that
holds assets (a decentralized autonomous organization, a smart contract with a treasury, an AI agent's wallet) is
either a being, if it has standing (004.05: then it holds rights and answers for itself, as any being), or not;
if not, the code may treat it as an entity only if it names beings behind it. The veil gives the reason. A program no
being answers for is an assetless vehicle for whoever set it running: they bear the cost of care and none of the harm,
so they take no more care than if no harm were possible (`unattached_more_risk`, the judgment-proof entity of
`Lex.Corporations` with no assets); attaching it to founders or controllers who answer in full restores efficient care
(`attached_efficient_iff`). A law recognizing the unattached program as a shield is the tort shield the veil rejects
(`unattachedProgram_not_justified`). The beings attached are the founders until a registration names controllers (the
least-cost avoiders: those whose acts set the program's risk). If the program has standing, no founder owns it
(`founder_not_owner`): the founder is guardian, principal or employer. -/

section Unbacked

/-- **W2 attaches every entity to beings**: there is a map choosing, for every entity, a being behind it who answers
for it. -/
theorem attachment_exists (W : World) : ∃ f : W.Entity → W.Being, ∀ e, f e ∈ W.members e :=
  ⟨fun e => (W.entity_backed e).some, fun e => (W.entity_backed e).some_mem⟩

/-- **No entity has no beings behind it** (W2). -/
theorem no_memberless (W : World) (e : W.Entity) : W.members e ≠ ∅ :=
  (W.entity_backed e).ne_empty

variable {X : Type*} {c q : X → ℝ} {h : ℝ}

/-- **A program no being answers for is taken with no care for its harm.** Those who set it running bear the cost of
care `c` and none of the expected harm `q · h` (`h > 0`); whatever they choose, the chance of harm is at least the
efficient one (`Corporations.judgmentProof_more_risk` with no assets). -/
theorem unattached_more_risk (hh : 0 < h) {xA xs : X} (hxA : Minimizes c xA) (hs : EfficientCare c q h xs) :
    q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hh (by rw [Corporations.assetless_subsidiary hh.le]; exact hxA) hs

/-- **Attached beings who answer in full take efficient care.** If founders or controllers bear the expected harm
(personal liability, or cover rated on care), their choice minimizes cost plus expected harm. -/
theorem attached_efficient_iff {x : X} : Minimizes (fun y => c y + q y * h) x ↔ EfficientCare c q h x :=
  Corporations.mandatoryInsurance_iff

end Unbacked

section UnbackedVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

/-- **Recognizing an unattached program as a shield is rejected** (every chooser weakly; the utilitarian strictly).
Read premise R of `Lex.Corporations` with `lL` the law that recognizes the program and leaves its victims to its
assets (none, so its founders choose `xA`, not the efficient `xs`), and `lM` the law that attaches it to beings who
answer, with cover: then `lM` is superior and `lL` not justified (`Corporations.tortShield_not_justified`). -/
theorem unattachedProgram_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare c q h xs) (hne : ¬ EfficientCare c q h xA) {lL lM : C.Law}
    (hR : Corporations.Reciprocal C G lL base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lM base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lM ∈ C.feasible) : C.Superior lM lL ∧ ¬ C.Justified lL :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

/-- **A program with standing is a being, and its founder does not own it** (`Lineages.ownership_rejected`):
under premise H (a bad owner harms the owned being), the law that lets the founder own it is not justified where a
relation the program can leave is feasible. -/
theorem founder_not_owner {lO lK : C.Law} {o b : W.Being} (h : Contract.HarmInBadHands C lO lK o b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lO :=
  Lineages.ownership_rejected h hK

end UnbackedVeil

/-! ## 6. (004.57) Owners beyond the residual; codetermination as a DEFAULT

`Lex.Corporations` (d): with every other claim fixed by contract, the owners, ranking actions by the residual, choose
the actions that maximize the entity's total value. Here the other claims are not all fixed. Workers who have made
firm-specific investments, and creditors near insolvency (`Lex.Insolvency` (d)), bear residual risk too: their payoff
`RW a` varies with the entity's decisions. Owners alone then maximize `RO`, not `RO + RW`, and may destroy value
(`owner_control_can_waste`: a closure that gains the owners one and costs the workers five). Two cures: protect the
stake by contract (tenure-tied severance), which fixes `RW` and restores the owners' efficiency
(`contract_protection_efficient`); or give the stake a voice. A board maximizing `wO RO + wW RW` is efficient for every
decision iff `wO = wW` (`weights_efficient_iff`): voice in proportion to the risk borne, a unit of stake a unit of
weight. Which cure is cheaper depends on the firm: the codetermination test (`ok`: the voice avoids more loss than its
decision cost) sorts firms, and both a mandate everywhere and a ban everywhere err against it
(`codeterminationMandate_not_justified`, `codeterminationBan_not_justified`). A legislature that must set one rule
for firms it cannot test one by one sets the majoritarian default (`majoritarian_default_iff`), from which a firm and
its workers may contract out together. -/

section CodeterminationClean

variable {A : Type*}

/-- **Equal weight per unit of stake is efficient.** A board maximizing `w RO + w RW` (`w > 0`) chooses exactly the
actions that maximize the total `RO + RW`. -/
theorem equal_weights_efficient (RO RW : A → ℝ) {w : ℝ} (hw : 0 < w) (a : A) :
    Maximizes (fun b => w * RO b + w * RW b) a ↔ Maximizes (fun b => RO b + RW b) a := by
  unfold Maximizes
  refine forall_congr' fun b => ?_
  dsimp only
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_iff_of_pos_left hw

/-- **Voice in proportion to the risk borne, and only that, is efficient for every decision.** With positive weights,
a board maximizing `wO RO + wW RW` chooses a total-maximizing action for every pair of stakes iff `wO = wW`. -/
theorem weights_efficient_iff {wO wW : ℝ} (hO : 0 < wO) (hW : 0 < wW) :
    (∀ (RO RW : Bool → ℝ) (a : Bool), Maximizes (fun b => wO * RO b + wW * RW b) a →
      Maximizes (fun b => RO b + RW b) a) ↔ wO = wW := by
  constructor
  · intro H
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e : wW * (wO / wW) = wO := by field_simp
      have key := H (fun b => if b then 1 else 0) (fun b => if b then 0 else wO / wW) false (fun b => by
        cases b <;> simp [e])
      have h1 := key true
      simp at h1
      have h2 : wO / wW < 1 := (div_lt_one hW).2 hlt
      linarith
    · have e : wO * (wW / wO) = wW := by field_simp
      have key := H (fun b => if b then 0 else wW / wO) (fun b => if b then 1 else 0) false (fun b => by
        cases b <;> simp [e])
      have h1 := key true
      simp at h1
      have h2 : wW / wO < 1 := (div_lt_one hO).2 hgt
      linarith
  · rintro rfl RO RW a h
    exact (equal_weights_efficient RO RW hO a).1 h

/-- **Owners alone may destroy value where others bear residual risk.** A closure (`true`) gains the owners one and
costs the workers' specific investment five: the owners choose it, and it does not maximize the total. -/
theorem owner_control_can_waste :
    Maximizes (fun b : Bool => if b then (1 : ℝ) else 0) true ∧
      ¬ Maximizes (fun b : Bool => (if b then (1 : ℝ) else 0) + (if b then 0 else 5)) true := by
  refine ⟨fun b => by cases b <;> norm_num, fun h => ?_⟩
  have := h false
  norm_num at this

/-- **Protection by contract restores the owners' efficiency.** If the workers' claim is fixed by contract at `F`
(tenure-tied severance covering their specific investment), an owner with any share `θ > 0` maximizes its payoff
exactly at the actions that maximize the total (`Corporations.owner_control_efficient`). -/
theorem contract_protection_efficient (RO : A → ℝ) {F θ w : ℝ} (hθ : 0 < θ) (a : A) :
    Maximizes (fun b => w + θ * RO b) a ↔ Maximizes (fun b => RO b + F) a := by
  rw [Corporations.owner_control_efficient F RO hθ a]
  unfold Maximizes
  exact forall_congr' fun b => by dsimp only; rw [add_comm F, add_comm F]

/-- **Owners who want more than the residual disagree.** With the same residual, an owner who values a social effect
of the action and one who values its opposite rank the actions oppositely: no unanimity (Hart and Zingales 2017). -/
theorem owners_disagree : ∃ R s₁ s₂ : Bool → ℝ,
    R false + s₁ false < R true + s₁ true ∧ R true + s₂ true < R false + s₂ false :=
  ⟨fun _ => 0, fun b => if b then 1 else 0, fun b => if b then 0 else 1, by norm_num, by norm_num⟩

end CodeterminationClean

section CodeterminationVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {passes : C.State → ι → Prop}

/-- **Mandatory codetermination everywhere is rejected (every chooser, given transfers).** The items are firms;
`v s i` is what the workers' voice adds (the loss it avoids, less its decision cost), and `passes s i` is the
codetermination test (the workers bear an uncovered residual stake and the voice avoids more than it costs). The test
sorts; where some firm fails it and the voice costs something (at-will workers without specific investment),
the mandate is not justified. -/
theorem codeterminationMandate_not_justified (hS : Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.all_not_justified hX hE hout herr hT hf

/-- **A ban on codetermination is rejected too (every chooser, given transfers)**: it errs where some firm passes the
test and the voice adds value (workers with uncovered firm-specific stakes, decisions no contract can fix). -/
theorem codeterminationBan_not_justified (hS : Sorting v passes) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, passes s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified hX hE hout herr hT hf

end CodeterminationVeil

/-! ## 7. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract of `Lex.Insolvency`'s builders over `Finance.Models.world` (three individuals, three equally
likely states, one bad actor in each: G3). -/

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)
open Securities.Models (gated_pos gated_neg)

/-! ### Model SO: a sorting, with both kinds of error rejected (sections 1, 3, 4, 6) -/

/-- The value of the one item (a distribution, a transfer, a form, a voice) in model SO: `3` in state `0` (it passes
the test), `−3` in state `1` (it fails), `0` in state `2` (it passes). -/
noncomputable def vS : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else if s = 1 then -3 else 0

/-- The test of model SO: the item passes except in state `1`. -/
def okS : Fin 3 → Unit → Prop := fun s _ => s ≠ 1

/-- **The test of model SO sorts.** -/
theorem sorting_S : Sorting vS okS := by
  refine ⟨fun s i h => ?_, fun s i h => ?_⟩
  · have h' : s ≠ 1 := h
    fin_cases s <;> simp_all [vS]
  · have h' : s = 1 := not_not.1 h
    subst h'
    norm_num [vS]

/-- Base of model SO₁: the test (`true`) adds `3` to being `0` in state `0`; the rule that lets everything through
(`false`) also adds `−3` in state `1`. -/
noncomputable def baseS1 : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, s, b => if s = 0 ∧ b = 0 then 13 else if s = 1 ∧ b = 0 then 7 else 10

/-- **Model SO₁: a sorting, with transfers and G3; the rule that lets everything through is rejected.** -/
theorem sorting_lets_through :
    Sorting vS okS ∧
    Alloc (mkT baseS1) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS (fun _ _ => True) ∧
    Alloc (mkT baseS1) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS ∧
    Contract.Transfers (mkT baseS1) Finset.univ ∧ ¬ (mkT baseS1).Justified (false, 0) ∧
    BadMinority (mkT baseS1) := by
  have hX : Alloc (mkT baseS1) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS
      (fun _ _ => True) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS1 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated True (vS s i)
    fin_cases s <;> simp +decide [baseS1, vS, gated, Fin.sum_univ_three] <;> norm_num
  have hE : Alloc (mkT baseS1) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS1 true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (okS s i) (vS s i)
    fin_cases s <;> simp +decide [baseS1, vS, okS, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨sorting_S, hX, hE, mkT_transfers baseS1, ?_, mk3u_badMinority⟩
  exact sorting_S.all_not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨1, (), Finset.mem_univ _, fun h => h rfl, by norm_num [vS]⟩ (mkT_transfers baseS1)
    (mkT_zero_feasible baseS1 true)

/-- Base of model SO₂: the test (`true`) as in SO₁; the rule that stops everything (`false`) gives everyone `10`. -/
noncomputable def baseS2 : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 13 else 10
  | false, _, _ => 10

/-- **Model SO₂: a sorting, with transfers and G3; the rule that stops everything is rejected.** -/
theorem sorting_stops :
    Alloc (mkT baseS2) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS (fun _ _ => False) ∧
    Alloc (mkT baseS2) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS ∧
    Contract.Transfers (mkT baseS2) Finset.univ ∧ ¬ (mkT baseS2).Justified (false, 0) ∧
    BadMinority (mkT baseS2) := by
  have hX : Alloc (mkT baseS2) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS
      (fun _ _ => False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS2 false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated False (vS s i)
    simp [baseS2, gated]
    norm_num
  have hE : Alloc (mkT baseS2) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vS okS := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseS2 true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (okS s i) (vS s i)
    fin_cases s <;> simp +decide [baseS2, vS, okS, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hX, hE, mkT_transfers baseS2, ?_, mk3u_badMinority⟩
  exact sorting_S.none_not_justified hX hE (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, (), Finset.mem_univ _, show (0 : Fin 3) ≠ 1 by decide, by norm_num [vS]⟩ (mkT_transfers baseS2)
    (mkT_zero_feasible baseS2 true)

/-! ### Model MN: a menu of forms (section 2) -/

/-- Welfare in model MN. Laws: `0` allows the corporate form only, `1` the partnership only, `2` both. Founder `0`
does better with the corporate form in state `0` and with the partnership otherwise; under the menu it gets the better
of the two. Its creditors and everyone else get `5` under every law (they price the form). -/
noncomputable def wMN : Fin 3 → Fin 3 → B → ℝ := fun l s b =>
  if b = 0 then (if l = 2 then 6 else if l = 0 then (if s = 0 then 6 else 4) else (if s = 0 then 4 else 6)) else 5

/-- **Model MN.** -/
noncomputable abbrev cMN : Contract Finance.Models.world := mk3u (Fin 3) Set.univ wMN

/-- **Premise MN is consistent, with G3, and both single-form laws are rejected in a model.** -/
theorem menu_consistent : Menu cMN 0 1 2 ∧ ¬ cMN.Justified 0 ∧ ¬ cMN.Justified 1 ∧ BadMinority cMN := by
  have hM : Menu cMN 0 1 2 := by
    refine ⟨fun s b => ?_, fun s b => ?_⟩
    · show wMN 0 s b ≤ wMN 2 s b
      fin_cases s <;> fin_cases b <;> norm_num [wMN]
    · show wMN 1 s b ≤ wMN 2 s b
      fin_cases s <;> fin_cases b <;> norm_num [wMN]
  refine ⟨hM, hM.not_justified_left ⟨1, 0, ?_⟩ (Set.mem_univ _), hM.not_justified_right ⟨0, 0, ?_⟩ (Set.mem_univ _),
    mk3u_badMinority⟩
  · show wMN 0 1 0 < wMN 2 1 0
    norm_num [wMN]
  · show wMN 1 0 0 < wMN 2 0 0
    norm_num [wMN]

/-- Welfare in model MN₀: the menu lets founder `0` choose a form whose risk falls on being `1`, who cannot price it
(an involuntary creditor without cover): `7` for the founder, `3` for being `1`. The single-form laws give everyone
`5`. -/
noncomputable def wMN0 : Fin 3 → Fin 3 → B → ℝ := fun l _ b =>
  if l = 2 then (if b = 0 then 7 else if b = 1 then 3 else 5) else 5

/-- **Model MN₀.** -/
noncomputable abbrev cMN0 : Contract Finance.Models.world := mk3u (Fin 3) Set.univ wMN0

/-- **Premise MN is needed.** In model MN₀ the menu takes from a being who cannot price the form (MN fails), and the
single-form law is justified: the cautious chooser objects to the menu, which leaves being `1` below `5`. -/
theorem menu_needed : ¬ Menu cMN0 0 1 2 ∧ cMN0.Justified 0 ∧ BadMinority cMN0 := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · have := h.geA 0 1
    change wMN0 0 0 1 ≤ wMN0 2 0 1 at this
    norm_num [wMN0] at this
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact Contract.not_superior_of_le fun s b => by
        show wMN0 1 s b ≤ wMN0 0 s b
        norm_num [wMN0]
    · refine Contract.not_superior_of_floor (t := 5) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (5 : ℝ) ≤ wMN0 0 s b
        norm_num [wMN0]
      · show wMN0 2 0 1 < 5
        norm_num [wMN0]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Sorting := Contract.Sorting
@[deprecated (since := "2026-12-11")] alias Sorting.waste := Contract.Sorting.waste
@[deprecated (since := "2026-12-11")] alias Sorting.not_justified := Contract.Sorting.not_justified
@[deprecated (since := "2026-12-11")] alias Sorting.not_superior := Contract.Sorting.not_superior
@[deprecated (since := "2026-12-11")] alias Sorting.all_not_justified := Contract.Sorting.all_not_justified
@[deprecated (since := "2026-12-11")] alias Sorting.none_not_justified := Contract.Sorting.none_not_justified

end Lex.CorporationsII
