/-
Lex.TradeII: the law of trade, standards, investment and money across borders, and the border adjustment of harm
charges. Articles 007.38,
008.18, 008.19, 008.20, 008.24, 008.25. Moved to the core (deprecated aliases here): the surplus step `rejected_of_surplus` (now
`Contract.Transfers.not_justified_of_total`), the panel drawn by lot `panelErr`, `panelErr_eq`, `lot_panel_lt`,
`lot_panel_of_badMinority` (now `Majority.*`), and the transfer model `Models.kdH`, `hnaH`, `TLaw`, `tw`, `mkT`,
`mkT_transfers` (now `Worlds.Trans3.*`); the three-person builder is `Worlds.mk3`.

Imports `Lex.Treaties` (it brings `Lex.International`, `Lex.ContractsII`, `Lex.PublicDebt`),
`Lex.Antitrust` (the predation test), `Lex.Animals` (the dolphin model),
`Lex.Finance`, `Lex.Property` and `Lex.CriminalGeneral` (the three-person
model builder). Lex.Polities, Lex.Defence, Lex.PropertyII, Lex.Health and Lex.Securities are neither imported nor
restated.

Premises: the veil (`Contract.Justified`, the one normative axiom); the one veil over birthplace
(`International.justified_iff_of_welfare`: polities have no standing of their own, so a trade rule is judged by what it
gives beings, at home and abroad alike); G and G3 in every model (three persons, one bad per state:
`Worlds.mk3_badMinority`); I (self-interest, governments included); and, for the every-chooser verdicts on
trade measures, the core's one transfers premise (`Contract.Transfers`: the redistribution of starting endowments, read
across borders as International's I-1 and I-3 do). "Every chooser" means every increasing concave valuation (Rawls
and Harsanyi at once). "Clean" means a model without the veil. No rule is added above the veil: the paternalism rules,
the rule against torture and the rule against killing an innocent to save others are the only rules above it, and none is used here.

**What is derived.**

§1 (008.18) **The large polity's tariff** (Johnson 1953). In the import market of a large polity (import demand
`a - p`, foreign export supply `p*`, tariff `t`, `p = p* + t`): `market_clears`; the importer's surplus
(`homeSurplus`), the exporters' (`foreignSurplus`), the world's (`worldSurplus`). `world_loss`: a tariff costs the
world exactly `t²/4`. `home_gain`, `optimal_tariff`, `optimal_tariff_unique`, `large_polity_gains`: the importing
polity gains `t(2a - 3t)/8`, most at the optimal tariff `a/3` (gain `a²/24`). `foreign_loss`, `loss_exceeds_gain`:
the exporters lose `t(2a - t)/8`, more than the importer gains, by exactly `t²/4`. `home_decomp`: the importer's gain
is a terms-of-trade gain (a transfer from foreign beings, `totGain`) less a local distortion `t²/8`. From the veil
(every chooser, given transfers; `largeTariff_not_justified`): the optimal tariff is rejected, which closes
International's open item I-3(6). Needed: `Models.tariff_needs_transfers` (without transfers the tariff is justified:
a cautious chooser who may be the importing polity's worst-off being prefers it).

§2 (008.18) **Reciprocity and MFN** (Bagwell and Staiger 1999). Two large polities, each with the payoff `payoff`:
`nash_dominant` (I: the optimal tariff is each government's dominant strategy), `payoff_sym`, `tariff_war` (both are
worse off at the Nash tariffs than at free trade: `-a²/36` each), `reciprocal_gain` (every reciprocal reduction helps
both), `unilateral_loses` (a unilateral reduction hurts the reducer: the reason for agreements that bind tariffs).
`politically_optimal`: once reciprocity holds the world price fixed, each government's own payoff from its tariff is
the local part `-t²/8`, best at zero: reciprocity neutralizes the terms-of-trade externality, which is the whole of the
problem. MFN: `discrimination_cost`, `mfn_cheapest`, `discrimination_extra` (different tariffs on equally efficient
suppliers raise the cost of supplying the same imports by exactly `(t₁ - t₂)²/4`). From the veil (every chooser,
given transfers): `nashTariffs_not_justified`, `discrimination_not_justified`.

§3 (008.19) **Trade remedies.** `lower_price_gain`: a lower import price (dumping, or a foreign subsidy) raises the
small importing polity's surplus by `d(α - 2pw) + d²`: a gift to buyers. `dumping_needs_recoupment`,
`dumping_predatory_iff` (`Antitrust.predation_needs_recoupment`, `predation_pays_iff`): pricing below cost is rational
only with recoupment, so the remedy test is the domestic predation test, whatever the seller's place. `duty_not_justified`
(every chooser, given transfers; `International.tariff_loss`): an anti-dumping or countervailing duty on non-predatory
imports is rejected; against predatory dumping the anti-predation rule applies (`Antitrust.rule_required`).
**Safeguards** (Sykes 1991): `safeguard_parts` (the producers' gain `t pw + t²/2`, the buyers' loss
`t(α - pw) - t²/2`, the revenue, together `-t²`), `safeguard_by_transfer` (the producers' gain paid as a transfer
leaves them as under the safeguard and the others `t²` better off in all), `safeguard_not_justified` (every chooser,
given transfers): a safeguard is insurance better given by compensation; in treaty form, a compensated escape clause
(`escape_clause_not_justified`, `Treaties.Escape`). **Retaliation**: `trade_retaliation_level`
(`Treaties.proportionate_unique`: an expected burden equal to the harm, the level `h / π`) and
`trade_retaliation_targeted` (`Treaties.targeted_countermeasure`): the proportionate rule, since a breach of a trade obligation
can be efficient; the least deterring response is for conduct with no gain the veil counts.

§4 (008.20) **Standards.** Premise `Standards`: a harm `h` per unit of non-compliant goods, a compliance cost `c`,
domestic and foreign quantities `qd`, `qf`, each being exposed in proportion to its use. `national_treatment`
(clean) and `Standards.not_justified` (every chooser, no transfers needed): a standard applied to foreign goods alone is
beaten by the same standard applied to all goods (where `c < h`) or by none (where `h < c`). Needed:
`Models.standards_needs_gap` (where `h = c` the one-sided standard costs buyers nothing; its producers' rent is a
tariff, §1). `mutual_recognition` (premise `DoubleCompliance`; every chooser): requiring compliance with a second
standard that protects no more is rejected (Cassis de Dijon). `harmonize_where_harm_crosses`
(`International.planetary_of_global`, P4): a harm that crosses borders goes to a level reaching all it affects.
**Animal-welfare measures** (`animal_measure`, from `Animals.M.thing_model`): for every standing `α` of the dolphin, a
law that relieves the animals the trade makes suffer and the law that does not are both justified by the veil; step 1
of the cascade (protection from suffering) admits the protective law alone. The one veil counts the dolphin wherever
it lives. Applied to domestic and foreign producers alike (`Standards`), such a measure stands.

§5 (008.24) **Investment.** `Invests`, `invests_full_iff`, `expropriation_deters` (clean, I): with compensation at
value the investor invests exactly when the project is worth its cost; with partial compensation and a chance of a bad
host government (G), some investment worth more than it costs is lost. `takings_humans_equal_chance`,
`takings_across_borders` (`Property.uncompensated_not_justified`; every chooser): the takings rule binds a polity
towards foreign owners as towards its own, since individuals weigh the same behind the veil wherever they live.
`Majority.panelErr_eq`, `Majority.lot_panel_lt`, `lot_beats_party`, `Majority.lot_panel_of_badMinority` (clean, G3): a panel of three drawn by
lot errs less often than one judge (`3ρ² - 2ρ³ < ρ` for `ρ < 1/2`), and under G3 every judge's chance of being bad is
below a half; a tribunal decided by a party-appointed arbitrator errs whenever that arbitrator is biased. Hence a
standing tribunal with judges drawn by lot (`standing_tribunal_superior`, `Treaties.tribunal_superior`).
`stabilization_not_justified` (`Treaties.perpetual_not_justified`; every chooser): a stabilization clause is a
perpetual commitment and is void; regulatory change is compensated at the investor's reliance instead.

§6 (008.25) **Money across borders.** `common_policy_best`, `common_gap_value` (clean): one monetary policy for two
regions leaves the gap `(e₁ - e₂)²/2`; `unionNet`, `union_pays_iff`, `mundell_symmetric`, `mundell_mobile`,
`mobility_helps` (Mundell 1961): a currency union pays where shocks are symmetric or labour mobile. Premise `Union`;
`Union.paretoBetter`, `Union.separate_not_justified` (every chooser), and `Models.union_choosers_split` (where the
union gains on average but loses in one state, the choosers split). **A lender of last resort for polities**:
`bagehot_repaid`, `penalty_screens`, `insolvent_loss` (clean: lending at a penalty against good collateral costs the
lender nothing and is drawn only in a run; lending to an insolvent polity is a transfer);
`polity_run_not_justified` (`Finance.RunRisk.uninsured_not_justified`; every chooser) and `illr_needs_conditions`
(`Finance.guarantee_alone_not_justified`). **Exchange-rate manipulation**: `export_subsidy_loss`,
`manipulation_loss` (a measure acting as an import tariff and an export subsidy of `t` costs the world `t²/2`),
`manipulation_not_justified` (every chooser, given transfers): rejected with tariffs.

§7 (007.38) **Border adjustment of harm charges.** One market, two sources of supply, a harm `h` per unit wherever
produced, charges `g₁` (home producers) and `g₂` (imports): `mPrice`, `market_clears2`, `mWorld_eq` (world surplus
`((c - h)² - Q(g₁ - h, g₂ - h))/3` with `Q(u, v) = u² + v² - uv`), `harm_charge_best` (best exactly when both sources
pay the harm charge). `border_adjustment`: with the home charge at `h`, an import charge `b` costs the world
`(b - h)²/3`: zero exactly at `b = h` (then it is no tariff: `equal_treatment`), the leakage cost `h²/3` at `b = 0`
(`leakage`: foreign output rises by `2h/3`), and an excess above `h` acts as a tariff. `rebate_neutral`: in a market
abroad that charges nothing, rebating the home charge on exports and not rebating it give the same world surplus;
neither internalizes the harm there (that needs the charge in that market, by treaty at the level reaching it).
From the veil (every chooser, given transfers): `border_charge_not_justified`.

**Premises introduced**, each shown consistent and, where feasible, needed (§8, models with G3): `Standards`
(`Models.standards_model`; needed: `Models.standards_needs_gap`), `DoubleCompliance` (`Models.double_model`), `Union`
(`Models.union_model`; `Models.union_choosers_split`), and the transfers premise with surplus totals
(`Models.tariff_model`: Transfers holds and the tariff is rejected; needed: `Models.tariff_needs_transfers`).

**Not derivable, and the rank suggested (all below the veil).**
1. Without transfers the trade verdicts are the utilitarian's only (`Models.tariff_needs_transfers`). The adopted
   redistribution of starting endowments supplies them; where a polity's beings cannot in fact be compensated, the
   cascade decides. DEFAULT: tariffs bound at zero, with adjustment transfers to the losers.
2. A currency union that gains on average and loses in some state: the choosers split
   (`Models.union_choosers_split`). DEFAULT: Mundell's expected criterion, with fiscal transfers between the members
   (the insurance the exchange rate gave).
3. The export rebate of a harm charge is neutral for the world (`rebate_neutral`): not derived either way. DEFAULT:
   rebate (the destination principle, as the VAT), pending a charge abroad.
4. Animal-welfare trade measures: the veil alone does not decide (`animal_measure`); step 1 of the cascade does.
-/
import Lex.Treaties
import Lex.Antitrust
import Lex.Animals
import Lex.Finance
import Lex.Property
import Lex.CriminalGeneral
import Lex.Majority

open Finset Filter

namespace Lex.TradeII

/-! ## 1. (008.18) The large polity's tariff (Johnson 1953) -/

section LargeTariff

/-- The imports of a large polity under a tariff `t`: its import demand is `a - p` at the domestic price `p`, the
foreign export supply is `p*` at the world price `p*`, and `p = p* + t`. -/
noncomputable def imports (a t : ℝ) : ℝ := (a - t) / 2

/-- The world price under the tariff `t`. -/
noncomputable def worldPrice (a t : ℝ) : ℝ := (a - t) / 2

/-- The importing polity's surplus from the import market: what its buyers gain on the imports (the area under its
import demand above the domestic price) plus the tariff revenue. -/
noncomputable def homeSurplus (a t : ℝ) : ℝ := (a - t) ^ 2 / 8 + t * ((a - t) / 2)

/-- The exporting polity's surplus: its producers' surplus at the world price. -/
noncomputable def foreignSurplus (a t : ℝ) : ℝ := (a - t) ^ 2 / 8

/-- The world's surplus from the market. -/
noncomputable def worldSurplus (a t : ℝ) : ℝ := homeSurplus a t + foreignSurplus a t

/-- **The market clears** (clean): at the world price `(a - t)/2` the import demand at the domestic price equals the
foreign export supply, and both equal the imports. -/
theorem market_clears (a t : ℝ) : a - (worldPrice a t + t) = imports a t ∧ worldPrice a t = imports a t := by
  unfold worldPrice imports
  constructor <;> ring

/-- The importer's surplus is the buyers' surplus on the imports, `m²/2`, plus the revenue `t m`. -/
theorem homeSurplus_eq (a t : ℝ) : homeSurplus a t = imports a t ^ 2 / 2 + t * imports a t := by
  unfold homeSurplus imports
  ring

/-- **A tariff costs the world exactly `t²/4`** (clean), whoever gains. -/
theorem world_loss (a t : ℝ) : worldSurplus a t = worldSurplus a 0 - t ^ 2 / 4 := by
  unfold worldSurplus homeSurplus foreignSurplus
  ring

/-- The world surplus is largest at free trade, and only there. -/
theorem world_best (a t : ℝ) : worldSurplus a t ≤ worldSurplus a 0 ∧ (worldSurplus a t = worldSurplus a 0 ↔ t = 0) := by
  rw [world_loss]
  refine ⟨by nlinarith [sq_nonneg t], fun h => ?_, fun h => by rw [h]; ring⟩
  have : t ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **The importing polity's gain from a tariff** (clean): `t (2a - 3t)/8`. -/
theorem home_gain (a t : ℝ) : homeSurplus a t - homeSurplus a 0 = t * (2 * a - 3 * t) / 8 := by
  unfold homeSurplus
  ring

/-- The distance of any tariff from the optimal one, in the importer's surplus: `(a - 3t)²/24`. -/
theorem optimal_tariff_gap (a t : ℝ) : homeSurplus a (a / 3) - homeSurplus a t = (a - 3 * t) ^ 2 / 24 := by
  unfold homeSurplus
  ring

/-- **The optimal tariff** (Johnson 1953; clean): the tariff `a/3` is best for the importing polity. -/
theorem optimal_tariff (a t : ℝ) : homeSurplus a t ≤ homeSurplus a (a / 3) := by
  have := optimal_tariff_gap a t
  nlinarith [sq_nonneg (a - 3 * t)]

/-- The optimal tariff is the only best one. -/
theorem optimal_tariff_unique {a t : ℝ} (h : homeSurplus a (a / 3) ≤ homeSurplus a t) : t = a / 3 := by
  have e := optimal_tariff_gap a t
  have h2 : (a - 3 * t) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 3 * t)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  linarith

/-- **A large polity gains by a tariff** (clean): `a²/24` at the optimal tariff, whenever it imports at all. -/
theorem large_polity_gains {a : ℝ} (ha : 0 < a) : homeSurplus a 0 < homeSurplus a (a / 3) := by
  have e : homeSurplus a (a / 3) - homeSurplus a 0 = a ^ 2 / 24 := by
    unfold homeSurplus
    ring
  nlinarith [pow_pos ha 2]

/-- **The exporters' loss** (clean): `t (2a - t)/8`. -/
theorem foreign_loss (a t : ℝ) : foreignSurplus a 0 - foreignSurplus a t = t * (2 * a - t) / 8 := by
  unfold foreignSurplus
  ring

/-- **The exporters lose more than the importer gains, by exactly `t²/4`** (clean): the large polity's gain is a
transfer from foreign beings plus a deadweight loss. -/
theorem loss_exceeds_gain (a t : ℝ) :
    (foreignSurplus a 0 - foreignSurplus a t) - (homeSurplus a t - homeSurplus a 0) = t ^ 2 / 4 := by
  unfold foreignSurplus homeSurplus
  ring

/-- The terms-of-trade gain: the imports times the fall in the world price the tariff brings about. -/
noncomputable def totGain (a t : ℝ) : ℝ := imports a t * (worldPrice a 0 - worldPrice a t)

/-- **The importer's gain is a terms-of-trade gain less a local distortion** (clean): `totGain a t - t²/8`. The first
part is paid by foreign beings; only the second is the polity's own. -/
theorem home_decomp (a t : ℝ) : homeSurplus a t - homeSurplus a 0 = totGain a t - t ^ 2 / 8 := by
  unfold homeSurplus totGain imports worldPrice
  ring

end LargeTariff

/-! ## 2. (008.18) Reciprocity and MFN (Bagwell and Staiger 1999) -/

section Reciprocity

/-- A polity's payoff in a pair of symmetric large polities: its gain from its own tariff `ti` in its import market,
less its exporters' loss from the other's tariff `tj`, relative to free trade. -/
noncomputable def payoff (a ti tj : ℝ) : ℝ := (homeSurplus a ti - homeSurplus a 0) - (foreignSurplus a 0 - foreignSurplus a tj)

/-- **The optimal tariff is each government's dominant strategy** (clean, I): whatever the other polity does. -/
theorem nash_dominant (a ti tj : ℝ) : payoff a ti tj ≤ payoff a (a / 3) tj := by
  unfold payoff
  linarith [optimal_tariff a ti]

/-- At equal tariffs `t` each polity's payoff is `-t²/4`. -/
theorem payoff_sym (a t : ℝ) : payoff a t t = -(t ^ 2 / 4) := by
  unfold payoff homeSurplus foreignSurplus
  ring

/-- **The tariff war** (clean): at the Nash tariffs both polities are worse off than at free trade. -/
theorem tariff_war {a : ℝ} (ha : 0 < a) : payoff a (a / 3) (a / 3) < payoff a 0 0 := by
  rw [payoff_sym, payoff_sym]
  nlinarith [pow_pos ha 2]

/-- **Every reciprocal reduction helps both** (clean). -/
theorem reciprocal_gain {a t t' : ℝ} (h : t' ^ 2 < t ^ 2) : payoff a t t < payoff a t' t' := by
  rw [payoff_sym, payoff_sym]
  linarith

/-- **A unilateral reduction hurts the polity that makes it** (clean): this is why tariffs are bound by agreement,
reciprocally. -/
theorem unilateral_loses {a : ℝ} (ha : 0 < a) : payoff a 0 (a / 3) < payoff a (a / 3) (a / 3) := by
  have := large_polity_gains ha
  unfold payoff
  linarith

/-- A government's own payoff from its tariff when reciprocity holds the world price fixed: its gain less the
terms-of-trade part. -/
noncomputable def localPayoff (a t : ℝ) : ℝ := (homeSurplus a t - homeSurplus a 0) - totGain a t

/-- **Reciprocity neutralizes the terms-of-trade externality** (Bagwell and Staiger; clean): with the world price
held fixed, a government's own payoff from its tariff is `-t²/8`, best at zero and only there: the politically optimal
tariff is free trade. -/
theorem politically_optimal (a t : ℝ) :
    localPayoff a t = -(t ^ 2 / 8) ∧ localPayoff a t ≤ localPayoff a 0 ∧ (localPayoff a t = localPayoff a 0 ↔ t = 0) := by
  have e : ∀ u, localPayoff a u = -(u ^ 2 / 8) := fun u => by
    unfold localPayoff
    rw [home_decomp]
    ring
  refine ⟨e t, by rw [e, e]; nlinarith [sq_nonneg t], fun h => ?_, fun h => by rw [h]⟩
  rw [e, e] at h
  have : t ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- The cost of supplying `x₁` and `x₂` from two equally efficient foreign suppliers (marginal cost `x`). -/
noncomputable def supplyCost (x₁ x₂ : ℝ) : ℝ := x₁ ^ 2 / 2 + x₂ ^ 2 / 2

/-- **The cost of discrimination** (clean): `supplyCost x₁ x₂ = (x₁ + x₂)²/4 + (x₁ - x₂)²/4`. -/
theorem discrimination_cost (x₁ x₂ : ℝ) : supplyCost x₁ x₂ = (x₁ + x₂) ^ 2 / 4 + (x₁ - x₂) ^ 2 / 4 := by
  unfold supplyCost
  ring

/-- **MFN supplies the same imports at least cost** (clean): splitting a total equally between equally efficient
suppliers is cheapest, and strictly so unless the split is already equal. -/
theorem mfn_cheapest (x₁ x₂ : ℝ) :
    supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) ≤ supplyCost x₁ x₂ ∧
      (supplyCost ((x₁ + x₂) / 2) ((x₁ + x₂) / 2) = supplyCost x₁ x₂ ↔ x₁ = x₂) := by
  rw [discrimination_cost, discrimination_cost]
  refine ⟨by nlinarith [sq_nonneg (x₁ - x₂)], fun h => ?_, fun h => by rw [h]; ring⟩
  have : (x₁ - x₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Discriminatory tariffs cost `(t₁ - t₂)²/4`** (clean): at the domestic price `p` the suppliers supply `p - t₁`
and `p - t₂`; the uniform tariff at their mean buys the same total, at a cost lower by exactly `(t₁ - t₂)²/4`. -/
theorem discrimination_extra (p t₁ t₂ : ℝ) :
    (p - t₁) + (p - t₂) = (p - (t₁ + t₂) / 2) + (p - (t₁ + t₂) / 2) ∧
      supplyCost (p - t₁) (p - t₂) - supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2) = (t₁ - t₂) ^ 2 / 4 := by
  unfold supplyCost
  constructor <;> ring

end Reciprocity

/-! ## 3. (008.19) Trade remedies and safeguards -/

section Remedies

/-- **Dumping and foreign subsidies are gifts to buyers** (clean). In a small importing polity (demand `α - p`,
supply `p`, world price `pw`), a fall of the import price by `d` raises its total surplus by `d (α - 2 pw) + d²`,
which is positive whenever it imports at `pw` (`2 pw ≤ α`) and `d > 0`. -/
theorem lower_price_gain (α pw d : ℝ) :
    International.tariffSurplus α (pw - d) 0 - International.tariffSurplus α pw 0 = d * (α - 2 * pw) + d ^ 2 := by
  unfold International.tariffSurplus
  ring

/-- The gift is positive. -/
theorem lower_price_gain_pos {α pw d : ℝ} (hm : 2 * pw ≤ α) (hd : 0 < d) :
    International.tariffSurplus α pw 0 < International.tariffSurplus α (pw - d) 0 := by
  have e := lower_price_gain α pw d
  nlinarith [mul_nonneg hd.le (by linarith : (0 : ℝ) ≤ α - 2 * pw), pow_pos hd 2]

/-- **Dumping below cost is predation only with recoupment** (clean, I; `Antitrust.predation_needs_recoupment`). An
exporter that sells below unit cost (`πP < 0`) against an accommodating profit `πD ≥ 0` gains by it only if the rivals
exit with positive chance and their exit raises its profit later. The test is the domestic one, whatever the seller's
place. -/
theorem dumping_needs_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hq : 0 ≤ q) (hP : πP < 0)
    (hD : 0 ≤ πD) (h : Antitrust.stream δ πD < Antitrust.predValue δ πP πD πM q) : 0 < q ∧ πD < πM :=
  Antitrust.predation_needs_recoupment h0 h1 hq hP hD h

/-- **The remedy test is the predation test** (clean; `Antitrust.predation_pays_iff`): low export prices harm the
importing polity's beings only when they pay the exporter through recoupment. -/
theorem dumping_predatory_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) :
    Antitrust.stream δ πD < Antitrust.predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD) :=
  Antitrust.predation_pays_iff h1

/-- **Safeguards in parts** (clean). A safeguard tariff `t` in a small polity gives its producers `t pw + t²/2`, takes
`t (α - pw) - t²/2` from its buyers and raises the revenue `t (α - 2pw - 2t)`: in all, `-t²`. -/
theorem safeguard_parts (α pw t : ℝ) :
    ((pw + t) ^ 2 / 2 - pw ^ 2 / 2) - ((α - pw) ^ 2 / 2 - (α - (pw + t)) ^ 2 / 2) +
        t * ((α - (pw + t)) - (pw + t)) = -t ^ 2 ∧
      (pw + t) ^ 2 / 2 - pw ^ 2 / 2 = t * pw + t ^ 2 / 2 := by
  constructor <;> ring

/-- **A transfer insures the producers at less cost** (clean): paying the producers the safeguard's gain to them,
`t pw + t²/2`, as a transfer, at free trade, leaves them exactly as under the safeguard and everyone else together
better off by `t²` than under it. -/
theorem safeguard_by_transfer (α pw t : ℝ) :
    International.tariffSurplus α pw 0 - International.tariffSurplus α pw t = t ^ 2 :=
  by rw [International.tariff_loss α pw t]; ring

end Remedies

/-! ## The veil: rejected by a lower surplus (every chooser, given transfers) -/

section Veil

variable {W : World} {C : Contract W}

/-- A nonzero real has a positive square: Mathlib's `sq_pos_of_ne_zero` (kept under this name;
the proofs below call Mathlib directly). -/
theorem sq_pos_of_ne {t : ℝ} (ht : t ≠ 0) : 0 < t ^ 2 :=
  sq_pos_of_ne_zero ht

/-- **(008.18) The large polity's optimal tariff is rejected (every chooser, given transfers).** Whatever the tariff
`t ≠ 0` (the optimal `a/3` included), where the beings of both polities (`G`) get the world surplus of the market under
the tariff and under free trade, free trade with the gain shared out beats the tariff. -/
theorem largeTariff_not_justified [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + worldSurplus a 0) (ht : t ≠ 0) : ¬ C.Justified lT :=
  Contract.Transfers.not_justified_of_total hT hlF hout hlT hlF' (by rw [world_loss]; linarith [sq_pos_of_ne_zero ht])

/-- **(008.18) The Nash tariffs are rejected: tariffs are bound reciprocally (every chooser, given transfers).** Where
two polities' beings get `κ s` plus both polities' payoffs at the tariffs `t ≠ 0`, the law binding both at zero beats
it. -/
theorem nashTariffs_not_justified [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law} {κ : C.State → ℝ}
    {a t : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (payoff a t t + payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (payoff a 0 0 + payoff a 0 0)) (ht : t ≠ 0) : ¬ C.Justified lN :=
  Contract.Transfers.not_justified_of_total hT hlB hout hlN hlB' (by rw [payoff_sym, payoff_sym]; linarith [sq_pos_of_ne_zero ht])

/-- **(008.18) Discrimination between suppliers is rejected: MFN (every chooser, given transfers).** Where the
supplying cost of the same imports is `supplyCost (p - t₁) (p - t₂)` under discriminatory tariffs and the uniform
tariff at their mean buys them at its own cost, the discriminatory law is not justified when `t₁ ≠ t₂`. -/
theorem discrimination_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law} {κ : C.State → ℝ}
    {p t₁ t₂ : ℝ} (hT : Contract.Transfers C G) (hlM : lM ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s = κ s + -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (ht : t₁ ≠ t₂) : ¬ C.Justified lD :=
  Contract.Transfers.not_justified_of_total hT hlM hout hlD hlM' (by
    have := (discrimination_extra p t₁ t₂).2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ht)])

/-- **(008.19) An anti-dumping or countervailing duty on non-predatory imports is rejected (every chooser, given
transfers).** The duty `t ≠ 0` lowers the importing polity's surplus by `t²` (`International.tariff_loss`); the
exporters lose too (they are left out of `G` here and are no better off under the duty). Against predatory dumping
the remedy is the anti-predation rule of `Lex.Antitrust` , not a duty. -/
theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lD :=
  Contract.Transfers.not_justified_of_total hT hlF hout hlD hlF' (by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht])

/-- **(008.19) A safeguard is rejected for compensation (every chooser, given transfers)** (Sykes 1991): the
insurance it gives the import-competing producers is given at less cost by a transfer (`safeguard_by_transfer`). -/
theorem safeguard_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law} {κ : C.State → ℝ}
    {α pw t : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lS :=
  duty_not_justified hT hlC hout hlS hlC' ht

/-- **(008.19) In treaty form, a safeguard is a compensated escape clause** (`Treaties.Escape.not_justified`):
a rigid trade agreement that collapses under import surges is rejected against the same agreement with a clause
suspending the concession against compensation (every chooser). -/
theorem escape_clause_not_justified {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ}
    (h : Treaties.Escape C lR lE high n) (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) (hlE : lE ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.not_justified hg hlE

/-- **(008.19) Retaliation in trade: the expected burden equals the harm** (`Treaties.proportionate_unique`;
clean, I). A suspension of concessions `k` imposed with chance `π > 0` deters exactly the breaches that gain less
than they harm (`h`) if and only if `k = h / π`: the DSU's "equivalent" level, scaled up by the chance of being
brought to account. A breach of a trade obligation can be efficient (it gains more than it harms), so this is the
proportionate rule, not the least deterring response (which is for conduct with no gain the veil counts). -/
alias trade_retaliation_level := Treaties.proportionate_unique

/-- **(008.19) Retaliation falls on the responsible beings** (`Treaties.targeted_countermeasure`; every chooser
weakly, the utilitarian strictly): with the same deterrence, a measure on a whole polity's trade costs its other beings
something for nothing. -/
alias trade_retaliation_targeted := Treaties.targeted_countermeasure

end Veil

/-! ## 4. (008.20) Standards -/

section Standards

/-- **National treatment** (clean): a standard against a harm `h` per unit of non-compliant goods, at a compliance
cost `c`, applied to the foreign goods `qf ≥ 0` alone, gains `(h - c) qf`; applied to all goods it gains
`(h - c)(qd + qf)`, and not applied, nothing. The one-sided standard never gains more than the better of the two. -/
theorem national_treatment {h c qd qf : ℝ} (hd : 0 ≤ qd) (hf : 0 ≤ qf) :
    (h - c) * qf ≤ max ((h - c) * (qd + qf)) 0 := by
  rcases le_or_gt c h with hc | hc
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

variable {W : World} {C : Contract W}

/-- **Premise `Standards`.** Goods of domestic and foreign origin (`qd`, `qf`) do a harm `h` per unit to the beings who
use them unless they comply with a standard, which costs `c` per unit, passed on in the price; each being's exposure
is its use `use b ≥ 0`. Under the one-sided standard `lD` (foreign goods only) a being bears `h qd + c qf` per unit of
use; under the uniform standard `lU`, `c (qd + qf)`; under none, `lN`, `h (qd + qf)`. The domestic producers' rent from
the one-sided standard is a tariff, judged in §1, and is not part of this premise. -/
structure Standards (C : Contract W) (lD lU lN : C.Law) (base : C.State → W.Being → ℝ) (use : W.Being → ℝ)
    (h c qd qf : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  disc : ∀ s b, C.welfare lD s b = base s b - use b * (h * qd + c * qf)
  unif : ∀ s b, C.welfare lU s b = base s b - use b * (c * (qd + qf))
  none : ∀ s b, C.welfare lN s b = base s b - use b * (h * (qd + qf))

/-- **(008.20(a)) The one-sided standard is rejected: national treatment (every chooser; no transfers needed).**
Where `h ≠ c`, some being uses the goods, and both origins are present, the standard applied to foreign goods alone is
beaten by the same standard applied to all goods (`c < h`) or by none (`h < c`): better for some being, worse for
none. -/
theorem Standards.not_justified [Nonempty C.State] {lD lU lN : C.Law} {base : C.State → W.Being → ℝ}
    {use : W.Being → ℝ} {h c qd qf : ℝ} (H : Standards C lD lU lN base use h c qd qf)
    (hu : ∃ b, 0 < use b) (hd : 0 < qd) (hf : 0 < qf) (hhc : h ≠ c) (hlU : lU ∈ C.feasible)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  rcases lt_or_gt_of_ne hhc with hlt | hgt
  · refine Contract.not_justified_of_better hlN (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · rw [H.disc, H.none]
      have := mul_le_mul_of_nonneg_left (by nlinarith : h * (qd + qf) ≤ h * qd + c * qf) (H.use_nonneg b)
      linarith
    · rw [H.disc, H.none]
      have := mul_lt_mul_of_pos_left (by nlinarith : h * (qd + qf) < h * qd + c * qf) hb₀
      linarith
  · refine Contract.not_justified_of_better hlU (fun s b => ?_) ⟨s₀, b₀, ?_⟩
    · rw [H.disc, H.unif]
      have := mul_le_mul_of_nonneg_left (by nlinarith : c * (qd + qf) ≤ h * qd + c * qf) (H.use_nonneg b)
      linarith
    · rw [H.disc, H.unif]
      have := mul_lt_mul_of_pos_left (by nlinarith : c * (qd + qf) < h * qd + c * qf) hb₀
      linarith

/-- **Premise `DoubleCompliance`.** A good that complies with its home polity's standard, which protects as well as
the importing polity's, must under `lX` also comply with the importer's, at the extra cost `c₂` per unit of use; under
mutual recognition, `lR`, it need not. -/
structure DoubleCompliance (C : Contract W) (lX lR : C.Law) (use : W.Being → ℝ) (c₂ : ℝ) : Prop where
  use_nonneg : ∀ b, 0 ≤ use b
  double : ∀ s b, C.welfare lX s b = C.welfare lR s b - use b * c₂

/-- **(008.20(a)) Mutual recognition (Cassis de Dijon; every chooser).** Requiring compliance with a second standard
that protects no more is rejected wherever it costs something and some being uses the good. -/
theorem mutual_recognition [Nonempty C.State] {lX lR : C.Law} {use : W.Being → ℝ} {c₂ : ℝ}
    (H : DoubleCompliance C lX lR use c₂) (hc : 0 < c₂) (hu : ∃ b, 0 < use b) (hlR : lR ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hu
  refine Contract.not_justified_of_better hlR (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · rw [H.double]
    nlinarith [mul_nonneg (H.use_nonneg b) hc.le]
  · rw [H.double]
    nlinarith [mul_pos hb₀ hc]

/-- **(008.20(a)) Harmonization where the harm crosses borders** (P4; `International.planetary_of_global`): a standard
against a harm that reaches beings in several polities is a task affecting all of them, and a subsidiary law assigns
it to a level whose scope reaches them all (a treaty, or the planetary level). -/
theorem harmonize_where_harm_crosses {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {G : Set W.Being}
    (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  International.planetary_of_global hP4 ht

end Standards

/-- **(008.20(b)) Animal-welfare trade measures** (from `Animals.M.thing_model`). For every standing `α ∈ (0, 1)` of
the dolphin: the law that lets a keeper (a fishing or trading producer, at home or abroad; the one veil counts the
dolphin wherever it lives) impose suffering on the dolphin for a gain in goods, and the law that relieves the dolphin,
are both justified by the veil; the utilitarian prefers the first; step 1 of the cascade (protection from suffering,
unweighted by standing) admits the protective law alone. Applied to every producer alike (`Standards`), the measure
stands; the veil alone does not decide it. -/
theorem animal_measure (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (Animals.M.m1 α hα0 hα1).Justified false ∧ (Animals.M.m1 α hα0 hα1).Justified true ∧
      ∀ (I : Institutions (Animals.M.m1 α hα0 hα1)) t, Contract.Cascade (Animals.M.m1 α hα0 hα1) I t = {true} :=
  let h := Animals.M.thing_model α hα0 hα1
  ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩

/-! ## 5. (008.24) Investment -/

section Investment

/-- An investor puts `I` into a project worth `R` to it when the expected return covers the cost: the host takes the
project with chance `p` (a bad host government, G) and then pays the share `κ` of its value. -/
def Invests (p κ R I : ℝ) : Prop := I ≤ (1 - p) * R + p * (κ * R)

/-- **With compensation at value the investor invests exactly in the projects worth their cost** (clean). -/
theorem invests_full_iff {p R I : ℝ} : Invests p 1 R I ↔ I ≤ R := by
  unfold Invests
  constructor <;> intro h <;> linarith

/-- **(008.24(a)) Expropriation without full compensation deters investment** (clean, I, G): where the host may take
(`p > 0`) and pays less than value (`κ < 1`), some project worth more than its cost is not undertaken. -/
theorem expropriation_deters {p κ R : ℝ} (hp : 0 < p) (hκ : κ < 1) (hR : 0 < R) :
    ∃ I, I < R ∧ ¬ Invests p κ R I := by
  have hl : 0 < p * (1 - κ) * R := mul_pos (mul_pos hp (by linarith)) hR
  refine ⟨R - p * (1 - κ) * R / 2, by linarith, fun h => ?_⟩
  unfold Invests at h
  nlinarith

variable {W : World} {C : Contract W}

/-- **Individuals weigh the same behind the veil, whatever their polity** (W7 and the standing axioms;
`Contract.chance_eq_of_human`): the equal-chance field of `Property.Takings` holds for any mix of domestic and foreign
individual owners. -/
theorem takings_humans_equal_chance {G : Finset W.Being} (hG : ∀ b ∈ G, W.kind b = .human) :
    ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b' :=
  fun b hb b' hb' => Contract.chance_eq_of_human (hG b hb) (hG b' hb')

/-- **(008.24(a)) Takings across borders** (`Property.uncompensated_not_justified`; every chooser, given equal
starting positions). Uncompensated takings are rejected against compensation at value; the owners `G` may belong to
any polity, since the premise asks only that they weigh the same behind the veil (`takings_humans_equal_chance`): the
host owes foreign owners what it owes its own. -/
theorem takings_across_borders {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Property.Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0)
    (hk : lk ∈ C.feasible) : ¬ C.Justified lu :=
  Property.uncompensated_not_justified hT hw hk

end Investment

section Tribunal

/-- **(008.24(b)) The lot beats party appointment** (clean). Where the deciding arbitrator of a party-appointed
tribunal (the chair the repeat players choose) is biased with a chance `q` no lower than any judge's `ρ`, the panel
drawn by lot errs strictly less. -/
theorem lot_beats_party {ρ q : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hq : ρ ≤ q) : Majority.panelErr ρ < q :=
  (Majority.lot_panel_lt h0 h1).trans_le hq

variable {W : World} {C : Contract W}

/-- **(008.24(b)) A standing tribunal is superior to self-judging when worth its cost** (`Treaties.tribunal_superior`;
every chooser, progressive cost). Investor–state disputes go to an independent tribunal; with the lot above, its
judges are drawn by lot from a standing roster. -/
theorem standing_tribunal_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  Treaties.tribunal_superior R hp hw

/-- **(008.24(c)) Stabilization clauses are void** (`Treaties.perpetual_not_justified`; every chooser). A clause
freezing a polity's law for an investor is a commitment binding later beings (`F`) to forgo regulation that can cost
them more (`c`) than it is worth to the investor (`v`); the law that lets the polity regulate and compensates the
investor's reliance is superior, and the clause is not justified. -/
theorem stabilization_not_justified {F : Finset W.Being} {lP lW : C.Law} {c v : C.State → ℝ}
    (h : Treaties.Breach C F lP lW c v) (hF : F.Nonempty) (hc : ∃ s, v s < c s) (hlW : lW ∈ C.feasible) :
    C.Superior lW lP ∧ ¬ C.Justified lP :=
  Treaties.perpetual_not_justified h hF hc hlW

end Tribunal

/-! ## 6. (008.25) Money across borders -/

section Money

/-- The squared output gaps of two regions with shocks `e₁`, `e₂` under one monetary policy `m`. -/
def commonGap (e₁ e₂ m : ℝ) : ℝ := (e₁ - m) ^ 2 + (e₂ - m) ^ 2

/-- **One policy for two regions** (clean): the mean of the shocks is the best common policy. -/
theorem common_policy_best (e₁ e₂ m : ℝ) : commonGap e₁ e₂ ((e₁ + e₂) / 2) ≤ commonGap e₁ e₂ m := by
  unfold commonGap
  nlinarith [sq_nonneg (m - (e₁ + e₂) / 2)]

/-- **What a union costs in stabilization** (clean): `(e₁ - e₂)²/2`, which separate currencies avoid (each region's
exchange rate absorbs its own shock). -/
theorem common_gap_value (e₁ e₂ : ℝ) : commonGap e₁ e₂ ((e₁ + e₂) / 2) = (e₁ - e₂) ^ 2 / 2 := by
  unfold commonGap
  ring

/-- The net gain of a currency union per period: the saving `T` in transaction costs, less the stabilization cost not
absorbed by labour mobility `μ ∈ [0, 1]`. -/
noncomputable def unionNet (T μ e₁ e₂ : ℝ) : ℝ := T - (1 - μ) * ((e₁ - e₂) ^ 2 / 2)

/-- **Mundell's criterion** (clean): a union pays exactly when the saving covers the unabsorbed asymmetric shock. -/
theorem union_pays_iff (T μ e₁ e₂ : ℝ) : 0 ≤ unionNet T μ e₁ e₂ ↔ (1 - μ) * ((e₁ - e₂) ^ 2 / 2) ≤ T := by
  unfold unionNet
  constructor <;> intro h <;> linarith

/-- **With symmetric shocks a union pays its whole saving** (clean). -/
theorem mundell_symmetric (T μ e : ℝ) : unionNet T μ e e = T := by
  unfold unionNet
  ring

/-- **With fully mobile labour a union pays its whole saving** (clean). -/
theorem mundell_mobile (T e₁ e₂ : ℝ) : unionNet T 1 e₁ e₂ = T := by
  unfold unionNet
  ring

/-- **More mobility never makes a union worse** (clean). -/
theorem mobility_helps {T μ μ' e₁ e₂ : ℝ} (h : μ ≤ μ') : unionNet T μ e₁ e₂ ≤ unionNet T μ' e₁ e₂ := by
  unfold unionNet
  nlinarith [sq_nonneg (e₁ - e₂)]

variable {W : World} {C : Contract W}

/-- **Premise `Union`.** Under the union `lU` each user of the currency (`G`) gets its welfare under separate currencies
`lS` plus the union's net gain `net s` in the state `s` (Mundell's `unionNet` with that state's shocks); every other
being is unaffected. -/
structure Union (C : Contract W) (G : Finset W.Being) (lS lU : C.Law) (net : C.State → ℝ) : Prop where
  members : ∀ s b, b ∈ G → C.welfare lU s b = C.welfare lS s b + net s
  outside : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lS s b

/-- **(008.25(a)) A union that gains in every state is better for some being and worse for none.** -/
theorem Union.paretoBetter {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ} (h : Union C G lS lU net)
    (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) (hp : ∃ s, 0 < net s) : C.ParetoBetter lU lS := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.members s b hb]; linarith [hn s]
    · rw [h.outside s b hb]
  · obtain ⟨s, hs⟩ := hp
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [h.members s b hb]; linarith⟩

/-- **(008.25(a)) Separate currencies are rejected where the union gains in every state (every chooser).** -/
theorem Union.separate_not_justified {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (h : Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) (hp : ∃ s, 0 < net s)
    (hlU : lU ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lU hlU (Contract.superior_of_paretoBetter (h.paretoBetter hG hn hp))

/-- **(008.25(a)) A union that loses in every state, and gains in none, is rejected (every chooser).** -/
theorem Union.union_not_justified {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (h : Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, net s ≤ 0) (hp : ∃ s, net s < 0)
    (hlS : lS ∈ C.feasible) : ¬ C.Justified lU := by
  refine Contract.not_justified_of_better hlS (fun s b => ?_) ?_
  · by_cases hb : b ∈ G
    · rw [h.members s b hb]; linarith [hn s]
    · rw [h.outside s b hb]
  · obtain ⟨s, hs⟩ := hp
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [h.members s b hb]; linarith⟩

/-- **(008.25(b)) Bagehot's rule costs the lender nothing** (clean): a loan `L` at the rate `r` against collateral
worth `V` after the haircut `hc` is repaid in full whenever `L (1 + r) ≤ (1 - hc) V`. -/
theorem bagehot_repaid {L r hc V : ℝ} (h : L * (1 + r) ≤ (1 - hc) * V) :
    min (L * (1 + r)) ((1 - hc) * V) = L * (1 + r) :=
  min_eq_left h

/-- **(008.25(b)) The penalty rate screens** (clean): a polity that can borrow in the market at `rm` pays more to the
lender of last resort at `rp > rm`, so it draws on it only when the market is closed to it (a run). -/
theorem penalty_screens {L rm rp : ℝ} (hL : 0 < L) (h : rm < rp) : L * (1 + rm) < L * (1 + rp) := by
  nlinarith

/-- **(008.25(b)) Lending to an insolvent polity is a transfer** (clean): where the collateral is worth less than the
debt, the lender loses the difference. -/
theorem insolvent_loss {L r hc V : ℝ} (h : (1 - hc) * V < L * (1 + r)) :
    0 < L * (1 + r) - min (L * (1 + r)) ((1 - hc) * V) := by
  rw [min_eq_right h.le]
  linarith

/-- **(008.25(b)) A run on a polity's liabilities is rejected against a guarantee (every chooser)**
(`Finance.RunRisk.uninsured_not_justified`): read `G` as the holders of a polity's short-term liabilities, in any
polity, and the guarantee as an international lender of last resort that makes waiting dominant. -/
theorem polity_run_not_justified {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop}
    {lu lg : C.Law} {u : ℝ → ℝ} {c₁ c₂ : ℝ} (h : Finance.RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  Finance.RunRisk.uninsured_not_justified h hu h1 h12 hrun hG hlg

/-- **(008.25(b)) A lender of last resort without conditions is rejected** (`Finance.guarantee_alone_not_justified`,
M-22): where a capital requirement (its conditions) is feasible, the guarantee alone is not justified (every chooser
weakly, the utilitarian strictly). For polities, the conditions are lending at a penalty against good collateral. -/
alias illr_needs_conditions := Finance.guarantee_alone_not_justified

/-- The world surplus of a polity's export market (foreign demand `b - p*`, home export supply `p`) under an export
subsidy `t`, `p = p* + t`. -/
noncomputable def exportWorld (b t : ℝ) : ℝ := (b + t) / 2 * (b - (b + t) / 2)

/-- **An export subsidy costs the world `t²/4`** (clean). -/
theorem export_subsidy_loss (b t : ℝ) : exportWorld b t = exportWorld b 0 - t ^ 2 / 4 := by
  unfold exportWorld
  ring

/-- **(008.25(c)) Exchange-rate manipulation as a terms-of-trade measure** (clean, by Lerner's symmetry): a measure
that acts on imports as a tariff `t` and on exports as a subsidy `t` costs the world `t²/2`. -/
theorem manipulation_loss (a b t : ℝ) :
    worldSurplus a t + exportWorld b t = worldSurplus a 0 + exportWorld b 0 - t ^ 2 / 2 := by
  rw [world_loss, export_subsidy_loss]
  ring

/-- **(008.25(c)) Manipulation is rejected with tariffs (every chooser, given transfers).** -/
theorem manipulation_not_justified [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law} {κ : C.State → ℝ}
    {a b t : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (worldSurplus a t + exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (worldSurplus a 0 + exportWorld b 0)) (ht : t ≠ 0) :
    ¬ C.Justified lM :=
  Contract.Transfers.not_justified_of_total hT hlF hout hlM hlF' (by rw [manipulation_loss]; linarith [sq_pos_of_ne_zero ht])

end Money

/-! ## 7. (007.38) Border adjustment of harm charges -/

section Border

/-- The price in a market with demand `c - p` and two sources of supply, each with marginal cost equal to its output,
charged `g₁` (home producers) and `g₂` (imports) per unit. -/
noncomputable def mPrice (c g₁ g₂ : ℝ) : ℝ := (c + g₁ + g₂) / 3

/-- The home producers' output. -/
noncomputable def supply1 (c g₁ g₂ : ℝ) : ℝ := mPrice c g₁ g₂ - g₁

/-- The imports. -/
noncomputable def supply2 (c g₁ g₂ : ℝ) : ℝ := mPrice c g₁ g₂ - g₂

/-- The world surplus of the market when every unit, wherever produced, does the harm `h`: the buyers' gross gain,
less the costs of production and the harm. -/
noncomputable def mWorld (c h g₁ g₂ : ℝ) : ℝ :=
  (c - h) * (supply1 c g₁ g₂ + supply2 c g₁ g₂) - (supply1 c g₁ g₂ + supply2 c g₁ g₂) ^ 2 / 2 -
    supply1 c g₁ g₂ ^ 2 / 2 - supply2 c g₁ g₂ ^ 2 / 2

/-- **The market clears** (clean): demand at `mPrice` equals the two sources' supply. -/
theorem market_clears2 (c g₁ g₂ : ℝ) : c - mPrice c g₁ g₂ = supply1 c g₁ g₂ + supply2 c g₁ g₂ := by
  unfold supply1 supply2 mPrice
  ring

/-- **The world surplus under any two charges** (clean): `((c - h)² - Q(g₁ - h, g₂ - h))/3`, where
`Q(u, v) = u² + v² - uv`. -/
theorem mWorld_eq (c h g₁ g₂ : ℝ) :
    mWorld c h g₁ g₂ = ((c - h) ^ 2 - ((g₁ - h) ^ 2 + (g₂ - h) ^ 2 - (g₁ - h) * (g₂ - h))) / 3 := by
  unfold mWorld supply1 supply2 mPrice
  ring

/-- **The harm charge on both sources is best, and only it** (clean): `mWorld c h g₁ g₂ ≤ mWorld c h h h`, with
equality exactly when `g₁ = h` and `g₂ = h`. -/
theorem harm_charge_best (c h g₁ g₂ : ℝ) :
    mWorld c h g₁ g₂ ≤ mWorld c h h h ∧ (mWorld c h g₁ g₂ = mWorld c h h h ↔ g₁ = h ∧ g₂ = h) := by
  rw [mWorld_eq, mWorld_eq]
  refine ⟨by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)], fun hE => ?_,
    fun ⟨e1, e2⟩ => by rw [e1, e2]⟩
  have hQ : (g₁ - h) ^ 2 + (g₂ - h) ^ 2 - (g₁ - h) * (g₂ - h) = 0 := by linarith
  have h1 : (g₁ - h) ^ 2 = 0 := by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)]
  have h2 : (g₂ - h) ^ 2 = 0 := by nlinarith [sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - h), sq_nonneg (g₂ - h)]
  have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  exact ⟨by linarith, by linarith⟩

/-- **(007.38) Border adjustment** (clean): with the home producers charged the harm `h`, an import charge `b` leaves
the world surplus `((c - h)² - (b - h)²)/3`: best exactly at `b = h`; at `b = 0` (no adjustment) the loss is `h²/3`,
and above `h` the excess acts as a tariff. -/
theorem border_adjustment (c h b : ℝ) : mWorld c h h b = ((c - h) ^ 2 - (b - h) ^ 2) / 3 := by
  rw [mWorld_eq]
  ring

/-- **(007.38) Leakage** (clean): without the border charge, imports are higher by `2h/3` than with it; production
moves abroad and does the same harm there. -/
theorem leakage (c h : ℝ) : supply2 c h 0 - supply2 c h h = 2 * h / 3 := by
  unfold supply2 mPrice
  ring

/-- **(007.38) At the harm charge the border charge is no tariff** (clean): home producers and imports are treated
alike and supply the same. -/
theorem equal_treatment (c h : ℝ) : supply1 c h h = supply2 c h h := rfl

/-- **(007.38) The export rebate is neutral for the world** (clean): in a market abroad that charges nothing, charging
the home exporters `h` (no rebate) and rebating it give the same world surplus; neither internalizes the harm there,
which needs the charge in that market (`harm_charge_best`). -/
theorem rebate_neutral (c h : ℝ) : mWorld c h h 0 = mWorld c h 0 0 := by
  rw [mWorld_eq, mWorld_eq]
  ring

variable {W : World} {C : Contract W}

/-- **(007.38) An import charge other than the harm charge is rejected (every chooser, given transfers).** -/
theorem border_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law} {κ : C.State → ℝ}
    {c h b : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + mWorld c h h h) (hb : b ≠ h) : ¬ C.Justified lB :=
  Contract.Transfers.not_justified_of_total hT hlH hout hlB hlH' (by
    rw [border_adjustment, border_adjustment]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hb)
    nlinarith)

end Border

/-! ## 8. Models: every axiom of `Lex.Axioms` holds, and G3

Three individuals (`Worlds.mk3` with every person human), one bad per state; welfare from a table. -/

namespace Models

open Worlds.Trans3 (kdH hnaH TLaw tw mkT mkT_transfers)

/-- The tariff model's base: under free trade (`false`) the importing polity's person 0 gets 1 and the exporting
polity's persons 1 and 2 get 3 each (total 7); under the tariff (`true`) person 0 gets 2 and persons 1 and 2 get 9/4
(total 13/2): the importer gains 1, the exporters lose 3/2, the world 1/2. -/
noncomputable def baseT (l : Bool) : Fin 3 → ℝ := if l then ![2, 9 / 4, 9 / 4] else ![1, 3, 3]

/-- **The transfers premise with surplus totals is consistent, with G3, and the large polity's tariff is rejected.** -/
theorem tariff_model :
    Contract.Transfers (mkT baseT) Finset.univ ∧ BadMinority (mkT baseT) ∧ ¬ (mkT baseT).Justified (true, 0) := by
  have : Nonempty (mkT baseT).State := ⟨((0 : Fin 3), ())⟩
  refine ⟨mkT_transfers baseT, Worlds.mk3_badMinority _ _ _, ?_⟩
  refine Contract.Transfers.not_justified_of_total (G := Finset.univ) (l' := ((false, 0) : TLaw)) (κ := fun _ => 0) (x := 13 / 2) (y := 7)
    (mkT_transfers baseT) (Set.mem_univ _) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (fun s => ?_)
    (by norm_num)
  · show ∑ b ∈ Finset.univ, tw baseT (true, 0) s b = 0 + 13 / 2
    simp [tw, baseT, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, tw baseT (false, 0) s b = 0 + 7
    simp [tw, baseT, Fin.sum_univ_three]
    norm_num

/-- The tariff model without transfers: the same two laws only. -/
noncomputable def wNT (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := baseT l

/-- **Transfers are needed.** Without them the large polity's tariff is justified: the cautious chooser `min (·, 2)`,
who may be the importing polity's worst-off being, strictly prefers it, although the world loses by it (the
utilitarian prefers free trade). -/
theorem tariff_needs_transfers :
    (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ()) (fun _ _ => True)).Justified
        true ∧
      ∀ T, (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ())
          (fun _ _ => True)).value T id true <
        (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wNT (fun _ _ _ => ())
          (fun _ _ => True)).value T id false := by
  refine ⟨(Worlds.mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min 2)
      (Filter.Eventually.of_forall fun T => ?_)), fun T => ?_⟩
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNT, baseT, min_def]
  · rw [Worlds.mk3_value, Worlds.mk3_value]
    norm_num [wNT, baseT]

/-- The standards model: law 0 the one-sided standard, 1 the uniform standard, 2 none; each person's welfare is 10
less its burden; `h = 2`, `c = 1`, `qd = qf = 1`, use 1. -/
noncomputable def wS (h c : ℝ) (l : Fin 3) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ :=
  10 - 1 * (if l = 0 then h * 1 + c * 1 else if l = 1 then c * (1 + 1) else h * (1 + 1))

/-- The standards model, with the harm `h` and the cost `c`. -/
noncomputable abbrev mkS (h c : ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit (Fin 3) Unit (wS h c) (fun _ _ _ => ()) (fun _ _ => True)

/-- In the standards model the premise holds, for every harm and cost. -/
theorem standards_premise (h c : ℝ) :
    Standards (mkS h c) 0 1 2 (fun _ _ => 10) (fun _ => 1) h c 1 1 :=
  ⟨fun _ => zero_le_one, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Premise `Standards` is consistent, with G3, and the one-sided standard is rejected** (`h = 2`, `c = 1`). -/
theorem standards_model : Standards (mkS 2 1) 0 1 2 (fun _ _ => 10) (fun _ => 1) 2 1 1 1 ∧ BadMinority (mkS 2 1) ∧
    ¬ (mkS 2 1).Justified 0 := by
  have : Nonempty (mkS 2 1).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨standards_premise 2 1, Worlds.mk3_badMinority _ _ _,
    (standards_premise 2 1).not_justified ⟨0, one_pos⟩ one_pos one_pos (by norm_num) (Set.mem_univ _)
      (Set.mem_univ _)⟩

/-- **The gap `h ≠ c` is needed.** Where the harm equals the cost (`h = c = 1`), every law gives every person the same,
and the one-sided standard is justified (its producers' rent is a tariff, judged in §1). -/
theorem standards_needs_gap : Standards (mkS 1 1) 0 1 2 (fun _ _ => 10) (fun _ => 1) 1 1 1 1 ∧
    (mkS 1 1).Justified 0 := by
  refine ⟨standards_premise 1 1, Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show wS 1 1 l' s b ≤ wS 1 1 0 s b
  unfold wS
  fin_cases l' <;> norm_num

/-- The double-compliance model: under mutual recognition (`true`) each person gets 1; under double compliance
(`false`), 1 less the extra cost 1/2. -/
noncomputable def wDC (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then 1 else 1 - 1 * (1 / 2)

/-- **Premise `DoubleCompliance` is consistent, with G3, and double compliance is rejected.** -/
theorem double_model :
    DoubleCompliance (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
        (fun _ _ => True)) false true (fun _ => 1) (1 / 2) ∧
      ¬ (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
        (fun _ _ => True)).Justified false := by
  have hD : DoubleCompliance (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
      (fun _ _ => True)) false true (fun _ => 1) (1 / 2) := ⟨fun _ => zero_le_one, fun _ _ => rfl⟩
  have : Nonempty (Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit wDC (fun _ _ _ => ())
      (fun _ _ => True)).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨hD, mutual_recognition hD (by norm_num) ⟨0, one_pos⟩ (Set.mem_univ _)⟩

/-- The union model: separate currencies (`false`) give each person 0; the union (`true`) gives each person the net
gain `n s` of the state. -/
noncomputable def wU (n : Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then n s.1 else 0

/-- The union model over the net gains `n`. -/
noncomputable abbrev mkU (n : Fin 3 → ℝ) : Contract (Worlds.pers 3 kdH hnaH) :=
  Worlds.mk3 (kd := kdH) (hna := hnaH) Unit Bool Unit (wU n) (fun _ _ _ => ()) (fun _ _ => True)

/-- In the union model the premise holds for the net gain of each state. -/
theorem union_premise (n : Fin 3 → ℝ) : Union (mkU n) Finset.univ false true (fun s => n s.1) :=
  ⟨fun s b _ => by show (if true = true then n s.1 else 0) = (if false = true then n s.1 else 0) + n s.1; simp,
    fun s b hb => absurd (Finset.mem_univ b) hb⟩

/-- **Premise `Union` is consistent, with G3, and separate currencies are rejected where the union gains in every
state** (net gains 1, 0, 0). -/
theorem union_model : Union (mkU ![1, 0, 0]) Finset.univ false true (fun s => ![1, 0, 0] s.1) ∧
    BadMinority (mkU ![1, 0, 0]) ∧ ¬ (mkU ![1, 0, 0]).Justified false := by
  refine ⟨union_premise _, Worlds.mk3_badMinority _ _ _, (union_premise _).separate_not_justified
    ⟨0, Finset.mem_univ _⟩ (fun s => ?_) ⟨((0 : Fin 3), ()), by simp⟩ (Set.mem_univ _)⟩
  obtain ⟨i, u⟩ := s
  fin_cases i <;> simp

/-- **Where the union gains on average but loses in one state, the choosers split** (net gains 2, 2, −1, an asymmetric
shock in state 2): both laws are justified; the utilitarian strictly prefers the union, the cautious chooser
`min (·, 0)` separate currencies. -/
theorem union_choosers_split :
    (mkU ![2, 2, -1]).Justified true ∧ (mkU ![2, 2, -1]).Justified false := by
  constructor
  · refine (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [wU, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  · refine (Worlds.mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 0)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [wU, Fintype.sum_prod_type, Fin.sum_univ_three, min_def]
    norm_num

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias kdH := Worlds.Trans3.kdH
@[deprecated (since := "2026-12-11")] alias hnaH := Worlds.Trans3.hnaH
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Trans3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Trans3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Trans3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Trans3.mkT_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias rejected_of_surplus := Contract.Transfers.not_justified_of_total
@[deprecated (since := "2026-12-11")] alias panelErr := Majority.panelErr
@[deprecated (since := "2026-12-11")] alias panelErr_eq := Majority.panelErr_eq
@[deprecated (since := "2026-12-11")] alias lot_panel_lt := Majority.lot_panel_lt
@[deprecated (since := "2026-12-11")] alias lot_panel_of_badMinority := Majority.lot_panel_of_badMinority

end Lex.TradeII
