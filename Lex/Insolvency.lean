/-
Lex.Insolvency: insolvency, credit and the enforcement of judgments. Articles 003.52, 004.23, 004.48,
004.50, 004.51, 004.52 and 006.35 (the part on discharge and exemptions).

Imports `Lex.Finance` (the Diamond–Dybvig run, reused as the creditors' race), `Lex.Corporations` (the judgment-proof
entity, the tort shield, the vehicle) and `Lex.Contracts` (consent defects).
Premises: the veil (`Contract.Justified`, the one normative axiom); G and G3 (every model has three actors and
one bad actor per state, `Models.mk3_badMinority`); I (I1, I2); the rule above the veil on irreversible surrender
(`Contract.NoSurrenderEnforced`, Const. Art. 13(5)); the code's choices that malice is not counted, that a bad actor's own
welfare counts, and that redistribution corrects a market failure (the core's one transfers premise, read here as the
price and terms of credit). Every result holds for every chooser (every increasing concave `φ`: Rawls and Harsanyi at
once) unless it says otherwise.

**Derived.**
* (a) **The creditors' race and the stay** (004.50(a), 003.52(c); Jackson 1982). Individual enforcement against an
  insolvent debtor is a run: the Diamond–Dybvig results of `Lex.Finance` carry over unchanged (`seize_best_in_race`,
  `wait_best_calm`, `race_example`; under I, `selfish_seizes`, `selfish_waits`). There is no race unless the debtor is
  insolvent at liquidation value (`no_race_of_solvent`): that is the trigger. Every seizure destroys going-concern
  value (`race_total`, `race_destroys`); the stay beats the full race for every creditor (`full_race_each`,
  `stay_beats_full_race`); under a stay no self-interested creditor seizes, good or bad (`selfish_stays`). Behind the
  veil (premise RC, `Race`): every chooser weakly prefers the stay (`Race.prefers`), the cautious chooser strictly
  wherever a race leaves some creditor below its pro-rata share (`Race.superior`), and individual enforcement is
  then not justified (`Race.not_justified`).
* (b) **Absolute priority** (004.50(b)). Security and entitlements lower the cost of credit (`breakEven_spec`,
  `breakEven_lt`); a deviation in bankruptcy invites forum shopping under I (`selfish_shops`), absolute priority does
  not (`selfish_no_shop`); a deviation is waste within the group of debtor and creditors, rejected by every chooser
  given transfers (`deviation_not_justified`, through `Waste.not_justified`); without transfers, by the utilitarian
  only (`Waste.util_lt`, `Waste.not_superior`).
* (c) **Reorganization against liquidation by market test** (004.50(c)). Bebchuk's options give every class its
  absolute-priority share whatever the firm is worth, with two classes and with three (`optSenior_eq`,
  `optJunior_eq`, `opt_sum`, `opt3Senior_eq`, `opt3Junior_eq`, `opt3Equity_eq`, `opt3_sum`; under I,
  `selfish_exercises`, `selfish_lapses`); in a second-price auction bidding one's value is dominant
  (`truthful_dominant`); the market test realizes `max V L` (`realized_eq`); a court valuation that errs across the
  liquidation value loses value (`misvalued_loss`). Judicial valuation is rejected where a market test is feasible,
  given transfers (`valuation_not_justified`).
* (d) **Gambling for resurrection and the duty to file** (004.50(d)). At insolvency the owners prefer any gamble with
  an upside (`gamble_for_resurrection`; under I, `selfish_gambles`); creditors in control choose the safe course
  (`creditors_choose_safe`; `trustee_safe`); before insolvency the incentive grows with the debt
  (`solvent_gamble_gain`, `low_debt_no_gamble`). The law without a duty to file is rejected, given transfers
  (`noDuty_not_justified`, through `not_justified_of_sure`: a sure total with a higher mean beats a risky one).
* (e) **Involuntary creditors first; secured credit with the carve-out** (004.52, 004.48; Bebchuk and Fried 1996).
  Priority is a transfer between the creditors (`fp_sum`, `co_sum`, `priority_transfer`, `tortFP_le`); full priority
  for secured credit makes the debtor judgment-proof toward its victims (`secured_shrinks_reach`,
  `fullPriority_underdeters`), the carve-out restores deterrence where the assets cover the harm
  (`carveout_deters`); with V87's insurance as the first line, full priority over involuntary creditors is rejected
  (`fullPriority_not_justified`; every chooser weakly, the utilitarian strictly). Notice filing: a secret lien costs a
  later lender (`secret_lien_loss`), a public register restores the price (`notice_restores`).
* (f) **Personal insolvency** (004.51, 003.52(b), 006.35). A debt that can never be discharged breaks the rule
  against enforced irreversible surrender (premise PD: `PerpetualDebt.breaks_rule`, `not_in_rules`, `not_in_order`); discharge after a period meets it
  (`discharge_meets`, `discharge_justifiedWithin`), and every law of the order of decision discharges
  (`discharge_required`): a requirement, not a policy. The rule does not reach debts from malice
  (`rule_ignores_nonconsensual`). Discharge and exemptions are insurance at a fair price (`Cut`): every chooser weakly
  prefers them, the cautious chooser strictly (`discharge_superior`, `exemption_superior`,
  `seizure_below_floor_not_justified`), the utilitarian strictly where seizure below the floor also causes suffering
  (`Cut.superior_util`). The waiting period bounds the moral hazard (`dischargeGain_eq`, `waiting_removes_gain`,
  `selfish_repays`). Discharging debts from malice would undo deterrence (`discharge_undeters`), and the veil rejects
  it (`maliceDebt_not_justified`, every chooser).
* (g) **Suretyship** (004.23). A guarantee shifts the default risk (`guarantee_shift`); an informed, self-interested
  guarantor gives one only for a benefit (`selfish_guarantees`, `selfish_refuses_unpaid`); an exploited guarantee is
  voidable (`exploitedSurety_not_justified`, every chooser weakly, the utilitarian strictly).
* (h) **Enforcement of judgments** (003.52(a)). An unenforced judgment is not paid (`selfish_ignores_unenforced`) and
  does not deter (`unenforced_no_deterrence`).
* (i) **Lineage estates** (004.51(d)). Per-copy estates let a lineage shed its debts (`fork_sheds`; under I,
  `selfish_sheds`, `selfish_lender_refuses`); a lineage estate does not depend on how the copies hold the assets
  (`lineage_estate_invariant`, `lineage_estate_ge`; `copies_one_estate`); per-copy estates are rejected
  (`perCopy_not_justified`).

**Tools** (section 1; proposed for the core): `superior_of_equalize_ge` (the core's equalizing lemma with the others
no worse off), `Cut` (a priced stop-loss cover, every chooser), `Waste` (with transfers every chooser, without them
the utilitarian), `not_justified_of_sure` (a sure total beats a lower mean, given transfers), `Choice` (I1 for a
choice between two actions).

**Premises introduced**, each consistent with every axiom and G3 in a model of section 11, and needed where shown:
* RC `Race`: consistent (`Models.race_consistent`); the race state is needed (`Models.race_needed`: without it the law
  without a stay is justified).
* `Waste` with the core's `Transfers`: consistent (`Models.waste_consistent`, `Models.gamble_consistent` for the sure
  total); transfers are needed for the every-chooser form (`Models.transfers_needed`: both laws justified).
* `Cut`: consistent (`Models.cut_consistent`); the fair price is needed (`Models.fairPrice_needed`).
* PD `PerpetualDebt`: consistent (`Models.perpetualDebt_consistent`).
* `Choice`: consistent, with a gain (`Models.choice_consistent`).
* Reused, consistent in their own modules: `Finance.PatientChoice` (`Finance.Models.dd_run`);
  `Corporations.Reciprocal`, `Corporations.Insured` (`Corporations.Models.tort_consistent`); `Corporations.Vehicle`
  (`Corporations.Models.vehicle_consistent`; deterrence needed, `Corporations.transfer_not_favoured`);
  `Contracts.ConsentDefect` (`Contracts.Small.fraud_world`).

**Not derivable, and the priority rules suggested.**
1. Without transfers (no repricing of credit), the choosers split on deviations from priority, on judicial valuation
   and on the duty to file (`Models.transfers_needed`). Suggested: a DEFAULT below the veil, absolute priority, the
   market test and the duty to file: the utilitarian's choice, and every chooser's wherever credit can be repriced.
2. The length of the waiting period: the veil requires discharge after a period (the rule against enforced irreversible surrender) and the period bounds the
   hazard (`waiting_removes_gain`), but any period long enough is justified. Suggested: the freedom step, the
   shortest period that leaves strategic discharge unprofitable for a debtor able to pay.
3. The level of the exempt floor: any floor at a fair price is preferred where it binds. Suggested: the social
   minimum the safety net guarantees (the cascade's floor step), so that enforcement never takes a being below what
   the polity would otherwise pay it.
4. The point before insolvency at which creditors get a voice: the gamble's pull grows with the debt
   (`solvent_gamble_gain`) but the veil fixes no threshold short of insolvency. Suggested: the duty to file at
   insolvency (derived); earlier restructuring by the debtor's choice (freedom).
5. The every-chooser form of the stay is proved for creditors of equal chance. A copy of a `k`-copy lineage has `1/k`
   of an individual's chance: its claims are held by the lineage estate (section 10), which counts once.

**Choices made**: Art. 13(5) read as requiring discharge of
debts from agreements (premise PD); discharge and exemptions judged ex ante as priced insurance, not ex post
transfers; involuntary creditors before secured creditors, with V87's insurance or capital first; the market test
(options or an auction) as the default way to decide reorganization; one estate per lineage under common control.
-/

import Lex.Finance
import Lex.Corporations
import Lex.Contracts

open Finset Filter

namespace Lex.Insolvency

open Contract (superior_of_paretoBetter not_justified_of_superior mass expect_eq_lot lot cut_le cut_lt_min
  value_eq_states subset_upto prefers_of_expect superior_of_expect' act_ne_of_lt exists_bad exists_good Transfers
  Redistributable WithTransfers not_justified_of_redistribution total NoSurrenderEnforced PaternalismRules
  expect_le_of_floor not_superior_of_le not_superior_of_lt prob_nonneg' state_le_of_equalize_ge prefers_of_equalize_ge
  superior_of_equalize_ge Cut Waste not_justified_of_sure Choice)

/-! ## 1. Tools (in the core)

The four tools the sections below share moved to the core, each once, with deprecated aliases at the end of this file: equalizing a group with the beings outside it no
worse off (`Contract.state_le_of_equalize_ge`, `prefers_of_equalize_ge`, `superior_of_equalize_ge`); the stop-loss cut
(`Contract.Cut`, of which insurance at one's own fair price, `Contract.Fair`, is a case: `Contract.Fair.toCut`); waste
(`Contract.Waste`); a sure total (`Contract.not_justified_of_sure`); and the two-action form of I1 (`Contract.Choice`).
Each holds for every chooser, except `Waste.util_lt` (utilitarian only). -/

/-! ## 2. (a) The creditors' race and the stay (Jackson 1982), the Diamond–Dybvig run reused

A debtor holds `N` units of assets, worth `1` each if seized and sold piecemeal, and `R > 1` each if kept together to
the end (the going concern). Its `N` creditors each hold a claim worth `c₁` units of liquidation value; a creditor who
enforces on its own (seizes) collects its claim in full while the assets last, first come, first served; those who
wait share what is left, grown at `R`. This is the Diamond–Dybvig deposit game of `Lex.Finance` (section 2) read for
creditors: seizing is withdrawing early, waiting is waiting, `Finance.early` and `Finance.late` are what each gets.
So the results of `Lex.Finance` carry over unchanged: individual enforcement is a run on the debtor. -/

section RaceClean

variable {N R c₁ k : ℝ}

/-- **(a) The race: seizing is the strict best response when every other creditor seizes** (`Finance.run_best`). If
the debtor cannot pay all but one creditor at liquidation value (`N < (N - 1) c₁`), a creditor who waits while the
other `N - 1` seize gets nothing, and one who seizes with them gets its pro-rata share of the liquidation value. -/
theorem seize_best_in_race (hN : 1 < N) (hins : N < (N - 1) * c₁) :
    Finance.late N R c₁ (N - 1) < Finance.early N c₁ N :=
  Finance.run_best hN hins

/-- **(a) The calm: waiting is the strict best response when no other creditor seizes** (`Finance.wait_best_strict`),
when the going concern pays each creditor more than its claim at liquidation value (`c₁ < late N R c₁ 0 = R`). So
both outcomes are equilibria: a race is a coordination failure, not a fact about the debtor. -/
theorem wait_best_calm (hIC : c₁ < Finance.late N R c₁ 0) :
    Finance.early N c₁ (0 + 1) < Finance.late N R c₁ 0 :=
  Finance.wait_best_strict le_rfl hIC

/-- **(a) No race outside insolvency** (`Finance.wait_dominant`). If the debtor can pay every claim at liquidation value
(`c₁ ≤ 1`: it is solvent even piecemeal), waiting is strictly better for a creditor whatever the others do. The race,
and with it the need for a collective proceeding, arises only at insolvency (`c₁ > 1`). -/
theorem no_race_of_solvent (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R) (hk : 0 ≤ k) (hkN : k + 1 ≤ N) :
    Finance.early N c₁ (k + 1) < Finance.late N R c₁ k :=
  Finance.wait_dominant hc0 hc1 hR hk hkN

/-- **(a) Both outcomes, in numbers** (`Finance.both_equilibria_example`): three creditors, one of whose claims is
due at once, `R = 5`, `c₁ = 2`. -/
theorem race_example :
    Finance.early 3 2 (1 + 1) < Finance.late 3 5 2 1 ∧ Finance.late 3 5 2 (3 - 1) < Finance.early 3 2 3 ∧
      Finance.late 3 5 2 1 = 5 / 2 :=
  Finance.both_equilibria_example

/-- **(a) What `k` seizures leave in all.** While the assets last (`k c₁ ≤ N`, `k < N`), the creditors together get the
going-concern value `R N` less `(R - 1)` for every unit seized: each unit sold piecemeal loses the going-concern
surplus. -/
theorem race_total (hk : k * c₁ ≤ N) (hkN : k < N) :
    k * Finance.early N c₁ k + (N - k) * Finance.late N R c₁ k = R * N - (R - 1) * (k * c₁) := by
  have hne : N - k ≠ 0 := (sub_pos.2 hkN).ne'
  simp only [Finance.early, Finance.late, hk, ite_true]
  field_simp
  ring

/-- **(a) Every seizure destroys value.** With at least one seizure (`0 < k`, a positive claim) and a going-concern
surplus (`1 < R`), the creditors together get strictly less than the going-concern value `R N`, which the stay
keeps. -/
theorem race_destroys (hk : k * c₁ ≤ N) (hkN : k < N) (hk0 : 0 < k) (hc : 0 < c₁) (hR : 1 < R) :
    k * Finance.early N c₁ k + (N - k) * Finance.late N R c₁ k < R * N := by
  rw [race_total hk hkN]
  have : 0 < (R - 1) * (k * c₁) := mul_pos (by linarith) (mul_pos hk0 hc)
  linarith

/-- **(a) The full race.** When every creditor seizes and the debtor is insolvent at liquidation value (`N < N c₁`),
each gets its pro-rata share `1` of the liquidation value: the creditors together get `N`, not `R N`. -/
theorem full_race_each (hN : 0 < N) (hins : N < N * c₁) : Finance.early N c₁ N = 1 := by
  have h : ¬ N * c₁ ≤ N := not_le.2 hins
  simp only [Finance.early, h, ite_false]
  exact div_self hN.ne'

/-- **(a) The stay beats the full race for every creditor.** Under a stay the going concern is kept and each creditor
gets its claim, or its share `R` of the going concern if that is less: `min c₁ R`, more than the `1` of the full
race, whenever the debtor is insolvent at liquidation value (`1 < c₁`) and the assets are worth more together
(`1 < R`). -/
theorem stay_beats_full_race (hc : 1 < c₁) (hR : 1 < R) : 1 < min c₁ R :=
  lt_min hc hR

end RaceClean

section RaceVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {seize wait : C.Action}
  {u : ℝ → ℝ} {N R c₁ n : ℝ}

/-- **(a) The race is an equilibrium under I** (`Finance.selfish_runs`, read for creditors). When all `N - 1` other
creditors seize and the debtor cannot pay all but one at liquidation value, a self-interested creditor does not wait:
it seizes too. Premise DG of `Lex.Finance` (`Finance.PatientChoice`) states what seizing and waiting pay it. -/
theorem selfish_seizes (hb : W.actor b) (hs : C.selfish s b)
    (hg : Finance.PatientChoice C l s b seize wait u N R c₁ (N - 1)) (hu : StrictMono u) (hN : 1 < N)
    (hins : N < (N - 1) * c₁) : C.act l s b ≠ wait :=
  Finance.selfish_runs hb hs hg hu hN hins

/-- **(a) The calm is an equilibrium under I** (`Finance.selfish_waits`): when only `n` others seize and the going
concern pays a waiting creditor more than its claim, a self-interested creditor does not seize. -/
theorem selfish_waits (hb : W.actor b) (hs : C.selfish s b)
    (hg : Finance.PatientChoice C l s b seize wait u N R c₁ n) (hu : StrictMono u) (hn : 0 ≤ n)
    (hIC : c₁ < Finance.late N R c₁ n) : C.act l s b ≠ seize :=
  Finance.selfish_waits hb hs hg hu hn hIC

/-- **(a) Under a stay no creditor seizes, good or bad** (I1). The stay voids a seizure after the opening of the
proceeding and avoids one made just before it (a preference): what was seized goes back to the estate and is shared
pro rata. Seizing then pays the creditor its share `p` less the cost `κ > 0` of seizing, and it harms no one, so it
gives a bad creditor no malice either; waiting pays `p`. A self-interested creditor does not seize. -/
theorem selfish_stays {p κ : ℝ} (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b seize wait p (-κ))
    (hκ : 0 < κ) : C.act l s b ≠ seize :=
  h.declines hb hs (by linarith)

/-- **Premise RC (the creditors' race).** The creditors `G` have equal chances `w0` behind the veil (true of
individuals, `Contract.chance_eq_of_human`). Under the stay `lS` (a collective proceeding: individual enforcement is
stayed, the assets are kept together or sold as a whole, and the proceeds are shared pro rata) each creditor gets the
same `m s` in each state. Under individual enforcement `lR` the creditors together get no more than under the stay
(a race only divides what the stay would share, and seizures break up the going concern, `race_destroys`). No other
being is better off under `lR` (the debtor's owners keep any surplus the going concern leaves). -/
structure Race (C : Contract W) (G : Finset W.Being) (lR lS : C.Law) (m : C.State → ℝ) (w0 : ℝ) : Prop where
  chance : ∀ b ∈ G, C.chance b = w0
  stay : ∀ s, ∀ b ∈ G, C.welfare lS s b = m s
  race_le : ∀ s, ∑ b ∈ G, C.welfare lR s b ≤ G.card * m s
  others : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lS s b

variable {G : Finset W.Being} {lR lS : C.Law} {m : C.State → ℝ} {w0 : ℝ}

/-- **(a) The creditors' bargain, behind the veil: every chooser weakly prefers the stay.** -/
theorem Race.prefers (h : Race C G lR lS m w0) : C.Prefers lS lR :=
  prefers_of_equalize_ge h.chance h.stay h.race_le h.others

/-- **(a) The stay is superior to individual enforcement** (every chooser weakly; the cautious chooser strictly)
wherever a race leaves some creditor, in some state, below its pro-rata share: the first to seize takes more, the
later get less, and the going concern is lost (`selfish_seizes` derives the race from I1; `no_race_of_solvent` says
it happens only at insolvency). -/
theorem Race.superior (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s) :
    C.Superior lS lR :=
  superior_of_equalize_ge h.chance h.stay h.race_le h.others hrace

/-- **(a) Individual enforcement against an insolvent debtor is not justified** where a collective proceeding with a
stay is feasible and a race can happen. -/
theorem Race.not_justified (h : Race C G lR lS m w0) (hrace : ∃ s, ∃ b ∈ G, C.welfare lR s b < m s)
    (hf : lS ∈ C.feasible) : ¬ C.Justified lR :=
  not_justified_of_superior hf (h.superior hrace)

end RaceVeil

/-! ## 3. (b) Absolute priority: keep the non-bankruptcy entitlements

A collective proceeding exists to stop the race, not to change who is owed what. If bankruptcy changed the order of
claims, a party favoured by the change would file to get it (forum shopping), even a debtor that needs no proceeding,
and lenders would price the change into credit. The change itself is a transfer within the group of debtor and
creditors, which the price of credit undoes ex ante; what remains is the cost of the strategic filings. -/

section PriorityClean

/-- **The break-even rate.** A competitive lender who lends one unit to a borrower that defaults with chance `p` and
then recovers `ρ` breaks even at the rate `r` with `(1 - p)(1 + r) + p ρ = 1`. -/
noncomputable def breakEven (p ρ : ℝ) : ℝ := (1 - p * ρ) / (1 - p) - 1

/-- The break-even rate pays the lender back on average. -/
theorem breakEven_spec {p ρ : ℝ} (hp : p < 1) : (1 - p) * (1 + breakEven p ρ) + p * ρ = 1 := by
  have hne : 1 - p ≠ 0 := (sub_pos.2 hp).ne'
  unfold breakEven
  field_simp
  ring

/-- **A higher recovery means cheaper credit.** With a positive chance of default, the break-even rate falls
strictly as the recovery in default rises. So (004.48(a)) security, which raises the secured lender's recovery,
lowers the cost of credit; and (b) a bankruptcy rule that cuts a class's recovery below its entitlement raises that
class's rate: the value of the entitlement is lost to credit and moved, at a price, to whoever gains. -/
theorem breakEven_lt {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) : breakEven p ρ < breakEven p ρ' := by
  unfold breakEven
  have h1 : 0 < 1 - p := sub_pos.2 hp
  have h2 : (1 - p * ρ) * (1 - p)⁻¹ < (1 - p * ρ') * (1 - p)⁻¹ :=
    mul_lt_mul_of_pos_right (by nlinarith) (inv_pos.2 h1)
  simp only [div_eq_mul_inv]
  linarith

/-- **(004.48(c)) A secret lien costs a later lender.** A lender that prices its loan on the recovery `ρ` it can see,
when a lien it cannot see cuts its recovery to `ρ' < ρ`, gets back strictly less than it lent on average: an unseen
priority moves value from creditors who could not price it. -/
theorem secret_lien_loss {p ρ ρ' : ℝ} (hp0 : 0 < p) (hp : p < 1) (hρ : ρ' < ρ) :
    (1 - p) * (1 + breakEven p ρ) + p * ρ' < 1 := by
  have := breakEven_spec (ρ := ρ) hp
  nlinarith

/-- **(004.48(c)) Notice filing restores the price.** A lender that sees the lien in a public register prices the
recovery `ρ'` it will get, and breaks even. -/
theorem notice_restores {p ρ' : ℝ} (hp : p < 1) : (1 - p) * (1 + breakEven p ρ') + p * ρ' = 1 :=
  breakEven_spec hp

end PriorityClean

section PriorityVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {file stay : C.Action} {p d κ : ℝ}

/-- **(b) Forum shopping, under I.** Where the bankruptcy rule moves `d` to a party that files, at a filing cost `κ`,
a self-interested party files whenever `κ < d`, whether or not the debtor needs a proceeding. -/
theorem selfish_shops (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b file stay p (d - κ)) (hd : κ < d) :
    C.act l s b ≠ stay :=
  h.takes hb hs (by linarith)

/-- **(b) Under absolute priority nobody shops** (I): filing moves nothing (`d = 0`) and costs `κ > 0`, so a
self-interested party files only when the proceeding itself is needed. -/
theorem selfish_no_shop (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b file stay p (0 - κ))
    (hκ : 0 < κ) : C.act l s b ≠ file :=
  h.declines hb hs (by linarith)

/-- **(b) Deviations from the entitlements are rejected (every chooser, given transfers).** Let `G` be the debtor's
owners and creditors. Under the deviating law `lD` the bankruptcy order of claims differs from the order outside
bankruptcy; the difference is a transfer within `G`, and the strategic filings it invites (`selfish_shops`) cost
`G` something in some state; nobody outside `G` gains. That is `Waste C G lD lA` against absolute priority `lA`. Where
the price and terms of credit can share a gain among `G` (the one transfers premise), `lD` is not justified. The
carve-outs the veil adds (involuntary creditors first, section 6; the exempt floor, section 7) are entitlements in
and out of bankruptcy alike, so they are no deviation. -/
theorem deviation_not_justified {G : Finset W.Being} {lD lA : C.Law} (h : Waste C G lD lA) (hT : Transfers C G)
    (hf : lA ∈ C.feasible) : ¬ C.Justified lD :=
  h.not_justified hT hf

end PriorityVeil

/-! ## 4. (c) Reorganization against liquidation, decided without valuation disputes

The estate should continue (be reorganized or sold as a going concern) exactly where its going-concern value exceeds
its liquidation value. A court that values the firm can err, and every class has an interest in the valuation. Two
devices decide without a court valuation: options (Bebchuk 1988), which give each junior class the right to buy out
the classes above it at the face value of their claims, and an auction of the going concern (Aghion, Hart and Moore
1992 combine the two). -/

section ReorgClean

/-- **Options, two classes.** The senior class holds a claim `D`; the junior class holds the option to buy it out at
`D`. The junior exercises exactly when the firm is worth more than `D`. The senior then gets `D`, or the firm `V`. -/
noncomputable def optSenior (V D : ℝ) : ℝ := if D < V then D else V

/-- What the junior class gets under the options: the firm less `D` if it exercises, else nothing. -/
noncomputable def optJunior (V D : ℝ) : ℝ := if D < V then V - D else 0

/-- **(c) The options give the senior class its absolute-priority share**, `min V D`, whatever the firm is worth, and
no one needs to know `V` but the junior class deciding whether to exercise. -/
theorem optSenior_eq (V D : ℝ) : optSenior V D = min V D := by
  unfold optSenior
  split_ifs with h
  · rw [min_eq_right h.le]
  · rw [min_eq_left (not_lt.1 h)]

/-- **(c) The options give the junior class its absolute-priority share**, `max (V - D) 0`. -/
theorem optJunior_eq (V D : ℝ) : optJunior V D = max (V - D) 0 := by
  unfold optJunior
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_lt.1 h])]

/-- Under the options the two classes share the whole firm. -/
theorem opt_sum (V D : ℝ) : optSenior V D + optJunior V D = V := by
  unfold optSenior optJunior
  split_ifs <;> ring

/-- **Options, three classes.** Senior claim `D₁`, junior claim `D₂`, equity. Equity holds the option to buy out both
at `D₁ + D₂`; the junior class holds the option to buy out the senior at `D₁`. Equity exercises when the firm is worth
more than `D₁ + D₂`; otherwise the junior class exercises when it is worth more than `D₁`. -/
noncomputable def opt3Senior (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then D₁ else if D₁ < V then D₁ else V

/-- What the junior class gets under the three-class options. -/
noncomputable def opt3Junior (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then D₂ else if D₁ < V then V - D₁ else 0

/-- What equity gets under the three-class options. -/
noncomputable def opt3Equity (V D₁ D₂ : ℝ) : ℝ := if D₁ + D₂ < V then V - D₁ - D₂ else 0

/-- **(c) Three classes: the senior class gets its absolute-priority share** `min V D₁`. -/
theorem opt3Senior_eq {D₂ : ℝ} (hD₂ : 0 ≤ D₂) (V D₁ : ℝ) : opt3Senior V D₁ D₂ = min V D₁ := by
  unfold opt3Senior
  simp only [min_def]
  split_ifs <;> linarith

/-- **(c) Three classes: the junior class gets its absolute-priority share** `min (max (V - D₁) 0) D₂`. -/
theorem opt3Junior_eq {D₂ : ℝ} (hD₂ : 0 ≤ D₂) (V D₁ : ℝ) :
    opt3Junior V D₁ D₂ = min (max (V - D₁) 0) D₂ := by
  unfold opt3Junior
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **(c) Three classes: equity gets its absolute-priority share** `max (V - D₁ - D₂) 0`. -/
theorem opt3Equity_eq (V D₁ D₂ : ℝ) : opt3Equity V D₁ D₂ = max (V - D₁ - D₂) 0 := by
  unfold opt3Equity
  simp only [max_def]
  split_ifs <;> linarith

/-- Under the three-class options the classes share the whole firm. -/
theorem opt3_sum (V D₁ D₂ : ℝ) : opt3Senior V D₁ D₂ + opt3Junior V D₁ D₂ + opt3Equity V D₁ D₂ = V := by
  unfold opt3Senior opt3Junior opt3Equity
  split_ifs <;> ring

/-- **A sealed-bid second-price auction.** A bidder who values the going concern at `v` and bids `x` against a highest
rival bid `r` wins exactly when `r < x`, and then pays `r`. -/
noncomputable def spPay (v x r : ℝ) : ℝ := if r < x then v - r else 0

/-- **(c) Bidding one's value is a dominant strategy** (Vickrey): whatever the rivals bid, no bid pays a bidder more
than its value. So the auction brings out the going-concern value without anyone valuing the firm for the court. -/
theorem truthful_dominant (v x r : ℝ) : spPay v x r ≤ spPay v v r := by
  unfold spPay
  split_ifs <;> linarith

/-- What the estate realizes when it sells the going concern for `P` exactly when `P` exceeds the liquidation value
`L`, and liquidates otherwise. -/
noncomputable def realized (P L : ℝ) : ℝ := if L < P then P else L

/-- **(c) The market test realizes the larger of the two values.** -/
theorem realized_eq (P L : ℝ) : realized P L = max P L := by
  unfold realized
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h)]

/-- **(c) A misvaluation that crosses the liquidation value loses value.** If a court continues the firm exactly when
its valuation `V̂` exceeds the liquidation value `L`, and `V̂` and the true going-concern value `V` lie on opposite
sides of `L`, the estate realizes strictly less than `max V L`. -/
theorem misvalued_loss {V V' L : ℝ} (hwrong : (L < V' ∧ V < L) ∨ (V' ≤ L ∧ L < V)) :
    (if L < V' then V else L) < max V L := by
  rcases hwrong with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : (if L < V' then V else L) = V := by simp only [h1, ite_true]
    rw [e, max_eq_right h2.le]
    exact h2
  · have e : (if L < V' then V else L) = L := by simp only [not_lt.2 h1, ite_false]
    rw [e, max_eq_left h2.le]
    exact h2

end ReorgClean

section ReorgVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {ex lapse : C.Action} {p V D : ℝ}

/-- **(c) A self-interested junior class exercises its option exactly when the firm is worth more than the claim
above it** (I1): exercising pays `V - D` over letting the option lapse. -/
theorem selfish_exercises (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b ex lapse p (V - D))
    (hV : D < V) : C.act l s b ≠ lapse :=
  h.takes hb hs (by linarith)

/-- **(c) and lets it lapse when the firm is worth less** (I1). -/
theorem selfish_lapses (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b ex lapse p (V - D))
    (hV : V < D) : C.act l s b ≠ ex :=
  h.declines hb hs (by linarith)

/-- **(c) Judicial valuation is rejected where a market test is feasible (every chooser, given transfers).** Let `G` be
the claimants. Under `lM` (options or an auction) the estate realizes `max V L` and shares it by absolute priority;
under `lV` (a court values the firm) it realizes no more, strictly less in a state where the valuation errs across
`L` (`misvalued_loss`) or the valuation dispute costs something, and nobody outside `G` gains: `Waste C G lV lM`. -/
theorem valuation_not_justified {G : Finset W.Being} {lV lM : C.Law} (h : Waste C G lV lM) (hT : Transfers C G)
    (hf : lM ∈ C.feasible) : ¬ C.Justified lV :=
  h.not_justified hT hf

end ReorgVeil

/-! ## 5. (d) Gambling for resurrection, and the duty to file

Owners with limited liability hold a call on the firm. Near insolvency, a gamble with a lower mean can raise the
value of that call, at the creditors' expense: the owners gain from the upside and the creditors bear the downside.
At insolvency the owners have nothing left to lose, and every gamble with an upside pays them. Whoever holds the
residual at insolvency, the creditors, chooses the safe course. A duty to file at insolvency hands control to them
(or to a trustee acting for them). -/

section GambleClean

/-- What the owners get from the safe course (a sure value `Vs`, debt `D`). -/
noncomputable def eqSafe (Vs D : ℝ) : ℝ := max (Vs - D) 0

/-- What the owners expect from the gamble (worth `Vh` with chance `θ`, nothing otherwise). -/
noncomputable def eqGamble (θ Vh D : ℝ) : ℝ := θ * max (Vh - D) 0

/-- What the creditors get from the safe course. -/
noncomputable def crSafe (Vs D : ℝ) : ℝ := min Vs D

/-- What the creditors expect from the gamble. -/
noncomputable def crGamble (θ Vh D : ℝ) : ℝ := θ * min Vh D

/-- **(d) Gambling for resurrection.** At insolvency (`Vs ≤ D`) the owners strictly prefer any gamble with a chance of
paying the debt (`θ > 0`, `D < Vh`), whatever its mean: the safe course leaves them nothing. -/
theorem gamble_for_resurrection {Vs D θ Vh : ℝ} (hins : Vs ≤ D) (hθ : 0 < θ) (hVh : D < Vh) :
    eqSafe Vs D < eqGamble θ Vh D := by
  unfold eqSafe eqGamble
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  exact mul_pos hθ (by linarith)

/-- **(d) Creditors in control choose the safe course** at insolvency when the gamble has the lower mean
(`θ Vh < Vs`): it gives them at most `θ Vh`, the safe course `Vs`. -/
theorem creditors_choose_safe {Vs D θ Vh : ℝ} (hins : Vs ≤ D) (hθ : 0 ≤ θ) (hneg : θ * Vh < Vs) :
    crGamble θ Vh D < crSafe Vs D := by
  unfold crGamble crSafe
  rw [min_eq_left hins]
  have : θ * min Vh D ≤ θ * Vh := mul_le_mul_of_nonneg_left (min_le_left _ _) hθ
  linarith

/-- **(d) Before insolvency the incentive grows with the debt.** For a solvent firm (`D ≤ Vs`, `D ≤ Vh`) the owners'
gain from the gamble is the loss of mean `θ Vh - Vs` plus the put on the creditors, `(1 - θ) D`. -/
theorem solvent_gamble_gain {Vs D θ Vh : ℝ} (hsol : D ≤ Vs) (hVh : D ≤ Vh) :
    eqGamble θ Vh D - eqSafe Vs D = (θ * Vh - Vs) + (1 - θ) * D := by
  unfold eqSafe eqGamble
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- **(d) With little debt the owners bear their own gambles**: when the put `(1 - θ) D` is at most the loss of mean,
a solvent firm's owners do not gain from the gamble. -/
theorem low_debt_no_gamble {Vs D θ Vh : ℝ} (hsol : D ≤ Vs) (hVh : D ≤ Vh) (hD : (1 - θ) * D ≤ Vs - θ * Vh) :
    eqGamble θ Vh D ≤ eqSafe Vs D := by
  have := solvent_gamble_gain (θ := θ) hsol hVh
  linarith

end GambleClean

section GambleVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {k : W.Being} {gamble safe : C.Action}
  {Vs D θ Vh : ℝ}

/-- **(d) Owners in control gamble at insolvency, under I.** If the owner-manager `k` chooses between the safe course
and the gamble with its owners' payoffs, a self-interested `k` does not take the safe course. -/
theorem selfish_gambles (hk : W.actor k) (hs : C.selfish s k)
    (h : Choice C l s k gamble safe (eqSafe Vs D) (eqGamble θ Vh D - eqSafe Vs D)) (hins : Vs ≤ D) (hθ : 0 < θ)
    (hVh : D < Vh) : C.act l s k ≠ safe :=
  h.takes hk hs (by linarith [gamble_for_resurrection hins hθ hVh])

/-- **(d) Creditors or their trustee in control do not gamble, under I.** -/
theorem trustee_safe (hk : W.actor k) (hs : C.selfish s k)
    (h : Choice C l s k gamble safe (crSafe Vs D) (crGamble θ Vh D - crSafe Vs D)) (hins : Vs ≤ D) (hθ : 0 ≤ θ)
    (hneg : θ * Vh < Vs) : C.act l s k ≠ gamble :=
  h.declines hk hs (by linarith [creditors_choose_safe hins hθ hneg])

/-- **(d) The law without a duty to file is rejected (every chooser, given transfers).** Let `G` be the owners and
creditors of a firm that is insolvent in the states considered. Under the duty to file (`lF`) control passes to the
creditors, who keep the safe value: `G`'s total is `Vs` in every state (`trustee_safe`). Without it (`lN`) the owners
gamble (`selfish_gambles`), and `G`'s total has a mean below `Vs`; nobody outside `G` gains. Where transfers within `G`
are possible (the price and terms of credit), `lN` is not justified: `lF` with each member's mean under `lN` plus an
equal share of the gain, paid for sure, is better for every member by every chooser's lights. -/
theorem noDuty_not_justified {G : Finset W.Being} {lN lF : C.Law} (hT : Transfers C G) (hf : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) (hsure : ∀ s, total C G lF s = Vs)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G lN s < mass C * Vs) : ¬ C.Justified lN :=
  not_justified_of_sure (Contract.Transfers.redistributable hT hf) hout hsure hmean

end GambleVeil

/-! ## 6. (e) Involuntary creditors first; secured credit with the carve-out (Bebchuk and Fried 1996)

A debtor with assets `A` owes a secured (or other contractual, adjusting) creditor `S` and a tort victim (an
involuntary, non-adjusting creditor) `H`. Under full priority the secured creditor is paid first; under the carve-out
the victim is. The two rules divide the same assets: the difference is a transfer between the two creditors. But the
secured creditor priced its rank, and the victim could not. Full priority lets the debtor and the secured creditor
agree to move value from the victim; and since the debtor answers to the victim only out of what the secured creditor
leaves, full priority works like the entity shield of `Lex.Corporations`: it under-deters. -/

section SecuredClean

/-- What the secured creditor recovers under full priority. -/
noncomputable def secFP (A S : ℝ) : ℝ := min A S

/-- What the tort victim recovers under full priority: what the secured creditor leaves, up to the harm. -/
noncomputable def tortFP (A S H : ℝ) : ℝ := min (max (A - S) 0) H

/-- What the tort victim recovers under the carve-out (victims first). -/
noncomputable def tortCO (A H : ℝ) : ℝ := min A H

/-- What the secured creditor recovers under the carve-out. -/
noncomputable def secCO (A S H : ℝ) : ℝ := min (max (A - H) 0) S

/-- Under full priority the two creditors share `min A (S + H)`. -/
theorem fp_sum {A S H : ℝ} (hH : 0 ≤ H) : secFP A S + tortFP A S H = min A (S + H) := by
  unfold secFP tortFP
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Under the carve-out the two creditors share the same `min A (S + H)`. -/
theorem co_sum {A S H : ℝ} (hS : 0 ≤ S) : secCO A S H + tortCO A H = min A (S + H) := by
  unfold secCO tortCO
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **(e) The carve-out never gives the victim less.** -/
theorem tortFP_le {A S H : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) : tortFP A S H ≤ tortCO A H :=
  min_le_min_right H (max_le (by linarith) hA)

/-- **(e) Priority is a transfer between the two creditors**: what the victim gains under the carve-out, the secured
creditor loses, and no more. -/
theorem priority_transfer {A S H : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) :
    tortCO A H - tortFP A S H = secFP A S - secCO A S H := by
  have h1 := fp_sum (A := A) (S := S) hH
  have h2 := co_sum (A := A) (H := H) hS
  linarith

/-- **(e) Full priority makes the debtor judgment-proof toward its victims** (`Corporations.judgmentProof_more_risk`).
Under full priority the debtor answers to a victim only out of what the secured creditor leaves, `max (A - S) 0`: its
owners bear `Corporations.cappedCost c q h (max (A - S) 0)`. If that is below the harm, the care they choose leaves at
least the chance of an accident that efficient care leaves: priority to secured credit is an entity shield by
contract. -/
theorem fullPriority_underdeters {X : Type*} {c q : X → ℝ} {h A S : ℝ} (hAS : max (A - S) 0 < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h (max (A - S) 0)) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hAS hxA hs

/-- **(e) The carve-out restores deterrence where the assets cover the harm** (`Corporations.minimumCapital_iff`): the
victims reach all of `A`, and if `h ≤ A` the owners bear the social cost and choose efficient care. -/
theorem carveout_deters {X : Type*} {c q : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Lex.Minimizes (Corporations.cappedCost c q h A) x ↔ Corporations.EfficientCare c q h x :=
  Corporations.minimumCapital_iff hA

/-- **(e) A secured debt shrinks what victims can reach**: with positive assets and a positive secured claim, the
victims reach strictly less than `A`. -/
theorem secured_shrinks_reach {A S : ℝ} (hA : 0 < A) (hS : 0 < S) : max (A - S) 0 < A :=
  max_lt (by linarith) hA

end SecuredClean

section SecuredVeil

variable {W : World} {C : Contract W}

/-- **(e) Full priority over involuntary creditors is rejected (every chooser weakly, the utilitarian strictly)**:
`Corporations.tortShield_not_justified`, read for priority. Under full priority (`lP`) the debtor's owners choose the
care `xA` that minimizes what they bear when victims reach only `max (A - S) 0` (`fullPriority_underdeters`), and every
being of `G` bears the social cost of `xA` on average (premise R, reciprocal exposure: behind the veil one may be the
debtor's owner or its victim). Under the carve-out with the insurance or capital of Article V87 (`lC`) the owners
choose efficient care `xs` (`carveout_deters`) and every being of `G` bears its social cost for sure. If `xA` is not
efficient, `lC` is superior and `lP` is not justified. The insurance or capital rule of V87 is the first line; the
carve-out is the second, for what insurance and capital do not cover. -/
theorem fullPriority_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X} {G : Finset W.Being}
    {lP lC : C.Law} {base : W.Being → ℝ} (hs : Corporations.EfficientCare c q h xs)
    (hne : ¬ Corporations.EfficientCare c q h xA)
    (hR : Corporations.Reciprocal C G lP base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lC base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lP s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lC ∈ C.feasible) : C.Superior lC lP ∧ ¬ C.Justified lP :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end SecuredVeil

/-! ## 7. (f) Personal insolvency: discharge, exemptions, debts not discharged

A debt that can never be discharged binds the debtor's future self for good. The rule against enforced irreversible surrender (Const. Art. 13(5): no agreement
that binds one's future self irreversibly is enforced; core `Contract.NoSurrenderEnforced`, ranked above the veil)
then requires discharge after a period: it is a requirement, not a policy (premise PD). The veil adds the reason for
the rest: discharge and exemptions are insurance against bad luck, bought at a fair price through the price of
credit (Jackson 1985), so every chooser prefers them (`Cut`). Their moral hazard is bounded by a waiting period and by
keeping debts from malice (intentional torts, fines) out of the discharge, since discharging them would undo
deterrence. That rule does not reach those debts: they come from no agreement. -/

section DischargeRule

variable {W : World} {C : Contract W} {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
  {lN lD : C.Law} {b : W.Being} {z : W.Liberty}

/-- **Premise PD (a debt that binds the future self).** Under `lN` the debtor `b` lacks the liberty `z` (to keep what
it earns beyond the exempt floor, a fresh start) because `lN` enforces `b`'s own agreement (its borrowing,
`bySurrender`), and nothing ever ends that (`irreversible`: no discharge, at any time). Under `lD` every agreement that
curtails a liberty can be undone: debts are discharged after a period. -/
structure PerpetualDebt (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (lN lD : C.Law) (b : W.Being) (z : W.Liberty) : Prop where
  bound : ¬ C.free lN b z
  by_agreement : bySurrender lN b z
  forever : irreversible lN b z
  discharge_reversible : ∀ b' z', bySurrender lD b' z' → ¬ irreversible lD b' z'

/-- **(f) A debt that can never be discharged breaks the rule against enforced irreversible surrender** (Const. Art. 13(5)). -/
theorem PerpetualDebt.breaks_rule (h : PerpetualDebt C bySurrender irreversible lN lD b z) :
    ¬ NoSurrenderEnforced C bySurrender irreversible lN :=
  fun hr => hr b z h.bound h.by_agreement h.forever

/-- **(f) Discharge after a period meets the rule against enforced irreversible surrender.** -/
theorem PerpetualDebt.discharge_meets (h : PerpetualDebt C bySurrender irreversible lN lD b z) :
    NoSurrenderEnforced C bySurrender irreversible lD :=
  fun b' z' _ hb => h.discharge_reversible b' z' hb

/-- **(f) The law without discharge is outside the paternalism rules**, whatever the competence test. -/
theorem PerpetualDebt.not_in_rules (h : PerpetualDebt C bySurrender irreversible lN lD b z) (L : Liberties C) :
    lN ∉ PaternalismRules C L bySurrender irreversible :=
  fun hm => h.breaks_rule hm.2

/-- **(f) Discharge is required, not a policy.** Wherever some feasible law meets the paternalism rules, every law the order
of decision admits (the paternalism rules, then the veil, then the cascade: `Contract.Order`) enforces no agreement that binds a
being's future self irreversibly: every debt from an agreement can be discharged. -/
theorem discharge_required {I : Institutions C} {t : ℝ} {l : C.Law}
    (hl : l ∈ Contract.Order C I t bySurrender irreversible)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    NoSurrenderEnforced C bySurrender irreversible l :=
  (Contract.order_justifiedWithin hl hR).2.1.2

/-- **(f) The order of decision never admits a law without discharge**, wherever some feasible law meets the paternalism rules. -/
theorem PerpetualDebt.not_in_order (h : PerpetualDebt C bySurrender irreversible lN lD b z) {I : Institutions C}
    {t : ℝ} (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    lN ∉ Contract.Order C I t bySurrender irreversible :=
  fun hl => h.breaks_rule (discharge_required hl hR)

/-- **(f) Discharge is required in the order with the three priority rules** (the `OrderL` form of
`discharge_required`): wherever some feasible law meets all three priority rules (`Contract.TRules`: the paternalism
rules, the torture rule, the rule against killing an innocent), every law the order with them admits enforces no
agreement that binds a being's future self irreversibly. -/
theorem discharge_required_rules {I : Institutions C} {t : ℝ} {permits kills : C.Law → Prop} {l : C.Law}
    (hl : l ∈ Contract.OrderL C I t (Contract.TRules C I.toLiberties bySurrender irreversible permits kills))
    (hR : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    NoSurrenderEnforced C bySurrender irreversible l :=
  (Contract.orderL_tRules_mem hl hR).1.2

/-- **(f) The order with the three priority rules never admits a law without discharge**, wherever some feasible
law meets them all. -/
theorem PerpetualDebt.not_in_orderL (h : PerpetualDebt C bySurrender irreversible lN lD b z) {I : Institutions C}
    {t : ℝ} {permits kills : C.Law → Prop}
    (hR : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    lN ∉ Contract.OrderL C I t (Contract.TRules C I.toLiberties bySurrender irreversible permits kills) :=
  fun hl => h.breaks_rule (discharge_required_rules hl hR)

/-- **(f) Discharge, if the veil justifies it, is chosen within the rule against enforced irreversible surrender.** -/
theorem PerpetualDebt.discharge_justifiedWithin (h : PerpetualDebt C bySurrender irreversible lN lD b z)
    (hj : C.Justified lD) : C.JustifiedWithin {l | NoSurrenderEnforced C bySurrender irreversible l} lD :=
  Contract.justifiedWithin_of_justified hj h.discharge_meets

/-- **(f) The rule against enforced irreversible surrender does not reach debts from malice.** A law meets the rule as soon as every curtailment it enforces
by agreement can be undone; what it does about debts that come from no agreement (intentional torts, fines) does not
enter. So excluding those debts from discharge never conflicts with Const. Art. 13(5). -/
theorem rule_ignores_nonconsensual {l : C.Law} (hrev : ∀ b z, bySurrender l b z → ¬ irreversible l b z) :
    NoSurrenderEnforced C bySurrender irreversible l :=
  fun b z _ hb => hrev b z hb

end DischargeRule

section DischargeVeil

variable {W : World} {C : Contract W} {D : Finset W.Being} {lN lD : C.Law} {t : W.Being → ℝ} {b₀ : W.Being}
  {s₀ : C.State}

/-- **(f) Discharge is insurance the veil buys** (Jackson 1985; every chooser weakly, the cautious chooser strictly).
Under `lD` a debtor whose debts exceed what it can pay is discharged after a period and keeps at least the floor `t`;
its creditors, who price the discharge into credit and spread it over many loans, charge for it in the better
states, and get the same return (`Cut`). If some debtor would otherwise fall below the floor in some state, `lD` is
superior to the law without discharge. -/
theorem discharge_superior (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lD lN :=
  h.superior hb₀ hs₀

/-- **(003.52(b), 004.51(c)) Exemptions are the same insurance** (every chooser weakly, the cautious chooser strictly):
a floor of assets and income that enforcement never takes, priced into credit. Seizing what a being needs to live
also makes it suffer; that suffering is part of its welfare under `lN`, so with it the cut gains in mean as well and
the utilitarian strictly prefers the floor too (`Cut.superior_util`). -/
theorem exemption_superior (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀) :
    C.Superior lD lN :=
  h.superior hb₀ hs₀

/-- **(f) Seizing below the floor is not justified** where the exemption is feasible and would bind. -/
theorem seizure_below_floor_not_justified (h : Cut C D lN lD t) (hb₀ : b₀ ∈ D) (hs₀ : C.welfare lN s₀ b₀ < t b₀)
    (hf : lD ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hb₀ hs₀ hf

end DischargeVeil

section DischargeHazard

/-- **What a debtor able to pay gains by seeking discharge.** Its debt is `D`; during a waiting period of `n` periods its
income above the exempt floor, `y` a period, goes to its creditors; the rest is then discharged. -/
noncomputable def dischargeGain (D y n : ℝ) : ℝ := D - min D (n * y)

/-- **(f) The waiting period bounds the gain**: at most what the period's income does not cover, `max (D - n y) 0`. -/
theorem dischargeGain_eq (D y n : ℝ) : dischargeGain D y n = max (D - n * y) 0 := by
  unfold dischargeGain
  rcases le_total D (n * y) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

/-- **(f) A long enough waiting period removes the gain** for a debtor whose income over the period covers its debt. -/
theorem waiting_removes_gain {D y n : ℝ} (h : D ≤ n * y) : dischargeGain D y n = 0 := by
  rw [dischargeGain_eq, max_eq_right (by linarith)]

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {seek repay : C.Action}
  {p D y n κ : ℝ}

/-- **(f) Under I, a debtor that can pay does not seek discharge** when the waiting period covers its debt and the
proceeding costs it anything (`κ > 0`: the period's limits, the record). -/
theorem selfish_repays (hb : W.actor b) (hs : C.selfish s b)
    (h : Choice C l s b seek repay p (dischargeGain D y n - κ)) (hD : D ≤ n * y) (hκ : 0 < κ) :
    C.act l s b ≠ seek :=
  h.declines hb hs (by rw [waiting_removes_gain hD]; linarith)

/-- **(f) Discharge would undo deterrence of malice.** An intentional harm that gains its author `g` (its malice
included) is deterred by full liability `h` when `g < h`; if a share `δ` of the liability can be discharged, the
expected sanction falls to `(1 - δ) h`, and every harm with `(1 - δ) h ≤ g < h` is no longer deterred. -/
theorem discharge_undeters {g h δ : ℝ} (hfull : g < h) (hdis : (1 - δ) * h ≤ g) : g < h ∧ ¬ g < (1 - δ) * h :=
  ⟨hfull, not_lt.2 hdis⟩

/-- **(f) Debts from malice stay undischarged: the veil rejects discharging them (every chooser)**
(`Corporations.Vehicle.not_justified`, read for discharge). The actor `k` can harm the beings `V` by `h` each, in the
states where it is bad. If its liability for an intentional harm could be discharged (`lD`), its estate pays each
victim only `a < h` and `k` keeps the rest; what it gains from the harm is malice, which the veil does not count.
If the liability is excluded from discharge (`lX`), the full liability deters `k` (I1:
`Corporations.selfish_refrains`), and nothing happens. Then `lX` is better for some and worse for none: `lD` is not
justified where `lX` is feasible. -/
theorem maliceDebt_not_justified {k : W.Being} {V : Finset W.Being} {lD lX : C.Law} {base : W.Being → ℝ}
    {h a : ℝ} (hD : Corporations.Vehicle C k V lD lX base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) (hf : lX ∈ C.feasible) : ¬ C.Justified lD :=
  hD.not_justified hk ha hah hV hf

end DischargeHazard

/-! ## 8. (g) Suretyship

A guarantee moves the creditor's loss in default to the guarantor. Between informed parties it is a trade like any
other, and it is enforced. An informed, self-interested guarantor gives one only for a benefit at least its expected
payment; a guarantee given for nothing by someone close to the debtor (the "emotional" surety of the BGB 138 case
law) is the mark of missing information or of a creditor exploiting a relationship. The veil's answer is Const.
Art. 13(6) with `Lex.Contracts`' consent defects: the exploiter is restricted (the guarantee is voidable where the
creditor knew or should have known), not every guarantee banned. -/

section SuretyClean

/-- What a guarantor of the shortfall, up to the cap `G`, pays when the debtor's assets `A` meet a debt `D`. -/
noncomputable def guarPays (D A G : ℝ) : ℝ := min (max (D - A) 0) G

/-- **(g) A guarantee shifts the default risk to the guarantor**: the creditor collects from the debtor and the
guarantor together `min D (A + G)`, exactly what the guarantor's cover adds to its own `min D A`. -/
theorem guarantee_shift {D A G : ℝ} (hG : 0 ≤ G) : min D A + guarPays D A G = min D (A + G) := by
  unfold guarPays
  simp only [min_def, max_def]
  split_ifs <;> linarith

end SuretyClean

section SuretyVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {accept refuse : C.Action}
  {p e f : ℝ}

/-- **(g) An informed, self-interested guarantor gives a guarantee for a benefit above its expected payment** (I1). -/
theorem selfish_guarantees (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b accept refuse p (f - e))
    (hf : e < f) : C.act l s b ≠ refuse :=
  h.takes hb hs (by linarith)

/-- **(g) and never for nothing** (I1): with no benefit and a positive expected payment, an informed, self-interested
guarantor refuses. A guarantee given for nothing comes from missing information or from exploitation. -/
theorem selfish_refuses_unpaid (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b accept refuse p (0 - e))
    (he : 0 < e) : C.act l s b ≠ accept :=
  h.declines hb hs (by linarith)

/-- **(g) Enforcing an exploited guarantee is rejected (every chooser weakly, the utilitarian strictly)**
(`Contracts.ConsentDefect.not_justified`, read for suretyship). The creditor `x` obtains a guarantee from `y` by
exploiting `y`'s dependence or ignorance in the states where `x` is bad; enforcing it is a transfer from `y` that
gains nothing and costs the pair something. With `x` and `y` of equal standing, voidability (`lV`) is superior to
enforcement (`lE`). The guarantee is restricted on the exploiter's side (Const. Art. 13(6)), and informed guarantees
stand. -/
theorem exploitedSurety_not_justified {x y : W.Being} {lE lV : C.Law} (h : Contracts.ConsentDefect C x y lE lV)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  h.not_justified hxy hch hx hloss hf

end SuretyVeil

/-! ## 9. (h) Enforcement of judgments

A judgment that is not enforced does not deter: the debtor who owes it does better by not paying (the enforcement
premise of `Lex.Contracts`, made explicit). The enforcement itself is bounded twice: by the exempt floor (section 7)
and, where the debtor is insolvent, by the stay (section 2). -/

section Enforcement

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {pay ignore : C.Action} {p J : ℝ}

/-- **(h) An unenforced judgment is not paid, under I**: paying it costs the debtor `J > 0`, not paying costs nothing. -/
theorem selfish_ignores_unenforced (hb : W.actor b) (hs : C.selfish s b) (h : Choice C l s b pay ignore p (0 - J))
    (hJ : 0 < J) : C.act l s b ≠ pay :=
  h.declines hb hs (by linarith)

/-- **(h) Deterrence needs enforcement.** An actor that gains `g > 0` from a wrong faces the expected sanction `e h`,
where `e` is the chance that the judgment is enforced: with no enforcement it is not deterred, whatever the judgment
says. -/
theorem unenforced_no_deterrence {g h : ℝ} (hg : 0 < g) : ¬ g < 0 * h := by
  rw [zero_mul]
  exact not_lt.2 hg.le

end Enforcement

/-! ## 10. (i) Lineage estates: a lineage cannot shed debts by forking

A lineage of AI copies under one control could put its assets in one copy and its debts in another, and let the
indebted copy fail. Estates per copy would let it shed every debt; creditors would then not lend to lineages at all.
One estate per lineage, under common control (the core's `Control.Same`), gives creditors what the lineage has,
however it spreads it over its copies. -/

section LineageClean

/-- **(i) Per-copy estates let a lineage shed its debts**: a creditor of a copy left without assets recovers nothing. -/
theorem fork_sheds {D : ℝ} (hD : 0 ≤ D) : min D 0 = 0 :=
  min_eq_right hD

/-- **(i) A lineage estate does not depend on how the lineage spreads its assets** over its `k` copies: moving assets
between copies (a permutation of the holdings) leaves what the creditor recovers unchanged. -/
theorem lineage_estate_invariant {k : ℕ} (a : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (D : ℝ) :
    min D (∑ i, a (e i)) = min D (∑ i, a i) := by
  rw [Equiv.sum_comp e a]

/-- **(i) A lineage estate gives a creditor at least what any one copy's estate would.** -/
theorem lineage_estate_ge {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (i : Fin k) (D : ℝ) :
    min D (a i) ≤ min D (∑ j, a j) :=
  min_le_min_left D (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i))

end LineageClean

section LineageVeil

variable {W : World} {C : Contract W} {l : C.Law} {s : C.State} {k c : W.Being} {shed keep lend refuse : C.Action}
  {p x κ L : ℝ}

/-- **(i) Copies of one lineage are under common control** (core `Control.Same`): they fall into one estate. -/
theorem copies_one_estate (K : Control C) {b b' : W.Being} (h : W.lineage b = W.lineage b') : K.Same b b' :=
  Or.inl h

/-- **(i) Under per-copy estates a self-interested lineage sheds its debts** (I1): shedding moves `x` to it at a
cost `κ < x`. -/
theorem selfish_sheds (hk : W.actor k) (hs : C.selfish s k) (h : Choice C l s k shed keep p (x - κ)) (hx : κ < x) :
    C.act l s k ≠ keep :=
  h.takes hk hs (by linarith)

/-- **(i) and a self-interested lender then does not lend** (I1): the loan `L > 0` would be lost. -/
theorem selfish_lender_refuses (hc : W.actor c) (hs : C.selfish s c) (h : Choice C l s c lend refuse p (0 - L))
    (hL : 0 < L) : C.act l s c ≠ lend :=
  h.declines hc hs (by linarith)

/-- **(i) Per-copy estates are rejected (every chooser).** If, with credit cut off under per-copy estates (`lC`), every
being is no better off than under one estate per lineage (`lL`), where lineages can borrow, and some being is better
off under `lL` in some state, `lC` is not justified (Pareto, the core's `not_justified_of_better`). -/
theorem perCopy_not_justified {lC lL : C.Law} (hf : lL ∈ C.feasible)
    (hle : ∀ s b, C.welfare lC s b ≤ C.welfare lL s b) (hlt : ∃ s b, C.welfare lC s b < C.welfare lL s b) :
    ¬ C.Justified lC :=
  Contract.not_justified_of_better hf hle hlt

end LineageVeil

/-! ## 11. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract over `Finance.Models.world` (three individuals on Earth, of the present generation, all of
them actors and parties), with three equally likely states and one bad actor in each (the state `s` makes the actor
`s` bad), so that bad actors are a minority (G3, `mk3_badMinority`). Welfare is given directly; it is split into a
share (its positive part) and a suffering (its negative part), which satisfies every resource and environment axiom
for any welfare, however large (so that budget-balanced transfers of any size stay within the axioms). -/

namespace Models

open Classical

/-- The beings of the models. -/
abbrev B := Fin 3

/-- A number is its positive part less its negative part. -/
theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- **The model builder.** Laws `L`, the feasible ones `F`, welfare `w`, liberties left free `fr`; actions `A`, with
`act` a best response by the payoffs `pay` (I1), which at the act are welfare (no malice); every actor
self-interested (I2). Three states, each equally likely, in which the actor of the same index is bad (G1, G2). Every
axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk3 (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) (A : Type)
    (act : L → Fin 3 → B → A) (pay : L → Fin 3 → B → A → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract Finance.Models.world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := s = b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_three]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    have h : (Finance.Models.world.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare := w
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ n := if n = 0 then ∑ b, max (w l s b) 0 else 0
  use l s _ n := if n = 0 then ∑ b, max (w l s b) 0 else 0
  regen _ x := x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (pos_sub_neg (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ := monotone_const
  use_nonneg l s _ n := by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => le_max_right _ _
    · exact le_rfl
  env_nonneg l s _ n := by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => le_max_right _ _
    · exact le_rfl
  env_step l s _ n := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_max_right _ _
  budget l s p n g hg := by
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
    · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
      simp [hn]
  Action := A
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act l s b := by rw [hpay, add_zero]
  selfish _ _ := True
  self_interest l s b _ _ a := hbr l s b a
  mostly_selfish _ _ := by
    have h : (0 : ℝ) < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) := by norm_num
    simp only [Finset.filter_true]
    linarith
  holds _ _ _ := True
  free := fr
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ h := h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- The builder with no choices to make (one action, whose payoff is welfare) and every liberty free. -/
noncomputable abbrev mk3u (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) : Contract Finance.Models.world :=
  mk3 L F w (fun _ _ _ => True) Unit (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

/-- **G3 holds in every model**: each actor is bad in one state of three. -/
theorem mk3_badMinority (L : Type) (F : Set L) (w : L → Fin 3 → B → ℝ) (fr : L → B → Unit → Prop) (A : Type)
    (act : L → Fin 3 → B → A) (pay : L → Fin 3 → B → A → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) :
    BadMinority (mk3 L F w fr A act pay hpay hbr) := by
  refine ⟨fun b _ => ?_⟩
  show 2 * Contract.pBad (mk3 L F w fr A act pay hpay hbr) b < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp <;> norm_num

/-- **G3 holds in every model without choices.** -/
theorem mk3u_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B → ℝ} : BadMinority (mk3u L F w) :=
  mk3_badMinority L F w (fun _ _ _ => True) Unit (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

/-! ### Model RC: the creditors' race (section 2) -/

/-- Welfare in model RC. Three creditors. Under the stay (`true`) each gets `1` in every state. Under individual
enforcement (`false`), in the state `0` the creditors race: creditor `0` seizes first and gets `2`, the others get
nothing, and a unit of the going concern is lost; in the other states nobody seizes and each gets `1`. -/
noncomputable def wRC : Bool → Fin 3 → B → ℝ
  | true, _, _ => 1
  | false, s, b => if s = 0 then (if b = 0 then 2 else 0) else 1

/-- **Model RC.** -/
noncomputable abbrev cRC : Contract Finance.Models.world := mk3u Bool Set.univ wRC

/-- **Premise RC is consistent, with G3, and the race law is rejected in a model.** -/
theorem race_consistent : Race cRC Finset.univ false true (fun _ => 1) 1 ∧
    (∃ s, ∃ b ∈ (Finset.univ : Finset B), cRC.welfare false s b < 1) ∧ ¬ cRC.Justified false ∧
    BadMinority cRC := by
  have hR : Race cRC Finset.univ false true (fun _ => 1) 1 := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun s => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩
    show ∑ b, wRC false s b ≤ (Finset.univ : Finset B).card * 1
    fin_cases s <;> norm_num [wRC]
  have hrace : ∃ s, ∃ b ∈ (Finset.univ : Finset B), cRC.welfare false s b < 1 :=
    ⟨0, 1, Finset.mem_univ _, by show wRC false 0 1 < 1; norm_num [wRC]⟩
  exact ⟨hR, hrace, hR.not_justified hrace (Set.mem_univ _), mk3u_badMinority⟩

/-- Welfare in model RC₀: no race ever happens; both laws give every creditor `1` in every state. -/
noncomputable def wRC0 : Bool → Fin 3 → B → ℝ := fun _ _ _ => 1

/-- **Model RC₀.** -/
noncomputable abbrev cRC0 : Contract Finance.Models.world := mk3u Bool Set.univ wRC0

/-- **The race is needed** (that some creditor, in some state, falls below its pro-rata share). In model RC₀ premise
RC holds, G3 holds, no race happens (the debtor is solvent at liquidation value: `no_race_of_solvent`), and individual
enforcement is justified: outside insolvency the veil does not require a stay. -/
theorem race_needed : Race cRC0 Finset.univ false true (fun _ => 1) 1 ∧ cRC0.Justified false ∧
    BadMinority cRC0 := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun s => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun _ _ => le_rfl⟩, mk3u_badMinority⟩
  show ∑ _b : B, (1 : ℝ) ≤ (Finset.univ : Finset B).card * 1
  simp

/-! ### Model TR: transfers within the group (sections 3, 4, 5) -/

/-- The laws of model TR: a base law (`true`, the law without waste; `false`, the wasteful law) with budget-balanced
transfers added. -/
abbrev TLaw := Bool × (Fin 3 → B → ℝ)

/-- The feasible laws of model TR: the transfers sum to zero in every state. -/
def tFeas : Set TLaw := {l | ∀ s, ∑ b, l.2 s b = 0}

/-- **Model TR** over a base welfare: each law's welfare is its base's plus its transfers. -/
noncomputable abbrev mkT (base : Bool → Fin 3 → B → ℝ) : Contract Finance.Models.world :=
  mk3u TLaw tFeas fun l s b => base l.1 s b + l.2 s b

/-- **The one transfers premise holds in model TR** for the whole group, whatever the base. -/
theorem mkT_transfers (base : Bool → Fin 3 → B → ℝ) : Transfers (mkT base) Finset.univ := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), fun s => ?_, fun s b => ?_⟩
  · show ∑ b, (l'.2 s b + τ s b) = 0
    rw [Finset.sum_add_distrib, hl' s, hτ s, add_zero]
  · simp only [Finset.mem_univ, ite_true]
    show base l'.1 s b + (l'.2 s b + τ s b) = base l'.1 s b + l'.2 s b + τ s b
    ring

/-- The base laws without transfers are feasible in model TR. -/
theorem mkT_zero_feasible (base : Bool → Fin 3 → B → ℝ) (x : Bool) :
    ((x, 0) : TLaw) ∈ (mkT base).feasible := fun s => by simp

/-- The base of model TR for waste (sections 3 and 4): the law without waste gives everyone `10`; the wasteful law
(a deviation from priority with forum shopping, or a court valuation that errs) costs creditor `0` two units in the
state `0`. -/
noncomputable def baseW : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 8 else 10

/-- **Waste with transfers is consistent, with G3, and the wasteful law is rejected in a model.** -/
theorem waste_consistent : Waste (mkT baseW) Finset.univ (false, 0) (true, 0) ∧ Transfers (mkT baseW) Finset.univ ∧
    ¬ (mkT baseW).Justified (false, 0) ∧ BadMinority (mkT baseW) := by
  have hW : Waste (mkT baseW) Finset.univ (false, 0) (true, 0) := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, (baseW false s b + (0 : Fin 3 → B → ℝ) s b) ≤ ∑ b, (baseW true s b + (0 : Fin 3 → B → ℝ) s b)
      fin_cases s <;> norm_num [baseW, Fin.sum_univ_three]
    · show ∑ b, (baseW false 0 b + (0 : Fin 3 → B → ℝ) 0 b) < ∑ b, (baseW true 0 b + (0 : Fin 3 → B → ℝ) 0 b)
      simp [baseW, Fin.sum_univ_three]
      norm_num
  exact ⟨hW, mkT_transfers baseW, hW.not_justified (mkT_transfers baseW) (mkT_zero_feasible baseW true),
    mk3u_badMinority⟩

/-- The base of model TR for the duty to file (section 5). Under the duty (`true`) the creditors `1` and `2` keep the
safe value, `15` each, in every state, and the owner `0` gets nothing: the total is a sure `30`. Without it (`false`)
the owner gambles: in the state `0` the gamble succeeds (the owner gets `20`, each creditor `10`); in the others it
fails and nobody gets anything. -/
noncomputable def baseG : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 0 else 15
  | false, s, b => if s = 0 then (if b = 0 then 20 else 10) else 0

/-- **The sure-total premises of `noDuty_not_justified` are consistent, with G3, and the law without a duty to file is
rejected in a model.** -/
theorem gamble_consistent : (∀ s, total (mkT baseG) Finset.univ (true, 0) s = 30) ∧
    ∑ s ∈ (mkT baseG).states, (mkT baseG).prob s * total (mkT baseG) Finset.univ (false, 0) s <
      mass (mkT baseG) * 30 ∧
    ¬ (mkT baseG).Justified (false, 0) ∧ BadMinority (mkT baseG) := by
  have hsure : ∀ s, total (mkT baseG) Finset.univ (true, 0) s = 30 := fun s => by
    show ∑ b, (baseG true s b + (0 : Fin 3 → B → ℝ) s b) = 30
    simp [baseG, Fin.sum_univ_three]
    norm_num
  have hmean : ∑ s ∈ (mkT baseG).states, (mkT baseG).prob s * total (mkT baseG) Finset.univ (false, 0) s <
      mass (mkT baseG) * 30 := by
    show ∑ s : Fin 3, (1 : ℝ) * ∑ b, (baseG false s b + (0 : Fin 3 → B → ℝ) s b) <
      (∑ _s : Fin 3, (1 : ℝ)) * 30
    simp [baseG, Fin.sum_univ_three]
    norm_num
  exact ⟨hsure, hmean, noDuty_not_justified (mkT_transfers baseG) (mkT_zero_feasible baseG true)
    (fun _ b hb => absurd (Finset.mem_univ b) hb) hsure hmean, mk3u_badMinority⟩

/-- Welfare in model TN: without transfers. The law without waste (`true`) leaves creditor `0` with nothing and the
others with `10`; the wasteful law (`false`) moves value to creditor `0` and loses one unit in all: `4, 5, 10`. -/
noncomputable def wTN : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 0 else 10
  | false, _, b => if b = 0 then 4 else if b = 1 then 5 else 10

/-- **Model TN.** -/
noncomputable abbrev cTN : Contract Finance.Models.world := mk3u Bool Set.univ wTN

/-- **The transfers premise is needed.** In model TN the wasteful law wastes (`Waste` holds), G3 holds, and the
wasteful law is justified: it also equalizes, and a cautious chooser prefers it (the law without waste leaves a
creditor below `4`, which the wasteful law never does: the core's `not_superior_of_floor`). The utilitarian alone
would reject it (`Waste.not_superior`), so the law without waste is justified too: the choosers split. Without
transfers the veil does not decide. So `deviation_not_justified`, `valuation_not_justified` and
`noDuty_not_justified` need the transfers premise for their every-chooser form, and the one transfers premise
fails in model TN. -/
theorem transfers_needed : Waste cTN Finset.univ false true ∧ cTN.Justified false ∧ cTN.Justified true ∧
    ¬ Transfers cTN Finset.univ ∧ BadMinority cTN := by
  have hW : Waste cTN Finset.univ false true := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wTN false s b ≤ ∑ b, wTN true s b
      simp [wTN, Fin.sum_univ_three]
      norm_num
    · show ∑ b, wTN false 0 b < ∑ b, wTN true 0 b
      simp [wTN, Fin.sum_univ_three]
      norm_num
  have hJ : cTN.Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (4 : ℝ) ≤ wTN false s b
        fin_cases b <;> norm_num [wTN]
      · show wTN true 0 0 < 4
        norm_num [wTN]
  have hJt : cTN.Justified true := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
    · exact Contract.superior_irrefl _
  exact ⟨hW, hJ, hJt, fun hT => hW.not_justified hT (Set.mem_univ true) hJ, mk3u_badMinority⟩

/-! ### Model CT: discharge and exemptions as a cut (section 7) -/

/-- Welfare in model CT. Being `0` is a debtor. Without the floor (`false`) it ends at `-5` in the state `0` (default,
everything seized and the debt never discharged) and at `3` otherwise. With the floor (`true`) it keeps `0` in
default and pays the price of the floor, `5/2`, in the other states: `1/2`. Its creditors, `1` and `2`, price the floor
and spread it: they get `10` either way. -/
noncomputable def wCT : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 0 then -5 else 3) else 10
  | true, s, b => if b = 0 then (if s = 0 then 0 else 1 / 2) else 10

/-- **Model CT.** -/
noncomputable abbrev cCT : Contract Finance.Models.world := mk3u Bool Set.univ wCT

/-- **The cut (discharge, exemptions) is consistent, with G3, and the law without it is rejected in a model.** -/
theorem cut_consistent : Cut cCT {0} false true (fun _ => 0) ∧ ¬ cCT.Justified false ∧ BadMinority cCT := by
  have hC : Cut cCT {0} false true (fun _ => 0) := by
    refine ⟨fun s b hb => ?_, fun s b hb hlt => ?_, fun b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show (0 : ℝ) ≤ wCT true s 0
      fin_cases s <;> norm_num [wCT]
    · rw [Finset.mem_singleton] at hb
      subst hb
      change wCT false s 0 < wCT true s 0 at hlt
      show wCT true s 0 = 0
      fin_cases s
      · norm_num [wCT]
      · norm_num [wCT] at hlt
      · norm_num [wCT] at hlt
    · rw [Finset.mem_singleton] at hb
      subst hb
      show ∑ s : Fin 3, (1 : ℝ) * wCT false s 0 ≤ ∑ s : Fin 3, (1 : ℝ) * wCT true s 0
      simp [wCT, Fin.sum_univ_three]
      norm_num
    · rw [Finset.mem_singleton] at hb
      show wCT true s b = wCT false s b
      simp [wCT, hb]
  exact ⟨hC, hC.not_justified (Finset.mem_singleton_self 0) (s₀ := 0) (by show wCT false 0 0 < 0; norm_num [wCT])
    (Set.mem_univ _), mk3u_badMinority⟩

/-- Welfare in model CT₀: the floor is overpriced. The debtor gets `-1` in default and `3` otherwise without the
floor, and `0` in every state with it. -/
noncomputable def wCT0 : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 0 then -1 else 3) else 10
  | true, _, b => if b = 0 then 0 else 10

/-- **Model CT₀.** -/
noncomputable abbrev cCT0 : Contract Finance.Models.world := mk3u Bool Set.univ wCT0

/-- **The fair price is needed** (the field `mean` of `Cut`). In model CT₀ every other field of `Cut` holds, the floor
binds (the debtor falls below it in default), G3 holds, and the law without the floor is justified: priced above its
fair cost, the floor lowers the debtor's mean, and the utilitarian prefers the law without it. -/
theorem fairPrice_needed : (∀ s, ∀ b ∈ ({0} : Finset B), (0 : ℝ) ≤ cCT0.welfare true s b) ∧
    (∀ s, ∀ b ∈ ({0} : Finset B), cCT0.welfare false s b < cCT0.welfare true s b → cCT0.welfare true s b = 0) ∧
    (∀ s b, b ∉ ({0} : Finset B) → cCT0.welfare true s b = cCT0.welfare false s b) ∧
    cCT0.welfare false 0 0 < 0 ∧ cCT0.Justified false ∧ BadMinority cCT0 := by
  refine ⟨fun s b hb => ?_, fun s b hb hlt => ?_, fun s b hb => ?_, by show wCT0 false 0 0 < 0; norm_num [wCT0],
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · rw [Finset.mem_singleton] at hb
    subst hb
    show (0 : ℝ) ≤ wCT0 true s 0
    norm_num [wCT0]
  · rw [Finset.mem_singleton] at hb
    subst hb
    show wCT0 true s 0 = 0
    norm_num [wCT0]
  · rw [Finset.mem_singleton] at hb
    show wCT0 true s b = wCT0 false s b
    simp [wCT0, hb]
  · cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_util (fun b => ?_) ⟨0, ?_⟩
      · show ∑ s : Fin 3, (1 : ℝ) * id (wCT0 true s b) ≤ ∑ s : Fin 3, (1 : ℝ) * id (wCT0 false s b)
        fin_cases b <;> norm_num [wCT0, Fin.sum_univ_three]
      · show ∑ s : Fin 3, (1 : ℝ) * id (wCT0 true s 0) < ∑ s : Fin 3, (1 : ℝ) * id (wCT0 false s 0)
        simp [wCT0, Fin.sum_univ_three]
        norm_num

/-! ### Model PD: a debt that binds the future self (section 7) -/

/-- Liberties in model PD: under the law without discharge (`false`) the debtor `0` lacks its fresh start. -/
def frPD : Bool → B → Unit → Prop := fun l b _ => l = true ∨ b ≠ 0

/-- **Model PD.** -/
noncomputable abbrev cPD : Contract Finance.Models.world :=
  mk3 Bool Set.univ (fun _ _ _ => 0) frPD Unit (fun _ _ _ => ()) (fun _ _ _ _ => 0) (fun _ _ _ => rfl)
    (fun _ _ _ _ => le_rfl)

/-- **Premise PD is consistent, with G3**: the debtor's curtailment comes from its own agreement, and without
discharge it is never undone. The law without discharge breaks the rule against enforced irreversible surrender; the law with it meets it. -/
theorem perpetualDebt_consistent :
    PerpetualDebt cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false true 0 () ∧
    ¬ NoSurrenderEnforced cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false ∧
    NoSurrenderEnforced cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) true ∧ BadMinority cPD := by
  have h : PerpetualDebt cPD (fun _ b _ => b = 0) (fun l _ _ => l = false) false true 0 () :=
    ⟨by show ¬ (false = true ∨ (0 : B) ≠ 0); simp, rfl, rfl, fun _ _ _ => by simp⟩
  exact ⟨h, h.breaks_rule, h.discharge_meets, mk3_badMinority Bool Set.univ (fun _ _ _ => 0) frPD Unit
    (fun _ _ _ => ()) (fun _ _ _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)⟩

/-! ### Model CH: a choice under I (sections 2–10) -/

/-- **Model CH.** One law; each actor can take `true` (worth `1` to it) or `false` (worth `0`), and takes `true`. -/
noncomputable abbrev cCH : Contract Finance.Models.world :=
  mk3 Unit Set.univ (fun _ _ _ => 1) (fun _ _ _ => True) Bool (fun _ _ _ => true)
    (fun _ _ _ a => if a then 1 else 0) (fun _ _ _ => rfl) (fun _ _ _ a => by cases a <;> norm_num)

/-- **The choice premise is consistent with every axiom, G3 included**, with a gain (`g = 1 > 0`): `Choice.takes`
then holds non-vacuously, and the actor indeed does not take the action that pays less. -/
theorem choice_consistent : Choice cCH () 0 0 true false 0 1 ∧ cCH.act () 0 0 ≠ false ∧ BadMinority cCH :=
  ⟨⟨by show (if true = true then (1 : ℝ) else 0) = 0 + 1; norm_num, rfl⟩, by decide,
    mk3_badMinority Unit Set.univ (fun _ _ _ => 1) (fun _ _ _ => True) Bool (fun _ _ _ => true)
      (fun _ _ _ a => if a then 1 else 0) (fun _ _ _ => rfl) (fun _ _ _ a => by cases a <;> norm_num)⟩

end Models

/-! ## Names moved -/

section Moved


@[deprecated (since := "2026-12-11")] alias prob_nonneg' := Contract.prob_nonneg'
@[deprecated (since := "2026-12-11")] alias state_le_of_equalize_ge := Contract.state_le_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias prefers_of_equalize_ge := Contract.prefers_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias superior_of_equalize_ge := Contract.superior_of_equalize_ge
@[deprecated (since := "2026-12-11")] alias Cut := Contract.Cut
@[deprecated (since := "2026-12-11")] alias Cut.expect_le := Contract.Cut.expect_le
@[deprecated (since := "2026-12-11")] alias Cut.prefers := Contract.Cut.prefers
@[deprecated (since := "2026-12-11")] alias Cut.superior := Contract.Cut.superior
@[deprecated (since := "2026-12-11")] alias Cut.superior_util := Contract.Cut.superior_util
@[deprecated (since := "2026-12-11")] alias Cut.not_justified := Contract.Cut.not_justified
@[deprecated (since := "2026-12-11")] alias Waste := Contract.Waste
@[deprecated (since := "2026-12-11")] alias Waste.not_justified := Contract.Waste.not_justified
@[deprecated (since := "2026-12-11")] alias Waste.util_lt := Contract.Waste.util_lt
@[deprecated (since := "2026-12-11")] alias Waste.not_superior := Contract.Waste.not_superior
@[deprecated (since := "2026-12-11")] alias not_justified_of_sure := Contract.not_justified_of_sure
@[deprecated (since := "2026-12-11")] alias Choice := Contract.Choice
@[deprecated (since := "2026-12-11")] alias Choice.takes := Contract.Choice.takes
@[deprecated (since := "2026-12-11")] alias Choice.declines := Contract.Choice.declines

end Moved

end Lex.Insolvency
