/-
Lex.Litigation: civil litigation, derived from the veil. Imports `Lex.Contracts` and `Lex.Worlds`. Nothing of
`Lex.Evidence` is needed. `Lex.Courts` is cited, not imported. `Waste` and its `util_lt` are the core's
(`Contract.Waste`), shared with `Lex.Insolvency`.

PREMISES. The veil (`Contract.Justified`, the one normative axiom); G (some actors are bad, every actor equally likely,
none identifiable ex ante: G1, G2) and G3 (bad actors a minority: every model has three actors, one bad per state);
I (I1: a self-interested actor takes its best response; I2); the adopted rules that the veil does not count malice (what a bad
actor gains from harming others) nor windfalls (gains the law does not entitle one to, obtained through a court's
error, core `Windfalls`); premise M for ordinary capabilities (malice at most the harm). "Every chooser" means every
increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so.

WHAT IS DERIVED

(1) Tools (every chooser). Selection (`gain`, `best`, `Mismatch`, `gain_le_best`, `gain_lt_best`, `gain_eq_best`): the
  rule that acts exactly where acting has positive social value yields the most over any class of cases, and any rule
  that mismatches a case of positive weight yields strictly less. In the contract: `Selects` (a group's total is a
  common part plus what a law's rule yields), `Selects.waste`, `Selects.not_justified` (every chooser, given the core's
  one transfers premise), `Selects.util_lt` (utilitarian only, without transfers); `Waste` with `not_justified`,
  `util_lt`, `not_superior`. A sure position at least the mean: `prefers_of_sure`, `superior_of_sure`. Abuse in the
  states where an actor is bad (G2): `Abuse.paretoBetter`, `Abuse.not_justified`. An error against one being whose
  favoured side's gain is a windfall: `WrongedOnly.paretoBetter`, `WrongedOnly.not_justified`;
  `welfare_eq_of_windfall` (the windfall rule at work).
(2) (003.44) The decision to sue (Shavell 1982, 1997). `private_sub_social` (the private gain exceeds the social value
  by `J + cd + cs - Δ`: the plaintiff ignores the defendant's and the court's costs and the deterrence it creates),
  `excess_suit`, `deficient_suit`, `neither_dominates`; `fee_aligns` (the fee `J + cd + cs - Δ`, a subsidy where
  negative, aligns the decision for every own cost), `suesWith_eq_best`; `free_court_test` (courts free at the point
  of use, Chapter 2 Art. K3, are the fee 0 and must pass the same test); `selfish_sues`, `selfish_stays` (I1);
  `suit_fee_not_justified` (every chooser, given transfers).
(3) (003.45) Settlement. `settle_range`, `joint_saving` (common beliefs: settlement always beats trial for the
  parties); `trial_iff_optimism` (Landes 1971; Gould 1973); `demandLow`, `demandHigh`, `screen_iff` (Bebchuk 1984:
  private information causes trials exactly when `π (cp + cd) < (1 - π)(qH - qL) x`), `screen_mono` (higher stakes,
  more trials); `priestKlein` (Priest and Klein 1984: tried cases lie within the parties' estimation error of the
  standard). Veil, every chooser, no transfers needed: `Trial`, `Settled`, `settlement_prefers`,
  `settlement_superior` (utilitarian strictly), `trial_not_justified` (enforcing settlements, and court conciliation
  that leads to them); `Release.superior`, `Release.not_justified` (a settlement binds its parties only).
(4) (003.46) Legal costs. `english_sub_american`, `english_favours_strong` (Shavell 1982; Katz 1987: loser pays raises
  the value of suits with a chance above 1/2), `sues_iff`; `english_riskier` (every chooser: for weak claims the
  English rule's prospect spreads further with no higher mean); `strong_split` (strong claims: the utilitarian prefers
  the English rule, the cautious `min (·, -c)` the American); `english_settles_iff`, `english_more_trials`,
  `english_more_trials_strict` (Shavell 1982: under optimism loser pays makes settlement harder);
  `perceivedSaving_eq`, `perceivedSaving_common` (with common beliefs no shifting rule matters),
  `shifting_narrows` (shifting to the other side narrows the range under optimism), `court_fee_widens` (a cost
  consequence paid to the court widens it; decoupling, cf. Polinsky and Che 1991); `capped_floor`,
  `cap_not_beaten` (loser pays capped at the loser's means is not overturned by uncapped loser pays: cautious chooser).
(5) (003.47) Disclosure and discovery. `unravel` (Grossman 1981; Milgrom 1981: silence reveals; favourable
  information need not be compelled); `below_belief` (Dye 1985; Shavell 1989: where the court cannot tell whether a
  party is informed, unfavourable information stays hidden in every equilibrium); `selfish_discloses` (I1). Veil:
  `Concealment.superior`, `Concealment.not_justified` (mandatory disclosure of unfavourable evidence where producing
  it costs less than the error it prevents; every chooser, utilitarian strictly). Discovery: `shifted`,
  `abusive_request`, `threshold_keeps` (the threshold keeps every efficient request), `threshold_bounds` (the
  responding side bears at most `τ`), `worthless_needs`, `requester_pays_all` (premise M), `premiseM_needed`,
  `discovery_not_justified` (every chooser, through `Abuse`).
(6) (003.48) Collective redress. `negative_value_liability` (negative-value claims are not brought and liability
  deters nothing), `aggregate_brought`, `opt_in_fails` (opt-in fails for small claims), `agency_gap`,
  `approval_bound`, `share_fee_monotone`; `collective_required` (every chooser, given transfers).
(7) (003.49) Lawyers' fees and funding. `contingency_finances`, `contingency_screens`, `contingency_insures` (every
  chooser prefers the contingency fee at the fair share to an hourly fee), `contingency_agency_bound`,
  `selfish_funder_drops` (I1: a funder in control can act against the claimant), `ban_not_justified` (every chooser,
  given transfers, where the ban blocks claims worth bringing).
(8) (003.50) Suits without merit (Rosenberg and Shavell 1985). `extract_iff`, `nuisance_pays_iff`,
  `sanction_deters_iff`, `early_dismissal`, `reimbursed_iff`; `good_no_nuisance`, `bad_nuisance` (I1 and G: only a
  bad actor brings one; what it extracts is malice); `nuisance_not_justified` (every chooser, through `Abuse`).
(9) (003.51) Summary procedures. `objects_iff`, `order_saves_iff`, `summary_not_justified` (every chooser: the same
  judgment at a lower cost).
(10) (003.53) Arbitration and mediation. `arbitration_agreed_iff` (an arbitration agreement is a contract),
  `unread_clause_not_justified` (through `Contracts.ExploitativeTerm`), `selfish_arbitrator_favours`,
  `selfish_arbitrator_merits` (I1: a repeat player's arbitrator favours it; one chosen by lot or by both rules on the
  merits), `repeatPlayer_not_justified` (every chooser, through `WrongedOnly`), `mediated_in_range`.
(11) (003.54 civil, 004.76) Limitation. `lateValue`, `lateValue_antitone`, `best_is_period` (the best rule for late
  suits is a period running from the act), `allowed_mono_harm` (the period rises with the harm), `period_finite` (it
  is finite for every harm when the actor discounts), `no_limit` (none only where the actor does not discount, as
  while a power shields it), `hidden_escapes` (a period from the act lets hidden harms
  escape: suits run from discovery, within the long-stop), `limitation_not_justified` (every chooser, given
  transfers).

PREMISES INTRODUCED (structures `… : Prop`, or hypotheses), each consistent in `Models`, and needed where shown:
- `Selects` with the core's `Transfers`: consistent with bite (`Models.selects_world`); transfers needed
  (`Models.transfers_needed`: without them both laws are justified).
- `Trial`, `Settled` with the range condition: consistent (`Models.settlement_world`, the defendant an AI); the range
  needed (`Models.range_needed`).
- `Release`: consistent (`Models.release_world`); `weaker` needed (`Models.release_weaker_needed`).
- `Concealment`: consistent (`Models.concealment_world`); `k < L` needed (`Models.disclosure_cost_needed`).
- `Abuse`: consistent (`Models.abuse_world`); its clause `good` (the remedy does not touch honest suits) needed
  (`Models.abuse_good_needed`).
- `WrongedOnly`: consistent (`Models.wronged_world`).
- The I1 payoff hypotheses of `bad_nuisance` and `good_no_nuisance`: consistent with I1 and G3 in a play built with
  `Worlds.buildOneBad` (`Models.nuisance_play`). Premise M: needed for `requester_pays_all` (`premiseM_needed`).
- G3 holds in every model (`Models.badMinority_mk`; `Worlds.oneBad_badMinority`).

NOT DERIVABLE, AND THE SUGGESTED RANK
1. Loser pays against each side paying its own: for weak claims every chooser sides with the claimant against the
   English rule (`english_riskier`); for strong claims the choosers split (`strong_split`). DEFAULT below the veil:
   loser pays, capped at the loser's means, with legal aid (Chapter 2, Art. K24); the admissible set runs from the
   American rule to the capped rule. Reason: the cap keeps every litigant above its floor (`cap_not_beaten`) while the
   shift still screens weak suits (`english_favours_strong`).
2. Offers of settlement with cost consequences (FRCP 68; cf. Spier 1994): not derived. Shifting costs to the
   other side narrows the settlement range under optimism (`shifting_narrows`, `english_more_trials`) and raises the
   stakes that cause screening trials (`screen_mono`); a consequence paid to the court widens the range
   (`court_fee_widens`) but loads risk onto parties in good faith, where the choosers split. Left open.
3. The size of a corrective filing fee or subsidy, the discovery threshold `τ`, the diligence period from discovery:
   empirical; DEFAULTs (none, beyond K3; a threshold at the cost of a proportionate request; a short period).
4. Remedies against suits without merit that would also chill honest suits: the veil does not decide
   (`Models.abuse_good_needed`); the error rates of the remedy decide, by Lex.Courts' Reform engine (not formalized).
5. Without transfers the selection results hold for the utilitarian only (`Selects.util_lt`,
   `Models.transfers_needed`): DEFAULT, the utilitarian's choice.
6. Mediation beyond voluntariness, and the scope of review of arbitral awards beyond exploitative terms and releases of
   third parties: not derived.
-/
import Lex.Contracts
import Lex.Worlds

open Finset Filter

namespace Lex.Litigation

open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

/-! ## 1. Tools

Four tools the sections share.
* **Selection** (`gain`, `best`, `gain_le_best`, `gain_lt_best`): a rule decides, case by case, whether to act (sue,
  allow a late suit, bring a class action); acting in case `i` adds `v i`. The rule that acts exactly where `v i > 0`
  yields the most, and any rule that acts against the sign of a case of positive weight yields strictly less.
* **Waste and selection in the contract** (`Waste`, `Selects`): where a law's decisions add less to a group's total
  than another law's, the veil rejects it given transfers within the group (every chooser), and the utilitarian
  prefers the other law without transfers. `Waste` and its `util_lt` are the core's one copy,
  which both this module and `Lex.Insolvency` use.
* **A sure position at least the mean** (`prefers_of_sure`, `superior_of_sure`): every chooser prefers a sure amount
  to a lottery whose mean is no higher (the core's `expect_le_of_floor`). Settlement is such a sure amount.
* **Abuse in the states where an actor is bad** (`Abuse`): under G2 every actor is bad in some state; a law that lets a
  bad actor impose a cost on another at a cost to itself, and changes nothing else, is beaten by the law that stops it
  (every chooser). Discovery abuse and nuisance suits are such abuse.
-/

/-! The four tools moved to the core, each once,
with deprecated aliases at the end of this file: the selection tool (`Selection.gain`, `Selection.best`,
`Selection.Mismatch`, `Selection.gain_le_best`, `Selection.gain_lt_best`, `Selection.gain_eq_best`; in the contract
`Contract.Selects`), waste (`Contract.Waste`, the one copy of what Lex.Insolvency and this module both stated), a sure
position at least the mean (`Contract.prefers_of_sure`, `Contract.superior_of_sure`), abuse in the states where an
actor is bad (`Contract.Abuse`), and an error against one being only with the windfall rule (`Contract.WrongedOnly`,
`Contract.welfare_eq_of_windfall`). -/

open Selection

variable {W : World} {C : Contract W}

/-! ## 2. (003.44) The decision to sue (Shavell 1982, 1997)

A potential plaintiff sues when the expected judgment `J` exceeds its own cost `cp`. The suit also costs the defendant
`cd` and the court `cs`, and the judgment is a transfer; its social value is the deterrence `Δ` it creates (the harm
it leads injurers to avoid) net of all three costs. -/

section Suing

variable {ι : Type*}

/-- The plaintiff's private gain from suing. -/
def privateGain (J cp : ℝ) : ℝ := J - cp

/-- The social value of the suit: deterrence net of every litigation cost; the judgment itself is a transfer. -/
def socialValue (Δ cp cd cs : ℝ) : ℝ := Δ - cp - cd - cs

/-- **(003.44) The divergence, exactly (Shavell).** The private gain exceeds the social value by the judgment plus the
costs the plaintiff does not bear, less the deterrence it does not count: `J + cd + cs - Δ`. The plaintiff ignores the
defendant's and the court's costs (too many suits) and the deterrence the suit creates (too few). -/
theorem private_sub_social (J Δ cp cd cs : ℝ) :
    privateGain J cp - socialValue Δ cp cd cs = J + cd + cs - Δ := by
  unfold privateGain socialValue; ring

/-- **(003.44) Too many suits.** A suit the plaintiff gains from can have negative social value: whenever the
deterrence it creates is less than all litigation costs. -/
theorem excess_suit {J Δ cp cd cs : ℝ} (hJ : cp < J) (hΔ : Δ < cp + cd + cs) :
    0 < privateGain J cp ∧ socialValue Δ cp cd cs < 0 := by
  unfold privateGain socialValue; constructor <;> linarith

/-- **(003.44) Too few suits.** A suit with positive social value may not be brought: whenever its deterrence
exceeds all costs but the expected judgment does not cover the plaintiff's cost. -/
theorem deficient_suit {J Δ cp cd cs : ℝ} (hJ : J ≤ cp) (hΔ : cp + cd + cs < Δ) :
    privateGain J cp ≤ 0 ∧ 0 < socialValue Δ cp cd cs := by
  unfold privateGain socialValue; constructor <;> linarith

/-- **(003.44) Neither bias dominates.** There are cases of each kind: a suit brought with negative social value
(`J = 2`, `Δ = 0`, unit costs), and a suit not brought with positive social value (`J = 0`, `Δ = 5`). -/
theorem neither_dominates :
    (0 < privateGain 2 1 ∧ socialValue 0 1 1 1 < 0) ∧ (privateGain 0 1 ≤ 0 ∧ 0 < socialValue 5 1 1 1) := by
  unfold privateGain socialValue; norm_num

/-- **(003.44) A corrective fee aligns the decision.** With a filing fee `τ = J + cd + cs - Δ` (a subsidy where
negative), a plaintiff gains from suing exactly when the suit has positive social value, whatever its own cost. -/
theorem fee_aligns (J Δ cp cd cs : ℝ) :
    0 < privateGain J cp - (J + cd + cs - Δ) ↔ 0 < socialValue Δ cp cd cs := by
  unfold privateGain socialValue; constructor <;> intro h <;> linarith

/-- The decision of a plaintiff that pays the fee `τ`, case by case. -/
noncomputable def suesWith (J cp : ι → ℝ) (τ : ℝ) (i : ι) : Bool := decide (0 < J i - cp i - τ)

/-- **(003.44) One fee for a class of cases.** Where the divergence `J + cd + cs - Δ` is the same `τ` for every case
of a class, the plaintiffs' decisions under the fee `τ` are the best rule for the class, case by case. -/
theorem suesWith_eq_best {ι : Type*} (J Δ cp cd cs : ι → ℝ) {τ : ℝ}
    (hτ : ∀ i, J i + cd i + cs i - Δ i = τ) (i : ι) :
    suesWith J cp τ i = best (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) i := by
  unfold suesWith best
  rw [← hτ i]
  exact decide_eq_decide.2 (fee_aligns (J i) (Δ i) (cp i) (cd i) (cs i))

/-- **(003.44) The free court is a subsidy that must pass the test.** Courts paid from general revenue (Chapter 2,
Article K3) charge the plaintiff no part of the court's cost `cs`: its decision is that of the fee `0`. Over a class
of cases this yields no more than the best rule, and strictly less wherever some case of positive weight is
decided against its social value (a suit with negative value brought, or one with positive value not brought:
`gain_lt_best`). -/
theorem free_court_test {ι : Type*} (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (J Δ cp cd cs : ι → ℝ) :
    gain I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp 0) ≤
      gain I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i))
        (best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) :=
  gain_le_best I hw _ _

/-- **I1 at work: a self-interested plaintiff sues when the expected judgment exceeds its cost.** If suing pays the
plaintiff `a + J - cp` and not suing `a`, with `cp < J`, a self-interested plaintiff does not stay away. -/
theorem selfish_sues {l : C.Law} {s : C.State} {p : W.Being} (hp : W.actor p) (hs : C.selfish s p)
    {sue stay : C.Action} {a J cp : ℝ} (hsue : C.payoffIf l s p sue = a + J - cp) (hstay : C.payoffIf l s p stay = a)
    (hJ : cp < J) : C.act l s p ≠ stay :=
  act_ne_of_lt (a := stay) (a' := sue) hp hs (by rw [hsue, hstay]; linarith)

/-- **I1 at work: a self-interested plaintiff does not sue when the expected judgment is below its cost.** -/
theorem selfish_stays {l : C.Law} {s : C.State} {p : W.Being} (hp : W.actor p) (hs : C.selfish s p)
    {sue stay : C.Action} {a J cp : ℝ} (hsue : C.payoffIf l s p sue = a + J - cp) (hstay : C.payoffIf l s p stay = a)
    (hJ : J < cp) : C.act l s p ≠ sue :=
  act_ne_of_lt (a := sue) (a' := stay) hp hs (by rw [hsue, hstay]; linarith)

/-- **(003.44) The veil rejects a fee that leaves suits mismatched (every chooser, given transfers).** Where the group
of plaintiffs, defendants, those the suits protect and the taxpayers gets a common part plus the social value of the
suits brought (`Selects`), a law whose fee leads some case of positive weight to be decided against its social value
is not justified, if a law with the corrective fee is feasible and transfers within the group are. -/
theorem suit_fee_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {κ : C.State → ℝ}
    {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (suesWith J cp τ))
    (h' : Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Mismatch (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp τ) i₀)
    (hT : Transfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  h.not_justified h' hw hout hi hw₀ hm hT hf

end Suing

/-! ## 3. (003.45) Settlement (Landes 1971; Gould 1973; Bebchuk 1984; Priest and Klein 1984) -/

section Settlement

/-- **(003.45(a)) With common beliefs, settlement always beats trial for the parties.** If both sides believe the
plaintiff wins `x` with chance `q`, the plaintiff accepts a settlement `S` exactly when `S ≥ q x - cp` and the defendant
offers it exactly when `S ≤ q x + cd` (I1). The range is never empty when the trial costs are not negative. -/
theorem settle_range (q x cp cd : ℝ) (hc : 0 ≤ cp + cd) : ∃ S, q * x - cp ≤ S ∧ S ≤ q * x + cd :=
  ⟨q * x - cp, le_rfl, by linarith⟩

/-- **(003.45(a)) The parties' joint gain from settling is their trial costs**, however a settlement within the
range divides it. -/
theorem joint_saving (q x cp cd S : ℝ) : (S - (q * x - cp)) + ((q * x + cd) - S) = cp + cd := by ring

/-- **(003.45(a)) Trials arise from divergent beliefs (Landes 1971; Gould 1973).** If the plaintiff believes it wins
with chance `qp` and the defendant believes it loses with chance `qd`, no settlement is acceptable to both exactly
when the plaintiff is more optimistic, by more than the trial costs: `cp + cd < (qp - qd) x`. -/
theorem trial_iff_optimism (qp qd x cp cd : ℝ) :
    (¬ ∃ S, qp * x - cp ≤ S ∧ S ≤ qd * x + cd) ↔ cp + cd < (qp - qd) * x := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨qp * x - cp, le_rfl, by linarith⟩
  · rintro h ⟨S, h1, h2⟩
    linarith

/-- The uninformed plaintiff's expected payoff from the low demand `qL x + cd`, which both types of defendant
accept. -/
def demandLow (qL x cd : ℝ) : ℝ := qL * x + cd

/-- The uninformed plaintiff's expected payoff from the high demand `qH x + cd`, which only the defendant who knows it
is likely to lose accepts (share `1 - π`); the other (share `π`) goes to trial, where the plaintiff expects
`qL x - cp`. -/
def demandHigh (π qL qH x cp cd : ℝ) : ℝ := (1 - π) * (qH * x + cd) + π * (qL * x - cp)

/-- **(003.45(a)) Private information causes trials (Bebchuk 1984).** The plaintiff does not know whether the
defendant loses with chance `qL` or `qH > qL`; the defendant does. A defendant accepts a demand exactly when it is at
most its expected trial loss `q x + cd` (I1), so the low demand settles every case and the high demand only the cases
of the likely loser. The plaintiff makes the high demand, and a trial follows with chance `π`, exactly when
`π (cp + cd) < (1 - π)(qH - qL) x`. -/
theorem screen_iff (π qL qH x cp cd : ℝ) :
    demandLow qL x cd < demandHigh π qL qH x cp cd ↔ π * (cp + cd) < (1 - π) * (qH - qL) * x := by
  have e : demandHigh π qL qH x cp cd - demandLow qL x cd = (1 - π) * (qH - qL) * x - π * (cp + cd) := by
    unfold demandHigh demandLow; ring
  constructor <;> intro h <;> linarith

/-- **(003.45(a), 003.46) Higher stakes, more trials.** In the screening model, raising the stake from `x` to `X ≥ x`
(as shifting the winner's costs to the loser does) keeps every trial: if the screening demand pays at `x`, it pays at
`X`. -/
theorem screen_mono {π qL qH x X cp cd : ℝ} (hπ : π ≤ 1) (hq : qL ≤ qH) (hX : x ≤ X)
    (h : π * (cp + cd) < (1 - π) * (qH - qL) * x) : π * (cp + cd) < (1 - π) * (qH - qL) * X := by
  have : (1 - π) * (qH - qL) * x ≤ (1 - π) * (qH - qL) * X :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) (by linarith))
  linarith

/-- **(003.45(b)) Priest and Klein (1984): the cases tried lie near the decision standard.** The plaintiff wins a case
of quality `y` when `y` exceeds the standard `y₀`. Each side estimates `y` with an error of at most `ε` and predicts the
outcome from its estimate (1 for a win of the plaintiff, 0 for a loss). With positive trial costs and a positive
judgment, a trial needs the plaintiff to predict a win and the defendant a loss, and that happens only for cases
within `ε` of the standard: every case farther from it settles. -/
theorem priestKlein {y y₀ ε ep ed x cp cd : ℝ} (hp : |ep - y| ≤ ε) (hd : |ed - y| ≤ ε) (hx : 0 ≤ x)
    (hc : 0 < cp + cd)
    (htrial : cp + cd < ((if y₀ < ep then 1 else 0) - (if y₀ < ed then 1 else 0)) * x) : |y - y₀| ≤ ε := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  by_cases h1 : y₀ < ep
  · by_cases h2 : y₀ < ed
    · simp only [h1, h2, ↓reduceIte, sub_self, zero_mul] at htrial
      linarith
    · simp only [h1, h2, ↓reduceIte, sub_zero, one_mul] at htrial
      push Not at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases h2 : y₀ < ed
    · simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul, one_mul] at htrial
      linarith
    · simp only [h1, h2, ↓reduceIte, sub_self, zero_mul] at htrial
      linarith

section Veil

open Classical

variable {p d : W.Being} {win : C.State → Prop} {ap ad x cp cd S : ℝ} {lT lS : C.Law}

/-- **Premise shape: trial.** Under `lT` the dispute between the plaintiff `p` and the defendant `d` is tried: in the
states `win` the plaintiff wins the judgment `x`; each side bears its own trial cost (`cp`, `cd`); apart from the
dispute each side's position (`ap`, `ad`) does not depend on the state. -/
structure Trial (C : Contract W) (p d : W.Being) (win : C.State → Prop) (ap ad x cp cd : ℝ) (lT : C.Law) :
    Prop where
  plaintiff : ∀ s, C.welfare lT s p = ap + (if win s then x else 0) - cp
  defendant : ∀ s, C.welfare lT s d = ad - (if win s then x else 0) - cd

/-- **Premise shape: settlement.** Under `lS` the dispute is settled for `S`, which the law enforces. -/
structure Settled (C : Contract W) (p d : W.Being) (ap ad S : ℝ) (lS : C.Law) : Prop where
  plaintiff : ∀ s, C.welfare lS s p = ap + S
  defendant : ∀ s, C.welfare lS s d = ad - S

/-- The weight of the states in which the plaintiff wins at trial. -/
noncomputable def pWin (C : Contract W) (win : C.State → Prop) : ℝ := ∑ s ∈ C.states with win s, C.prob s

/-- The plaintiff's mean at trial: `mass (ap - cp) + pWin x`. -/
theorem Trial.mean_plaintiff (h : Trial C p d win ap ad x cp cd lT) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s p = mass C * (ap - cp) + pWin C win * x := by
  have e : ∀ s, C.prob s * C.welfare lT s p = C.prob s * (ap - cp) + C.prob s * (if win s then x else 0) :=
    fun s => by rw [h.plaintiff s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ite_prop]
  unfold mass pWin
  ring

/-- The defendant's mean at trial: `mass (ad - cd) - pWin x`. -/
theorem Trial.mean_defendant (h : Trial C p d win ap ad x cp cd lT) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s d = mass C * (ad - cd) - pWin C win * x := by
  have e : ∀ s, C.prob s * C.welfare lT s d = C.prob s * (ad - cd) - C.prob s * (if win s then x else 0) :=
    fun s => by rw [h.defendant s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_prop]
  unfold mass pWin
  ring

/-- **(003.45(c)) Enforcing settlements: every chooser prefers a settlement in the range to trial.** If the settlement
is at least the plaintiff's mean at trial and at most the defendant's mean loss (`pWin x - mass cp ≤ mass S ≤
pWin x + mass cd`, the range of `settle_range` in weights), and no other being (the court's taxpayers above all) is
worse off in any state, every chooser weakly prefers the law that enforces the settlement: it is a sure amount with no
lower mean for each side (`prefers_of_sure`). Court conciliation (ZPO 278) leads to such settlements. -/
theorem settlement_prefers (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) : C.Prefers lS lT := by
  refine prefers_of_sure (G := {p, d}) (x := fun b => if b = p then ap + S else ad - S)
    (fun b hb s => ?_) (fun b hb => ?_) (fun s b hb => ?_)
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · simp [hS.plaintiff s]
    · rw [Finset.mem_singleton.1 hb]; simp [Ne.symm hpd, hS.defendant s]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
    · rw [Finset.mem_singleton.1 hb]; simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hout s b hb.1 hb.2

/-- **(003.45(c)) Settlement beats trial (superior).** As `settlement_prefers`, with positive trial costs
(`0 < mass (cp + cd)`): one side's settlement lies strictly above its mean at trial, so every chooser weakly prefers
the settlement and the utilitarian strictly. -/
theorem settlement_superior (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < mass C * (cp + cd)) :
    C.Superior lS lT := by
  have hsure : ∀ b ∈ ({p, d} : Finset W.Being), ∀ s,
      (fun b => if b = p then ap + S else ad - S) b ≤ C.welfare lS s b := by
    intro b hb s
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp [hS.plaintiff s]
    · rw [Finset.mem_singleton.1 hb]; simp [Ne.symm hpd, hS.defendant s]
  have hmean : ∀ b ∈ ({p, d} : Finset W.Being), ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤
      mass C * (fun b => if b = p then ap + S else ad - S) b := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
    · rw [Finset.mem_singleton.1 hb]; simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]; linarith
  have hout' : ∀ s b, b ∉ ({p, d} : Finset W.Being) → C.welfare lT s b ≤ C.welfare lS s b := by
    intro s b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hout s b hb.1 hb.2
  by_cases hstrict : pWin C win * x - mass C * cp < mass C * S
  · refine superior_of_sure hsure hmean hout' (b₀ := p) (by simp) ?_
    simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
  · refine superior_of_sure hsure hmean hout' (b₀ := d) (by simp) ?_
    simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]
    have : mass C * cp + mass C * cd = mass C * (cp + cd) := by ring
    linarith

/-- **(003.45(c)) The veil rejects a law that does not enforce settlements** where enforcing one in the range is
feasible: without enforcement the parties cannot rely on a settlement and go to trial. -/
theorem trial_not_justified (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < mass C * (cp + cd))
    (hf : lS ∈ C.feasible) : ¬ C.Justified lT :=
  fun hj => hj.2 lS hf (settlement_superior hT hS hpd hlo hhi hout hc)

end Veil

variable {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ} {lB lP : C.Law}

/-- **Premise shape: a settlement that releases a third party's claim.** Under `lB` a settlement between the injurer
`x` and others also extinguishes the claim `k` of the third party `t`, without `t`'s consent: `x` keeps `k`, `t`
loses it and bears any further harm `dmg ≥ 0` from the deterrence lost. Under `lP` a settlement binds its parties
only. The released party is not left the better off of the two (`weaker`), and no other being gains under `lB`. -/
structure Release (C : Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law) : Prop where
  injurer : ∀ s, C.welfare lB s x = C.welfare lP s x + k
  third : ∀ s, C.welfare lB s t = C.welfare lP s t - k - dmg s
  dmg_nonneg : ∀ s, 0 ≤ dmg s
  weaker : ∀ s, C.welfare lP s t - k ≤ C.welfare lP s x
  rest : ∀ s b, b ≠ x → b ≠ t → C.welfare lB s b ≤ C.welfare lP s b

/-- **(003.45(c)) A settlement binds its parties only (every chooser).** With injurer and third party of equal
standing, the law under which a settlement can release a third party's claim without its consent is a transfer that
gains nothing, so every chooser weakly prefers the law under which it binds the parties only; where the lost
deterrence costs something in some state, that law is superior (the utilitarian strictly). -/
theorem Release.superior (h : Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t)
    (hk : 0 ≤ k) (hd : ∃ s, 0 < dmg s) : C.Superior lP lB := by
  refine superior_of_pair hxt hch (fun s => Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩) h.rest ?_
  · rw [h.third s]; linarith [h.weaker s, h.dmg_nonneg s]
  · rw [h.third s]; linarith [h.dmg_nonneg s]
  · rw [h.third s, h.injurer s]; linarith [h.dmg_nonneg s]
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, by rw [h.third s, h.injurer s]; linarith⟩

/-- **(003.45(c)) The veil rejects settlements that bind third parties without their consent** where the law under
which settlements bind their parties only is feasible. -/
theorem Release.not_justified (h : Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t)
    (hk : 0 ≤ k) (hd : ∃ s, 0 < dmg s) (hf : lP ∈ C.feasible) : ¬ C.Justified lB :=
  fun hj => hj.2 lP hf (h.superior hxt hch hk hd)

end Settlement

/-! ## 4. (003.46) Legal costs: who pays (Shavell 1982; Katz 1987) -/

section Costs

/-- A plaintiff's expected value of suing under the American rule (each side pays its own costs). -/
def americanValue (q x cp : ℝ) : ℝ := q * x - cp

/-- A plaintiff's expected value of suing under the English rule (the loser pays both sides' costs). -/
def englishValue (q x cp cd : ℝ) : ℝ := q * x - (1 - q) * (cp + cd)

/-- **(003.46(a)) The two rules, exactly.** Moving from the American to the English rule changes the plaintiff's
expected value by `q cp - (1 - q) cd`: it recovers its costs when it wins, and pays the defendant's when it loses. -/
theorem english_sub_american (q x cp cd : ℝ) :
    englishValue q x cp cd - americanValue q x cp = q * cp - (1 - q) * cd := by
  unfold englishValue americanValue; ring

/-- **(003.46(a)) The English rule favours strong suits and discourages weak ones (Shavell 1982; Katz 1987).** With
equal costs `c > 0` on both sides, the English rule raises the value of a suit exactly when its chance of success is
above one half. -/
theorem english_favours_strong {q x c : ℝ} (hc : 0 < c) :
    americanValue q x c < englishValue q x c c ↔ 1 / 2 < q := by
  have e : englishValue q x c c - americanValue q x c = (2 * q - 1) * c := by
    unfold englishValue americanValue; ring
  constructor
  · intro h
    by_contra hq
    push Not at hq
    have : (2 * q - 1) * c ≤ 0 := by nlinarith
    linarith
  · intro hq
    have : 0 < (2 * q - 1) * c := mul_pos (by linarith) hc
    linarith

/-- **(003.46(a)) When suits are brought.** Under the American rule a plaintiff sues exactly when `cp < q x`; under the
English rule exactly when `(1 - q)(cp + cd) < q x` (I1). -/
theorem sues_iff (q x cp cd : ℝ) :
    (0 < americanValue q x cp ↔ cp < q * x) ∧ (0 < englishValue q x cp cd ↔ (1 - q) * (cp + cd) < q * x) := by
  unfold americanValue englishValue
  constructor <;> constructor <;> intro h <;> linarith

/-- **(003.46(b)) The English rule loads risk onto weak but honest claimants (every chooser).** For a claim whose
chance of success `q` is low enough that the English rule does not raise its mean (`q cp ≤ (1 - q) cd`, for instance
`q ≤ 1/2` with equal costs), every chooser values the plaintiff's prospect under the American rule (`x - cp` or `-cp`)
at least as highly as under the English rule (`x` or `-(cp + cd)`): the English prospect spreads further with no
higher mean. -/
theorem english_riskier {φ : ℝ → ℝ} (hφ : Chooser φ) {q x cp cd : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (hcp : 0 ≤ cp) (hcd : 0 ≤ cd) (hw : q * cp ≤ (1 - q) * cd) :
    q * φ x + (1 - q) * φ (-(cp + cd)) ≤ q * φ (x - cp) + (1 - q) * φ (-cp) := by
  have h := two_point (S := (Finset.univ : Finset Bool)) (π := fun b => if b then q else 1 - q)
    (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith) hφ
    (X := fun b => if b then x - cp else -cp) (Y := fun b => if b then x else -(cp + cd)) (a := x)
    (c := -(cp + cd)) (by linarith)
    (fun b _ => by cases b <;> simp)
    (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith)
    (by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; nlinarith)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm] using h

/-- **(003.46(b)) For strong claims the choosers split.** With equal costs `c > 0` and a chance of success `q` in
`(1/2, 1)`, the utilitarian prefers the English rule for the plaintiff (a higher mean), while the cautious chooser
`min (·, -c)` prefers the American rule (the English rule's loss, `-2c`, is worse). -/
theorem strong_split {q x c : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hx : 0 ≤ x) (hc : 0 < c) :
    q * (x - c) + (1 - q) * (-c) < q * x + (1 - q) * (-(c + c)) ∧
      q * min x (-c) + (1 - q) * min (-(c + c)) (-c) < q * min (x - c) (-c) + (1 - q) * min (-c) (-c) := by
  constructor
  · nlinarith
  · rw [min_eq_right (by linarith : -c ≤ x), min_eq_left (by linarith : -(c + c) ≤ -c),
      min_eq_right (by linarith : -c ≤ x - c), min_self]
    nlinarith

/-- **(003.46(c)) Under divergent beliefs, the English rule makes settlement harder (Shavell 1982).** Under the
English rule the plaintiff expects `qp x - (1 - qp)(cp + cd)` from trial and the defendant expects to pay
`qd (x + cp + cd)`; a settlement acceptable to both exists exactly when `(qp - qd)(x + cp + cd) ≤ cp + cd`. -/
theorem english_settles_iff (qp qd x cp cd : ℝ) :
    (∃ S, qp * x - (1 - qp) * (cp + cd) ≤ S ∧ S ≤ qd * (x + (cp + cd))) ↔
      (qp - qd) * (x + (cp + cd)) ≤ cp + cd := by
  constructor
  · rintro ⟨S, h1, h2⟩; nlinarith
  · intro h; exact ⟨qp * x - (1 - qp) * (cp + cd), le_rfl, by nlinarith⟩

/-- **(003.46(c)) Every case that settles under the English rule settles under the American rule** when the plaintiff
is the more optimistic (`qd ≤ qp`) and costs are not negative: the loser-pays rule raises the stake each optimist
expects to win. -/
theorem english_more_trials {qp qd x cp cd : ℝ} (hopt : qd ≤ qp) (hc : 0 ≤ cp + cd)
    (h : (qp - qd) * (x + (cp + cd)) ≤ cp + cd) : (qp - qd) * x ≤ cp + cd := by
  nlinarith [mul_nonneg (sub_nonneg.2 hopt) hc]

/-- **(003.46(c)) Strictly more trials.** A plaintiff sure to win facing a defendant sure to win (`qp = 1`, `qd = 0`),
with `x = 1` and costs `3/2` in all: the case settles under the American rule and is tried under the English rule. -/
theorem english_more_trials_strict :
    (1 - 0 : ℝ) * 1 ≤ 3 / 2 ∧ ¬ ((1 - 0 : ℝ) * (1 + 3 / 2) ≤ 3 / 2) := by norm_num

/-- **The joint saving each side perceives from settling**, by its own belief, when a share `α` of the winner's costs
is shifted to the loser and the loser also pays a fee `f` to the court: the defendant's expected trial loss less the
plaintiff's expected trial value. A settlement acceptable to both exists exactly when it is not negative. -/
def perceivedSaving (qp qd x cp cd α f : ℝ) : ℝ :=
  (qd * x + cd + α * (qd * cp - (1 - qd) * cd) + qd * f) -
    (qp * x - cp + α * (qp * cp - (1 - qp) * cd) - (1 - qp) * f)

/-- **(003.46(c)) The perceived saving, exactly.** It is `cp + cd - (qp - qd)(x + α (cp + cd)) + (1 - (qp - qd)) f`. -/
theorem perceivedSaving_eq (qp qd x cp cd α f : ℝ) :
    perceivedSaving qp qd x cp cd α f = cp + cd - (qp - qd) * (x + α * (cp + cd)) + (1 - (qp - qd)) * f := by
  unfold perceivedSaving; ring

/-- **(003.46(c)) With common beliefs no shifting rule matters.** If both sides hold the same belief, the perceived
saving is `cp + cd + f` whatever the share `α` shifted: settlement is always possible (costs not negative). -/
theorem perceivedSaving_common (q x cp cd α f : ℝ) :
    perceivedSaving q q x cp cd α f = cp + cd + f := by
  rw [perceivedSaving_eq]; ring

/-- **(003.46(c)) Shifting costs to the other side narrows the range under optimism.** If the plaintiff is the more
optimistic and costs are not negative, a larger share shifted to the loser never widens the perceived saving. -/
theorem shifting_narrows {qp qd x cp cd f α α' : ℝ} (hopt : qd ≤ qp) (hc : 0 ≤ cp + cd) (hα : α ≤ α') :
    perceivedSaving qp qd x cp cd α' f ≤ perceivedSaving qp qd x cp cd α f := by
  rw [perceivedSaving_eq, perceivedSaving_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hopt) (mul_nonneg (sub_nonneg.2 hα) hc)]

/-- **(003.46(c)) A cost consequence paid to the court widens the range (decoupling; cf. Polinsky and Che 1991).**
If the loser of a trial pays a fee to the court rather than to the other side, a larger fee never narrows the
perceived saving while `qp - qd ≤ 1` (by `perceivedSaving_eq` it widens it by `(1 - (qp - qd))(f' - f)`): each side
counts the fee as a cost of trial it may bear. An offer of settlement whose rejection exposes the rejecting party, if it does no better at trial,
to such a fee works this way when the judgment is all or nothing and the offers lie between. -/
theorem court_fee_widens {qp qd x cp cd α f f' : ℝ} (hdiv : qp - qd ≤ 1) (hf : f ≤ f') :
    perceivedSaving qp qd x cp cd α f ≤ perceivedSaving qp qd x cp cd α f' := by
  rw [perceivedSaving_eq, perceivedSaving_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hdiv) (sub_nonneg.2 hf)]

/-- **(003.46(b)) A cap protects the loser's means.** If the costs shifted to a losing plaintiff are capped at `K`, the
loser ends no lower than `-cp - K`, whatever the defendant spent. -/
theorem capped_floor (cp cd K : ℝ) : -cp - K ≤ -cp - min cd K := by
  have := min_le_right cd K; linarith

/-- **(003.46(b)) Loser pays with a cap cannot be overturned by loser pays without one.** If the capped law keeps every
litigant of `G` at or above the floor `t` (with legal aid for those who cannot fund a suit), the uncapped law leaves
some litigant below `t` in some state, and the two laws agree on every other being, the uncapped law is not
superior: the cautious chooser `min (·, t)` objects (the core's `not_superior_of_floorOn`). -/
theorem cap_not_beaten {G : Finset W.Being} {lK lE : C.Law} {t : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lK s b) (hfloor : ∀ s b, b ∈ G → t ≤ C.welfare lK s b)
    (hbelow : ∃ s, ∃ b ∈ G, C.welfare lE s b < t) : ¬ C.Superior lE lK :=
  not_superior_of_floorOn hout hfloor hbelow

end Costs

/-! ## 5. (003.47) Disclosure and discovery (Grossman 1981; Milgrom 1981; Dye 1985; Shavell 1989) -/

section Disclosure

/-- **(003.47(a)) Unravelling.** A party known to hold verifiable information discloses it whenever its value to the
party exceeds what the court infers from silence (I1). If every type that stays silent is worth at most the court's
belief `b`, and the belief is the weighted mean of the silent types (Bayes), every silent type is worth exactly `b`:
silence reveals, and nothing favourable stays hidden. Disclosure of favourable information need not be compelled. -/
theorem unravel {τ : Type*} (S : Finset τ) (π v : τ → ℝ) (hπ : ∀ t ∈ S, 0 < π t) (b : ℝ)
    (hbayes : ∑ t ∈ S, π t * v t = b * ∑ t ∈ S, π t) (hsilent : ∀ t ∈ S, v t ≤ b) : ∀ t ∈ S, v t = b := by
  have hsum : ∑ t ∈ S, π t * (b - v t) = 0 := by
    have e : ∑ t ∈ S, π t * (b - v t) = (∑ t ∈ S, π t) * b - ∑ t ∈ S, π t * v t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e, hbayes]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hπ t ht).le (sub_nonneg.2 (hsilent t ht))).1 hsum
  intro t ht
  rcases mul_eq_zero.1 (hz t ht) with h | h
  · exact absurd h (hπ t ht).ne'
  · linarith

/-- **(003.47(a)) Unfavourable information stays hidden where the court cannot tell whether a party is informed
(Dye 1985; Shavell 1989).** Parties without information (weight `r > 0`, their cases worth `m` on average) are silent
too, so the court's belief `b` about silence is the weighted mean of `m` and the silent informed types. If every silent
type is worth at least `v₀` and `v₀ < m`, then `v₀ < b`: a party whose information is worth `v₀` keeps it hidden in
every equilibrium (disclosing would lower the court's view of its case). Mandatory disclosure is needed for such
unfavourable information, and only for it. -/
theorem below_belief {τ : Type*} (S : Finset τ) (π v : τ → ℝ) (hπ : ∀ t ∈ S, 0 ≤ π t) {r m b v₀ : ℝ}
    (hr : 0 < r) (hbayes : (r + ∑ t ∈ S, π t) * b = r * m + ∑ t ∈ S, π t * v t) (hlow : ∀ t ∈ S, v₀ ≤ v t)
    (hm : v₀ < m) : v₀ < b := by
  have h1 : ∑ t ∈ S, π t * v₀ ≤ ∑ t ∈ S, π t * v t :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hlow t ht) (hπ t ht)
  have hP : 0 ≤ ∑ t ∈ S, π t := Finset.sum_nonneg hπ
  have h2 : (r + ∑ t ∈ S, π t) * v₀ < (r + ∑ t ∈ S, π t) * b := by
    rw [hbayes, add_mul, Finset.sum_mul]
    have := mul_lt_mul_of_pos_left hm hr
    linarith
  exact lt_of_mul_lt_mul_left h2 (by linarith)

/-- **I1 at work: a self-interested party discloses favourable information.** If disclosing pays the party `v` (the
court then sees the value) and silence pays the court's belief `b < v`, it does not stay silent. -/
theorem selfish_discloses {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {disclose silent : C.Action} {v b : ℝ} (hd : C.payoffIf l s x disclose = v) (hsil : C.payoffIf l s x silent = b)
    (hvb : b < v) : C.act l s x ≠ silent :=
  act_ne_of_lt (a := silent) (a' := disclose) hx hs (by rw [hd, hsil]; exact hvb)

section Veil

open Classical

variable {x y : W.Being} {k L : ℝ} {hide : C.State → Prop} {lN lD : C.Law}

/-- **Premise shape: concealment.** In the states `hide`, `x` holds evidence against itself; under `lN` it keeps it
hidden and the court decides wrongly against `y`, who loses `L`; what `x` gains by the wrong decision is a windfall the
veil does not count (the windfall rule; `welfare_eq_of_windfall`). Under `lD` disclosure is mandatory: producing the evidence
costs `x` the amount `k` and the court decides rightly. The wronged party is not left the better off of the two
(`weaker`), and no other being gains under `lN`. -/
structure Concealment (C : Contract W) (x y : W.Being) (k L : ℝ) (hide : C.State → Prop) (lN lD : C.Law) :
    Prop where
  holder : ∀ s, C.welfare lD s x = C.welfare lN s x - (if hide s then k else 0)
  opponent : ∀ s, C.welfare lN s y = C.welfare lD s y - (if hide s then L else 0)
  weaker : ∀ s, hide s → C.welfare lD s y - L ≤ C.welfare lD s x
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b

/-- **(003.47(a)) Mandatory disclosure of unfavourable evidence (every chooser).** With holder and opponent of equal
standing, if producing the evidence costs less than the wrong decision it prevents (`0 ≤ k < L`) and the evidence is
hidden in some state, every chooser weakly prefers mandatory disclosure and the utilitarian strictly. -/
theorem Concealment.superior (h : Concealment C x y k L hide lN lD) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hk : 0 ≤ k) (hkL : k < L) (he : ∃ s, hide s) : C.Superior lD lN := by
  refine superior_of_pair hxy hch (fun s => ?_) h.rest ?_
  · have hx := h.holder s
    have hy := h.opponent s
    by_cases hs : hide s
    · simp only [hs, ↓reduceIte] at hx hy
      have hw := h.weaker s hs
      exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩
    · simp only [hs, ↓reduceIte, sub_zero] at hx hy
      exact Or.inl ⟨by linarith, by linarith⟩
  · obtain ⟨s, hs⟩ := he
    have hx := h.holder s
    have hy := h.opponent s
    simp only [hs, ↓reduceIte] at hx hy
    exact ⟨s, by linarith⟩

/-- **(003.47(a)) The veil rejects a law without mandatory disclosure of unfavourable evidence** where disclosure costs
less than the error it prevents and a law requiring it is feasible. -/
theorem Concealment.not_justified (h : Concealment C x y k L hide lN lD) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hk : 0 ≤ k) (hkL : k < L) (he : ∃ s, hide s) (hf : lD ∈ C.feasible) :
    ¬ C.Justified lN :=
  fun hj => hj.2 lD hf (h.superior hxy hch hk hkL he)

end Veil

/-- The part of the responding side's cost that the requester bears under the threshold `τ`: everything above
`τ`. -/
noncomputable def shifted (co τ : ℝ) : ℝ := max (co - τ) 0

/-- **(003.47(b)) Under G, discovery is a tool of a bad litigant.** When each side bears its own costs, a request
worth nothing to the requester is still made by a bad requester whose malice from the other side's cost `m` exceeds
its own cost `cr` (I1 with the malice in its payoff). -/
theorem abusive_request {cr m : ℝ} (h : cr < m) : 0 < 0 - cr + m := by linarith

/-- **(003.47(b)) The threshold keeps every efficient request.** Under the rule that the requester bears the responding
side's cost above `τ ≥ 0`, a requester still makes every request whose value exceeds the costs of both sides. -/
theorem threshold_keeps {v cr co τ : ℝ} (hτ : 0 ≤ τ) (hco : 0 ≤ co) (hv : cr + co < v) :
    cr + shifted co τ < v := by
  unfold shifted
  have : max (co - τ) 0 ≤ co := max_le (by linarith) hco
  linarith

/-- **(003.47(b)) The threshold bounds the burden.** The responding side bears `co - shifted co τ`, at most `τ`. -/
theorem threshold_bounds (co τ : ℝ) : co - shifted co τ ≤ τ := by
  unfold shifted
  have := le_max_left (co - τ) 0
  linarith

/-- **(003.47(b)) Worthless requests need cheap requests.** With malice at most the harm (premise M, adopted for
ordinary capabilities: `m ≤ co`), a request worth nothing is made under the threshold only if it costs the requester
less than `τ`. -/
theorem worthless_needs {cr co τ m : ℝ} (hm : m ≤ co) (h : cr + shifted co τ < m) : cr < τ := by
  unfold shifted at h
  have := le_max_left (co - τ) 0
  linarith

/-- **(003.47(b)) If the requester pays all, no worthless request is made** (premise M, and requests not free). -/
theorem requester_pays_all {cr co m : ℝ} (hcr : 0 ≤ cr) (hm : m ≤ co) : ¬ cr + shifted co 0 < m := fun h => by
  have := worthless_needs hm h
  linarith

/-- **Premise M is needed for `requester_pays_all`.** With malice above the harm (2 against a cost of 1 to the other
side), a request of no value is made even when the requester pays all. -/
theorem premiseM_needed : (0 : ℝ) + shifted 1 0 < 2 := by
  unfold shifted; norm_num

/-- **(003.47(b)) The veil rejects discovery without a cost rule against abuse (every chooser).** Where, in the states
in which the requester `x` is bad, the law without the threshold lets it make worthless requests that cost it `cr`
and the other side `co > 0`, the threshold stops them (`worthless_needs`), and nothing else changes (efficient requests
are kept, `threshold_keeps`), the law without the threshold is not justified. -/
theorem discovery_not_justified {x y : W.Being} {cr co : ℝ} {lN lP : C.Law} (h : Abuse C x y cr co lN lP)
    (hx : W.actor x) (hcr : 0 ≤ cr) (hco : 0 < co) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hx hcr hco hf

end Disclosure

/-! ## 6. (003.48) Collective redress for negative-value claims -/

section Collective

/-- **(003.48) Negative-value claims are not brought, and the injurer pays nothing.** Each of `n` victims holds a claim
worth `q h` in expectation that costs `c` to bring. If `q h ≤ c`, no victim sues (I1), and the injurer's expected
liability, `n` times what a suit would recover, is nil: liability deters nothing. -/
theorem negative_value_liability (n : ℕ) {q h c : ℝ} (hneg : q * h ≤ c) :
    (n : ℝ) * (if c < q * h then q * h else 0) = 0 := by
  simp [not_lt.2 hneg]

/-- **(003.48) Aggregation brings the suit.** A collective action for `n` claims costs `F + k n`; if the cost per claim
`k` is below a claim's expected value, the collective action is worth bringing as soon as `n > F / (q h - k)`, and then
the injurer's expected liability is `n q h`, as if every victim could sue. -/
theorem aggregate_brought {n : ℕ} {q h F k : ℝ} (hk : k < q * h) (hn : F / (q * h - k) < n) :
    F + k * n < q * h * n := by
  have hpos : 0 < q * h - k := by linarith
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

/-- **(003.48) Opt-in fails for small claims; opt-out does not.** If joining a collective action costs each victim
`cj` and its share of the recovery net of fees, `(1 - φ) q h`, is below that, no victim joins (I1), and the claims are
not aggregated. Under opt-out, inclusion costs nothing and exit stays free. -/
theorem opt_in_fails {φ q h cj : ℝ} (hlt : (1 - φ) * q * h < cj) : (1 - φ) * q * h - cj < 0 := by linarith

/-- **(003.48, 003.49) The agency problem of counsel paid a share of the recovery.** Counsel receives a share `φ > 0` of
the recovery and bears the trial cost `K`. For every settlement `S` above `R - K / φ` it prefers settling to a trial
expected to recover `R` (`φ R - K < φ S`), while the clients prefer trial whenever `S < R`. -/
theorem agency_gap {φ R K S : ℝ} (hφ : 0 < φ) (hlo : R - K / φ < S) : φ * R - K < φ * S := by
  have : φ * (R - K / φ) < φ * S := mul_lt_mul_of_pos_left hlo hφ
  rw [mul_sub, mul_div_cancel₀ K hφ.ne'] at this
  exact this

/-- **(003.48) Court approval bounds the clients' loss.** If the court approves a settlement only when it is at least
`R - δ`, the clients' loss from an approved settlement against trial, net of counsel's share, is at most `(1 - φ) δ`. -/
theorem approval_bound {φ R S δ : ℝ} (hφ : φ ≤ 1) (hS : R - δ ≤ S) : (1 - φ) * R - (1 - φ) * S ≤ (1 - φ) * δ := by
  nlinarith

/-- **(003.48) A fee tied to the recovery points counsel the clients' way.** With a share `φ > 0`, counsel strictly
prefers a larger settlement; a flat fee leaves it indifferent to the amount. -/
theorem share_fee_monotone {φ S S' : ℝ} (hφ : 0 < φ) (h : S < S') : φ * S < φ * S' :=
  mul_lt_mul_of_pos_left h hφ

/-- **(003.48) The veil requires collective redress where it is worth its cost (every chooser, given transfers).** In a
class of cases where no individual suit is brought (the law without collective redress decides every case "no suit")
and the collective action has positive social value in some case of positive weight (its deterrence exceeds its
costs), the law without collective redress is not justified, if a law that brings the collective action exactly
where it has positive value is feasible and transfers within the group are. -/
theorem collective_required {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lI lA : C.Law} [Nonempty C.State] (hI : Selects C G I w v κ lI fun _ => false)
    (hA : Selects C G I w v κ lA (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : Transfers C G) (hf : lA ∈ C.feasible) : ¬ C.Justified lI :=
  hI.not_justified hA hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩) hT hf

end Collective

/-! ## 7. (003.49) Lawyers' fees: contingency fees and litigation funding -/

section Fees

/-- **(003.49) Contingency fees finance claimants who cannot pay.** If a claim's expected value exceeds the lawyer's
cost (`0 < c < q x`), the share `c / (q x)` lies in `(0, 1)`, lets the lawyer break even, and leaves the claimant
`q x - c > 0` in expectation, with nothing paid in advance: a claimant whose means are below `c` can sue. -/
theorem contingency_finances {q x c : ℝ} (hc : 0 < c) (hqx : c < q * x) :
    0 < c / (q * x) ∧ c / (q * x) < 1 ∧ c / (q * x) * (q * x) = c ∧
      (1 - c / (q * x)) * (q * x) = q * x - c := by
  have hpos : 0 < q * x := by linarith
  refine ⟨div_pos hc hpos, (div_lt_one hpos).2 hqx, div_mul_cancel₀ c hpos.ne', ?_⟩
  rw [sub_mul, one_mul, div_mul_cancel₀ c hpos.ne']

/-- **(003.49) Contingency fees screen weak claims.** A lawyer paid a share `φ` takes a claim only if its cost is
covered in expectation, `c ≤ φ q x`; so it refuses every claim whose chance of success is below `c / (φ x)`. -/
theorem contingency_screens {φ q x c : ℝ} (hφx : 0 < φ * x) (h : c ≤ φ * (q * x)) : c / (φ * x) ≤ q := by
  rw [div_le_iff₀ hφx]; linarith

/-- **(003.49) Contingency fees insure the claimant (every chooser).** At the fair share `f` (`f q x = c`), the
claimant's prospect under a contingency fee, `(1 - f) x` if it wins and 0 if it loses, has the same mean as under an
hourly fee paid in any case (`x - c` or `-c`) and lies between those two outcomes: every chooser weakly prefers the
contingency fee. -/
theorem contingency_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c)
    (hqx : c ≤ q * x) (hf : f * (q * x) = c) :
    q * φ (x - c) + (1 - q) * φ (-c) ≤ q * φ ((1 - f) * x) + (1 - q) * φ 0 := by
  have hx : 0 ≤ x := by
    by_contra hx; push Not at hx; nlinarith
  have hfx : f * x * q = c := by rw [← hf]; ring
  have hfx0 : 0 ≤ f * x := by
    by_contra h0; push Not at h0; nlinarith
  have hcfx : c ≤ f * x := by nlinarith
  have hfx1 : f * x ≤ x := by nlinarith
  have h := two_point (S := (Finset.univ : Finset Bool)) (π := fun b => if b then q else 1 - q)
    (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith) hφ
    (X := fun b => if b then (1 - f) * x else 0) (Y := fun b => if b then x - c else -c) (a := x - c)
    (c := -c) (by linarith)
    (fun b _ => by cases b <;> simp)
    (fun b _ => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith)
    (by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; nlinarith)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm] using h

/-- **(003.49) The agency cost of a contingency fee is bounded.** If counsel paid a share `φ ∈ (0, 1]` settles for `S`
because settling spares it the trial cost `K` (`φ R - K < φ S`), the claimant's loss against trial is at most
`(1 - φ) K / φ`. (Leaving the settlement to the claimant, informed of the offer and of counsel's assessment, is the
article's answer; it is not formalized.) -/
theorem contingency_agency_bound {φ R K S : ℝ} (hφ : 0 < φ) (hφ1 : φ ≤ 1) (h : φ * R - K < φ * S) :
    (1 - φ) * (R - S) ≤ (1 - φ) * (K / φ) := by
  have h1 : R - S < K / φ := by
    rw [lt_div_iff₀ hφ]; nlinarith
  exact mul_le_mul_of_nonneg_left h1.le (by linarith)

/-- **I1 at work: a funder in control can act against the claimant.** A funder with control of the case whose share of
the recovery pays it `a` and whose tie to the other side pays it `B > a` for dropping the case drops it (I1), though
the claimant would recover. This is the ground for leaving control of the case with the claimant; the veil comparison
itself is not formalized. -/
theorem selfish_funder_drops {l : C.Law} {s : C.State} {f : W.Being} (hf : W.actor f) (hs : C.selfish s f)
    {pursue drop : C.Action} {a B : ℝ} (hp : C.payoffIf l s f pursue = a) (hd : C.payoffIf l s f drop = B)
    (hB : a < B) : C.act l s f ≠ pursue :=
  act_ne_of_lt (a := pursue) (a' := drop) hf hs (by rw [hp, hd]; exact hB)

/-- **(003.49) The veil rejects a ban on contingency fees and funding where it blocks suits worth bringing (every
chooser, given transfers).** In a class of claims whose holders cannot pay a lawyer in advance, a ban decides every
case "no suit"; if some claim of positive weight has positive social value (Shavell's test, section 2), the ban is not
justified where the law permitting contingency fees and funding (which brings the claims worth bringing) is feasible
and transfers within the group are. -/
theorem ban_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lB lC : C.Law} [Nonempty C.State] (hB : Selects C G I w v κ lB fun _ => false)
    (hC : Selects C G I w v κ lC (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : Transfers C G) (hf : lC ∈ C.feasible) : ¬ C.Justified lB :=
  collective_required hB hC hw hout hi hw₀ hv hT hf

end Fees

/-! ## 8. (003.50) Frivolous and nuisance suits (Rosenberg and Shavell 1985) -/

section Nuisance

/-- **Extraction.** A demand `S` can be extracted from a defendant whose alternative costs it `T` exactly when `S ≤ T`
(I1); the plaintiff, who spends `cf`, gains from some demand exactly when `cf < T`. -/
theorem extract_iff (cf T : ℝ) : (∃ S, S ≤ T ∧ cf < S) ↔ cf < T :=
  ⟨fun ⟨_, h1, h2⟩ => h2.trans_le h1, fun h => ⟨T, le_rfl, h⟩⟩

/-- **(003.50) A suit without merit extracts a settlement (Rosenberg and Shavell 1985).** The defendant must spend
`cr` to respond or suffer a default judgment, before the plaintiff need spend anything on trial; so a suit without
merit, which costs `cf` to file, pays exactly when `cf < cr`. -/
theorem nuisance_pays_iff (cf cr : ℝ) : (∃ S, S ≤ cr ∧ cf < S) ↔ cf < cr := extract_iff cf cr

/-- **(003.50) A sanction on filing suits without merit deters them** exactly when the expected sanction `e` closes the
gap: the suit pays only if `cf + e < cr`. -/
theorem sanction_deters_iff (cf cr e : ℝ) : (∃ S, S ≤ cr ∧ cf + e < S) ↔ cf + e < cr := extract_iff (cf + e) cr

/-- **(003.50) Early dismissal at a cost `ce ≤ cf` defeats them**: the defendant pays no more than `ce`, which no longer
covers the filing cost. -/
theorem early_dismissal {cf ce : ℝ} (h : ce ≤ cf) : ¬ ∃ S, S ≤ ce ∧ cf < S := fun hex =>
  absurd ((extract_iff cf ce).1 hex) (not_lt.2 h)

/-- **(003.50) Reimbursing the defendant who wins** a share `ρ` of its response cost lowers what the suit can extract to
`(1 - ρ) cr`. -/
theorem reimbursed_iff (cf cr ρ : ℝ) : (∃ S, S ≤ (1 - ρ) * cr ∧ cf < S) ↔ cf < (1 - ρ) * cr :=
  extract_iff cf ((1 - ρ) * cr)

/-- **I1 and G at work: a good actor brings no suit without merit.** What a suit without merit extracts is a gain from
harming others, malice, which a good actor does not have (the core's `malice_good`). If filing pays `a - cf` plus the
plaintiff's malice and staying away pays `a`, with `cf > 0`, a good self-interested plaintiff stays away. -/
theorem good_no_nuisance {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    (hgood : ¬ C.bad s x) {file stay : C.Action} {a cf : ℝ}
    (hfile : C.payoffIf l s x file = a - cf + C.malice l s x) (hstay : C.payoffIf l s x stay = a) (hcf : 0 < cf) :
    C.act l s x ≠ file :=
  act_ne_of_lt (a := file) (a' := stay) hx hs (by rw [hfile, hstay, C.malice_good l s x hgood]; linarith)

/-- **I1 and G at work: a bad actor brings such a suit where it pays.** If its malice (what it can extract) exceeds the
filing cost, a bad self-interested plaintiff does not stay away. -/
theorem bad_nuisance {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {file stay : C.Action} {a cf : ℝ} (hfile : C.payoffIf l s x file = a - cf + C.malice l s x)
    (hstay : C.payoffIf l s x stay = a) (hm : cf < C.malice l s x) : C.act l s x ≠ stay :=
  act_ne_of_lt (a := stay) (a' := file) hx hs (by rw [hfile, hstay]; linarith)

/-- **(003.50) The veil rejects a law without sanctions or early dismissal for suits without merit (every chooser).**
Under G every plaintiff may be bad (G2); in the states where it is, the law without a remedy lets it file (cost `cf`,
its gain being malice) and take `S > 0` from the defendant, and the remedy stops it without touching honest suits.
That law is not justified where the remedy is feasible. -/
theorem nuisance_not_justified {x y : W.Being} {cf S : ℝ} {lN lR : C.Law} (h : Abuse C x y cf S lN lR)
    (hx : W.actor x) (hcf : 0 ≤ cf) (hS : 0 < S) (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hx hcf hS hf

end Nuisance

/-! ## 9. (003.51) Summary procedures: payment orders, summary judgment, default -/

section Summary

/-- **(003.51) A payment order decides as a trial would.** A debtor objects to a payment order exactly when its defence
is worth more to it than the cost of objecting, `ko`: one with a defence worth `D > ko` objects and gets a full trial;
one without (`D = 0`) does not object, and the claim, uncontested, is paid. -/
theorem objects_iff (D ko : ℝ) : (0 < D - ko ↔ ko < D) ∧ (0 ≤ ko → ¬ 0 < (0 : ℝ) - ko) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro h h'; linarith

/-- **(003.51) The order saves costs at the same accuracy.** With the order's fee credited to the trial when the debtor
objects, a share `u` of uncontested claims costs `ko` each instead of the trial's `K`: the expected cost falls exactly
when some claims are uncontested and the order is cheaper. -/
theorem order_saves_iff (u K ko : ℝ) : u * ko + (1 - u) * K < K ↔ 0 < u * (K - ko) := by
  constructor <;> intro h <;> nlinarith

/-- **(003.51) Deciding without a trial what a trial would decide the same way is required (every chooser).** If under
the summary procedure every being gets the same judgment `J` as under a full trial, in every state, at a cost no
higher, and strictly lower for some being in some state (an undisputed claim; an uncontested payment order), the law
that requires the full trial is not justified where the summary procedure is feasible. -/
theorem summary_not_justified {lT lS : C.Law} {base J cT cS : C.State → W.Being → ℝ}
    (hT : ∀ s b, C.welfare lT s b = base s b + J s b - cT s b)
    (hS : ∀ s b, C.welfare lS s b = base s b + J s b - cS s b) (hle : ∀ s b, cS s b ≤ cT s b)
    (hlt : ∃ s b, cS s b < cT s b) (hf : lS ∈ C.feasible) : ¬ C.Justified lT := by
  refine not_justified_of_better hf (fun s b => ?_) ?_
  · rw [hT, hS]; linarith [hle s b]
  · obtain ⟨s, b, h⟩ := hlt
    exact ⟨s, b, by rw [hT, hS]; linarith⟩

end Summary

/-! ## 10. (003.53) Arbitration and mediation -/

section Arbitration

/-- **(003.53) An arbitration agreement is a contract: informed parties agree to it exactly when it gains one at least
what it costs the other** (`Lex.Contracts.informed_agree`; Chapter 3, Article V27). -/
theorem arbitration_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g := Contracts.informed_agree

/-- **(003.53) An arbitration clause in unread standard terms binds only where informed parties would agree** (Chapter
3, Article V43). A clause that gains the drafter `g` and costs the reader `h > g` is an exploitative term, and the veil
rejects enforcing it (`Lex.Contracts.ExploitativeTerm.not_justified`), given equal standing. -/
theorem unread_clause_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  hT.not_justified hxy hch hg hgh hx hf

/-- **I1 at work: an arbitrator chosen by a repeat player favours it.** If ruling for the repeat player brings the
arbitrator its fee plus the value `R > 0` of being chosen again, and ruling on the merits against it brings the fee
alone, a self-interested arbitrator does not rule on the merits against it (Lex.Courts' dependence result). -/
theorem selfish_arbitrator_favours {l : C.Law} {s : C.State} {z : W.Being} (hz : W.actor z) (hs : C.selfish s z)
    {merits favour : C.Action} {fee R : ℝ} (hm : C.payoffIf l s z merits = fee)
    (hfav : C.payoffIf l s z favour = fee + R) (hR : 0 < R) : C.act l s z ≠ merits :=
  act_ne_of_lt (a := merits) (a' := favour) hz hs (by rw [hm, hfav]; linarith)

/-- **I1 at work: chosen by lot, or by both sides, the arbitrator rules on the merits.** Its next appointment no longer
depends on its ruling, so with any value `ε > 0` of a correct award (its standing among those who choose by lot or
jointly), a self-interested arbitrator does not favour either side. -/
theorem selfish_arbitrator_merits {l : C.Law} {s : C.State} {z : W.Being} (hz : W.actor z) (hs : C.selfish s z)
    {merits favour : C.Action} {fee ε : ℝ} (hm : C.payoffIf l s z merits = fee + ε)
    (hfav : C.payoffIf l s z favour = fee) (hε : 0 < ε) : C.act l s z ≠ favour :=
  act_ne_of_lt (a := favour) (a' := merits) hz hs (by rw [hm, hfav]; linarith)

/-- **(003.53) The veil rejects arbitration in which a repeat player alone chooses the arbitrator (every chooser).**
If, so chosen, the arbitrator decides wrongly against the one-shot party `y` in some states (a loss `L > 0`), the
repeat player's gain from the wrong award is a windfall the veil does not count (the windfall rule, read for arbitrators), and
nothing else differs, the law requiring selection by lot or by both sides is Pareto-better. -/
theorem repeatPlayer_not_justified {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err]
    {lR lL : C.Law} (h : WrongedOnly C y L err lR lL) (hL : 0 < L) (he : ∃ s, err s) (hf : lL ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.not_justified hL he hf

/-- **(003.53) Mediation never makes a party worse off by its own lights.** A settlement reached in mediation binds
only if both accept it, and each accepts only what is at least its own expected value of trial (I1): a mediated
settlement lies in the range of each side's beliefs. -/
theorem mediated_in_range {qp qd x cp cd S : ℝ} (hp : qp * x - cp ≤ S) (hd : S ≤ qd * x + cd) :
    0 ≤ S - (qp * x - cp) ∧ 0 ≤ (qd * x + cd) - S := ⟨by linarith, by linarith⟩

end Arbitration

/-! ## 11. (003.54, 004.76) Limitation of civil claims -/

section Limitation

/-- **The value of allowing a suit `t` periods after the act**: the deterrence it adds, `d δ^t` (an actor discounts a
sanction `t` periods away by `δ^t`), less the expected cost of error `L e t` (evidence decays, so the chance of a
wrong decision `e t` rises), less the litigation cost `k`. -/
noncomputable def lateValue (d δ L k : ℝ) (e : ℕ → ℝ) (t : ℕ) : ℝ := d * δ ^ t - L * e t - k

/-- **(003.54) The value of a late suit falls with time** when deterrence is discounted (`0 ≤ δ ≤ 1`) and evidence
decays (`e` rising). -/
theorem lateValue_antitone {d δ L k : ℝ} {e : ℕ → ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 0 ≤ L)
    (he : Monotone e) : Antitone (lateValue d δ L k e) := by
  intro a b hab
  unfold lateValue
  have h1 : δ ^ b ≤ δ ^ a := pow_le_pow_of_le_one hδ0 hδ1 hab
  have h2 : e a ≤ e b := he hab
  nlinarith [mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hL]

/-- **(003.54) The best rule for late suits is a limitation period running from the act.** If the value of allowing a
suit falls with the time since the act, then over any horizon `N` there is a period `T ≤ N` such that, for every
`t < N`, allowing a suit at `t` has positive value exactly when `t < T`. -/
theorem best_is_period {D : ℕ → ℝ} (hD : Antitone D) (N : ℕ) : ∃ T ≤ N, ∀ t < N, (0 < D t ↔ t < T) := by
  classical
  have hex : ∃ T, T = N ∨ D T ≤ 0 := ⟨N, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun t ht => ⟨fun hpos => ?_, fun hlt => ?_⟩⟩
  · by_contra hge
    push Not at hge
    rcases Nat.find_spec hex with h | h
    · omega
    · linarith [hD hge]
  · have := Nat.find_min hex hlt
    push Not at this
    exact this.2

/-- **(003.54) The period rises with the harm.** If the deterrence a late suit adds is proportional to the harm
(`d = a h`), a suit allowed at `t` for a harm `h` is allowed at `t` for every larger harm. -/
theorem allowed_mono_harm {a δ L k h h' : ℝ} {e : ℕ → ℝ} {t : ℕ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hh : h ≤ h')
    (hpos : 0 < lateValue (a * h) δ L k e t) : 0 < lateValue (a * h') δ L k e t := by
  unfold lateValue at *
  have : a * h * δ ^ t ≤ a * h' * δ ^ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ha) (pow_nonneg hδ t)
  linarith

/-- **(003.54) A finite period exists for every harm.** If the actor discounts (`δ < 1`), litigation costs
something (`k > 0`) and the error cost is not negative, then some time after the act a suit has negative value: the
long-stop is finite, however grave the harm (`allowed_mono_harm` makes it longer for graver harms). -/
theorem period_finite {d δ L k : ℝ} {e : ℕ → ℝ} (hδ1 : δ < 1) (hk : 0 < k) (hLe : ∀ t, 0 ≤ L * e t) :
    ∃ t, lateValue d δ L k e t < 0 := by
  unfold lateValue
  by_cases hd : d ≤ 0
  · refine ⟨0, ?_⟩
    have := hLe 0
    simp only [pow_zero, mul_one]
    linarith
  · push Not at hd
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hk hd) hδ1
    refine ⟨n, ?_⟩
    have h1 : d * δ ^ n < k := by
      have := mul_lt_mul_of_pos_left hn hd
      rwa [mul_div_cancel₀ k hd.ne'] at this
    have := hLe n
    linarith

/-- **(003.54) No limitation only where the actor does not discount.** If the actor does not discount the sanction
(`δ = 1`: one who expects to hold power for long; cf. Rome Statute art. 29) and the deterrence exceeds the largest
error cost plus the litigation cost (the chance of error is at most one), a suit has positive value at every time. The
same result read the other way (`period_finite`, `hidden_escapes`): while a power shields the injurer from suit, the
clock should not run. -/
theorem no_limit {d L k : ℝ} {e : ℕ → ℝ} (hL : 0 ≤ L) (he : ∀ t, e t ≤ 1) (hd : L + k < d) (t : ℕ) :
    0 < lateValue d 1 L k e t := by
  unfold lateValue
  have := mul_le_mul_of_nonneg_left (he t) hL
  simp only [one_pow, mul_one]
  linarith

/-- **(003.54) A period running from the act lets hidden harms escape.** If a harm stays hidden for `h₀` periods and
suits are allowed only before `T ≤ h₀` periods after the act, no suit can ever be brought, and the injurer of a harm
it can hide that long faces no liability. Suits must run from discovery, within the long-stop the value of late suits
sets (`best_is_period`). -/
theorem hidden_escapes {h₀ T : ℕ} (hT : T ≤ h₀) : ¬ ∃ t, h₀ ≤ t ∧ t < T := by
  rintro ⟨t, h1, h2⟩; omega

/-- **(003.54) The veil rejects a limitation rule that allows suits of negative value or bars suits of positive value
(every chooser, given transfers).** Over the times `range N`, a law whose rule mismatches some time of positive weight
is not justified where the law allowing suits exactly where they have positive value (a period, by
`best_is_period`) is feasible and transfers within the group are. -/
theorem limitation_not_justified {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ} {lX lP : C.Law}
    {d : ℕ → Bool} [Nonempty C.State] (hX : Selects C G (Finset.range N) w D κ lX d)
    (hP : Selects C G (Finset.range N) w D κ lP (best D)) (hw : ∀ i ∈ Finset.range N, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b) {t₀ : ℕ} (ht : t₀ < N) (hw₀ : 0 < w t₀)
    (hm : Mismatch D d t₀) (hT : Transfers C G) (hf : lP ∈ C.feasible) : ¬ C.Justified lX :=
  hX.not_justified hP hw hout (Finset.mem_range.2 ht) hw₀ hm hT hf

end Limitation

/-! ## 12. Models: every premise consistent, and the ones the results rest on shown needed

Every model is a contract over a world of five beings: three adult actors (two individuals, 0 and 1, and an AI, 2), an
individual 3 who does not act, and a dolphin, 4 (standing 1/2, not a party). Six states: which adult is the bad actor
(`s.1`) and an independent fact (`s.2`). Each adult is bad in two states of six, so G3 holds in every model
(`Models.badMinority_mk`). The AI is a party like any other: in the settlement model it is the defendant, so nothing
below turns on kind. -/

namespace Models

/-! The world of these models is `Lex.Worlds.Small` (the one builder, from `Lex.Family`; the world this
module wrote was the same, and its `B`, `S`, `kindF`, `subF`, `world`, `bad`, `ch`, `upto_all` and `V` are deprecated
aliases of it): five beings, individuals 0, 1 and 3, an AI 2, a dolphin 4; six states, which adult is bad and an
independent fact. -/

open Worlds.Small (B S kindF subF world bad ch upto_all V)

/-- The contract of a model with laws `L`, feasible laws `feas` and welfare table `w`: `Worlds.Small.mk` with every
liberty left free. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S → B → ℝ) : Contract world :=
  Worlds.Small.mk L feas w fun _ _ _ => True

variable {L : Type} {feas : Set L} {w : L → S → B → ℝ}

/-- **G3 holds in every model**: each adult is bad in two of the six states, so with chance 1/3
(`Worlds.Small.badMinority_mk`). -/
theorem badMinority_mk : BadMinority (mk L feas w) := Worlds.Small.badMinority_mk

/-- In a model a law's value over any horizon is `V` of its welfare table. -/
theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w).value T φ l = V φ (w l) :=
  Worlds.Small.value_mk T φ l

/-- If some chooser strictly prefers `l'` on `V`, the law `l` is not superior to it. -/
theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V φ (w l) < V φ (w l')) :
    ¬ (mk L feas w).Superior l l' :=
  Worlds.Small.not_superior_mk h

/-- The total weight of the six states is 6. -/
theorem mass_mk : mass (mk L feas w) = 6 := by
  simp [mass]

/-! ### Abuse: discovery requests and suits without merit -/

/-- Under `false` (no remedy), the adult 0, in the states where it is bad, files a suit without merit or a worthless
discovery request: it costs 0 the amount 1 and the defendant 1 the amount 2. Under `true` (sanctions, early dismissal,
or the requester paying above a threshold) it does not. -/
noncomputable def abW (l : Bool) (s : S) (b : B) : ℝ :=
  if l = false ∧ s.1 = 0 then (if b = 0 then -1 else if b = 1 then -2 else 0) else 0

/-- The abuse model. -/
noncomputable abbrev abM : Contract world := mk Bool Set.univ abW

/-- **(003.47(b), 003.50) Abuse: consistent, with bite.** The premise `Abuse` holds, the law without a remedy is not
justified (`nuisance_not_justified`, `discovery_not_justified`), and the law with it is. -/
theorem abuse_world : Abuse abM 0 1 1 2 false true ∧ ¬ abM.Justified false ∧ abM.Justified true := by
  have hA : Abuse abM 0 1 1 2 false true := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s b hs h0 h1 => ?_, fun s b hs => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [abW, bad]
  refine ⟨hA, hA.not_justified (show (0 : B).val < 3 by decide) (by norm_num) (by norm_num) (Set.mem_univ _),
    Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by
      show abW false s b ≤ abW true s b
      obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [abW]
  · exact Contract.superior_irrefl _

/-- With the remedy also costing the honest plaintiff 0 something (it chills its honest suits: `5/2` in the states
where it is good and the fact is 0), the premise's clause `good` fails, and the veil no longer decides: both laws are
justified (the cautious chooser `min (·, -2)` and the utilitarian disagree). -/
noncomputable def abW' (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if s.1 ≠ 0 ∧ s.2 = 0 ∧ b = 0 then -5 / 2 else 0) else abW false s b

/-- The abuse model with a remedy that chills honest suits. -/
noncomputable abbrev abM' : Contract world := mk Bool Set.univ abW'

/-- **The clause `good` of `Abuse` is needed.** If stopping the abuse also chills honest suits, the law without the
remedy is justified (as is the law with it). -/
theorem abuse_good_needed : abM'.Justified false ∧ abM'.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (-2), chooser_min (-2), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, abW', abW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, abW', abW]⟩
    · exact Contract.superior_irrefl _

/-! ### An error against one being -/

/-- Under `false` the being 1 loses 2 in the states whose fact is 0 (a wrong decision: the arbitrator chosen by the
repeat player, or hidden evidence that costs nothing to produce); the gain of the side favoured is a windfall and is
not counted. Under `true` the decision is right. -/
noncomputable def wrW (l : Bool) (s : S) (b : B) : ℝ := if l = false ∧ s.2 = 0 ∧ b = 1 then -2 else 0

/-- The model of an error against one being. -/
noncomputable abbrev wrM : Contract world := mk Bool Set.univ wrW

/-- **(003.53, 003.47) `WrongedOnly`: consistent, with bite.** The premise holds and the law with the error is not
justified (`repeatPlayer_not_justified`). -/
theorem wronged_world : WrongedOnly wrM 1 2 (fun s => s.2 = 0) false true ∧ ¬ wrM.Justified false := by
  have hW : WrongedOnly wrM 1 2 (fun s => s.2 = 0) false true := by
    refine ⟨fun s => ?_, fun s b hb => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp [wrW]
    · show wrW false s b ≤ wrW true s b
      unfold wrW; simp [hb]
  exact ⟨hW, hW.not_justified (by norm_num) ⟨((0 : Fin 3), (0 : Fin 2)), rfl⟩ (Set.mem_univ _)⟩

/-! ### Settlement: the individual 0 against the AI 2 -/

/-- Under `false` the dispute between the individual 0 and the AI 2 is tried: 0 wins 4 when the fact is 0, each side
pays 1 in costs. Under `true` it is settled for 2. -/
noncomputable def stW (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 2 else if b = 2 then -2 else 0)
  else (if b = 0 then (if s.2 = 0 then 4 else 0) - 1 else if b = 2 then -(if s.2 = 0 then 4 else 0) - 1 else 0)

/-- The settlement model. -/
noncomputable abbrev stM : Contract world := mk Bool Set.univ stW

/-- The plaintiff wins in three states of six. -/
theorem pWin_st : pWin stM (fun s => s.2 = 0) = 3 := by
  unfold pWin
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

/-- **(003.45) Settlement: consistent, with bite.** `Trial` and `Settled` hold (the AI is the defendant), the
settlement 2 lies in the range (the plaintiff's mean at trial is 1, the defendant's mean loss 3), and so the
settlement is superior and the law that does not enforce it is not justified. -/
theorem settlement_world : Trial stM 0 2 (fun s => s.2 = 0) 0 0 4 1 1 false ∧ Settled stM 0 2 0 0 2 true ∧
    stM.Superior true false ∧ ¬ stM.Justified false := by
  have hT : Trial stM 0 2 (fun s => s.2 = 0) 0 0 4 1 1 false := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show stW false s 0 = _
      by_cases h : s.2 = 0 <;> simp [stW, h]
    · show stW false s 2 = _
      by_cases h : s.2 = 0 <;> simp [stW, h]
  have hS : Settled stM 0 2 0 0 2 true := ⟨fun s => by simp [stW], fun s => by simp [stW]⟩
  have hsup : stM.Superior true false := by
    refine settlement_superior hT hS (by decide) ?_ ?_ (fun s b h0 h2 => ?_) ?_
    · rw [pWin_st, mass_mk]; norm_num
    · rw [pWin_st, mass_mk]; norm_num
    · show stW false s b ≤ stW true s b
      simp [stW, h0, h2]
    · rw [mass_mk]; norm_num
  exact ⟨hT, hS, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- Under `true` the dispute is settled for 5, above the defendant's mean loss at trial (3). -/
noncomputable def stW' (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 5 else if b = 2 then -5 else 0) else stW false s b

/-- The settlement model with a settlement outside the range. -/
noncomputable abbrev stM' : Contract world := mk Bool Set.univ stW'

/-- **The range condition is needed.** A settlement above the defendant's mean loss at trial is not required: both
trial and that settlement are justified (the utilitarian prefers the settlement, which saves costs; the cautious
chooser `min (·, -1)` prefers trial, which spares the defendant its sure loss of 5). -/
theorem range_needed : stM'.Justified false ∧ stM'.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (-1), chooser_min (-1), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, stW', stW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, stW', stW]⟩
    · exact Contract.superior_irrefl _

/-! ### Concealment of unfavourable evidence -/

/-- Under `false` the individual 0 hides evidence against itself when the fact is 0, and the individual 1 loses 3 by
the wrong decision; under `true` disclosure is mandatory and costs 0 the amount `k` when there is something to
disclose. -/
noncomputable def coW (k : ℝ) (l : Bool) (s : S) (b : B) : ℝ :=
  if s.2 = 0 then (if l = false then (if b = 1 then -3 else 0) else (if b = 0 then -k else 0)) else 0

/-- The concealment model with disclosure cost `k`. -/
noncomputable abbrev coM (k : ℝ) : Contract world := mk Bool Set.univ (coW k)

/-- **(003.47(a)) Concealment: consistent, with bite.** With disclosure costing 1 against a wrong decision costing 3,
`Concealment` holds, mandatory disclosure is superior and the law without it is not justified. -/
theorem concealment_world : Concealment (coM 1) 0 1 1 3 (fun s => s.2 = 0) false true ∧
    (coM 1).Superior true false ∧ ¬ (coM 1).Justified false := by
  have hC : Concealment (coM 1) 0 1 1 3 (fun s => s.2 = 0) false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s b h0 h1 => ?_⟩
    · show coW 1 true s 0 = coW 1 false s 0 - _
      by_cases h : s.2 = 0 <;> simp [coW, h]
    · show coW 1 false s 1 = coW 1 true s 1 - _
      by_cases h : s.2 = 0 <;> simp [coW, h]
    · show coW 1 true s 1 - 3 ≤ coW 1 true s 0
      have hs' : s.2 = 0 := hs
      simp [coW, hs']
    · show coW 1 false s b ≤ coW 1 true s b
      by_cases h : s.2 = 0 <;> simp [coW, h, h0, h1]
  have hsup := hC.superior (by decide) (by simp [ch]) (by norm_num) (by norm_num) ⟨((0 : Fin 3), (0 : Fin 2)), rfl⟩
  exact ⟨hC, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **The cost condition is needed.** With disclosure costing 4 against a wrong decision costing 3, the law without
mandatory disclosure is justified: the utilitarian prefers it. -/
theorem disclosure_cost_needed : (coM 4).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, coW]⟩

/-! ### A settlement that releases a third party's claim -/

/-- Under `true` a settlement binds its parties only: the third party 0 keeps its claim (welfare `a`), the injurer 1
is at 0. Under `false` the settlement releases 0's claim of 1: the injurer gains 1, the third party loses 1 and a
further `δ` from the deterrence lost. -/
noncomputable def rlW (a δ : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then a else 0) else (if b = 0 then a - 1 - δ else if b = 1 then 1 else 0)

/-- The release model. -/
noncomputable abbrev rlM (a δ : ℝ) : Contract world := mk Bool Set.univ (rlW a δ)

/-- **(003.45(c)) Release: consistent, with bite.** With the third party at 1 and a deterrence loss of 1, `Release`
holds and the law letting settlements bind third parties is not justified. -/
theorem release_world : Release (rlM 1 1) 1 0 1 (fun _ => 1) false true ∧ ¬ (rlM 1 1).Justified false := by
  have hR : Release (rlM 1 1) 1 0 1 (fun _ => 1) false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun _ => zero_le_one, fun s => ?_, fun s b h1 h0 => ?_⟩
    · show rlW 1 1 false s 1 = rlW 1 1 true s 1 + 1
      simp [rlW]
    · show rlW 1 1 false s 0 = rlW 1 1 true s 0 - 1 - 1
      simp [rlW]
    · show rlW 1 1 true s 0 - 1 ≤ rlW 1 1 true s 1
      simp [rlW]
    · show rlW 1 1 false s b ≤ rlW 1 1 true s b
      simp [rlW, h1, h0]
  exact ⟨hR, hR.not_justified (by decide) (by simp [ch]) zero_le_one ⟨((0 : Fin 3), (0 : Fin 2)), one_pos⟩
    (Set.mem_univ _)⟩

/-- **The clause `weaker` of `Release` is needed.** Where the third party is much the better off (at 5) and the
deterrence lost is small (1/2), both laws are justified: the utilitarian keeps the claim with the third party, the
cautious chooser `min (·, 1/2)` welcomes the transfer to the worse-off injurer. -/
theorem release_weaker_needed : (rlM 5 (1 / 2)).Justified false ∧ (rlM 5 (1 / 2)).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (1 / 2), chooser_min (1 / 2), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, rlW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, rlW]⟩
    · exact Contract.superior_irrefl _

/-! ### Selection with and without transfers -/

/-- One class of cases with weight 1 and social value 1 (a suit worth bringing, a class action worth its cost, a late
suit worth allowing). -/
noncomputable def one : Unit → ℝ := fun _ => 1

/-- Under `false` the case is not acted on (no suit); under `true` it is, and its value 1 goes to the individual 0.
-/
noncomputable def seW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ b = 0 then 1 else 0

/-- The selection model with transfers within the group `{0, 1}`: a law is a decision and a transfer `τ s b` to each
member of the group. -/
noncomputable def seTW (l : Bool × (S → B → ℝ)) (s : S) (b : B) : ℝ :=
  seW l.1 s b + if b ∈ ({0, 1} : Finset B) then l.2 s b else 0

/-- The selection model with transfers. -/
noncomputable abbrev seTM : Contract world := mk (Bool × (S → B → ℝ)) Set.univ seTW

/-- **(003.44, 003.48, 003.49, 003.54) `Selects` with transfers: consistent, with bite.** The one transfers premise
holds for the group `{0, 1}`, the law that decides by the best rule and the law that never acts both satisfy
`Selects`, and the law that never acts is not justified (`Selects.not_justified`: the decision to sue, collective
redress, the ban on contingency fees, limitation). -/
theorem selects_world : Transfers seTM {0, 1} ∧
    Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (false, fun _ _ => 0) (fun _ => false) ∧
    Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (true, fun _ _ => 0) (best one) ∧
    ¬ seTM.Justified (false, fun _ _ => 0) := by
  have hT : Transfers seTM {0, 1} := by
    intro l' _ τ _
    refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), Set.mem_univ _, fun s b => ?_⟩
    show seTW _ s b = seTW l' s b + _
    unfold seTW
    by_cases hb : b ∈ ({0, 1} : Finset B)
    · simp only [hb, ↓reduceIte]; ring
    · simp only [hb, ↓reduceIte, add_zero]
  have h0 : Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (false, fun _ _ => 0) (fun _ => false) := by
    refine ⟨fun s => ?_⟩
    simp [total, gain, seTW, seW, one]
  have h1 : Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (true, fun _ _ => 0) (best one) := by
    refine ⟨fun s => ?_⟩
    simp [total, gain, seTW, seW, one, best]
  refine ⟨hT, h0, h1, h0.not_justified h1 (fun _ _ => by norm_num [one]) (fun s b hb => ?_) (Finset.mem_univ ())
    (by norm_num [one]) (Or.inr ⟨rfl, by norm_num [one]⟩) hT (Set.mem_univ _)⟩
  show seTW _ s b ≤ seTW _ s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [seTW, seW, hb.1, hb.2]

/-- Under `true` the case is acted on, its value 1 going to 0 as 2 and costing 1 the amount 1 (a suit worth bringing
in total, at the defendant's cost); under `false` it is not. -/
noncomputable def ntW (l : Bool) (_ : S) (b : B) : ℝ := if l = true then (if b = 0 then 2 else if b = 1 then -1 else 0)
  else 0

/-- The selection model without transfers. -/
noncomputable abbrev ntM : Contract world := mk Bool Set.univ ntW

/-- **The transfers premise is needed.** Without transfers, `Selects` holds for both laws, yet both are justified:
the utilitarian prefers acting (a total of 1), the cautious chooser `min (·, 0)` not acting (which spares 1 its loss).
-/
theorem transfers_needed : Selects ntM {0, 1} Finset.univ one one (fun _ => 0) false (fun _ => false) ∧
    Selects ntM {0, 1} Finset.univ one one (fun _ => 0) true (best one) ∧ ntM.Justified false ∧ ntM.Justified true := by
  refine ⟨⟨fun s => ?_⟩, ⟨fun s => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · simp [total, gain, ntW, one]
  · simp [total, gain, ntW, one, best]
    norm_num
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ntW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ntW]⟩
    · exact Contract.superior_irrefl _

/-! ### The play of a suit without merit, with I1 and G3 -/

/-- What the play costs: when the individual 0 is the bad actor (state 0) it files a suit without merit, paying 1, and
the defendant 1 pays it 2. -/
noncomputable def nuσ (_ : Unit) (s b : Fin 3) : ℝ := if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then 2 else 0

/-- The malice of the bad plaintiff: the 2 it extracts. -/
noncomputable def nuMal (_ : Unit) (s b : Fin 3) : ℝ := if s = 0 ∧ b = 0 then 2 else 0

/-- Whom files: the plaintiff 0, when it is bad. -/
def nuAct (_ : Unit) (s b : Fin 3) : Bool := decide (s = 0 ∧ b = 0)

/-- Payoffs: the plaintiff 0 filing pays 1 and, when bad, gains its malice 2; staying away pays 0. Others' payoffs do
not depend on their action. -/
noncomputable def nuPay (l : Unit) (s b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then (if a = true then -1 + (if s = 0 then 2 else 0) else 0) else -nuσ l s b

/-- The play of a suit without merit, built with `Lex.Worlds.buildOneBad`: three individuals, one bad per state. -/
noncomputable abbrev nuC : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Unit Bool nuσ
    (fun _ s b => by unfold nuσ; split_ifs <;> norm_num) nuAct nuPay nuMal
    (fun _ s b => by unfold nuMal; split_ifs <;> norm_num)
    (fun _ s b h => by
      unfold nuMal
      split_ifs with hsb
      · exact absurd (hsb.2.trans hsb.1.symm) h
      · rfl)
    (fun _ s b => by
      unfold nuPay nuAct nuσ nuMal
      fin_cases s <;> fin_cases b <;> simp)
    (fun _ s b a => by
      unfold nuPay nuAct
      fin_cases s <;> fin_cases b <;> cases a <;> simp)

/-- **(003.50) The premises of `bad_nuisance` and `good_no_nuisance` are consistent with I1 and G3.** In the play,
bad actors are a minority; when the plaintiff 0 is bad (state 0) filing pays `0 - 1 + malice` with malice 2 above the
filing cost, and staying away pays 0, so it files; when it is good (state 1) its malice is nil and it stays away. -/
theorem nuisance_play : BadMinority nuC ∧
    (nuC.payoffIf () 0 0 true = 0 - 1 + nuC.malice () 0 0 ∧ nuC.payoffIf () 0 0 false = 0 ∧
      1 < nuC.malice () 0 0) ∧
    (¬ nuC.bad 1 0 ∧ nuC.payoffIf () 1 0 true = 0 - 1 + nuC.malice () 1 0 ∧ nuC.payoffIf () 1 0 false = 0) ∧
    nuC.act () 0 0 = true ∧ nuC.act () 1 0 = false := by
  refine ⟨Worlds.oneBad_badMinority (by norm_num) (by norm_num), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show nuPay () 0 0 true = 0 - 1 + nuMal () 0 0
    simp [nuPay, nuMal]
  · show nuPay () 0 0 false = 0
    simp [nuPay]
  · show (1 : ℝ) < nuMal () 0 0
    simp [nuMal]
  · show ¬ Worlds.oneBad 3 1 0
    unfold Worlds.oneBad
    decide
  · show nuPay () 1 0 true = 0 - 1 + nuMal () 1 0
    simp [nuPay, nuMal]
  · show nuPay () 1 0 false = 0
    simp [nuPay]
  · show nuAct () 0 0 = true
    decide
  · show nuAct () 1 0 = false
    decide

/-! ### Names moved to the core -/

@[deprecated (since := "2026-12-11")] alias B := Worlds.Small.B
@[deprecated (since := "2026-12-11")] alias S := Worlds.Small.S
@[deprecated (since := "2026-12-11")] alias kindF := Worlds.Small.kindF
@[deprecated (since := "2026-12-11")] alias subF := Worlds.Small.subF
@[deprecated (since := "2026-12-11")] alias world := Worlds.Small.world
@[deprecated (since := "2026-12-11")] alias bad := Worlds.Small.bad
@[deprecated (since := "2026-12-11")] alias ch := Worlds.Small.ch
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Small.upto_all
@[deprecated (since := "2026-12-11")] alias V := Worlds.Small.V

end Models

/-! ## Names moved to the core -/

@[deprecated (since := "2026-12-11")] alias gain := Selection.gain
@[deprecated (since := "2026-12-11")] alias best := Selection.best
@[deprecated (since := "2026-12-11")] alias term_le_best := Selection.term_le_best
@[deprecated (since := "2026-12-11")] alias Mismatch := Selection.Mismatch
@[deprecated (since := "2026-12-11")] alias term_lt_best := Selection.term_lt_best
@[deprecated (since := "2026-12-11")] alias gain_le_best := Selection.gain_le_best
@[deprecated (since := "2026-12-11")] alias gain_lt_best := Selection.gain_lt_best
@[deprecated (since := "2026-12-11")] alias gain_eq_best := Selection.gain_eq_best
@[deprecated (since := "2026-12-11")] alias Waste := Contract.Waste
@[deprecated (since := "2026-12-11")] alias Waste.not_justified := Contract.Waste.not_justified
@[deprecated (since := "2026-12-11")] alias Waste.util_lt := Contract.Waste.util_lt
@[deprecated (since := "2026-12-11")] alias Waste.not_superior := Contract.Waste.not_superior
@[deprecated (since := "2026-12-11")] alias Selects := Contract.Selects
@[deprecated (since := "2026-12-11")] alias Selects.waste := Contract.Selects.waste
@[deprecated (since := "2026-12-11")] alias Selects.not_justified := Contract.Selects.not_justified
@[deprecated (since := "2026-12-11")] alias Selects.util_lt := Contract.Selects.util_lt
@[deprecated (since := "2026-12-11")] alias prefers_of_sure := Contract.prefers_of_sure
@[deprecated (since := "2026-12-11")] alias superior_of_sure := Contract.superior_of_sure
@[deprecated (since := "2026-12-11")] alias Abuse := Contract.Abuse
@[deprecated (since := "2026-12-11")] alias Abuse.paretoBetter := Contract.Abuse.paretoBetter
@[deprecated (since := "2026-12-11")] alias Abuse.not_justified := Contract.Abuse.not_justified
@[deprecated (since := "2026-12-11")] alias WrongedOnly := Contract.WrongedOnly
@[deprecated (since := "2026-12-11")] alias WrongedOnly.paretoBetter := Contract.WrongedOnly.paretoBetter
@[deprecated (since := "2026-12-11")] alias WrongedOnly.not_justified := Contract.WrongedOnly.not_justified
@[deprecated (since := "2026-12-11")] alias welfare_eq_of_windfall := Contract.welfare_eq_of_windfall

end Lex.Litigation
