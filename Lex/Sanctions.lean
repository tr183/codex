/-
Lex.Sanctions: the law of sanctions, derived from the veil. Imports Lex.CriminalGeneral
(it brings Lex.Criminal, Lex.DueProcess, Lex.Proportionality and Lex.Worlds) and Lex.Lineages (it brings
Lex.Corporations).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean model" means hypotheses on real numbers with no veil, under premise I (a self-interested
actor offends when its gain exceeds the expected sanction; a tie goes to the lawful act). Veil results are proved in
the general axiom system, mostly through Lex.CriminalGeneral's ledger (`Ledger`: welfare is what conduct brings, less
the sanctions borne, plus the fines received). Every model is a `Contract` over three persons of any kinds but animals,
one bad actor per state, so bad actors are a minority (G3) and kind is never the ground of a result.

Closes: 005.18, 005.19, 005.20, 005.21, 005.22, 005.23, 005.24, 005.25.

WHAT IS DERIVED
1. Day-fines (005.18).
   - Monetary gains (clean, Polinsky and Shavell 1991): the least deterring fine is `G / p` whatever the wealth
     (`money_deters_iff`, `fineLoss_id`), so a flat fine suffices.
   - Non-monetary gains (every increasing concave welfare of money): a fine takes less welfare from the richer
     (`fineLoss_anti`); a fine that deters the rich deters the poor (`detersAt_of_richer`), so the least deterring fine
     rises with wealth; a flat fine deters alike offenders unequally (`flat_unequal`; equal rights). With logarithmic
     welfare the deterring fine is a fixed fraction of wealth, the day-fine (`log_dayFine`, `log_dayFine_exact`,
     `log_dayFine_deters_iff`), and a flat fine takes strictly less from the richer (`log_flat_strict`).
   - Veil (every chooser): day-fines are superior to a flat fine that deters everyone, and the flat fine is not
     justified, where the receipts are the same (`DayFines.superior`, `DayFines.flat_not_justified`). Premise needed
     (`dayFines_receipt_needed`) and consistent (`dayFines_consistent`).
2. Confiscation of proceeds (005.19).
   - Clean: confiscation lowers the fine deterrence needs by the whole gain (`confiscation_deters_iff`) and deters
     offenders a fine bounded by wealth cannot (`confiscation_deters_more`, `confiscation_strict`).
   - Veil, reading the offender's gain as unentitled (the core's `Windfalls`; the reading adopted): confiscation
     passed to the victim costs the veil nothing and is superior (`confiscation_superior`; consistent:
     `confiscation_consistent`); confiscation comes before any welfare-destroying sanction
     (`confiscation_before_prison`).
3. Imprisonment (005.20).
   - The term: the least that deters is `g / (p v)` (`term_deters_iff`); a term longer than deters or incapacitates is
     not justified (every chooser, `longer_term_not_justified`); any burden beyond what the conduct requires is not
     (`Excess.superior`, `Excess.not_justified`).
   - Conditions: a humane regime of the same total loss deters alike and never takes more from a wrongly convicted
     being released on exoneration, strictly less if released early (`humane_le`, `humane_lt`); the humane regime is
     superior (every chooser, `humane_superior`; consistent: `humane_consistent`) where it costs others no more.
     Where it costs others more, the veil
     admits both and step 0 of the cascade (protection from suffering, unweighted) keeps only the humane one (model
     HC1: `harsh_conditions_model`; `harsh_not_protectsExAnte`).
   - Probation: a suspended term secures compliance at no cost to the complying (`probation_complies_iff`); where the
     conditions deter, probation with them is the least restrictive sanction (`Excess`).
   - Parole and review: detention pays in an initial segment of periods when danger declines (`detention_pays_earlier`,
     `parole_due`); review of a long term saves `(1 - π) N d - κ` (`review_gain`) and always pays for terms long
     enough (`review_pays_of_long`): life terms only with periodic review.
4. Incapacitation (005.21): detention pays exactly when the expected harm prevented exceeds its cost
   (`incapacitation_pays_iff`), judged on the posterior from conduct (`detain_iff_posterior`); a rule by kind
   misjudges some actor in some state (`detention_by_kind_misjudges`); preventive detention in conditions not
   punitive (the distance requirement: `distance_requirement`); for AIs, restriction of capabilities before suspension
   or deletion where it prevents the same harm (`restriction_superior`).
5. Irreversible sanctions (005.22): where wrongful convictions occur and some are remedied, a reversible sanction of
   equal deterrence is superior to an irreversible one, which is not justified (every chooser; `reversible_le`,
   `reversible_lt`, `ErrorSanction.superior`, `ErrorSanction.irreversible_not_justified`). This rejects the death
   penalty, corporal punishment, and the deletion of a copy as punishment wherever suspension deters as much: the
   dilution 1/k does not rescue deletion, and the last copy weighs as a death (`deletion_weight`, from
   `Contract.copy_chance`, `Lineages.deletion_last`). Consistent (`irreversible_consistent`); equal deterrence needed
   (`equal_deterrence_needed`).
6. Repeat offenders and records (005.23): a schedule that does not rise leaves every revealed offender undeterred
   (`flat_reoffends`); escalation deters the repeat (`escalation_deters_iff`) and raises the cost of the first offence
   (`escalation_first`); expungement adds the stigma it saves to the margin for staying lawful
   (`expungement_margin`, `expungement_deters_more`). Behind the veil, escalation is superior to a flat schedule
   even though the impulsive repeat offender bears more (model RO1, every chooser: `escalation_model`).
7. Self-reporting and leniency (005.24): a self-report sanction equal to the expected sanction leaves deterrence
   unchanged (`selfReport_deters_iff`) and removes risk (`selfReport_risk`); behind the veil it is superior (every
   chooser, `selfReport_superior`; consistent: `selfReport_consistent`); leniency for the first to report makes
   reporting dominant (`leniency_dominant`), a dilemma for the offenders (`leniency_dilemma`), and deters more
   (`leniency_deters_more`, `leniency_strict`); a cooperation discount is truthful only up to the expected perjury
   sanction (`discount_truthful_iff`).
8. Probability and severity; public and private enforcement (005.25): Becker (`becker_cheaper`); a bound on the
   sanction fixes the least probability (`prob_needed_iff`, `least_prob_anti`); at equal expected sanction a rarer,
   more severe sanction takes more from every concave chooser on the account of those who bear it
   (`secant_loss`, `severity_costs_more`), so the chooser family splits on probability against severity (model PS1,
   `severity_split_model`): a DEFAULT; a bribe window opens whenever the enforcer's reward is below the sanction
   (`bribe_window_iff`; closed by a bounty equal to the fine, `bounty_closes_window`), a bounty makes private
   enforcement pursue cases of negative social value (`private_overenforces_iff`) and adds to the gain from false
   accusation (`bounty_adds_incentive`). Behind the veil, under G, public enforcement is superior to bounties where
   the expected extortion exceeds its cost (model PE1, every chooser: `public_enforcement_model`), and that clause is
   needed (model PE2: `public_enforcement_needed`).
9. The code's choices applied: restitution (the victim's share is `min F (h / 2)`, the rest to the victims' fund:
   `split_sum`, `toFund_nonneg`, `toVictim_le_half`, `victimless`, `equal_at_half`, `victim_whole`, `fund_net`);
   deletion of copies (`deletion_weight`).

PREMISES (each a hypothesis or a structure): `DayFines` (same conduct; the burdens of a day-fine and a flat fine);
`Excess`; `ErrorSanction` (equal deterrence, errors remedied in part); the `Windfalls` reading of proceeds; the
hypotheses of `humane_superior` and `selfReport_superior`; clean-model hypotheses inline.

NOT DERIVABLE: the numbers (day-fine fraction, review interval, escalation ratio,
leniency discount, the probability of detection); where the chooser family splits (probability against severity:
DEFAULT); prison conditions where the humane regime costs others more (decided by step 0 of the cascade, not the veil);
the split of fines between victim and fund (an accounting DEFAULT: no being's welfare depends on it once
the fund makes the victim whole); Const. Art. 11 for incapacitating measures (not derivable here: CostOnly fails).

CHOICES MADE: day-fines only for non-monetary
gains; confiscated proceeds restore the victim up to the whole harm, then the fund; the unentitled-gain reading of
proceeds; humane conditions as the rule, with step 0 of the cascade where the veil admits harsh ones; abolition of
the death penalty, of corporal punishment and of deletion as punishment (the reversible alternative always exists);
review of life terms; expungement after a lawful period; public enforcement with private suits for compensation.
-/
import Lex.CriminalGeneral
import Lex.Lineages

open Finset Filter

namespace Lex.Sanctions

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger Excess)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {W : World} {C : Contract W}

/-! ## 0. Excess burdens (general axiom system) -/

/-! `Excess` (an excess burden: the same conduct and receipts, more burden), with `Excess.superior` and
`Excess.not_justified`, moved to the core with the ledger (`Contract.Excess`); the old names remain
as deprecated aliases at the end of this file. -/

/-! ## 1. Day-fines (005.18) -/

section DayFines

/-- **The welfare a fine takes.** An offender whose welfare from wealth is `u` and whose wealth is `w` loses
`u w - u (w - F)` when fined `F`. -/
def fineLoss (u : ℝ → ℝ) (w F : ℝ) : ℝ := u w - u (w - F)

/-- **A fine deters a non-monetary gain** `g` (malice, thrill; in units of welfare) when the chance `p` of conviction
times the welfare the fine takes covers it (premise I; a tie goes to the lawful act). -/
def DetersAt (u : ℝ → ℝ) (p g w F : ℝ) : Prop := g ≤ p * fineLoss u w F

/-- **(a) Where welfare is linear in money, a fine takes the same welfare at every wealth**: `F`. -/
theorem fineLoss_id (w F : ℝ) : fineLoss id w F = F := by
  unfold fineLoss
  simp only [id]
  ring

/-- **(a) Monetary gains: the least deterring fine is `G / p`, whatever the offender's wealth** (Polinsky and Shavell
1991). An offender who gains `G` in money and is convicted with chance `p > 0` is deterred by the fine `F` exactly when
`G / p ≤ F`. Wealth does not enter, so a flat fine suffices for monetary gains, where it can be paid. -/
theorem money_deters_iff {p G F : ℝ} (hp : 0 < p) : G ≤ p * F ↔ G / p ≤ F := by
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- **(b) A fine takes less welfare from a richer offender** (every increasing concave welfare of money, the chooser
family's own curvature). For `F ≥ 0` and `w ≤ w'`: `u w' - u (w' - F) ≤ u w - u (w - F)`. -/
theorem fineLoss_anti {u : ℝ → ℝ} (hu : Chooser u) {w w' F : ℝ} (hF : 0 ≤ F) (hw : w ≤ w') :
    fineLoss u w' F ≤ fineLoss u w F := by
  unfold fineLoss
  exact Contract.chooser_incr hu (a := w - F) (b := w) (c := w' - F) (d := w') (by linarith) (by linarith) (by ring)

/-- A larger fine takes more welfare (`u` increasing). -/
theorem fineLoss_mono {u : ℝ → ℝ} (hu : Monotone u) (w : ℝ) {F F' : ℝ} (h : F ≤ F') :
    fineLoss u w F ≤ fineLoss u w F' := by
  unfold fineLoss
  linarith [hu (show w - F' ≤ w - F by linarith)]

/-- **(b) A fine that deters a richer offender deters a poorer one.** So the least fine that deters a non-monetary
gain rises with the offender's wealth. -/
theorem detersAt_of_richer {u : ℝ → ℝ} (hu : Chooser u) {p g w w' F : ℝ} (hp : 0 ≤ p) (hF : 0 ≤ F)
    (hw : w ≤ w') (h : DetersAt u p g w' F) : DetersAt u p g w F :=
  le_trans h (mul_le_mul_of_nonneg_left (fineLoss_anti hu hF hw) hp)

/-- **(c) A flat fine treats alike offenders unequally (equal rights).** Wherever a fine takes strictly less welfare
from the richer of two offenders (as it does for every strictly concave welfare of money: `log_flat_strict`), there is
a non-monetary gain that the flat fine deters in the poorer and not in the richer: two offenders alike in act and gain,
deterred unequally. -/
theorem flat_unequal {u : ℝ → ℝ} {p w w' F : ℝ} (hp : 0 < p) (hlt : fineLoss u w' F < fineLoss u w F) :
    ∃ g, DetersAt u p g w F ∧ ¬ DetersAt u p g w' F :=
  ⟨p * fineLoss u w F, le_rfl, fun h => (not_le.2 (mul_lt_mul_of_pos_left hlt hp)) h⟩

/-- **The bridge to the veil premise.** A flat fine `F` that deters the richest offender (it takes at least `k` from
wealth `wmax`) takes at least `k` from every poorer offender: the clause `deters_all` of `DayFines`. -/
theorem flat_takes_at_least {u : ℝ → ℝ} (hu : Chooser u) {k w wmax F : ℝ} (hF : 0 ≤ F) (hw : w ≤ wmax)
    (h : k ≤ fineLoss u wmax F) : k ≤ fineLoss u w F :=
  h.trans (fineLoss_anti hu hF hw)

/-- **(b) The day-fine, with logarithmic welfare.** A fine set as a fixed fraction `θ < 1` of wealth takes
`- log (1 - θ)` from an offender of any wealth `w > 0`: the same welfare at every wealth. -/
theorem log_dayFine {w θ : ℝ} (hw : 0 < w) (hθ : θ < 1) : fineLoss Real.log w (θ * w) = - Real.log (1 - θ) := by
  unfold fineLoss
  rw [show w - θ * w = (1 - θ) * w by ring, Real.log_mul (sub_pos.2 hθ).ne' hw.ne']
  ring

/-- **The day-fine that deters exactly.** For any welfare loss `k`, the fraction `1 - exp (-k)` of wealth takes exactly
`k` from an offender of any wealth. -/
theorem log_dayFine_exact {w : ℝ} (hw : 0 < w) (k : ℝ) : fineLoss Real.log w ((1 - Real.exp (-k)) * w) = k := by
  rw [log_dayFine hw (by linarith [Real.exp_pos (-k)]),
    show (1 : ℝ) - (1 - Real.exp (-k)) = Real.exp (-k) by ring, Real.log_exp]
  ring

/-- **The day-fine deters alike at every wealth**: it deters the non-monetary gain `g` exactly when
`g ≤ p · (- log (1 - θ))`, whatever the offender's wealth. -/
theorem log_dayFine_deters_iff {p g w θ : ℝ} (hw : 0 < w) (hθ : θ < 1) :
    DetersAt Real.log p g w (θ * w) ↔ g ≤ p * (- Real.log (1 - θ)) := by
  unfold DetersAt
  rw [log_dayFine hw hθ]

/-- **(b) With logarithmic welfare a flat fine takes strictly less from the richer**: for `0 < F < w < w'`. -/
theorem log_flat_strict {w w' F : ℝ} (hF : 0 < F) (hFw : F < w) (hw : w < w') :
    fineLoss Real.log w' F < fineLoss Real.log w F := by
  unfold fineLoss
  have h1 : 0 < w - F := by linarith
  have h2 : 0 < w' - F := by linarith
  have h3 : 0 < w := by linarith
  have h4 : 0 < w' := by linarith
  have key : Real.log (w' * (w - F)) < Real.log (w * (w' - F)) :=
    Real.log_lt_log (mul_pos h4 h1) (by nlinarith)
  rw [Real.log_mul h4.ne' h1.ne', Real.log_mul h3.ne' h2.ne'] at key
  linarith

/-- **Premise of the day-fine comparison** (a reading of a contract through the ledger). Two laws, a day-fine law
`lD` and a flat-fine law `lF`, induce the same conduct (the flat fine deters every offender the day-fine deters, and
conversely). A convicted being (`conv`) bears, in welfare, `k` under the day-fine (the welfare loss that deters, the
same at every wealth: `log_dayFine_exact`) and `flat b ≥ k` under the flat fine (which deters every being, so it takes
at least `k` from each: `detersAt_of_richer`); a being not convicted bears the same under both. -/
structure DayFines (L : Ledger C) (lD lF : C.Law) where
  conv : C.State → W.Being → Prop
  k : ℝ
  flat : W.Being → ℝ
  same_conduct : C.act lD = C.act lF
  day_conv : ∀ s b, conv s b → L.burden lD s b = k
  flat_conv : ∀ s b, conv s b → L.burden lF s b = flat b
  not_conv : ∀ s b, ¬ conv s b → L.burden lD s b = L.burden lF s b
  deters_all : ∀ b, k ≤ flat b

namespace DayFines

variable {L : Ledger C} {lD lF : C.Law} (D : DayFines L lD lF)

include D in
/-- Under day-fines no being bears more, in any state. -/
theorem burden_le (s : C.State) (b : W.Being) : L.burden lD s b ≤ L.burden lF s b := by
  by_cases hc : D.conv s b
  · rw [D.day_conv s b hc, D.flat_conv s b hc]
    exact D.deters_all b
  · rw [D.not_conv s b hc]

/-- **Day-fines are superior to a flat fine (every chooser weakly, the utilitarian strictly)** where the receipts are
the same (the victim's share, at most half the harm, is reached under both; the rest goes to the victims' fund) and
some convicted being bears more under the flat fine than the deterring loss `k` (a poorer offender, for strictly
concave welfare of money: `log_flat_strict`). -/
theorem superior (hr : ∀ s b, L.receipt lD s b = L.receipt lF s b) (hs : ∃ s b, D.conv s b ∧ D.k < D.flat b) :
    C.Superior lD lF := by
  obtain ⟨s, b, hc, hk⟩ := hs
  refine L.superior_of_same_conduct D.same_conduct D.burden_le (fun s b => (hr s b).ge) ⟨s, b, Or.inl ?_⟩
  rw [D.day_conv s b hc, D.flat_conv s b hc]
  exact hk

/-- **A flat fine on a non-monetary gain is not justified (every chooser)** where day-fines are feasible, under the
same conditions. -/
theorem flat_not_justified (hr : ∀ s b, L.receipt lD s b = L.receipt lF s b) (hD : lD ∈ C.feasible)
    (hs : ∃ s b, D.conv s b ∧ D.k < D.flat b) : ¬ C.Justified lF :=
  fun hj => hj.2 lD hD (D.superior hr hs)

end DayFines

end DayFines

/-! ## 2. Confiscation of proceeds (005.19) -/

section Confiscation

/-- **(005.19) Confiscation lowers the fine deterrence needs by the whole gain.** An offender who gains `G` in money,
convicted with chance `p`, loses the gain to confiscation on conviction and pays the fine `F`: it is deterred exactly
when `(1 - p) G ≤ p F`, so the fine needed is `G / p - G`, not `G / p`. -/
theorem confiscation_deters_iff {p G F : ℝ} : G ≤ p * (G + F) ↔ (1 - p) * G ≤ p * F := by
  constructor <;> intro h <;> linarith

/-- **Confiscation deters every offender the fine alone deters.** With wealth `A` collectable before the offence, a
fine alone deters only gains `G ≤ p A`; with the gain confiscated as well, every such gain is deterred. -/
theorem confiscation_deters_more {p G A : ℝ} (hp : 0 ≤ p) (hG : 0 ≤ G) (h : G ≤ p * A) : G ≤ p * (G + A) := by
  nlinarith [mul_nonneg hp hG]

/-- **And more:** for `p > 0` and `A > 0`, some gain is deterred with confiscation that the fine alone, bounded by
the wealth `A`, does not deter. -/
theorem confiscation_strict {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    ∃ G, p * A < G ∧ G ≤ p * (G + A) := by
  refine ⟨p * A * (1 + p), ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos hp hp) hA]
  · nlinarith [mul_pos (mul_pos (mul_pos hp hp) hp) hA]

/-- **(005.19) Confiscation passed to the victim costs the veil nothing and is superior (every chooser weakly, the
utilitarian strictly).** Read through the core's `Windfalls`: the offender's gain from the offence is unentitled (like
a windfall from a court's error: the reading of 005.19 adopted). Under `lK` the offender `o` gets
`G s ≥ 0` less and its unentitled gain is `G s` less, so its counted welfare is unchanged; the victim `v` gets `G s`
more; nobody else is touched. Where some `G s > 0`, `lK` is superior. -/
theorem confiscation_superior (F : Windfalls C) {lN lK : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lK s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lK s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lK s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lK s b = C.welfare lN s b) : C.Superior lK lN := by
  have ho : ∀ s, C.welfare lK s o = C.welfare lN s o := fun s => by
    rw [F.welfare_eq, F.welfare_eq, hgo, hwo]
    ring
  refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hbo : b = o
    · rw [hbo]
      exact (ho s).ge
    · by_cases hbv : b = v
      · rw [hbv, hv]
        linarith [hG s]
      · exact (hrest s b hbo hbv).ge
  · obtain ⟨s, hs⟩ := hpos
    exact ⟨s, v, by rw [hv]; linarith⟩

/-- **(005.19) Confiscation comes before any welfare-destroying sanction (every chooser weakly, the utilitarian
strictly).** Under `lP` the offender `o` is imprisoned for `x s ≥ 0` (in welfare) and keeps an unentitled gain; under
`lC` the same amount is confiscated instead and passed to the victim `v`. The offender's payoff by its own lights is
the same (`hgo`: equal deterrence), but what is taken is now its windfall (`hwo`), so its counted welfare rises by
`x s`; the victim gains `x s`; nobody else is touched. -/
theorem confiscation_before_prison (F : Windfalls C) {lP lC : C.Law} {o v : W.Being} {x : C.State → ℝ}
    (hx : ∀ s, 0 ≤ x s) (hpos : ∃ s, 0 < x s)
    (hgo : ∀ s, F.gets lC s o = F.gets lP s o) (hwo : ∀ s, F.windfall lC s o = F.windfall lP s o - x s)
    (hv : ∀ s, C.welfare lC s v = C.welfare lP s v + x s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lC s b = C.welfare lP s b) : C.Superior lC lP := by
  have ho : ∀ s, C.welfare lC s o = C.welfare lP s o + x s := fun s => by
    rw [F.welfare_eq, F.welfare_eq, hgo, hwo]
    ring
  refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hbo : b = o
    · rw [hbo, ho]
      linarith [hx s]
    · by_cases hbv : b = v
      · rw [hbv, hv]
        linarith [hx s]
      · exact (hrest s b hbo hbv).ge
  · obtain ⟨s, hs⟩ := hpos
    exact ⟨s, v, by rw [hv]; linarith⟩

end Confiscation

/-! ## 3. Imprisonment: the term, conditions, probation, parole, review (005.20) -/

section Imprisonment

/-- **(a) The least term that deters.** A term `t` takes `v` per unit of time; with conviction chance `p` it deters the
gain `g` exactly when `g / (p v) ≤ t` (`p v > 0`). -/
theorem term_deters_iff {p v g t : ℝ} (hpv : 0 < p * v) : g ≤ p * (v * t) ↔ g / (p * v) ≤ t := by
  rw [div_le_iff₀ hpv]
  constructor <;> intro h <;> linarith

/-- **(a) The lawful term is the larger of what deters and what incapacitates**: a term meets both needs exactly when
it is at least their maximum; the least such term is that maximum. -/
theorem term_lawful_iff (tD tI t : ℝ) : (tD ≤ t ∧ tI ≤ t) ↔ max tD tI ≤ t := max_le_iff.symm

/-- **(a) A term longer than the conduct requires is not justified (every chooser).** Under `lS` each convicted being
(`conv`) serves `t`, under `lL` it serves `t' > t`, each unit costing it `v > 0`; the conduct and receipts are the
same (the longer term deters or incapacitates no one the shorter does not), and the beings not convicted bear the same.
If someone is convicted in some state, `lL` is not justified. -/
theorem longer_term_not_justified (L : Ledger C) {lS lL : C.Law} (hl : lS ∈ C.feasible)
    (hact : C.act lS = C.act lL) (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b)
    {conv : C.State → W.Being → Prop} {v t t' : ℝ} (hv : 0 < v) (htt : t < t')
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) :
    ¬ C.Justified lL := by
  have hlt : v * t < v * t' := mul_lt_mul_of_pos_left htt hv
  have hsup : C.Superior lS lL := by
    refine L.superior_of_same_conduct hact (fun s b => ?_) (fun s b => (hr s b).ge) ?_
    · by_cases hc : conv s b
      · rw [hS s b hc, hL s b hc]
        exact hlt.le
      · rw [hN s b hc]
    · obtain ⟨s, b, hc⟩ := hex
      exact ⟨s, b, Or.inl (by rw [hS s b hc, hL s b hc]; exact hlt)⟩
  exact fun hj => hj.2 lS hl hsup

/-- **(b) A humane regime never takes more from the wrongly convicted.** A harsh regime takes `h` per unit of time for
the term `tH`; a humane one takes `v ≤ h` per unit for the term `tM` with the same total loss (`v tM = h tH`), so it
deters alike. A being released at time `τ ≥ 0` (on exoneration) loses `v · min τ tM` under the humane regime and
`h · min τ tH` under the harsh one: never more. -/
theorem humane_le {h v tH tM τ : ℝ} (hv : 0 ≤ v) (hvh : v ≤ h) (hτ : 0 ≤ τ) (heq : v * tM = h * tH) :
    v * min τ tM ≤ h * min τ tH := by
  rcases le_total τ tH with h1 | h1
  · rw [min_eq_left h1]
    calc v * min τ tM ≤ v * τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hv
      _ ≤ h * τ := mul_le_mul_of_nonneg_right hvh hτ
  · rw [min_eq_right h1]
    calc v * min τ tM ≤ v * tM := mul_le_mul_of_nonneg_left (min_le_right _ _) hv
      _ = h * tH := heq

/-- **(b) Strictly less, for a being released early.** If the humane regime is strictly milder (`0 < v < h`) and the
being is released after some time but before the humane term ends (`0 < τ < tM`), it loses strictly less. -/
theorem humane_lt {h v tH tM τ : ℝ} (hv : 0 < v) (hvh : v < h) (hτ : 0 < τ) (hτM : τ < tM)
    (heq : v * tM = h * tH) : v * min τ tM < h * min τ tH := by
  rw [min_eq_left hτM.le]
  rcases le_total τ tH with h1 | h1
  · rw [min_eq_left h1]
    exact mul_lt_mul_of_pos_right hvh hτ
  · rw [min_eq_right h1, ← heq]
    exact mul_lt_mul_of_pos_left hτM hv

/-- **(b) The humane regime is superior (every chooser weakly, the utilitarian strictly).** Under `lH` (harsh) and
`lM` (humane, same total loss) a being whose release time is `rel s b ≥ 0` (the full term or more for the guilty, the
time of exoneration for the wrongly convicted, `0` for the others) bears `h · min (rel s b) (tH b)` and
`v · min (rel s b) (tM b)`. Equal total loss means equal deterrence: the conduct is the same; the receipts are the same,
and the longer humane term costs others no more (it is in no being's burden). If some being is released before the
humane term ends, `lM` is superior: the guilty lose the same, the wrongly convicted less. -/
theorem humane_superior (L : Ledger C) {lM lH : C.Law} (hact : C.act lM = C.act lH)
    (hr : ∀ s b, L.receipt lM s b = L.receipt lH s b) {h v : ℝ} (hv : 0 < v) (hvh : v < h)
    {tH tM : W.Being → ℝ} (heq : ∀ b, v * tM b = h * tH b) {rel : C.State → W.Being → ℝ}
    (hrel : ∀ s b, 0 ≤ rel s b)
    (bM : ∀ s b, L.burden lM s b = v * min (rel s b) (tM b))
    (bH : ∀ s b, L.burden lH s b = h * min (rel s b) (tH b))
    (hearly : ∃ s b, 0 < rel s b ∧ rel s b < tM b) : C.Superior lM lH := by
  refine L.superior_of_same_conduct hact (fun s b => ?_) (fun s b => (hr s b).ge) ?_
  · rw [bM, bH]
    exact humane_le hv.le hvh.le (hrel s b) (heq b)
  · obtain ⟨s, b, h1, h2⟩ := hearly
    exact ⟨s, b, Or.inl (by rw [bM, bH]; exact humane_lt hv hvh h1 h2 (heq b))⟩

/-- **(b) Harsh conditions fail step 0 of the cascade** (P5 ex ante, unweighted by standing) whenever a feasible
humane law spares the prisoner suffering it does not consent to, leaves it better off ex ante, and puts no being
through as much expected suffering as the harsh law puts it. -/
theorem harsh_not_protectsExAnte {lH lM : C.Law} (hM : lM ∈ C.feasible) {s : C.State} {b : W.Being}
    (hlt : C.suffering lM s b < C.suffering lH s b) (hc : ¬ C.consents lH s b)
    (hw : C.expWelfare lH b < C.expWelfare lM b)
    (hs : ∀ b', Contract.expSuffering C lM b' < Contract.expSuffering C lH b) :
    ¬ Contract.ProtectsExAnte C lH := by
  intro hP
  rcases hP s b lM hM hlt with h | h | ⟨b', h⟩
  · exact hc h
  · exact absurd h (not_le.2 hw)
  · exact absurd h (not_le.2 (hs b'))

/-- **(c) Probation: the suspended term secures compliance.** A probationer whose breach of the conditions gains it
`gb` and is detected with chance `q > 0` complies exactly when the suspended term `S` is at least `gb / q`; a
complying probationer never serves it, so the threat costs it nothing. -/
theorem probation_complies_iff {q gb S : ℝ} (hq : 0 < q) : gb ≤ q * S ↔ gb / q ≤ S := by
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

/-- **(d) Detention pays in an initial segment of periods.** If the harm a detainee would do at liberty in period `n`,
`r n`, declines over time (`Antitone r`), and detention in period `n` pays (`d ≤ r n`, `d` its cost), it pays in every
earlier period. -/
theorem detention_pays_earlier {r : ℕ → ℝ} (hr : Antitone r) {d : ℝ} {m n : ℕ} (hmn : m ≤ n) (h : d ≤ r n) :
    d ≤ r m :=
  h.trans (hr hmn)

/-- **(d) Parole is due once detention stops paying, and stays due**: if `r n < d`, then `r m < d` for every later
period `m`. -/
theorem parole_due {r : ℕ → ℝ} (hr : Antitone r) {d : ℝ} {m n : ℕ} (hnm : n ≤ m) (h : r n < d) : r m < d :=
  (hr hnm).trans_lt h

/-- **(e) What review of a long term saves.** A detainee remains dangerous for good with chance `π` (doing harm `r` per
period if released) or not at all; detention costs `d` per period for `N` periods. Without review the law detains for
all `N` periods (net cost `N d - π N r`); with a review that reveals the danger at cost `κ`, only the dangerous are
detained (net cost `π N d - π N r + κ`). The saving is `(1 - π) N d - κ`. -/
theorem review_gain (π N d r κ : ℝ) :
    (N * d - π * N * r) - (π * N * d - π * N * r + κ) = (1 - π) * N * d - κ := by
  ring

/-- **(e) Life terms only with review: review pays for every term long enough.** For `π < 1` and `d > 0`, whatever
the review costs, there is a length beyond which review saves more than it costs. -/
theorem review_pays_of_long {π d κ : ℝ} (hπ : π < 1) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → κ < (1 - π) * N * d := by
  have hc : 0 < (1 - π) * d := mul_pos (by linarith) hd
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (κ / ((1 - π) * d))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : κ < N₀ * ((1 - π) * d) := (div_lt_iff₀ hc).1 hN₀
  nlinarith [mul_le_mul_of_nonneg_right h1 hc.le]

end Imprisonment

/-! ## 4. Incapacitation and preventive detention (005.21) -/

section Incapacitation

/-- **(a) Incapacitation pays exactly when the expected harm prevented exceeds its cost**: detaining for a period
whose cost (the detainee's loss and the public cost) is `d` prevents harm `H` with chance `ρ`. -/
theorem incapacitation_pays_iff (ρ H d : ℝ) : 0 < ρ * H - d ↔ d < ρ * H := sub_pos

/-- **(a) Judged on the posterior from conduct.** With prior chance `π` of danger and an observed conduct whose
likelihood is `a` if dangerous and `c` if not (both positive), detention pays exactly when
`π a H > d (π a + (1 - π) c)`, i.e. when the posterior chance of danger times the harm exceeds the cost. -/
theorem detain_iff_posterior {π a c H d : ℝ} (hden : 0 < π * a + (1 - π) * c) :
    d < (π * a / (π * a + (1 - π) * c)) * H ↔ d * (π * a + (1 - π) * c) < π * a * H := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden]

/-- **(a) Never by kind.** Every rule that detains by kind (or by any predicate fixed in advance) misjudges each actor
in some state: it detains it when it is good or frees it when it is bad (G2; `DueProcess.provision_misjudges`). -/
theorem detention_by_kind_misjudges (k : Kind) {b : W.Being} (hb : W.actor b) :
    ∃ s, (W.kind b = k ∧ ¬ C.bad s b) ∨ (¬ W.kind b = k ∧ C.bad s b) :=
  DueProcess.provision_misjudges (C := C) (fun x => W.kind x = k) hb

/-- **(b) The distance requirement (every chooser).** Preventive detention `lP` that adds a burden `e s b ≥ 0`
(punitive conditions) to the restraint of `lD`, preventing the same harm (the same conduct) and paying the same
receipts, is not justified wherever the burden is positive for someone: preventive detention is restraint only, in
conditions distinct from punishment (the BVerfG's Abstandsgebot as the derived form). -/
theorem distance_requirement (L : Ledger C) {lD lP : C.Law} (hl : lD ∈ C.feasible) {e : C.State → W.Being → ℝ}
    (h : Excess L lD lP e) (hpos : ∃ s b, 0 < e s b) : ¬ C.Justified lP :=
  h.not_justified hl hpos

/-- **(c) For AIs, restriction of capabilities before suspension or deletion (every chooser).** A restriction `lR`
that prevents the same harm as a suspension or deletion `lS` (the same conduct) at a smaller burden `e ≥ 0` is
superior to it wherever the difference is positive somewhere. -/
theorem restriction_superior (L : Ledger C) {lR lS : C.Law} {e : C.State → W.Being → ℝ} (h : Excess L lR lS e)
    (hpos : ∃ s b, 0 < e s b) : C.Superior lR lS :=
  h.superior hpos

end Incapacitation

/-! ## 5. Irreversible sanctions (005.22) -/

section Irreversible

/-- **The wrongly convicted lose no more under a reversible sanction.** A reversible sanction of weight `D` (a term)
ends on exoneration, after a part `x ∈ [0, D]` has been served, and that part is compensated in the fraction
`κ ≥ 0` (at most 1 in the code): the wrongly convicted being loses `(1 - κ) x ≤ D`, while an irreversible sanction of the same weight
(death, corporal punishment, deletion) takes `D` and cannot be undone. -/
theorem reversible_le {κ x D : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxD : x ≤ D) : (1 - κ) * x ≤ D := by
  nlinarith

/-- **Strictly less, when the error is remedied in part**: if some compensation is paid for a positive part served
(`0 < κ`, `0 < x`), or the being is released before the whole weight is served (`x < D`). -/
theorem reversible_lt {κ x D : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxD : x ≤ D)
    (h : (0 < κ ∧ 0 < x) ∨ x < D) : (1 - κ) * x < D := by
  rcases h with ⟨h1, h2⟩ | h1
  · nlinarith
  · nlinarith

/-- **Premise of the comparison of a reversible and an irreversible sanction** (a reading through the ledger). The
reversible law `lR` and the irreversible law `lI` deter alike (the same conduct: a reversible sanction of equal
deterrence exists) and pay the same receipts. A being wrongly convicted in a state (`wrong`) bears `D b` under `lI`
and `(1 - κ) · served s b` under `lR` (released on exoneration after serving `served s b ∈ [0, D b]`, compensated in
the fraction `κ ∈ [0, 1]`); every other being bears the same under both (the guilty serve the whole weight). Wrongful
convictions occur because no rule fixed in advance convicts exactly the bad (`DueProcess.provision_misjudges`). -/
structure ErrorSanction (L : Ledger C) (lR lI : C.Law) where
  wrong : C.State → W.Being → Prop
  D : W.Being → ℝ
  served : C.State → W.Being → ℝ
  κ : ℝ
  same_conduct : C.act lR = C.act lI
  same_receipt : ∀ s b, L.receipt lR s b = L.receipt lI s b
  irr_wrong : ∀ s b, wrong s b → L.burden lI s b = D b
  rev_wrong : ∀ s b, wrong s b → L.burden lR s b = (1 - κ) * served s b
  rest : ∀ s b, ¬ wrong s b → L.burden lR s b = L.burden lI s b
  served_nonneg : ∀ s b, 0 ≤ served s b
  served_le : ∀ s b, served s b ≤ D b
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1

namespace ErrorSanction

variable {L : Ledger C} {lR lI : C.Law} (E : ErrorSanction L lR lI)

include E in
/-- Under the reversible sanction no being bears more, in any state. -/
theorem burden_le (s : C.State) (b : W.Being) : L.burden lR s b ≤ L.burden lI s b := by
  by_cases hw : E.wrong s b
  · rw [E.rev_wrong s b hw, E.irr_wrong s b hw]
    exact reversible_le E.κ_nonneg (E.served_nonneg s b) (E.served_le s b)
  · rw [E.rest s b hw]

/-- **(005.22) A reversible sanction of equal deterrence is superior to an irreversible one (every chooser weakly,
the utilitarian strictly)** wherever some wrongly convicted being, in some state, is compensated for a positive part
served or released before the whole weight is served. -/
theorem superior (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) :
    C.Superior lR lI := by
  obtain ⟨s, b, hw, h⟩ := herr
  refine L.superior_of_same_conduct E.same_conduct E.burden_le (fun s b => (E.same_receipt s b).ge)
    ⟨s, b, Or.inl ?_⟩
  rw [E.rev_wrong s b hw, E.irr_wrong s b hw]
  exact reversible_lt E.κ_nonneg (E.served_nonneg s b) (E.served_le s b) h

/-- **(005.22) The irreversible sanction is not justified (every chooser)** where the reversible one is feasible: the
death penalty, corporal punishment, and the deletion of a copy (the last copy above all) as punishment. -/
theorem irreversible_not_justified (hR : lR ∈ C.feasible)
    (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) : ¬ C.Justified lI :=
  fun hj => hj.2 lR hR (E.superior herr)

end ErrorSanction

/-- **Deleting a copy: the weight 1/k, the last copy as a death** (deleting a copy weighs `1/k`;
Lex.Lineages). A being `b` that is not an animal has an individual's chance over its number of copies, and an
individual's chance when it is the last copy. The rejection of irreversible sanctions (`ErrorSanction.superior`) is a
Pareto argument and holds at every positive weight: the dilution lightens a copy's deletion behind the veil but never
makes it justified where a reversible sanction (suspension, restriction) deters as much. -/
theorem deletion_weight {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    C.chance b = C.chance h / copies b ∧ (copies b = 1 → C.chance b = C.chance h) :=
  ⟨Contract.copy_chance hb hh, Lineages.deletion_last hb hh⟩

end Irreversible

/-! ## 6. Repeat offenders, records and expungement (005.23) -/

section Repeat

/-- **(a) A schedule that does not rise leaves every revealed offender undeterred.** An offender who offended under the
first sanction `s1` (convicted with chance `p ≥ 0`) gains more than `p s1` (premise I); a repeat sanction `s2 ≤ s1`
does not deter it, if its gain is unchanged. -/
theorem flat_reoffends {p s1 s2 g : ℝ} (hp : 0 ≤ p) (h1 : p * s1 < g) (h2 : s2 ≤ s1) : p * s2 < g :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hp) h1

/-- **(a) Escalation deters the repeat**: the repeat sanction `s2` deters the gain `g` exactly when `g / p ≤ s2`. -/
theorem escalation_deters_iff {p s2 g : ℝ} (hp : 0 < p) : g ≤ p * s2 ↔ g / p ≤ s2 := by
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- **(a) Escalation also raises the cost of the first offence** (Polinsky and Shavell 1998): an offender who will
offend again faces, for a first offence, its sanction `p s1` and, through the record, the step `p (s2 - s1)` on the
next conviction; at no cost to those it deters. -/
theorem escalation_first {p s1 s2 : ℝ} (hp : 0 ≤ p) (h : s1 ≤ s2) : p * s1 ≤ p * s1 + p * (p * (s2 - s1)) := by
  have : 0 ≤ p * (p * (s2 - s1)) := mul_nonneg hp (mul_nonneg hp (by linarith))
  linarith

/-- **(b) Expungement adds the stigma it saves to the margin for staying lawful.** An ex-offender values a lawful life at
`V` less the stigma of its record, `X` with a permanent record or `Xe ≤ X` with expungement after a lawful period; if
it offends again (gain `g`, expected sanction `p s`) it bears the stigma `X` either way (the clock restarts). The margin
for staying lawful is `p s - g` without expungement and `p s - g + (X - Xe)` with it. -/
theorem expungement_margin (V X Xe g p s : ℝ) :
    (V - Xe) - (V - X + g - p * s) = (p * s - g) + (X - Xe) := by
  ring

/-- **(b) Expungement deters more**: where it saves stigma (`Xe < X`), some ex-offender who would offend again with a
permanent record stays lawful with expungement. -/
theorem expungement_deters_more {X Xe p s : ℝ} (h : Xe < X) :
    ∃ g, (p * s - g) < 0 ∧ 0 ≤ (p * s - g) + (X - Xe) :=
  ⟨p * s + (X - Xe), by linarith, by linarith⟩

end Repeat

/-! ## 7. Self-reporting, leniency, cooperation (005.24) -/

section SelfReport

/-- **Self-reporting leaves deterrence unchanged** (Kaplow and Shavell 1994): with the self-report sanction `r` equal to
the expected sanction `p S`, an offender planning to report is deterred exactly when it would be without the option. -/
theorem selfReport_deters_iff {p S r g : ℝ} (hr : r = p * S) : g ≤ r ↔ g ≤ p * S := by
  rw [hr]

/-- **Self-reporting removes the risk** (every concave welfare `u`): the sure sanction `p S` takes no more than the
lottery of `S` with chance `p` (Jensen). -/
theorem selfReport_risk {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {p w S : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * u (w - S) + (1 - p) * u w ≤ u (w - p * S) := by
  have h := hu.2 (Set.mem_univ (w - S)) (Set.mem_univ w) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at h
  rwa [show p * (w - S) + (1 - p) * w = w - p * S by ring] at h

/-- **Self-reporting behind the veil (every chooser weakly, the utilitarian strictly).** Under `lS` the offender `o`
bears, in every state, its expected welfare under `lN` (the self-report sanction equals the expected sanction:
deterrence unchanged), and every other being is no worse off in any state (the same conduct; enforcement spared), some
strictly. Then `lS` is superior: by Jensen every concave chooser values the offender's sure position at least as its
lottery. This is the core's certainty equivalent (`Contract.superior_of_certain`). -/
theorem selfReport_superior {lN lS : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare lS s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / Contract.mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lS s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lS s b) : C.Superior lS lN :=
  Contract.superior_of_certain ho hrest hgain

/-- **Leniency makes reporting dominant** (Motta and Polo 2003; Spagnolo 2004). Two partners in a joint offence (a
cartel, a bribe) each choose to report or stay silent. Silence by both costs each the expected sanction `p S`; the
first to report while the other is silent bears `rL`, the other `S`; if both report each bears `rB`. With `rL ≤ p S`
and `rB ≤ S`, reporting is at least as good whatever the partner does. -/
theorem leniency_dominant {p S rL rB : ℝ} (hL : rL ≤ p * S) (hB : rB ≤ S) : -(p * S) ≤ -rL ∧ -S ≤ -rB :=
  ⟨by linarith, by linarith⟩

/-- **A dilemma for the offenders**: if both reporting costs each more than both staying silent (`p S < rB`), both are
worse off than under silence, yet each reports. -/
theorem leniency_dilemma {p S rB : ℝ} (h : p * S < rB) : -rB < -(p * S) := by linarith

/-- **Leniency deters more**: once reporting is dominant, the joint offence costs each partner `rB` for certain, so
every gain deterred without leniency (`g ≤ p S`) is deterred with it when `p S ≤ rB`. -/
theorem leniency_deters_more {p S rB g : ℝ} (h : p * S ≤ rB) (hg : g ≤ p * S) : g ≤ rB := hg.trans h

/-- **And strictly more**: when `p S < rB`, some gain is deterred with leniency and not without. -/
theorem leniency_strict {p S rB : ℝ} (h : p * S < rB) : ∃ g, p * S < g ∧ g ≤ rB := ⟨rB, h, le_rfl⟩

/-- **A cooperation discount is truthful only up to the expected perjury sanction** (003.42): a discount `d` for
testimony does not pay a false witness exactly when it is at most the chance `q` of detecting perjury times its
sanction `P`. -/
theorem discount_truthful_iff {d q P : ℝ} : d ≤ q * P ↔ ¬ q * P < d := not_lt.symm

end SelfReport

/-! ## 8. Probability and severity; public and private enforcement (005.25) -/

section Enforcement

/-- **(a) Becker (1968).** With costless fines and risk-neutral offenders, any probability `p` and fine `S` below the
largest fine `Smax` can be replaced by a strictly lower probability with the largest fine and the same expected
sanction: enforcement that costs more with `p` costs strictly less. -/
theorem becker_cheaper {p S Smax : ℝ} (hp : 0 < p) (hS : 0 < S) (hSm : S < Smax) :
    ∃ p', 0 < p' ∧ p' < p ∧ p' * Smax = p * S := by
  have hM : 0 < Smax := hS.trans hSm
  refine ⟨p * S / Smax, div_pos (mul_pos hp hS) hM, ?_, div_mul_cancel₀ _ hM.ne'⟩
  rw [div_lt_iff₀ hM]
  nlinarith

/-- **(b) A bound on the sanction fixes the least probability.** With the sanction bounded by `Sb > 0` (the offender's
wealth, R4; marginal deterrence, Const. Art. 13; no irreversible sanctions, section 5), deterring the gain `g` needs
`p ≥ g / Sb`. -/
theorem prob_needed_iff {p g Sb : ℝ} (hSb : 0 < Sb) : g ≤ p * Sb ↔ g / Sb ≤ p := by
  rw [div_le_iff₀ hSb]

/-- **(b) The tighter the bound, the higher the least probability.** -/
theorem least_prob_anti {g Sb Sb' : ℝ} (hg : 0 ≤ g) (hSb : 0 < Sb) (h : Sb ≤ Sb') : g / Sb' ≤ g / Sb :=
  div_le_div_of_nonneg_left hg hSb h

/-- **The secant of a concave function grows to the left.** For concave `φ`, `0 < S ≤ S'`:
`(φ w - φ (w - S)) S' ≤ (φ w - φ (w - S')) S`: the loss per unit of a larger cut is larger. -/
theorem secant_loss {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w S S' : ℝ} (hS : 0 < S) (hSS : S ≤ S') :
    (φ w - φ (w - S)) * S' ≤ (φ w - φ (w - S')) * S := by
  have hS' : 0 < S' := lt_of_lt_of_le hS hSS
  have hk : S / S' * S' = S := div_mul_cancel₀ S hS'.ne'
  have hl0 : 0 ≤ S / S' := (div_pos hS hS').le
  have hl1 : 0 ≤ 1 - S / S' := sub_nonneg.2 ((div_le_one hS').2 hSS)
  have hc := hφ.2 (Set.mem_univ (w - S')) (Set.mem_univ w) hl0 hl1 (by ring)
  simp only [smul_eq_mul] at hc
  have e : S / S' * (w - S') + (1 - S / S') * w = w - S := by linear_combination (-1 : ℝ) * hk
  rw [e] at hc
  have key : φ w - φ (w - S) ≤ S / S' * (φ w - φ (w - S')) := by linarith
  calc (φ w - φ (w - S)) * S' ≤ S / S' * (φ w - φ (w - S')) * S' := mul_le_mul_of_nonneg_right key hS'.le
    _ = (φ w - φ (w - S')) * S := by rw [mul_comm (S / S'), mul_assoc, hk]

/-- **(b) At equal expected sanction, severity costs every concave chooser more** on the account of those who bear it
(the wrongly convicted, the impulsive). A sanction `S` with chance `q` and a sanction `S' ≥ S` with chance `q'`, with
the same expected sanction (`q S = q' S'`): the expected loss in `φ` is no larger under the milder, likelier sanction.
Read for an offender with concave welfare `u`, the same inequality says the severe sanction deters it more. -/
theorem severity_costs_more {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w S S' q q' : ℝ} (hS : 0 < S)
    (hSS : S ≤ S') (hq' : 0 ≤ q') (heq : q * S = q' * S') :
    (φ w - φ (w - S)) * q ≤ (φ w - φ (w - S')) * q' := by
  have h := secant_loss hφ (w := w) hS hSS
  have h2 := mul_le_mul_of_nonneg_right h hq'
  have e1 : (φ w - φ (w - S)) * q * S = (φ w - φ (w - S)) * S' * q' := by
    rw [mul_assoc, heq]
    ring
  have h3 : (φ w - φ (w - S)) * q * S ≤ (φ w - φ (w - S')) * q' * S := by
    rw [e1]
    linarith
  exact le_of_mul_le_mul_right h3 hS

/-- **(c) A bribe window opens whenever the enforcer's reward is below the sanction** (Becker and Stigler 1974): a bribe
`b` that leaves both the offender (who would bear `F`) and the enforcer (who would earn `R`) better off exists exactly
when `R < F`. -/
theorem bribe_window_iff {R F : ℝ} : (∃ b, R < b ∧ b < F) ↔ R < F :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun h => ⟨(R + F) / 2, by linarith, by linarith⟩⟩

/-- **(c) A bounty equal to the fine closes the window** (Becker and Stigler's proposal). -/
theorem bounty_closes_window (F : ℝ) : ¬ ∃ b, F < b ∧ b < F := fun ⟨_, h1, h2⟩ => lt_asymm h1 h2

/-- **(c) A bounty makes private enforcement pursue cases of negative social value** (Landes and Posner 1975). A private
enforcer paid the bounty `B` per conviction, convicting with chance `π`, pursues every case whose cost `c` is at most
`B π`; the case is worth `δ - c` to society, `δ` its deterrence value. Some pursued case is of negative social value
exactly when `δ < B π`. -/
theorem private_overenforces_iff {δ B π : ℝ} : (∃ c, c ≤ B * π ∧ δ < c) ↔ δ < B * π :=
  ⟨fun ⟨_, h1, h2⟩ => h2.trans_le h1, fun h => ⟨B * π, le_rfl, h⟩⟩

/-- **(c) A bounty adds to the gain from a false accusation.** A bad enforcer (G) who gains `m` from harming an innocent
and risks the liability `L` with chance `q` accuses falsely when `q L < m`; with a bounty `B` collected with chance
`ε` on a false conviction it does so whenever `q L < m + ε B`: in every case it would without the bounty, and more. -/
theorem bounty_adds_incentive {q L m ε B : ℝ} (hεB : 0 ≤ ε * B) (h : q * L < m) : q * L < m + ε * B := by linarith

end Enforcement

/-! ## 9. The code's choices: restitution and the victims' fund -/

section Restitution

/-- **The victim's share of a fine** (restitution, the adopted split): up to half the harm. -/
noncomputable def toVictim (F h : ℝ) : ℝ := min F (h / 2)

/-- **The victims' fund's share**: the rest of the fine (all of it for an offence without an identifiable victim). -/
noncomputable def toFund (F h : ℝ) : ℝ := F - toVictim F h

/-- The two shares make up the fine. -/
theorem split_sum (F h : ℝ) : toVictim F h + toFund F h = F := by
  unfold toFund
  ring

/-- The fund's share is never negative. -/
theorem toFund_nonneg (F h : ℝ) : 0 ≤ toFund F h := by
  unfold toFund toVictim
  linarith [min_le_left F (h / 2)]

/-- The victim never receives more than half the harm from the fine. -/
theorem toVictim_le_half (F h : ℝ) : toVictim F h ≤ h / 2 := min_le_right _ _

/-- **A fine without an identifiable victim goes wholly to the fund** (harm to an identified victim `0`). -/
theorem victimless {F : ℝ} (hF : 0 ≤ F) : toVictim F 0 = 0 ∧ toFund F 0 = F := by
  have : toVictim F 0 = 0 := by
    unfold toVictim
    rw [zero_div]
    exact min_eq_right hF
  refine ⟨this, ?_⟩
  unfold toFund
  rw [this, sub_zero]

/-- **Why half the harm**: at a fine of half the harm the offender (`-h/2`) and the victim (`-h + h/2`) end equally
well off (before insurance); a larger fine to the victim would leave the offender worse off than the victim. -/
theorem equal_at_half (h : ℝ) : -(h / 2) = -h + h / 2 := by ring

/-- **The fund makes the victim whole, whatever the split**: the victim loses `h`, receives its share of the fine, and
the fund pays the rest of its loss. -/
theorem victim_whole (F h : ℝ) : -h + toVictim F h + (h - toVictim F h) = 0 := by ring

/-- **The fund's net position is `F - h`, whatever the split**: it receives the rest of the fine and pays the rest of
the victim's loss. No being's welfare depends on the split: the split is an accounting rule (adopted), not a
derived one. -/
theorem fund_net (F h : ℝ) : toFund F h - (h - toVictim F h) = F - h := by
  unfold toFund
  ring

/-! ### The split inside the contract (the core's victims' fund `Fund`)

`Lex.Criminal` and the models below keep the fund outside the contract. With the core's premise
structure `Fund` the fund's flows are booked inside it: what the fund pays a victim and what it levies on taxpayers are
part of their welfare. The adopted split then changes no being's welfare and no verdict of the veil. -/

/-- **The victim is made whole inside the contract, whatever the split**: a victim that loses `h`,
receives its share `toVictim F h` of the fine directly (in its base) and the rest of its loss from the fund, and pays
no levy, ends at what it had without the offence. -/
theorem fund_victim_whole (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {w F h : ℝ}
    (hbase : K.base l s v = w - h + toVictim F h) (hpay : K.payout l s v = h - toVictim F h)
    (hlevy : K.levy l s v = 0) : C.welfare l s v = w :=
  K.victim_whole hbase hpay hlevy

/-- **The taxpayers' levy is the harm less the fine, whatever the split** (inside the contract): with one
victim, the fund's share `toFund F h` of the fine paid in and the rest of the victim's loss paid out, the levy on the
taxpayers is `h - F`, the fund's net position (`fund_net`) borne by general revenue. -/
theorem fund_levy (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {F h : ℝ} (hvic : K.victims = {v})
    (hpay : K.payout l s v = h - toVictim F h) (hfines : K.fromFines l s = toFund F h) :
    ∑ b ∈ K.payers, K.levy l s b = h - F :=
  K.levy_eq_of_split hvic hpay hfines

/-- **The split is an accounting rule, inside the veil** (every chooser). Two feasible laws that differ
only in how fines are split between the victim and the fund, with the fund making the victim whole under both and the
same levy on each taxpayer, give every being the same welfare (`Fund.welfare_eq_of_split`); so one is justified
exactly when the other is. This removes the caveat of keeping the fund outside the contract: counting the fund's receipts as gains to
taxpayers changes nothing the veil decides about the split. -/
theorem split_justified_iff (K : Fund C) {l l' : C.Law} {v : W.Being} (hf : l ∈ C.feasible)
    (hf' : l' ∈ C.feasible) (hbase : ∀ s b, b ≠ v → K.base l s b = K.base l' s b)
    (hpay : ∀ s b, b ≠ v → K.payout l s b = K.payout l' s b) (hlevy : ∀ s b, K.levy l s b = K.levy l' s b)
    (hv : ∀ s, C.welfare l s v = C.welfare l' s v) : C.Justified l ↔ C.Justified l' := by
  have h := K.welfare_eq_of_split hbase hpay hlevy hv
  exact ⟨fun hj => Contract.justified_congr hj hf' fun s b => (h s b).symm,
    fun hj => Contract.justified_congr hj hf fun s b => h s b⟩

end Restitution

/-! ## M. Models: three persons, one bad actor per state (G3)

Every model is a `Contract` over three persons whose kinds are a parameter (`kd`, no animals), built with
Lex.CriminalGeneral's `mk3` (Lex.Criminal's `mk`): every axiom of `Lex.Axioms` holds, and bad actors are a minority
(G3, `mk3_badMinority`). Each welfare table is what the clean model named in its docstring gives; payoffs are flat in
the contract, so I1 holds for any conduct. -/

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### Day-fines -/

/-- What the conduct brings in the day-fine models: the impulsive offence harms the victim (person 1) by `h`. -/
noncomputable def outDF (h : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3 → Unit) (b : Fin 3) : ℝ := if b = 1 then -h else 0

/-- The burden in the day-fine models: the convicted poor offender (person 0) bears 1 under the day-fine (`true`), 2
under the flat fine (`false`), which takes more from the poor. -/
noncomputable def burdenDF (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then 1 else 2) else 0

/-- Receipts in model DF0: the harm is 2, and the victim receives its share, half the harm (1), under both laws; the
rest of the flat fine goes to the victims' fund. -/
noncomputable def receiptDF0 (_ : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 1 then 1 else 0

/-- Receipts in model DF1: the harm is 4, and the victim receives the whole fine, 1 or 2 (at most half the harm). -/
noncomputable def receiptDF1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 1 then (if l then 1 else 2) else 0

/-- Welfare in model DF0: `(-1, -1, 0)` under the day-fine, `(-2, -1, 0)` under the flat fine. -/
noncomputable def wDF0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  outDF 2 s (fun _ => ()) b - burdenDF l s b + receiptDF0 l s b

/-- Welfare in model DF1: `(-1, -3, 0)` under the day-fine, `(-2, -2, 0)` under the flat fine. -/
noncomputable def wDF1 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  outDF 4 s (fun _ => ()) b - burdenDF l s b + receiptDF1 l s b

/-- The contract of model DF0. -/
noncomputable abbrev cDF0 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wDF0 (fun _ _ _ => ()) (fun _ _ => True)

/-- The contract of model DF1. -/
noncomputable abbrev cDF1 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wDF1 (fun _ _ _ => ()) (fun _ _ => True)

/-- The ledger of model DF0. -/
noncomputable def ledgerDF0 : Ledger (cDF0 (kd := kd) (hna := hna)) where
  out := outDF 2
  burden := burdenDF
  receipt := receiptDF0
  welfare_eq _ _ _ := rfl

/-- The ledger of model DF1. -/
noncomputable def ledgerDF1 : Ledger (cDF1 (kd := kd) (hna := hna)) where
  out := outDF 4
  burden := burdenDF
  receipt := receiptDF1
  welfare_eq _ _ _ := rfl

/-- The day-fine reading of model DF0: person 0 is convicted, the deterring loss is 1, the flat fine takes 2 from it. -/
noncomputable def dayDF0 : DayFines (ledgerDF0 (kd := kd) (hna := hna)) true false where
  conv _ b := b = 0
  k := 1
  flat _ := 2
  same_conduct := rfl
  day_conv s b hb := by
    show burdenDF true s b = 1
    simp [burdenDF, hb]
  flat_conv s b hb := by
    show burdenDF false s b = 2
    simp [burdenDF, hb]
  not_conv s b hb := by
    show burdenDF true s b = burdenDF false s b
    simp [burdenDF, hb]
  deters_all _ := by norm_num

/-- The day-fine reading of model DF1 (the same burdens). -/
noncomputable def dayDF1 : DayFines (ledgerDF1 (kd := kd) (hna := hna)) true false where
  conv _ b := b = 0
  k := 1
  flat _ := 2
  same_conduct := rfl
  day_conv s b hb := by
    show burdenDF true s b = 1
    simp [burdenDF, hb]
  flat_conv s b hb := by
    show burdenDF false s b = 2
    simp [burdenDF, hb]
  not_conv s b hb := by
    show burdenDF true s b = burdenDF false s b
    simp [burdenDF, hb]
  deters_all _ := by norm_num

/-- **The day-fine premise is consistent, with G3 (model DF0).** Whatever the kinds of the three persons: the same
conduct, the same receipts, the flat fine takes more from the convicted poor offender; the day-fine law is justified and
the flat-fine law is not. -/
theorem dayFines_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lD lF : C.Law) (D : DayFines L lD lF),
      BadMinority C ∧ (∀ s b, L.receipt lD s b = L.receipt lF s b) ∧ (∃ s b, D.conv s b ∧ D.k < D.flat b) ∧
        C.Justified lD ∧ ¬ C.Justified lF := by
  have hr : ∀ s b, (ledgerDF0 (kd := kd) (hna := hna)).receipt true s b =
      (ledgerDF0 (kd := kd) (hna := hna)).receipt false s b := fun _ _ => rfl
  have hs : ∃ s b, (dayDF0 (kd := kd) (hna := hna)).conv s b ∧
      (dayDF0 (kd := kd) (hna := hna)).k < (dayDF0 (kd := kd) (hna := hna)).flat b :=
    ⟨((0 : Fin 3), ()), 0, rfl, by norm_num [dayDF0]⟩
  exact ⟨cDF0, ledgerDF0, true, false, dayDF0, mk3_badMinority _ _ _, hr, hs,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (dayDF0.superior hr hs)),
    dayDF0.flat_not_justified hr (Set.mem_univ _) hs⟩

/-- **The clause "the same receipts" is needed (model DF1).** Every other clause of the day-fine premise holds, G3
holds, the flat fine takes more from the convicted poor offender, and yet the flat fine is justified: it pays the
victim (the worse off) more, up to half the harm (4 / 2 = 2), and the chooser `min (·, -2)` strictly prefers it. This
is why the day-fine is a floor, raised toward half the harm for restitution as far as the offender can pay (R4(6)):
with the victim's share reached under both laws, the receipts are the same, and the rest of a larger fine goes to the
victims' fund. -/
theorem dayFines_receipt_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lD lF : C.Law) (D : DayFines L lD lF),
      BadMinority C ∧ (∃ s b, D.conv s b ∧ D.k < D.flat b) ∧ C.Justified lF := by
  refine ⟨cDF1, ledgerDF1, true, false, dayDF1, mk3_badMinority _ _ _,
    ⟨((0 : Fin 3), ()), 0, rfl, by norm_num [dayDF1]⟩, ?_⟩
  refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2))
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  norm_num [wDF1, outDF, burdenDF, receiptDF1]

/-! ### Irreversible sanctions -/

/-- The burden in model IR0: the guilty bad actor (person 0) bears 1 under both laws; person 2, wrongly convicted,
bears 1 under the irreversible sanction (`false`) and `1/2` under the reversible one (`true`: released after serving
1, compensated in half). -/
noncomputable def burdenIR (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 1 then 0 else if b = 2 ∧ l = true then 1 / 2 else 1

/-- Welfare in model IR0: minus the burden. -/
noncomputable def wIR (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := 0 - burdenIR l s b + 0

/-- The contract of model IR0. -/
noncomputable abbrev cIR : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wIR (fun _ _ _ => ()) (fun _ _ => True)

/-- The ledger of model IR0. -/
noncomputable def ledgerIR : Ledger (cIR (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden := burdenIR
  receipt _ _ _ := 0
  welfare_eq _ _ _ := rfl

/-- The reading of model IR0 as a comparison of a reversible and an irreversible sanction. -/
noncomputable def errIR : ErrorSanction (ledgerIR (kd := kd) (hna := hna)) true false where
  wrong _ b := b = 2
  D _ := 1
  served _ _ := 1
  κ := 1 / 2
  same_conduct := rfl
  same_receipt _ _ := rfl
  irr_wrong s b hb := by
    show burdenIR false s b = 1
    simp [burdenIR, hb]
  rev_wrong s b hb := by
    show burdenIR true s b = (1 - 1 / 2) * 1
    rw [hb]
    norm_num [burdenIR]
  rest s b hb := by
    show burdenIR true s b = burdenIR false s b
    simp [burdenIR, hb]
  served_nonneg _ _ := zero_le_one
  served_le _ _ := le_rfl
  κ_nonneg := by norm_num
  κ_le := by norm_num

/-- **The comparison of sanctions under error is consistent, with G3 (model IR0).** Whatever the kinds of the three
persons: the reversible sanction deters alike, a wrongly convicted person is released and compensated in half; the
reversible sanction is justified and the irreversible one is not. -/
theorem irreversible_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lR lI : C.Law) (E : ErrorSanction L lR lI),
      BadMinority C ∧ (∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) ∧
        C.Justified lR ∧ ¬ C.Justified lI := by
  have herr : ∃ s b, (errIR (kd := kd) (hna := hna)).wrong s b ∧
      ((0 < (errIR (kd := kd) (hna := hna)).κ ∧ 0 < (errIR (kd := kd) (hna := hna)).served s b) ∨
        (errIR (kd := kd) (hna := hna)).served s b < (errIR (kd := kd) (hna := hna)).D b) :=
    ⟨((0 : Fin 3), ()), 2, rfl, Or.inl ⟨by norm_num [errIR], by norm_num [errIR]⟩⟩
  exact ⟨cIR, ledgerIR, true, false, errIR, mk3_badMinority _ _ _, herr,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (errIR.superior herr)),
    errIR.irreversible_not_justified (Set.mem_univ _) herr⟩

/-- Welfare in model IR1: under the irreversible sanction (`false`) the bad actor is deterred and person 2, wrongly
convicted, loses 1: `(0, 0, -1)`; under the reversible one (`true`), which does not deter, the bad actor offends and
serves 1, the victim (person 1) loses 10, and person 2 loses `1/2`: `(-1, -10, -1/2)`. -/
noncomputable def wIR1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-1, -10, -1 / 2] else ![0, 0, -1]

/-- Conduct in model IR1: person 0 offends under the reversible sanction only. -/
def actIR1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : Bool := decide (b = 0 ∧ l = true)

/-- **The clause "equal deterrence" is needed (model IR1).** With G3, the wrongly convicted being is better off under
the reversible sanction in every state, but the reversible sanction deters less (the conduct differs), and the
irreversible sanction is justified: the utilitarian strictly prefers it. So the rejection of irreversible sanctions
rests on a reversible sanction of equal deterrence existing; the code takes it to exist (the reversible alternative always exists, as the module header's choices say). -/
theorem equal_deterrence_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lR lI : C.Law), BadMinority C ∧
      (∀ s, C.welfare lI s 2 < C.welfare lR s 2) ∧ C.act lR ≠ C.act lI ∧ C.Justified lI := by
  refine ⟨mk3 (kd := kd) (hna := hna) Unit Bool Bool wIR1 actIR1 (fun _ _ => True), true, false,
    mk3_badMinority _ _ _, fun s => ?_, fun h => ?_, ?_⟩
  · show wIR1 false s 2 < wIR1 true s 2
    norm_num [wIR1]
  · have := congrFun (congrFun h ((0 : Fin 3), ())) 0
    simp [actIR1] at this
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wIR1]

/-! ### Prison conditions: the veil admits both, step 0 keeps the humane regime -/

/-- Release times in model HC0: the guilty bad actor (person 0) serves the whole term (2), person 1 is not convicted,
person 2 is wrongly convicted and released on exoneration at time 1. -/
noncomputable def relHC : Fin 3 → ℝ := ![2, 0, 1]

/-- The burden in model HC0: the humane regime (`true`) takes 1 per unit of time for the term 2, the harsh regime
(`false`) 2 per unit for the term 1 (the same total loss, so the same deterrence). -/
noncomputable def burdenHC (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then 1 * min (relHC b) 2 else 2 * min (relHC b) 1

/-- Welfare in model HC0: minus the burden: `(-2, 0, -1)` humane, `(-2, 0, -2)` harsh. -/
noncomputable def wHC0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := 0 - burdenHC l s b + 0

/-- The contract of model HC0. -/
noncomputable abbrev cHC0 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wHC0 (fun _ _ _ => ()) (fun _ _ => True)

/-- The ledger of model HC0. -/
noncomputable def ledgerHC0 : Ledger (cHC0 (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden := burdenHC
  receipt _ _ _ := 0
  welfare_eq _ _ _ := rfl

/-- **The premises of `humane_superior` are consistent, with G3 (model HC0).** Whatever the kinds of the three
persons: the same total loss (`1 · 2 = 2 · 1`), the same conduct and receipts, no extra cost to others, and a wrongly
convicted person released at time 1, before the humane term ends; the humane regime is justified and the harsh one is
not. -/
theorem humane_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lM lH : C.Law), BadMinority C ∧
      C.act lM = C.act lH ∧ (∀ s b, L.receipt lM s b = L.receipt lH s b) ∧
      C.Superior lM lH ∧ C.Justified lM ∧ ¬ C.Justified lH := by
  have hsup : (cHC0 (kd := kd) (hna := hna)).Superior true false := by
    refine humane_superior ledgerHC0 rfl (fun _ _ => rfl) (h := 2) (v := 1) (by norm_num) (by norm_num)
      (tH := fun _ => 1) (tM := fun _ => 2) (fun _ => by norm_num) (rel := fun _ b => relHC b)
      (fun _ b => ?_) (fun _ _ => rfl) (fun _ _ => rfl) ⟨((0 : Fin 3), ()), 2, ?_, ?_⟩
    · fin_cases b <;> norm_num [relHC]
    · norm_num [relHC]
    · norm_num [relHC]
  exact ⟨cHC0, ledgerHC0, true, false, mk3_badMinority _ _ _, rfl, fun _ _ => rfl, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- Welfare in model HC1. The humane regime (`true`) takes `1/2` from the prisoner (person 0: it loses its liberty
for longer, and is released on exoneration) and costs the taxpayer (person 1) `7/4` for the longer term:
`(-1/2, -7/4, 0)`. The harsh regime (`false`) takes 2 from the prisoner and costs nothing more: `(-2, 0, 0)`. -/
noncomputable def wHC (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-1 / 2, -7 / 4, 0] else ![-2, 0, 0]

/-- **Harsh conditions: the veil admits them, step 0 of the cascade does not (model HC1).** Whatever the kinds of the
three persons, with G3: where the humane regime costs others more, both regimes are justified (the utilitarian strictly
prefers the harsh one, the chooser `min (·, -1)` the humane one); the harsh regime fails protection from suffering ex
ante (`harsh_not_protectsExAnte`), the humane one meets it, so step 0 (P5, unweighted by standing) keeps the humane
regime and drops the harsh one. The builder books every loss as suffering, the taxpayer's too; the verdict holds
because the harsh regime puts the prisoner through more (2 per state) than the humane regime puts anyone (7/4). -/
theorem harsh_conditions_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lM lH : C.Law), BadMinority C ∧ C.Justified lM ∧ C.Justified lH ∧
      (∀ T, C.value T id lM < C.value T id lH) ∧ Contract.ProtectsExAnte C lM ∧ ¬ Contract.ProtectsExAnte C lH ∧
        lM ∈ Contract.cascadeSuffering C ∧ lH ∉ Contract.cascadeSuffering C := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wHC (fun _ _ _ => ()) (fun _ _ => True)
  have hjM : C.Justified true := (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-1))
    (Filter.Eventually.of_forall fun T => by rw [mk3_value, mk3_value]; norm_num [wHC]))
  have hjH : C.Justified false := (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => by rw [mk3_value, mk3_value]; norm_num [wHC]))
  have hES : ∀ (l : Bool) (b : Fin 3), Contract.expSuffering C l b = 3 * max (-(wHC l ((0 : Fin 3), ()) b)) 0 := by
    intro l b
    simp [Contract.expSuffering, C, wHC]
  have hEW : ∀ (l : Bool) (b : Fin 3), C.expWelfare l b = 3 * wHC l ((0 : Fin 3), ()) b := by
    intro l b
    simp [Contract.expWelfare, C, wHC]
  have hP : Contract.ProtectsExAnte C true := by
    intro s b l' _ hlt
    cases l'
    · right; right
      refine ⟨0, ?_⟩
      rw [hES, hES]
      have hlt' : max (-(wHC false s b)) 0 < max (-(wHC true s b)) 0 := hlt
      fin_cases b
      · norm_num [wHC] at hlt'
      · norm_num [wHC]
      · norm_num [wHC] at hlt'
    · exact absurd hlt (lt_irrefl _)
  have hnP : ¬ Contract.ProtectsExAnte C false := by
    refine harsh_not_protectsExAnte (lM := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 0) ?_
      (fun h => h) ?_ ?_
    · show max (-(wHC true ((0 : Fin 3), ()) 0)) 0 < max (-(wHC false ((0 : Fin 3), ()) 0)) 0
      norm_num [wHC]
    · rw [hEW, hEW]
      norm_num [wHC]
    · intro b'
      rw [hES, hES]
      fin_cases b' <;> norm_num [wHC]
  refine ⟨C, true, false, mk3_badMinority _ _ _, hjM, hjH, fun T => ?_, hP, hnP,
    Contract.mem_cascadeSuffering hjM (Or.inl hP),
    fun h => hnP (Contract.filterOr_of_exists ⟨true, hjM, hP⟩ h)⟩
  rw [mk3_value, mk3_value]
  norm_num [wHC]

/-! ### Probability against severity: the chooser family splits -/

/-- Welfare in model PS1. States `(j, z)`: `z` says whether an error convicts person 2 under the rare severe sanction.
Under Becker's rule (`true`: low probability, high severity) person 2 loses 6 when `z` holds; under the other rule
(`false`: high probability, low severity) it loses 3 always, and the extra enforcement costs person 1 one. The expected
sanction on person 2 is the same (3). -/
noncomputable def wPS (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then ![0, 0, if s.2 then -6 else 0] else ![0, -1, -3]

/-- **Probability against severity: the chooser family splits (model PS1).** Whatever the kinds of the three persons,
with G3: both rules are justified; the utilitarian strictly prefers the rare severe sanction (cheaper enforcement,
the same expected sanction), the chooser `min (·, -3)` strictly prefers the likely mild one (no spread). Hence the mix
is a DEFAULT for the legislature, within the bounds of section 8 (b). -/
theorem severity_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law), BadMinority C ∧ C.Justified lB ∧ C.Justified lP ∧
      (∀ T, C.value T id lP < C.value T id lB) ∧
      (∀ T, C.value T (fun x => min x (-3)) lB < C.value T (fun x => min x (-3)) lP) := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wPS (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, wPS]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x (-3)) true < C.value T (fun x => min x (-3)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, wPS]
    norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)),
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-3)) (Filter.Eventually.of_forall hmin)),
    hid, hmin⟩

/-! ### Self-reporting: consistent -/

/-- Welfare in model SR0. States `(j, z)`: `z` says whether an offence not reported would be detected. Without
self-reporting (`false`) the offender (person 0) bears 2 when detected and nothing otherwise, and the investigation
costs person 1 one; with self-reporting (`true`) the offender bears the expected sanction 1 for certain and nobody is
investigated. -/
noncomputable def wSR (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then ![-1, 0, 0] else ![if s.2 then -2 else 0, -1, 0]

/-- **Self-reporting is consistent, with G3 (model SR0).** Whatever the kinds of the three persons: the offender bears
its expected sanction for certain, nobody is worse off, the investigation is spared; self-reporting is justified and
the law without it is not. -/
theorem selfReport_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lS : C.Law), BadMinority C ∧
      (∀ s, C.welfare lS s 0 = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' 0) / Contract.mass C) ∧
      C.Justified lS ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSR (fun _ _ _ => ()) (fun _ _ => True)
  have ho : ∀ s, C.welfare true s 0 = (∑ s' ∈ C.states, C.prob s' * C.welfare false s' 0) / Contract.mass C := by
    intro s
    simp [C, Contract.mass, Fintype.sum_prod_type, wSR]
    norm_num
  have hsup : C.Superior true false := by
    refine selfReport_superior ho (fun s b hb => ?_) ⟨((0 : Fin 3), true), 1, show (1 : Fin 3) ≠ 0 by decide, ?_⟩
    · show wSR false s b ≤ wSR true s b
      fin_cases b
      · exact absurd rfl hb
      · norm_num [wSR]
      · norm_num [wSR]
    · show wSR false ((0 : Fin 3), true) 1 < wSR true ((0 : Fin 3), true) 1
      norm_num [wSR]
  exact ⟨C, false, true, mk3_badMinority _ _ _, ho,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-! ### Confiscation: consistent -/

/-- Welfare in model CF0: without confiscation (`false`) the victim (person 1) has lost 2 to the offender (person 0),
whose gain is unentitled and not counted: `(0, -2, 0)`; with confiscation passed to the victim (`true`): `(0, 0, 0)`. -/
noncomputable def wCF (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 0, 0] else ![0, -2, 0]

/-- The offender's unentitled gain in model CF0: 2 without confiscation, nothing with it. -/
noncomputable def gainCF (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 0 ∧ l = false then 2 else 0

/-- **Confiscation is consistent, with G3 (model CF0).** Whatever the kinds of the three persons: the offender's gain is
a windfall (`Windfalls.ofGain`); confiscating it to the victim leaves the offender's counted welfare unchanged and makes
the victim whole; confiscation is justified and its absence is not. -/
theorem confiscation_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (F : Windfalls C) (lN lK : C.Law) (G : C.State → ℝ), BadMinority C ∧
      (∀ s, F.gets lK s 0 = F.gets lN s 0 - G s) ∧ (∀ s, F.windfall lK s 0 = F.windfall lN s 0 - G s) ∧
      C.Justified lK ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCF (fun _ _ _ => ()) (fun _ _ => True)
  let F : Windfalls C := Windfalls.ofGain C gainCF (fun l s b => by unfold gainCF; split_ifs <;> norm_num)
  have hgo : ∀ s, F.gets true s 0 = F.gets false s 0 - 2 := fun s => by
    show wCF true s 0 + gainCF true s 0 = wCF false s 0 + gainCF false s 0 - 2
    norm_num [wCF, gainCF]
  have hwo : ∀ s, F.windfall true s 0 = F.windfall false s 0 - 2 := fun s => by
    show gainCF true s 0 = gainCF false s 0 - 2
    norm_num [gainCF]
  have hsup : C.Superior true false := by
    refine confiscation_superior F (o := 0) (v := 1) (G := fun _ => 2) (fun _ => by norm_num)
      ⟨((0 : Fin 3), ()), by norm_num⟩ hgo hwo (fun s => ?_) (fun s b h0 h1 => ?_)
    · show wCF true s 1 = wCF false s 1 + 2
      norm_num [wCF]
    · show wCF true s b = wCF false s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wCF]
  exact ⟨C, F, false, true, fun _ => 2, mk3_badMinority _ _ _, hgo, hwo,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-! ### Repeat offenders: escalation beats a flat schedule -/

/-- Welfare in model RO1. States `(j, z)`: the repeat offender (person 0) acts on impulse when `z` holds and follows
its self-interest otherwise; person 1 is its victim, person 2 untouched. Under a flat schedule (`false`) the revealed
offender is not deterred (`flat_reoffends`): it offends again in every state, bears 1, and the victim loses 4:
`(-1, -4, 0)`. Under escalation (`true`) the self-interested repeat is deterred (`escalation_deters_iff`):
`(0, 0, 0)`; the impulsive one offends anyway and bears the higher sanction 3: `(-3, -4, 0)`. -/
noncomputable def wRO (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then (if s.2 then ![-3, -4, 0] else ![0, 0, 0]) else ![-1, -4, 0]

/-- **Escalation for repeat offences is superior to a flat schedule (model RO1, every chooser).** Whatever the kinds
of the three persons, with G3: the impulsive repeat offender bears more under escalation, yet every chooser weakly
prefers escalation and the utilitarian strictly (the victims spared cover the offender's extra burden, by monotonicity
alone); escalation is justified and the flat schedule is not. -/
theorem escalation_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lF : C.Law), BadMinority C ∧
      (∃ s, C.welfare lE s 0 < C.welfare lF s 0) ∧ C.Superior lE lF ∧ C.Justified lE ∧ ¬ C.Justified lF := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRO (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, wRO]
      linarith [hφ.1 (show (-4 : ℝ) ≤ -3 by norm_num), hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, wRO]
      norm_num
  refine ⟨C, true, false, mk3_badMinority _ _ _, ⟨((0 : Fin 3), true), ?_⟩, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩
  show wRO true ((0 : Fin 3), true) 0 < wRO false ((0 : Fin 3), true) 0
  norm_num [wRO]

/-! ### Public against private enforcement -/

/-- Welfare in models PE. Person 2 is the enforcer, person 1 a potential target, person 0 the taxpayer. Under private
enforcement for a bounty (`false`) a bad enforcer (G; in the states where person 2 is bad) extorts the target, who
loses 6 (the enforcer's gain is malice, not counted); otherwise nothing happens. Under public enforcement (`true`), a
salaried official with liability, the extortion does not pay (`bounty_adds_incentive`) and the taxpayer pays `c`. -/
noncomputable def wPE (c : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-c, 0, 0] else (if s.1 = 2 then ![0, -6, 0] else ![0, 0, 0])

/-- **Public enforcement is superior where the expected extortion exceeds its cost (model PE1, every chooser).**
Whatever the kinds of the three persons, with G3 (the enforcer is bad with chance 1/3): with public enforcement
costing 1 (below the expected extortion, 6 / 3 = 2), every concave chooser weakly prefers public enforcement (the
spread of the extortion costs more than the sure cost: concavity) and the utilitarian strictly; public enforcement is
justified and private enforcement for bounties is not. -/
theorem public_enforcement_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lPub lPriv : C.Law), BadMinority C ∧ C.Superior lPub lPriv ∧
      C.Justified lPub ∧ ¬ C.Justified lPriv := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPE 1) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hc := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-6 : ℝ)) (by norm_num : (0 : ℝ) ≤ 5 / 6)
        (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [show (5 / 6 : ℝ) * 0 + 1 / 6 * (-6) = -1 by norm_num] at hc
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
      linarith [hφ.1 (show (-6 : ℝ) ≤ 0 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
      norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- **The clause "the expected extortion exceeds the cost of public enforcement" is needed (model PE2).** With G3 and
public enforcement costing 3 (above the expected extortion, 2), private enforcement for bounties is justified: the
utilitarian strictly prefers it. Where bounties are used (whistleblower rewards, where the information is otherwise
unobtainable), the rule follows the comparison. -/
theorem public_enforcement_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lPub lPriv : C.Law), BadMinority C ∧ C.Justified lPriv ∧
      (∀ T, C.value T id lPub < C.value T id lPriv) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPE 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
    norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid⟩

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Excess := Contract.Excess
@[deprecated (since := "2026-12-11")] alias Excess.superior := Contract.Excess.superior
@[deprecated (since := "2026-12-11")] alias Excess.not_justified := Contract.Excess.not_justified

end Lex.Sanctions
