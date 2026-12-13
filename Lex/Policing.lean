/-
Lex.Policing: search and the warrant, thresholds of suspicion for each measure, mass surveillance and the data it
gathers, force by officials (necessity, recording, review), entrapment, interrogation without coercion, robots using
force in policing, and strikes by the police. Shared tools moved out (deprecated aliases at the end): `badCount`
to the core, the correlated-badness lemmas to Lex.Checks, `measureThr` to Lex.DueProcess, the builder with offices
`mkO` to Lex.Worlds).

Imports: Lex.Defences (it brings Lex.CriminalProcedure, Lex.PersonalRights, Lex.Evidence, Lex.Lineages, Lex.Speech,
Lex.Courts, Lex.CriminalGeneral, Lex.Criminal, Lex.DueProcess), Lex.ThreeActors, Lex.Checks and Lex.Concentration.

Articles 002.19, 003.26, 005.13, 005.16, 006.63 (the domestic part; armed conflict is Lex.WarLaw's), and Lex.Employment's
open case of police strikes. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi
at once); where a result holds for fewer choosers it says so. "Clean" means hypotheses on real numbers, no veil, under
premise I.

WHAT IS DERIVED
1. Search as a coercive act needs a judge's warrant (002.19 (a)).
   - Under Lex.Checks' premise read with common control, every justified law makes a search need two offices whose
     holders are under different control (`search_needs_concurrence`, from `Checks.justified_checkedC`).
   - The warrant as Lex.Checks' remedy: superior when worth its cost and progressive (`warrant_superior`), worth it
     exactly when `p (1 − p) H̄ > c̄` for independent holders (`warrant_worth_iff`).
   - A judge bad whenever the officer is (the same being, a copy, a holder under the police's control) prevents nothing
     (`Checks.prevented_zero_of_together`), and its warrant is never superior
     (`Checks.dependent_warrant_not_superior`): the judge must be independent.
   - Exigent circumstances: where the warrant's delay costs more than it prevents, the veil does not require it
     (`exigent_no_warrant`); the check comes after the fact (§4).
   - A warrant lapses (003.26 (c)): as evidence goes stale a search stops paying after some period and never pays again
     (`warrant_lapses`, `lapsed_stays`; clean).
2. A threshold of suspicion for each measure (002.19 (b), 003.26 (b)).
   - A measure is Lex.DueProcess' trial with the measure's cost to the target in place of the sanction (`tOf_eq`,
     `measureThr`); the utilitarian threshold is `χA c / (χV h)` (`measureThr_id`).
   - Every chooser's own threshold rises with the measure's cost to the innocent (`measureThr_mono`; strictly for strictly
     increasing choosers, `measureThr_strictMono`), and lies at or below its conviction threshold
     (`measure_le_conviction`): searches on less evidence than convictions.
   - Each chooser's best rule is its threshold (`measure_rule_best`); the floor under `Severe` (`measure_floor`), the
     ceiling under `VictimSevere` (`measure_ceiling`); no measure on the prior alone (`no_measure_on_prior`), and under G3
     wherever the measure's threshold is at least 1/2 (`no_measure_on_prior_G3`, via Lex.ThreeActors).
3. Mass surveillance and the data it gathers (002.19 (c)).
   - Clean: searching everyone nets `n (π h − c)`; it pays iff `c < π h` (`searchAll_pays_iff`), never under G3 when
     `h ≤ 2 c` (`searchAll_fails_of_G3`).
   - General axiom system: under G3 the honest use of searching everyone is negative wherever a find averts no more
     than a search costs (`honestTotal_neg_of_G3`, with `badCount`, `sum_badCount`).
   - Read as Lex.PersonalRights' exception: mass surveillance is rejected for every chooser where its honest use never
     pays and the losses are deep (`massSurveillance_rejected`, `massSurveillance_rejected_G3`), and above the abuse
     bound otherwise (`massSurveillance_above_bound`); the utilitarian's exact condition (`massSurveillance_util_iff`).
   - The data: one concentrated store is rejected where splitting, minimizing and deleting cost less than the harm they
     remove, `κ < p (D − Ds)` (`dataStore_rejected`, Lex.Concentration's (c)); data kept beyond its purpose, protecting
     nobody, is rejected (`retention_rejected`, Lex.Speech's privacy).
4. Force by officials (005.13).
   - (a) Force for arrest or defence, the least sufficient, is superior to forbidding it (`arrest_force_superior`); more
     than the least sufficient is not justified (`excess_force_not_justified`). (c) Lethal force against a being that
     is no threat to life or body (flight, property) is rejected where the deaths are deep losses
     (`lethal_force_rejected`); the reasonable official's Hand threshold (`official_reasonable_iff`).
   - (b) Recording and review (clean): an abuse is deterred iff its gain is below the expected liability
     (`abuse_deterred_iff`); recording deters more (`recording_deters_more`); without a record (`unrecorded_undeters`)
     or with liability the official does not bear (`unborne_undeters`) nothing is deterred; liability above the largest
     gain deters all (`liability_deters_all`).
5. Entrapment (005.16). Clean: an offence is manufactured iff `x − i < g ≤ x` (`manufactured_iff`); an ordinary offer
   manufactures nothing (`ordinary_offer_manufactures_nothing`); an inducement above it does
   (`excess_inducement_manufactures`). Veil: the defence beats convicting the induced (`entrapment_defence_superior`,
   Pareto) and stings at ordinary offers beat none (`sting_superior`, a pair shift).
6. Interrogation without coercion (003.26 (a)). A coerced statement is worthless as evidence
   (`coerced_statement_worthless`); with the honest use of coercion never paying, the rule against it is superior for
   every chance of being bad (`coercion_rule_superior`). Coercion for information is torture (Lex.PersonalRights, the rule against torture).
7. Robots using force in policing (006.63). A robot route with lighter liability evades the rule
   (`robot_route_evades`); controller liability as for its own force closes it (`robot_route_closed`); a robot without
   standing may not kill to protect itself (`robot_lethal_self_protection_rejected`); force rules are kind-blind
   (`license_kind_blind`, G2); fleets are capped by controller (`fleet_capped`).
8. Police strikes. Where no minimum service is feasible, a strike right is rejected where an independent award sets pay
   as the bargain would (`policeStrike_not_justified`, a pair shift); otherwise every chooser follows the utilitarian on
   deep losses (`policeStrike_weighing`), and with shallow losses the choosers split (`Models.strike_split`).

PREMISES, EACH CONSISTENT AND NEEDED (models of §M; every axiom of `Lex.Axioms` holds, and G3)
- The warrant premise (`Checks.CheckPremiseC`, the remedy worth its cost and progressive): consistent with G3, with two
  offices (`Models.warrant_model`); worth its cost needed (`Models.warrant_needed`); progressive cost needed
  (`Checks.TwoOffices.regressive_unchecked_justified`).
- Deep losses (`Banded`) and useless honest use for mass surveillance and coercion: consistent (`Models.surveillance_model`);
  deep losses needed (`Models.surveillance_shallow`); the abuse bound needed (`PersonalRights.Models.bomb_model`).
- The base-rate hypotheses of `honestTotal_neg_of_G3`: consistent (`Models.searchAll_G3_model`).
- Recording (the banded comparison): consistent (`Models.recording_model`).
- Entrapment (pair shift for stings, Pareto for the defence): consistent (`Models.entrapment_model`).
- Police strikes (pair shift with an award): consistent (`Models.strike_model`); the award's "no less" clause and deep
  losses needed (`Models.strike_split`).
- Cited, not restated: `Severe` for measures (`ThreeActors.Due3.trial_consistent`, `ThreeActors.Due3.severe_needed`);
  force and lethal force (`Defences.Models.defence_model`, `least_force_needed`, `property_model`); the data cap
  (`Concentration.Models.consistent_cap`); privacy (`Speech.Models.privacy_consistent`, `exposure_needed`).

NOT DERIVABLE, AND THE RANK (no rule is added above the veil)
- The numbers: thresholds per measure, warrant lifetimes, the review window after exigent searches, liability amounts,
  the ordinary offer. DEFAULTs below the veil (the utilitarian's `χA c / (χV h)` as the tie-break).
- Mass surveillance below the abuse bound where its honest use pays (a catastrophic harm, a high base rate): the veil may
  keep it. Stated as derived: allowed only under a statute for a listed catastrophic hazard, with a warrant for each
  query, split and minimized storage and a sunset; the alternative (an absolute ban) would be a new rule above the veil,
  which is not added.
- Where exposure costs are shallow and fall on beings better off than the victims, the verdict on surveillance is the
  utilitarian's only (`Models.surveillance_shallow`).
- Police strikes where the award gives officers less and the harm is shallow: the choosers split; the ban with an
  award is the derived default (the utilitarian's verdict).

CHOICES MADE
P1 warrant from an independent judge, exigent exception with prompt review; P2 a threshold per measure, all below t*,
numbers DEFAULT; P3 no surveillance without individual suspicion save a listed catastrophic hazard as derived; P4 data
purpose-bound, split, deleted; P5 force: least sufficient, lethal only against a threat to life or grave bodily harm,
every use recorded and reviewed, personal and official liability; P6 entrapment: objective test (inducement above the
ordinary offer), conviction barred; P7 no coercion in interrogation, interrogations recorded; P8 robots: controller
liability, no lethal self-protection without standing, kind-blind rules, fleets capped by controller; P9 police
strikes: banned where no minimum service is feasible, pay set by compulsory independent arbitration.
-/
import Lex.Defences
import Lex.ThreeActors
import Lex.Checks
import Lex.Concentration

open Finset Filter

namespace Lex.Policing

open Contract (badCount badCount_nonneg sum_badCount)

/-! ## 1. Search as a coercive act: the warrant (002.19 (a), 003.26 (c)) -/

section Warrant

variable {W : World} {C : Contract W}

/-- **A search needs the concurrence of a second office under different control** (every chooser; Lex.Checks'
derivation read for searches). Under the premise of checks and balances read with common control
(`Checks.CheckPremiseC`: holders are actors, so by G any holder may be bad; wherever a coercive act lacks a second
office, a feasible law adds one, worth its cost and with progressive cost), every law the veil does not reject makes
every coercive act, a search among them, need two offices whose holders are under different control. Read for a
search: the police office that asks, and an independent judge who grants the warrant. -/
theorem search_needs_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  (Checks.justified_checkedC h P).2.1 a ha

/-- **The warrant is superior to the unchecked search** (every chooser weakly, the utilitarian strictly). Read
`Checks.Remedy C holder lP lW` as the law `lP` that lets the police office (`acting`) search on its own judgment and
the law `lW` that needs a judge's warrant (`checking`): a bad officer's abusive search (harm `harm b` to the beings it
targets) is stopped exactly when the judge is good, and the warrant costs `cost s b` (delay, the court's time). If the
warrant is worth its cost and its cost is progressive, `lW` is superior to `lP`, and `lP` is not justified wherever
`lW` is feasible. -/
theorem warrant_superior {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (hp : R.Progressive) (hw : R.Worth) : C.Superior lW lP ∧ (lW ∈ C.feasible → ¬ C.Justified lP) :=
  ⟨R.superior hp hw, fun hf hj => hj.2 lW hf (R.superior hp hw)⟩

/-- **When a warrant is worth its cost: `p (1 − p) H̄ > c̄`** (Lex.Checks' exact condition, read for a search). With
the officer's and the judge's badness independent, and a warrant cost that does not depend on the state, the warrant
is worth its cost exactly when its expected cost is below the chance that the officer is bad and the judge good times
the harm an abusive search does, weighted by the chance of being each being searched. -/
theorem warrant_worth_iff {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b) :
    R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass :=
  R.worth_iff_indep ha hc hind κ hκ

/-- **Exigent circumstances.** Where the warrant's expected cost (the harm its delay lets happen) exceeds the harm it
prevents, the law that needs it is not superior to the search without it: the veil does not require a warrant before
the search. The check then comes after the fact (§4: recording and review). -/
theorem exigent_no_warrant {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (hw : R.gain < R.burden) : ¬ C.Superior lW lP :=
  R.not_superior_of_lt hw

end Warrant

/-! ### A warrant lapses (003.26 (c)) -/

section Lapse

/-- **A warrant lapses** (clean). A warrant issued on evidence that pays a search at issue loses its ground as the
evidence goes stale: if the chance that the search still finds what it seeks falls by a factor `δ < 1` per period
(`q₀ δᵗ`), a search that saves `h` and costs the searched `c > 0` stops paying after some period `T`, and pays at no
later period. This is the emergency-power sunset (Const. Art. 102) for a single act. -/
theorem warrant_lapses {q₀ δ h c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ T : ℕ, ∀ t, T ≤ t → q₀ * δ ^ t * h < c := by
  have ht : Tendsto (fun t : ℕ => q₀ * δ ^ t * h) atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul q₀).mul_const h
    simpa using this
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  exact ⟨T, hT⟩

/-- **Once lapsed, always lapsed** (clean): the search's expected saving `q₀ δᵗ h` never rises again. -/
theorem lapsed_stays {q₀ δ h c : ℝ} (hq : 0 ≤ q₀) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) {t t' : ℕ}
    (htt : t ≤ t') (hlap : q₀ * δ ^ t * h < c) : q₀ * δ ^ t' * h < c := by
  have : δ ^ t' ≤ δ ^ t := pow_le_pow_of_le_one hδ0 hδ1 htt
  have : q₀ * δ ^ t' * h ≤ q₀ * δ ^ t * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hq) hh
  linarith

end Lapse

/-! ## 2. A threshold of suspicion for each measure (002.19 (b), 003.26 (b)) -/

section Thresholds

variable {W : World} {C : Contract W}

open DueProcess (measureThr tOf_eq measureThr_id measureThr_mono)

/-- **Strictly, for strictly increasing choosers.** -/
theorem measureThr_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ) {χA χV wA wV c c' h : ℝ} (hχA : 0 < χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hcc : c < c') :
    measureThr φ χA χV wA wV c h < measureThr φ χA χV wA wV c' h := by
  unfold measureThr
  rw [div_lt_div_iff₀ hD hD]
  have h1 : φ (wA - c') < φ (wA - c) := hφ (by linarith)
  have h2 : χA * (φ wA - φ (wA - c)) < χA * (φ wA - φ (wA - c')) :=
    mul_lt_mul_of_pos_left (by linarith) hχA
  exact mul_lt_mul_of_pos_right h2 hD

/-- **Every measure's threshold lies below the threshold for conviction (every chooser).** Two trials share the
target, the victim, their welfare and the harm averted; the first applies a measure that costs the target no more than
the sanction of the second. Then, for every increasing `φ`, the measure's threshold is at most the conviction
threshold: a search, being cheaper for the innocent than a sanction, is warranted on less evidence than a conviction.
(With a strictly increasing `φ` and a cheaper measure, strictly: `measureThr_strictMono`.) -/
theorem measure_le_conviction {E E' : Type} [DecidableEq E] [DecidableEq E'] (Tm : DueProcess.Trial C E)
    (Tc : DueProcess.Trial C E') (hA : Tm.accused = Tc.accused) (hV : Tm.victim = Tc.victim) (hwA : Tm.wA = Tc.wA)
    (hwV : Tm.wV = Tc.wV) (hh : Tm.harm = Tc.harm) (hpen : Tm.pen ≤ Tc.pen) {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hD : 0 < C.chance Tc.victim * (φ Tc.wV - φ (Tc.wV - Tc.harm))) : Tm.tOf φ ≤ Tc.tOf φ := by
  rw [tOf_eq, tOf_eq, hA, hV, hwA, hwV, hh]
  exact measureThr_mono hφ (C.chance_pos _).le hD hpen

/-- **Each chooser's best rule for a measure is its own threshold** (`DueProcess.Trial.ruleAt_best`, read for a
measure): apply the measure exactly where the posterior chance of guilt exceeds `measureThr φ`. -/
theorem measure_rule_best {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E) {φ : ℝ → ℝ}
    (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (r : Finset E) :
    ∀ᶠ n in atTop, C.value n φ (T.law r) ≤ C.value n φ (T.law (T.ruleAt (T.tOf φ))) :=
  T.ruleAt_best h₁ h₂ r

/-- **The floor for a measure (every chooser).** Where the measure's cost to an innocent target is the more severe
loss (`Severe`: the target starts and ends no better off than the unprotected victim), a justified law applies the
measure only on evidence whose posterior chance of guilt is at least the utilitarian threshold `t*` of the measure. -/
theorem measure_floor {E : Type} [DecidableEq E] (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) :
    T.tOf id ≤ T.post e :=
  T.floor_post hS h₂ hj he hp

/-- **The ceiling for a measure (every chooser).** Where the unprevented harm is the more severe loss
(`VictimSevere`), a justified law applies the measure on all evidence on which it gains for the utilitarian: below the
threshold the veil leaves the choice to the cautious, above it the measure is required. -/
theorem measure_ceiling {E : Type} [DecidableEq E] (T : DueProcess.Trial C E) (hS : T.VictimSevere)
    {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (hpos : 0 < T.net id e) : e ∈ r :=
  T.ceiling hS hj hpos

/-- **No measure without individual evidence (every chooser).** Where the evidence cannot tell targets apart (one
possible observation: searching on the prior alone), the measure's cost to an innocent is the more severe loss, and the
prior chance of guilt (the same for every actor, G2) is below the measure's threshold, every justified law applies no
measure: the presumption of innocence, read for searches. -/
theorem no_measure_on_prior {E : Type} [DecidableEq E] [Fintype E] [Subsingleton E] (T : DueProcess.Trial C E)
    (hS : T.Severe) (h₂ : 0 < T.cost₂ id) (hp : T.cost₂ id * ∑ e', T.pG e' < T.cost₁ id * ∑ e', T.pI e')
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  T.acquits_without_evidence hS h₂ hp hj

/-- **No measure on the prior alone under G3 (every chooser).** Lex.ThreeActors' presumption of innocence under G3
(`DueProcess.Trial.acquits_of_badMinority`), read for a measure: with no evidence that tells targets apart, the
measure's cost to an innocent the more severe loss, and the measure's threshold at least 1/2 (`0 < c₂ ≤ c₁`: its
chance-weighted cost to the target at least the net harm it averts), G3 alone puts the prior below the threshold, and
every justified law applies no measure. -/
theorem no_measure_on_prior_G3 {E : Type} [DecidableEq E] [Fintype E] [Subsingleton E] (hG : BadMinority C)
    (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id)
    {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ :=
  DueProcess.Trial.acquits_of_badMinority hG T hS h₂ hc hj

end Thresholds

/-! ## 3. Mass surveillance and the data it gathers (002.19 (c)) -/

section Surveillance

/-- **Searching everyone, honestly** (clean). Searching `n` beings on the prior alone, a share `π` of them guilty,
finds `π n` offenders, each find averting `h`, and costs each searched being `c`: the net is `n (π h − c)`. -/
def searchAllNet (n π h c : ℝ) : ℝ := n * (π * h - c)

/-- **Searching everyone pays exactly when the base rate times the harm averted exceeds the cost per search** (clean):
`π h > c`, that is `h > c / π`. For small base rates the harm averted per offender found must be very large. -/
theorem searchAll_pays_iff {n π h c : ℝ} (hn : 0 < n) : 0 < searchAllNet n π h c ↔ c < π * h := by
  unfold searchAllNet
  constructor
  · intro h0
    by_contra hc
    push Not at hc
    nlinarith
  · intro h0
    exact mul_pos hn (by linarith)

/-- **Under G3 searching everyone never pays unless the harm averted is more than twice the cost per search**
(clean). Bad actors are a minority (`π < 1/2`), so if `h ≤ 2 c` (and `c > 0`), searching everyone loses. -/
theorem searchAll_fails_of_G3 {n π h c : ℝ} (hn : 0 < n) (hπ : π < 1 / 2) (hh : 0 ≤ h) (hhc : h ≤ 2 * c)
    (hc : 0 < c) : searchAllNet n π h c < 0 := by
  unfold searchAllNet
  have : π * h < c := by
    rcases hh.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hc
    · nlinarith
  exact mul_neg_of_pos_of_neg hn (by linarith)

variable {W : World} {C : Contract W}

/-- **Under G3, the honest use of searching everyone loses wherever a find averts no more than a search costs**
(general axiom system). An office held by the actor `o` searches every being of the finite set `Srch` (all actors)
when it is good, each search costing `c > 0`, each bad actor found averting `h ≤ c`; the honest use in a state in
which `o` is good is `h · (bad actors among the searched) − c · |Srch|`. Bad actors being a minority (G3), the
expected finds are fewer than half the searches, and the office is good in more than half of the weight; so the honest
total is negative. -/
theorem honestTotal_neg_of_G3 (hG3 : BadMinority C) {o : W.Being} (ho : W.actor o) {Srch : Finset W.Being}
    (hS : ∀ b ∈ Srch, W.actor b) (hne : Srch.Nonempty) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hhc : h ≤ c)
    {hon : C.State → ℝ} (hon_eq : ∀ s, ¬ C.bad s o → hon s = h * badCount C Srch s - c * Srch.card) :
    Contract.honestTotal C o hon < 0 := by
  classical
  set M := ∑ s ∈ C.states, C.prob s with hM
  set N : ℝ := (Srch.card : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast hne.card_pos
  have h1 : Contract.honestTotal C o hon =
      h * ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s -
        c * N * ∑ s ∈ C.states with ¬ C.bad s o, C.prob s := by
    unfold Contract.honestTotal
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hon_eq s (Finset.mem_filter.1 hs).2]
    ring
  have h2 : ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s ≤ ∑ b ∈ Srch, Contract.pBad C b := by
    rw [← sum_badCount]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ =>
      mul_nonneg (C.prob_pos s).le (badCount_nonneg Srch s)
  have h3 : 2 * ∑ b ∈ Srch, Contract.pBad C b < N * M := by
    have e : N * M = ∑ _b ∈ Srch, M := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, e]
    exact Finset.sum_lt_sum_of_nonempty hne fun b hb => hG3.lt_half b (hS b hb)
  have h4 : ∑ s ∈ C.states with ¬ C.bad s o, C.prob s = M - Contract.pBad C o := by
    have := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
    unfold Contract.pBad
    linarith
  have h5 := hG3.lt_half o ho
  have hP0 : 0 ≤ ∑ b ∈ Srch, Contract.pBad C b := Finset.sum_nonneg fun b _ => Contract.pBad_nonneg b
  have hX0 : 0 ≤ ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (badCount_nonneg Srch s)
  rw [h1, h4]
  set X := ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * badCount C Srch s
  set P := ∑ b ∈ Srch, Contract.pBad C b
  set p := Contract.pBad C o
  have k1 : h * X ≤ c * P := le_trans (mul_le_mul_of_nonneg_left h2 hh) (mul_le_mul_of_nonneg_right hhc hP0)
  have k2 : 2 * (c * P) < c * (N * M) := by nlinarith
  have k3 : c * (N * M) < 2 * (c * N * (M - p)) := by nlinarith [mul_pos hc hNpos]
  linarith

/-- **Mass surveillance is rejected where its honest use never pays (every chooser, deep losses).** Read
`Contract.Exception C lS lR o G A hon` as the law `lS` that lets the office held by `o` search everyone when it
judges it useful (a bad holder uses the data for malice, the abuse `A`) and the law `lR` that allows searches only on
individual suspicion under a warrant. If the honest use never pays (by the base rate: `searchAll_pays_iff`,
`honestTotal_neg_of_G3`), the abuse is positive and the losses are deep (`Banded`), the rule is superior and mass
surveillance is not justified, whatever the officials' chance of being bad. -/
theorem massSurveillance_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A)
    (hR : lR ∈ C.feasible) : C.Superior lR lS ∧ ¬ C.Justified lS :=
  ⟨hE.rule_superior_of_useless hB hlh hh hA, fun hj => hj.2 lR hR (hE.rule_superior_of_useless hB hlh hh hA)⟩

/-- **Mass surveillance under G3 (every chooser, deep losses).** Where a find averts no more than a search costs, G3
alone makes the honest total negative (`honestTotal_neg_of_G3`), and mass surveillance is rejected whatever the
officials' chance of being bad, as long as a bad holder's abuse is not negative. -/
theorem massSurveillance_rejected_G3 (hG3 : BadMinority C) {lS lR : C.Law} {o : W.Being} {G : Finset W.Being}
    {A : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) (hA : 0 ≤ A) {Srch : Finset W.Being}
    (hS : ∀ b ∈ Srch, W.actor b) (hne : Srch.Nonempty) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) (hhc : h ≤ c)
    (hon_eq : ∀ s, ¬ C.bad s o → hon s = h * badCount C Srch s - c * Srch.card) (hR : lR ∈ C.feasible) :
    C.Superior lR lS ∧ ¬ C.Justified lS := by
  have hlt : Contract.honestTotal C o hon < Contract.pBad C o * A :=
    (honestTotal_neg_of_G3 hG3 hE.official hS hne hh hc hhc hon_eq).trans_le
      (mul_nonneg (Contract.pBad_nonneg o) hA)
  exact ⟨hE.rule_superior hB hlh hlt, fun hj => hj.2 lR hR (hE.rule_superior hB hlh hlt)⟩

/-- **Where the honest use pays, mass surveillance is rejected above the abuse bound (every chooser, deep
losses).** If the honest use brings at most `h' ≥ 0` per state in which the office is good, and the officials' chance
of being bad (as a share of the states' weight) exceeds `h' / (h' + A)`, the rule is superior. Below the bound the veil
may keep surveillance (the ticking-bomb structure of `PersonalRights.Models.bomb_model`): the case of a catastrophic
harm and a reliable, checked office. -/
theorem massSurveillance_above_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {h' : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h')
    (h0 : 0 ≤ h') (hA : 0 < A) (hp : h' / (h' + A) < Contract.pBad C o / Contract.mass C) :
    C.Superior lR lS :=
  hE.rule_superior_above_bound hB hlh hh h0 hA hp

/-- **The utilitarian's account of mass surveillance, exactly**: the utilitarian prefers the rule iff the honest total
is below the officials' chance of being bad times the abuse (`Contract.Exception.util_iff`). -/
theorem massSurveillance_util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔
      Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

/-- **Collected data under the information-domain cap (every chooser).** Read `Concentration.Exposure` for the beings
whose data an office holds: a law `lC` keeps all of it in one store under one controller (gain `G`, and in the states
where a bad holder controls it, a harm `D` to every exposed being); a law `lS` splits control of it, minimizes it and
deletes it after use, at a cost `κ`, leaving a bad holder only the harm `Ds`. If `κ < p (D − Ds)` the concentrated
store is not justified (Lex.Concentration's (c), read for data). -/
theorem dataStore_rejected (E : Concentration.Exposure C) {lC lS : C.Law} {G D Ds κ : ℝ} (hC : E.Gives lC G (G - D))
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D) (hκ0 : 0 ≤ κ)
    (hκ : κ < E.p * (D - Ds)) : ¬ C.Justified lC :=
  E.split_rejects_concentrated hC hS hSf hDs hDsD hκ0 hκ

/-- **Data kept beyond its use is rejected (every chooser).** Read `Speech.Exposure C l l' a d` for data an office
`a` keeps about `d` after the purpose for which it was gathered is spent (`l`), against deletion (`l'`): if keeping it
protects nobody else directly, `l` is not justified (`Speech.not_justified_exposure`). -/
theorem retention_rejected {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Speech.Exposure C l l' a d)
    (hD : Speech.DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  Speech.not_justified_exposure hf he hD

end Surveillance

/-! ## 4. Force by officials (005.13) -/

section Force

variable {W : World} {C : Contract W}

/-- **(a) Force for arrest or defence, the least sufficient, is superior to forbidding it** (every chooser weakly,
the utilitarian strictly). Read `Contract.PairShift C lN lF sus pro` for an official: `lN` forbids the official force,
`lF` allows the least force sufficient to make an arrest or stop an attack; in each state the suspect `sus s` (a bad
actor there, under G) is no worse off than the being `pro s` it would harm ends unprotected, and the force costs it no
more than it spares. The official's enforcement interest is the protection of `pro`; it gives the official no license
beyond the defender's. -/
theorem arrest_force_superior {lN lF : C.Law} {sus pro : C.State → W.Being} (h : Contract.PairShift C lN lF sus pro)
    (hF : lF ∈ C.feasible) : C.Superior lF lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hF⟩

/-- **(a) Force beyond the least sufficient is not justified** (every chooser). Two laws induce the same conduct (the
arrest is made, the attack stopped and deterred, alike); one lets officials use more force: the heavier law is not
justified (`Defences.idle_burden_not_justified`, the ledger of Lex.CriminalGeneral). -/
theorem excess_force_not_justified (L : Contract.Ledger C) {l lX : C.Law} (hl : l ∈ C.feasible)
    (hact : C.act l = C.act lX) (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b)
    (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b) (hlt : ∃ s b, L.burden l s b < L.burden lX s b) :
    ¬ C.Justified lX :=
  Defences.idle_burden_not_justified L hl hact hb hr hlt

/-- **(c) Lethal force against a suspect who is no lethal threat is rejected (every chooser, deep losses).** Read
`Defences.lethal_for_property_rejected` for an official: `lL` lets officials kill to stop the flight of a suspect who
threatens no one's life or body, or to protect property; `lM` allows only non-lethal force. The deaths are deep losses,
the arrests and goods gained shallow gains (`Banded`); where the veil-weighted net gain of `lL` is negative, `lL` is
not justified. Against an imminent threat to life or grave bodily harm the force averts a loss as deep as it inflicts,
and (a) applies. -/
theorem lethal_force_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Defences.lethal_for_property_rejected hM hB hlh hnet

/-- **(c) The reasonable official** (Lex.Defences' Hand threshold, read for officials). An official that believes
with chance `μ` that force is needed, and answers for the harm `d` it does an innocent exactly when a reasonable
official's belief would have been below `d / (d + h)`, uses force exactly at or above that threshold. -/
theorem official_reasonable_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defences.Defends (Defences.reasonableLiab d h μ) μ h ↔ Defences.handBelief d h ≤ μ :=
  Defences.reasonable_defends_iff hd hh hμ

/-- **What an abuse of force (or of an interrogation) pays the official**: its gain `m` (malice for a bad official,
G; a shortcut for a careless one) less the expected liability: the chance `r` that the abuse is proved, times the
liability `f` the official itself bears. -/
def abusePay (m r f : ℝ) : ℝ := m - r * f

/-- **(b) Review deters exactly when the expected liability exceeds the gain** (clean; premise I). -/
theorem abuse_deterred_iff {m r f : ℝ} : abusePay m r f < 0 ↔ m < r * f := by
  unfold abusePay
  constructor <;> intro h <;> linarith

/-- **(b) Recording deters more** (clean). Recording every use of force raises the chance `r` that an abuse is proved;
an abuse deterred at `r` is deterred at every higher `r'`. -/
theorem recording_deters_more {m r r' f : ℝ} (hf : 0 ≤ f) (hr : r ≤ r') (h : abusePay m r f < 0) :
    abusePay m r' f < 0 := by
  unfold abusePay at *
  nlinarith

/-- **(b) Without a record, review deters nothing** (clean). Where an abuse cannot be proved (no record; the
official's word against the victim's, and the official's claimed belief decides: `Defences.subjective_claim_undeters`),
every positive gain is taken: under G a bad official abuses in the states in which it is bad. -/
theorem unrecorded_undeters {m f : ℝ} (hm : 0 < m) : 0 < abusePay m 0 f := by
  unfold abusePay
  linarith

/-- **(b) Liability the official does not bear deters nothing** (clean; as `Evidence.office_liability_fails`). Where
only the office pays, the official's own payoff is its whole gain. So liability is personal as well as official: the
office compensates the victim, and the official answers in an amount that deters. -/
theorem unborne_undeters {m r : ℝ} (hm : 0 < m) : 0 < abusePay m r 0 := by
  unfold abusePay
  linarith

/-- **(b) Liability above the largest gain deters every abuse** (clean). Under G the gain of a bad official is not
known ex ante; if every such gain is at most `M`, a liability `f` with `r f > M` deters them all. -/
theorem liability_deters_all {M m r f : ℝ} (hm : m ≤ M) (hf : M < r * f) : abusePay m r f < 0 := by
  unfold abusePay
  linarith

end Force

/-! ## 5. Entrapment (005.16) -/

section Entrapment

/-- **A being offends** when its gain `g` from the offence, with the inducement `i` an official offers, exceeds the
expected sanction `x` (premise I). -/
def Offends (g i x : ℝ) : Prop := x < g + i

/-- **A manufactured offence** (clean): the being offends under the inducement and would not without it exactly when
`x − i < g ≤ x`. -/
theorem manufactured_iff {g i x : ℝ} : (Offends g i x ∧ ¬ Offends g 0 x) ↔ (x - i < g ∧ g ≤ x) := by
  unfold Offends
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by push Not; linarith⟩

/-- **An ordinary offer manufactures nothing** (clean). A sting that offers no more than the ordinary offer `ī` the
being meets anyway in the world (a buyer, a bribe, an opening) catches only beings that would offend when that offer
comes. -/
theorem ordinary_offer_manufactures_nothing {g i ī x : ℝ} (hi : i ≤ ī) (h : Offends g i x) : Offends g ī x := by
  unfold Offends at *
  linarith

/-- **An inducement above the ordinary offer manufactures offences** (clean): some being offends under it that would
not offend under the ordinary offer. -/
theorem excess_inducement_manufactures {i ī x : ℝ} (hi : ī < i) : ∃ g, Offends g i x ∧ ¬ Offends g ī x :=
  ⟨x - ī, by unfold Offends; linarith, by unfold Offends; push Not; linarith⟩

variable {W : World} {C : Contract W}

/-- **The entrapment defence is superior to convicting the induced** (every chooser weakly, the utilitarian strictly).
`lU` convicts beings induced by more than an ordinary offer; `lD` (the defence) does not, and is otherwise the same.
The induced being is better off under `lD` in some state and nobody is worse off (an official's gain from a manufactured
conviction is malice under G, or a reward the law need not pay): `lD` is superior and `lU` is not justified. Under the
defence the conviction pays a self-interested official nothing, so it does not offer the excess (I1;
`Evidence.exclusion_deters_zealous`); a malicious one is checked by liability (`Evidence.liability_deters`). -/
theorem entrapment_defence_superior {lU lD : C.Law} (hD : lD ∈ C.feasible)
    (hle : ∀ s b, C.welfare lU s b ≤ C.welfare lD s b) (hlt : ∃ s b, C.welfare lU s b < C.welfare lD s b) :
    C.Superior lD lU ∧ ¬ C.Justified lU :=
  ⟨Contract.superior_of_paretoBetter ⟨hle, hlt⟩, Contract.not_justified_of_better hD hle hlt⟩

/-- **Stings at ordinary offers are superior to none** (every chooser weakly, the utilitarian strictly). Read
`Contract.PairShift C lN lO off vic` as: without stings (`lN`) the ready offender `off s` harms its victim `vic s`; with
stings at ordinary offers (`lO`) it is caught first, at a sanction no deeper than the harm it would have done. -/
theorem sting_superior {lN lO : C.Law} {off vic : C.State → W.Being} (h : Contract.PairShift C lN lO off vic)
    (hO : lO ∈ C.feasible) : C.Superior lO lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hO⟩

end Entrapment

/-! ## 6. Interrogation without coercion (003.26 (a), with 002.13) -/

section Interrogation

variable {W : World} {C : Contract W}

/-- **A coerced statement is worthless as evidence** (every valuation; `Evidence.coerced_worthless`). A statement made
under coercion is made by the guilty and the innocent alike (its likelihood ratio is one), so convicting on it gains
exactly what convicting on the prior alone gains. -/
theorem coerced_statement_worthless {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)
    (φ : ℝ → ℝ) {e : E} (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T :=
  Evidence.coerced_worthless T φ hcoerce hp hP

/-- **No coercion in interrogation, for every chance of being bad** (every chooser, deep losses). Read
`Contract.Exception C lS lR o G A hon` as the law `lS` that lets the interrogating office coerce when its holder
judges it useful and the law `lR` that never lets it. A bad holder coerces for malice (`A > 0`); a good holder's
coercion yields a statement that is worthless as evidence (`coerced_statement_worthless`) and costs its target, so the
honest use never pays (`hon ≤ 0`). Then the rule is superior and the standard not justified, whatever the officials'
chance of being bad. Where coercion yields information rather than evidence (a location), it is torture, and the rule
is Lex.PersonalRights' (`torture_rule_superior`; below its bound, the priority rule against torture). -/
theorem coercion_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) (hR : lR ∈ C.feasible) :
    C.Superior lR lS ∧ ¬ C.Justified lS :=
  massSurveillance_rejected hE hB hlh hh hA hR

end Interrogation

/-! ## 7. Robots and autonomous systems using force in policing (006.63, domestic part) -/

section Robots

/-- **(a) A robot route with lighter liability evades the rule** (clean). A controller that uses force with gain `g`
answers, if the force is proved (chance `r > 0`), with `f` when it acts itself and `fR < f` when it acts through a
robot. Some gain then strikes through the robot that would not strike directly: the robot is used to evade. -/
theorem robot_route_evades {r fR f : ℝ} (hr : 0 < r) (hf : fR < f) : ∃ g, r * fR < g ∧ ¬ r * f < g :=
  ⟨r * f, mul_lt_mul_of_pos_left hf hr, lt_irrefl _⟩

/-- **(a) Liability for the robot's force as for one's own closes the route** (clean). If the controller answers for
force through the robot at least as for its own (`f ≤ fR`), whatever strikes through the robot would strike directly:
the robot adds no license. So force by a robot without standing is its controller's act. -/
theorem robot_route_closed {g r fR f : ℝ} (hr : 0 ≤ r) (hf : f ≤ fR) (h : r * fR < g) : r * f < g :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf hr) h

variable {W : World} {C : Contract W}

/-- **(b) A robot without standing may not kill to protect itself** (every chooser, deep losses). A robot that is not
a being is property; lethal force to protect it is lethal force for property (`Defences.lethal_for_property_rejected`):
where the deaths are deep losses and the net gain negative, the law allowing it is not justified. -/
theorem robot_lethal_self_protection_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Defences.lethal_for_property_rejected hM hB hlh hnet

open Classical in
/-- **(c) Force rules are kind-blind (G2).** What a license to use force costs in the hands of its holder turns only
on whether the holder is bad, and every actor, an individual, an AI in a robot or a merged being, is bad with the same
chance: the expected abuse of the license is the same whoever holds it. So no kind of holder earns a wider license by
its kind; a robot with standing is an official like any other, under §4. -/
theorem license_kind_blind {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) :=
  Contract.same_chance hx hy A B

/-- **(d) A fleet of force-capable robots is capped by controller** (the core's control rule, read for force). A cap
on what each controller holds of the force domain, summed over every robot and entity it controls, caps every robot:
splitting a fleet among shells does not evade it (holders under common control count as one). -/
theorem fleet_capped {K : Type*} [DecidableEq K] {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)}
    {l : C.Law} {s : C.State} {κ : ℝ} (hcap : ∀ c, Contract.ctrlPower C ctrl H l s .force c ≤ κ) :
    ∀ h ∈ H, C.power l s .force h ≤ κ :=
  Contract.cap_of_ctrlCap hcap

end Robots

/-! ## 8. Strikes by the police (Lex.Employment's open case; M47) -/

section Strikes

variable {W : World} {C : Contract W}

/-- **A police strike right is rejected where an independent award sets pay as the bargain would** (every chooser
weakly, the utilitarian strictly). Where no minimum service keeps others as well off (Lex.Employment's open case), read
`Contract.PairShift C lS lA emp off` as: `lS` lets the police strike; `lA` bans the strike and has pay set by an
independent body (compulsory arbitration) at what the strike would win. In each state the employer `emp s` and the
officer `off s` are no better off under `lS`, no other being is better off under it, and somewhere a third party is
worse off (left unprotected while bad actors act, G). Then `lA` is superior and the strike right is not justified. -/
theorem policeStrike_not_justified {lS lA : C.Law} {emp off : C.State → W.Being}
    (h : Contract.PairShift C lS lA emp off) (hA : lA ∈ C.feasible) : C.Superior lA lS ∧ ¬ C.Justified lS :=
  ⟨h.superior, h.not_justified hA⟩

/-- **Where the award gives the officers less, every chooser follows the utilitarian on deep losses.** If the move
from the ban to the strike right is banded (the unprotected third parties' losses deep, the officers' gains shallow)
and its veil-weighted net gain is negative (the strike's gain is a transfer from the payers, the harm to third parties
a net loss), the strike right is not justified. Where the losses are not deep, the choosers split
(`Models.strike_split`). -/
theorem policeStrike_weighing {lS lA : C.Law} (hA : lA ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lS lA lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lS lA T < 0) : ¬ C.Justified lS :=
  Contract.not_justified_of_banded hA hB hlh hnet

end Strikes

/-! ## M. Models (three persons of any kinds but animals; one bad actor per state, so G3 holds)

Every model is Lex.Worlds' `mk3` (or `Worlds.mkO`, the same with two offices): persons `0, 1, 2` of the kinds
`kd` (individuals, AIs in cyberspace, merged beings: every result holds whatever the kinds), states `(j, z)` of weight 1
with the person `j` the bad actor, every axiom of `Lex.Axioms` holding, and bad actors a minority
(`Worlds.mk3_badMinority`). -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne badJ mkO holderO mkO_welfare mkO_bad
  mkO_value mkO_badMinority mkO_justified_iff ctrlO mkO_holders_differ)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### The warrant (002.19 (a)): a model with two offices -/

/-- Model W: person 0 holds the police office, person 1 the judge's, person 2 is the target. In the state in which
the officer is bad, a search on its own judgment (`false`) is abusive: the target loses `H`. A warrant (`true`) stops it
(the judge is good there, one bad actor per state) and costs the target `c` in every state (delay, intrusion of the
proceedings). -/
noncomputable def wW (H c : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then -c else (if s.1 = 0 then -H else 0)) else 0

/-- The warrant of model W as Lex.Checks' remedy: the police office acts, the judge checks; the abusive search harms
the target by `H`, the warrant costs it `c`. -/
noncomputable def remW (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    Checks.Remedy (mkO (kd := kd) (hna := hna) (wW H c)) holderO false true where
  acting := false
  checking := true
  distinct := by intro h; cases h
  affected := univ
  harm b := if b = 2 then H else 0
  cost _ b := if b = 2 then c else 0
  harm_nonneg b := by split_ifs <;> linarith
  cost_nonneg _ b := by split_ifs <;> linarith
  harm_out b hb := absurd (mem_univ b) hb
  cost_out _ b hb := absurd (mem_univ b) hb
  welfare_eq s b := by
    rw [mkO_welfare, mkO_welfare]
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> simp [wW, holderO, badJ]

/-- The warrant prevents `H` in all (the abusive search in the one state where the officer is bad). -/
theorem remW_gain (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (remW (kd := kd) (hna := hna) H c hH hc).gain = H := by
  unfold Checks.Remedy.gain Checks.Remedy.prevented
  show ∑ s : Fin 3 × Unit, ∑ b : Fin 3, (1 : ℝ) * 1 * _ = H
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, remW, holderO, badJ]

/-- The warrant costs `3 c` in all (`c` to the target in each of the three states). -/
theorem remW_burden (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) :
    (remW (kd := kd) (hna := hna) H c hH hc).burden = 3 * c := by
  unfold Checks.Remedy.burden
  show ∑ s : Fin 3 × Unit, ∑ b : Fin 3, (1 : ℝ) * 1 * _ = 3 * c
  simp [remW]

/-- The warrant's cost is progressive in model W when it is at most the harm: the target it spares is the target
that pays, and is no better off before being spared than after paying. -/
theorem remW_progressive (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (hcH : c ≤ H) :
    (remW (kd := kd) (hna := hna) H c hH hc).Progressive := by
  intro s b s' b' hp hq
  rcases s with ⟨j, u⟩
  rcases s' with ⟨j', u'⟩
  simp only [Checks.Remedy.prevented] at hp hq ⊢
  change 0 < (if b' = 2 then c else 0) at hq
  have hb' : b' = 2 := by by_contra hne; simp [hne] at hq
  subst hb'
  fin_cases j <;> fin_cases b <;> fin_cases j' <;> simp_all [wW, holderO, remW, badJ]

/-- **The premise of checks and balances holds in model W** (read with common control) when the warrant is worth its
cost (`3 c < H`) and progressive (`c ≤ H`). -/
theorem premiseW (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (hw : 3 * c < H) :
    Checks.CheckPremiseC (mkO (kd := kd) (hna := hna) (wW H c)) holderO (ctrlO (wW H c)) where
  holder_actor _ := trivial
  office _ _ o hn := absurd ⟨!o, mkO_holders_differ (wW H c) o, show (!o) ≠ o by cases o <;> decide⟩ hn
  act l _ a _ hn := by
    cases l
    · refine ⟨true, Set.mem_univ _, remW H c hH hc, by simp, by simp, ?_, remW_progressive H c hH hc (by linarith)⟩
      show (remW (kd := kd) (hna := hna) H c hH hc).burden < (remW (kd := kd) (hna := hna) H c hH hc).gain
      rw [remW_gain, remW_burden]
      exact hw
    · exact absurd ⟨false, true, mkO_holders_differ (wW H c) true, by simp, by simp⟩ hn

/-- **The warrant premise is consistent, with G3 (model W, `H = 4`, `c = 1`).** Whatever the kinds of the three
persons, the premise of checks and balances (read with common control) holds, the warrant is worth its cost and
progressive, the law that needs a warrant is justified and satisfies P3 with common control, and the law that lets the
police search on its own judgment is not justified. -/
theorem warrant_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (holder : C.Office → Fin 3) (K : Control C) (lP lW : C.Law)
      (R : Checks.Remedy C holder lP lW), BadMinority C ∧ Checks.CheckPremiseC C holder K ∧ R.Worth ∧
        R.Progressive ∧ C.Justified lW ∧ ¬ C.Justified lP ∧ C.CheckedC holder K lW := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hw : (remW (kd := kd) (hna := hna) 4 1 h4 h1).Worth := by
    show (remW (kd := kd) (hna := hna) 4 1 h4 h1).burden < (remW (kd := kd) (hna := hna) 4 1 h4 h1).gain
    rw [remW_burden, remW_gain]
    norm_num
  have hp := remW_progressive (kd := kd) (hna := hna) 4 1 h4 h1 (by norm_num)
  have hsup := (warrant_superior (remW (kd := kd) (hna := hna) 4 1 h4 h1) hp hw).1
  have hJ : (mkO (kd := kd) (hna := hna) (wW 4 1)).Justified true :=
    (mkO_justified_iff _ true).2 (Contract.superior_asymm hsup)
  have hP := premiseW (kd := kd) (hna := hna) 4 1 h4 h1 (by norm_num)
  exact ⟨mkO (kd := kd) (hna := hna) (wW 4 1), holderO, ctrlO (wW 4 1), false, true, remW 4 1 h4 h1,
    mkO_badMinority _, hP, hw, hp, hJ,
    fun hj => hj.2 true (Set.mem_univ _) hsup, Checks.justified_checkedC hJ hP⟩

/-- Under the law `false` of a model with offices a search needs only the police office: the law does not satisfy P3
with common control. -/
theorem not_checked_false (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    ¬ (mkO (kd := kd) (hna := hna) w).CheckedC holderO (ctrlO w) false := by
  rintro ⟨-, h2, -, -⟩
  obtain ⟨o, o', hne, ho, ho'⟩ := h2 () trivial
  have e1 : o = false := ho
  have e2 : o' = false := ho'
  subst e1
  subst e2
  exact hne (Control.same_refl _ _)

/-- **Worth its cost is needed (model W, `H = 2`, `c = 1`).** The warrant is progressive but costs more than it
prevents (3 against 2): the law that lets the police search on its own judgment is justified, though it does not
satisfy P3 (the search needs only one office). Without the premise the veil does not require a warrant: the exigent
case of `exigent_no_warrant`. -/
theorem warrant_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (holder : C.Office → Fin 3) (K : Control C) (lP lW : C.Law)
      (R : Checks.Remedy C holder lP lW), BadMinority C ∧ R.Progressive ∧ R.gain < R.burden ∧ C.Justified lP ∧
        ¬ C.CheckedC holder K lP := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have hlt : (remW (kd := kd) (hna := hna) 2 1 h2 h1).gain < (remW (kd := kd) (hna := hna) 2 1 h2 h1).burden := by
    rw [remW_burden, remW_gain]
    norm_num
  have hp := remW_progressive (kd := kd) (hna := hna) 2 1 h2 h1 (by norm_num)
  have hJ : (mkO (kd := kd) (hna := hna) (wW 2 1)).Justified false :=
    (mkO_justified_iff _ false).2 (exigent_no_warrant (remW 2 1 h2 h1) hlt)
  exact ⟨mkO (kd := kd) (hna := hna) (wW 2 1), holderO, ctrlO (wW 2 1), false, true, remW 2 1 h2 h1,
    mkO_badMinority _, hp, hlt, hJ, not_checked_false (wW 2 1)⟩

/-! ### Mass surveillance (002.19 (c)) and coercive interrogation (003.26 (a)) -/

/-- Model SV: person 0 holds the office. In the state in which it is bad, surveillance (`true`) lets it abuse the data
against person 1 (−3); without it (`false`) nobody is harmed. In the states in which person `j ≠ 0` is bad, `j` plans a
harm of 1 to `j + 1`; surveillance searches `j` and the bystander `j + 2` (a cost of 1 each) and catches `j` first, so
`j + 1` is spared; without it the harm falls. -/
noncomputable def wSV (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -3 else 0)
  else if l then (if b = s.1 + 1 then 0 else -1) else (if b = s.1 + 1 then -1 else 0)

/-- The honest use of surveillance in model SV: −1 in each state in which person 0 is good (1 spared, 2 searched). -/
noncomputable def honSV (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else -1

/-- **Mass surveillance rejected (model SV; every chooser, G3).** The exception premise holds with abuse 3 and an honest
use of −1 per good state (the search of everyone costs more than it saves: a find averts 1, each search costs 1); the
losses are deep (banded at `−1, 0`); so the rule (individual suspicion) is superior for every chooser, surveillance is
not justified and the rule is. The same model instantiates `coercion_rule_superior` (read `true` as coercive
interrogation whose statement is worthless). -/
theorem surveillance_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 3 hon ∧ Contract.Banded C lS lR (-1) 0 ∧
        (∀ s, ¬ C.bad s 0 → hon s ≤ 0) ∧ C.Superior lR lS ∧ ¬ C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSV (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 3 honSV := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSV true s b - wSV false s b) = -3
      simp [wSV, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSV true s b - wSV false s b) = honSV s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wSV, honSV]
      · simp [Fin.sum_univ_three, wSV, honSV]
  have hB : Contract.Banded C true false (-1) 0 := by
    intro s b
    show (wSV true s b < wSV false s b → wSV true s b ≤ -1 ∧ wSV false s b ≤ 0) ∧
      (wSV false s b < wSV true s b → -1 ≤ wSV false s b ∧ 0 ≤ wSV true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wSV]
  have hh : ∀ s, ¬ C.bad s 0 → honSV s ≤ 0 := fun s _ => by
    unfold honSV
    split_ifs <;> norm_num
  have hres := massSurveillance_rejected hE hB (by norm_num) hh (by norm_num) (Set.mem_univ _)
  exact ⟨C, true, false, univ, honSV, mk3_badMinority _ _ _, hE, hB, hh, hres.1, hres.2,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hres.1)⟩

/-- **The hypotheses of `honestTotal_neg_of_G3` hold together (G3).** In a three-person model (any welfare table), an
office held by person 0 that searches all three persons, each find averting 1 and each search costing 1, has a negative
honest total: in each state one person in three is bad, so a search of everyone finds one offender at the cost of three
searches. -/
theorem searchAll_G3_model (w : Unit → Fin 3 × Unit → Fin 3 → ℝ) :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (hon : C.State → ℝ), BadMinority C ∧
      (∀ s, ¬ C.bad s 0 → hon s = 1 * badCount C univ s - 1 * (univ : Finset (Fin 3)).card) ∧
        Contract.honestTotal C 0 hon < 0 := by
  let C := mk3 (kd := kd) (hna := hna) Unit Unit Unit w (fun _ _ _ => ()) (fun _ _ => True)
  have hG : BadMinority C := mk3_badMinority _ _ _
  exact ⟨C, fun s => 1 * badCount C univ s - 1 * (univ : Finset (Fin 3)).card, hG, fun _ _ => rfl,
    honestTotal_neg_of_G3 hG trivial (fun _ _ => trivial) univ_nonempty zero_le_one one_pos le_rfl
      fun _ _ => rfl⟩

/-- Model SS: as model SV with shallow losses. The abuse costs person 1 only 6/5, and a search costs only 1/4. -/
noncomputable def wSS (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -6/5 else 0)
  else if l then (if b = s.1 + 1 then 0 else -1/4) else (if b = s.1 + 1 then -1 else 0)

/-- The honest use of surveillance in model SS: 1/2 per good state (1 spared, two searches of 1/4). -/
noncomputable def honSS (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1/2

/-- **Deep losses are needed (model SS; G3).** The exception premise holds (abuse 6/5, honest use 1/2 per good state),
and the utilitarian strictly prefers the rule (the abuse outweighs the honest use: 6/5 against 1); yet the cautious
chooser `min (·, −1/4)` strictly prefers surveillance (the crime victims are the worst off, the searched and the abused
not far below the rest), and both laws are justified. Where the searched bear only shallow costs and the abuse is no
deeper than the harm averted, the verdict is the utilitarian's only. -/
theorem surveillance_shallow :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G (6/5) hon ∧
        (∀ T, C.value T id lS < C.value T id lR) ∧
        (∀ T, C.value T (fun x => min x (-1/4)) lR < C.value T (fun x => min x (-1/4)) lS) ∧
        C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSS (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ (6/5) honSS := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSS true s b - wSS false s b) = -(6/5)
      simp [wSS, h0]
      norm_num
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wSS true s b - wSS false s b) = honSS s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wSS, honSS]
        norm_num
      · simp [Fin.sum_univ_three, wSS, honSS]
        norm_num
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSS]
  have hM : ∀ T, C.value T (fun x => min x (-1/4)) false < C.value T (fun x => min x (-1/4)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSS]
  exact ⟨C, true, false, univ, honSS, mk3_badMinority _ _ _, hE, hU, hM,
    (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min (-1/4))
      (Filter.Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))⟩

/-! ### Recording and review of force (005.13 (b)) -/

/-- Model RC: person 0 is the officer. Without recording (`false`), in the state in which it is bad it abuses force
against person 1 (−3), and review cannot prove it (`unrecorded_undeters`). With recording (`true`) the abuse is proved
and deterred (`abuse_deterred_iff`); the recording costs every being 1/4, from general revenue. -/
noncomputable def wRC (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then -1/4 else (if s.1 = 0 ∧ b = 1 then -3 else 0)

/-- **Recording is required (model RC; every chooser, G3).** The move from recording to none is banded at `−1, 0`
(the abused person's loss deep, the saving of the cost shallow) with a negative net gain, so recording is superior for
every chooser: the law without it is not justified, the law with it is. -/
theorem recording_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law),
      BadMinority C ∧ Contract.Banded C lN lR (-1) 0 ∧ C.Superior lR lN ∧ ¬ C.Justified lN ∧
        C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRC (fun _ _ _ => ()) (fun _ _ => True)
  have hB : Contract.Banded C false true (-1) 0 := by
    intro s b
    show (wRC false s b < wRC true s b → wRC false s b ≤ -1 ∧ wRC true s b ≤ 0) ∧
      (wRC true s b < wRC false s b → -1 ≤ wRC true s b ∧ 0 ≤ wRC false s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wRC]
  have hnet : ∀ᶠ T in atTop, Contract.netGain C false true T < 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wRC]
  have hsup : C.Superior true false := Contract.superior_of_banded hB (by norm_num) hnet
  exact ⟨C, false, true, mk3_badMinority _ _ _, hB, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)⟩

/-! ### Entrapment (005.16) -/

/-- Model EN: three laws. In the state `(j, ·)` person `j` is bad and ready to harm `j + 1` (by 2); person `j + 2` is
good and would offend only under an inducement above the ordinary offer. Law 0: no stings; the harm falls. Law 1:
stings at ordinary offers, with the entrapment defence; `j` is caught first (a sanction of 1), nobody else is touched.
Law 2: stings without limit; `j` is caught, and `j + 2` is induced and convicted (a sanction of 1). -/
noncomputable def wEN (l : Fin 3) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = 0 then (if b = s.1 + 1 then -2 else 0)
  else if l = 1 then (if b = s.1 then -1 else 0)
  else (if b = s.1 ∨ b = s.1 + 2 then -1 else 0)

/-- **The entrapment defence, with stings at ordinary offers, is the one justified law (model EN; every chooser, G3).**
Stings at ordinary offers are superior to none (the pair shift of the ready offender and its victim), and the defence
is superior to stings without limit (Pareto: the induced being is spared, nobody loses). -/
theorem entrapment_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lO lU : C.Law) (off vic : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lN lO off vic ∧ C.Superior lO lU ∧ ¬ C.Justified lN ∧
        ¬ C.Justified lU ∧ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit (Fin 3) Unit wEN (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Contract.PairShift C 0 1 (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inl ?_⟩⟩
    · show wEN 0 s (s.1 + 1) ≤ wEN 1 s s.1 ∧ wEN 0 s (s.1 + 1) ≤ wEN 1 s (s.1 + 1) ∧
        wEN 0 s s.1 + wEN 0 s (s.1 + 1) ≤ wEN 1 s s.1 + wEN 1 s (s.1 + 1)
      rcases s with ⟨j, u⟩
      fin_cases j <;> norm_num [wEN]
    · show wEN 0 s b ≤ wEN 1 s b
      rcases s with ⟨j, u⟩
      fin_cases j <;> fin_cases b <;> simp_all [wEN]
    · show wEN 0 ((0 : Fin 3), ()) 0 + wEN 0 ((0 : Fin 3), ()) (0 + 1) <
        wEN 1 ((0 : Fin 3), ()) 0 + wEN 1 ((0 : Fin 3), ()) (0 + 1)
      norm_num [wEN]
  have hle : ∀ s b, C.welfare 2 s b ≤ C.welfare 1 s b := fun s b => by
    show wEN 2 s b ≤ wEN 1 s b
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wEN]
  have hlt : ∃ s b, C.welfare 2 s b < C.welfare 1 s b :=
    ⟨((0 : Fin 3), ()), 2, by show wEN 2 ((0 : Fin 3), ()) 2 < wEN 1 ((0 : Fin 3), ()) 2; norm_num [wEN]⟩
  have hD := entrapment_defence_superior (C := C) (lU := 2) (lD := 1) (Set.mem_univ _) hle hlt
  have h0 := hS.superior
  refine ⟨C, 0, 1, 2, _, _, mk3_badMinority _ _ _, hS, hD.1, hS.not_justified (Set.mem_univ _), hD.2,
    Set.mem_univ _, fun l' _ hl' => ?_⟩
  fin_cases l'
  · exact Contract.superior_asymm h0 hl'
  · exact Contract.superior_irrefl _ hl'
  · exact Contract.superior_asymm hD.1 hl'

/-! ### Police strikes (Lex.Employment's open case) -/

/-- Model PS: person 0 stands for those who pay the police, person 1 is an officer, person 2 a third party. Under both
laws the officer's pay rises by 1 at the payers' cost (the strike's bargain, or the independent award). Under the strike
right (`true`) no minimum service is possible: in the state `(j, ·)` the bad actor `j` harms `j + 1` by 2 while the
police are out. Under the ban with an award (`false`) nobody is harmed. -/
noncomputable def wPS (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  (if b = 0 then -1 else if b = 1 then 1 else 0) - (if l ∧ b = s.1 + 1 then 2 else 0)

/-- **A police strike right is rejected where an award replicates the bargain (model PS; every chooser, G3).** The pair
shift holds (payer and officer no better off under the strike right, the third party worse off where harmed), so the
ban with the award is superior, the strike right is not justified, and the ban is. -/
theorem strike_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lA : C.Law) (emp off : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lS lA emp off ∧ ¬ C.Justified lS ∧ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Contract.PairShift C true false (fun _ => 0) (fun _ => 1) := by
    refine ⟨fun _ => (by decide : (0 : Fin 3) ≠ 1), fun _ => rfl, fun s => Or.inl ?_, fun s b h1 h2 => ?_,
      ⟨((1 : Fin 3), ()), Or.inr ⟨2, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ?_⟩⟩⟩
    · show wPS true s 0 ≤ wPS false s 0 ∧ wPS true s 1 ≤ wPS false s 1
      rcases s with ⟨j, u⟩
      fin_cases j <;> norm_num [wPS]
    · show wPS true s b ≤ wPS false s b
      rcases s with ⟨j, u⟩
      fin_cases j <;> fin_cases b <;> norm_num [wPS]
    · show wPS true ((1 : Fin 3), ()) 2 < wPS false ((1 : Fin 3), ()) 2
      norm_num [wPS]
  exact ⟨C, true, false, _, _, mk3_badMinority _ _ _, hS, hS.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hS.superior)⟩

/-- Model PN: as model PS, but the award gives the officer nothing (it stays at 0, the payers at 2), while the strike
would win it 1 at the payers' cost (they fall to 1); the third party is at 2. The harm while the police are out is only
1/2. -/
noncomputable def wPN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then 2 else 1) - (if b = s.1 + 1 then 1/2 else 0) else (if b = 1 then 0 else 2)

/-- **Where the award gives the officers less and the harm is shallow, the choosers split (model PN; G3).** The
utilitarian strictly prefers the ban (the strike's gain to the officer is a transfer, its harm a net loss); the cautious
chooser `min (·, 1/2)` strictly prefers the strike right (the officer is the worst off under the ban); both laws are
justified. So the derivation of `policeStrike_not_justified` needs the award to give the officers no less, and
`policeStrike_weighing` needs deep losses. -/
theorem strike_split :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lA : C.Law),
      BadMinority C ∧ (∀ s, C.welfare lA s 1 < C.welfare lS s 1) ∧ (∀ T, C.value T id lS < C.value T id lA) ∧
        (∀ T, C.value T (fun x => min x (1/2)) lA < C.value T (fun x => min x (1/2)) lS) ∧
        C.Justified lS ∧ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPN (fun _ _ _ => ()) (fun _ _ => True)
  have hO : ∀ s, C.welfare false s 1 < C.welfare true s 1 := fun s => by
    show wPN false s 1 < wPN true s 1
    rcases s with ⟨j, u⟩
    fin_cases j <;> norm_num [wPN]
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPN]
  have hM : ∀ T, C.value T (fun x => min x (1/2)) false < C.value T (fun x => min x (1/2)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPN]
  exact ⟨C, true, false, mk3_badMinority _ _ _, hO, hU, hM,
    (mk3_justified_iff _ _ _ true).2 (Contract.not_superior_of_lt (chooser_min (1/2))
      (Filter.Eventually.of_forall hM)),
    (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))⟩

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mkO := Worlds.mkO
@[deprecated (since := "2026-12-11")] alias holderO := Worlds.holderO
@[deprecated (since := "2026-12-11")] alias mkO_welfare := Worlds.mkO_welfare
@[deprecated (since := "2026-12-11")] alias mkO_bad := Worlds.mkO_bad
@[deprecated (since := "2026-12-11")] alias mkO_value := Worlds.mkO_value
@[deprecated (since := "2026-12-11")] alias mkO_badMinority := Worlds.mkO_badMinority
@[deprecated (since := "2026-12-11")] alias mkO_justified_iff := Worlds.mkO_justified_iff
@[deprecated (since := "2026-12-11")] alias ctrlO := Worlds.ctrlO
@[deprecated (since := "2026-12-11")] alias holders_differ := Worlds.mkO_holders_differ

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias prevented_zero_of_together := Checks.prevented_zero_of_together
@[deprecated (since := "2026-12-11")] alias dependent_warrant_not_superior := Checks.dependent_warrant_not_superior
@[deprecated (since := "2026-12-11")] alias measureThr := DueProcess.measureThr
@[deprecated (since := "2026-12-11")] alias tOf_eq := DueProcess.tOf_eq
@[deprecated (since := "2026-12-11")] alias measureThr_id := DueProcess.measureThr_id
@[deprecated (since := "2026-12-11")] alias measureThr_mono := DueProcess.measureThr_mono
@[deprecated (since := "2026-12-11")] alias badCount := Contract.badCount
@[deprecated (since := "2026-12-11")] alias badCount_nonneg := Contract.badCount_nonneg
@[deprecated (since := "2026-12-11")] alias sum_badCount := Contract.sum_badCount

end Lex.Policing
