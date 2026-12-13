/-
Lex.WarLaw: the law of armed conflict (jus in bello) and international crimes, derived from the veil.
Moved to the core: premise S (`Spares`,
with `paretoBetter`, `superior`, `not_justified`, `toWar`) to the core as `Contract.Spares` (one premise with
Lex.International's `War`: `International.War.toSpares`); `half_le_bound_iff` and `ban_not_derived_G3` to the core
beside `Contract.Exception` (Lex.PersonalRights' rules against standards, moved there too); the "a zero chance of
sanction deters nothing" theorems below are now proved by the core's `Lex.zero_chance_undeters` and
`Lex.zero_chance_pays`. The scope of the sacrifice rule is stated in the docstring of `Contract.SacrificeRule`.
Imports Lex.Defences (it brings Lex.CriminalProcedure, Lex.PersonalRights, Lex.Evidence, Lex.CriminalGeneral,
Lex.Criminal, Lex.Proportionality, Lex.Lineages) and Lex.AIGovernance (it brings Lex.SpecialPart,
Lex.International, Lex.LongRun, Lex.Bottlenecks, Lex.Concentration, Lex.Catastrophe). Lex.Treaties is NOT imported: its `immunity_undeters` is restated here as `immune_undeterred`. Lex.Peace
(jus ad bellum) is neither imported nor restated: when force may be used at all is its question; this
module takes the conflict as given and asks how it may be fought, and who answers for crimes in it.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean" means hypotheses on real numbers, no veil, under premise I (a self-interested being acts
when what it gains exceeds what it expects to bear). Every model is a `Contract` over three persons of any kinds but
animals (`Worlds.mk3`), one bad actor per state, so bad actors are a minority (G3); every theorem about a model
holds whatever the persons' kinds (human, AI in cyberspace or as a robot, merged being).

Articles 005.47, 006.63 (armed-conflict part), 008.08 (c) (officials), 008.35, 008.43, 008.44.

WHAT IS DERIVED
1. Jus in bello as Pareto improvements (008.43 (a)). Behind the veil one may be a civilian, a combatant or a prisoner on
   either side. A rule that spares beings harm without changing what any being gets otherwise (in particular, without
   changing which side wins) is superior for every chooser and its absence is not justified (premise S, `Spares`:
   `Spares.superior`, `Spares.not_justified`). Readings: distinction, precaution and humane treatment
   (`restraint_superior`); superfluous injury (`superfluous_rejected`, 008.43 (c)); reprisals against protected beings
   where individual liability deters as well (`reprisals_rejected`); capture rather than kill where capture neutralizes
   as well at no added risk (`capture_superior`, the rule of least sufficient force, in war). Model RS (consistent); model RN
   (the clause "nothing else changes" is needed: a restraint that decides the war is not derived).
2. Prisoners and quarter. A self-interested combatant surrenders when captivity is worth at least fighting on; humane
   treatment widens surrender (`humane_widens_surrender`); denying quarter leaves none (`no_quarter_no_surrender`). At
   the veil, quarter with detention costs paid by others is preferred by every chooser where a payer ends no lower than
   the prisoner killed (`quarter_superior`, Lex.Defences' `PairShift` read for payer and prisoner; model Q; the cost
   clause needed, model Q1). Torture and coercive interrogation of prisoners: the torture rule (`prisoner_torture_rule`, reading of
   `PersonalRights.torture_rule_superior`).
3. Proportionality as the Hand rule, and its constraint by the sacrifice rule (008.43 (b)).
   (a) In doubt, civilian (AP I 50 (1)): an object is attacked only if the belief that it is a military objective is
       at least the Hand threshold `d / (d + a)`; that threshold is at least one half exactly when a mistaken strike
       costs at least the advantage (`half_le_handBelief_iff`, `doubt_civilian`).
   (b) Incidental harm: the utilitarian prefers a law permitting proportionate attacks under review to a ban on any
       attack with incidental harm exactly when the honest net gain exceeds the expected abuse
       (`Contract.Exception` read for attacks: `hand_util_iff`, `hand_not_beaten`). Review that verifies the
       military objective cuts the abuse to `(1 − v) A`; where that is at most the honest gain per good state, the abuse
       bound is at least one half, beyond the reach of G3 (`bound_anti`, `half_le_bound_iff`, `reviewed_bound_ge_half`):
       the rule "never" is NOT derived for incidental harm to a verified objective (`ban_not_derived_G3`, general
       axiom system; model IN: G3, the Hand law justified, the ban not superior). An absolute ban would make shielding pay: the aggressor whose objectives are
       shielded faces no defence (`shielding_defeats_ban`), while the Hand rule keeps deterrence
       (`hand_keeps_deterrence`).
   (c) Attacks directed at non-combatants, and harm whose advantage flows THROUGH the harm to non-combatants (terror,
       coercion, starvation as a method, using them as means), are the sacrifice rule's case: the claim is unverifiable, so under G the
       exception is abused and the rule is derived above the bound (`means_rule_superior`, reading of
       `Defences.sacrifice_rule_superior`), and absolute below it (the sacrifice rule). In the Hand rule only the advantage from the
       objective counts: `counted`, `b41_proportionate`, `b41_stricter`.
   (d) Precaution (AP I 57): among means of equal advantage, the one with least incidental harm (`restraint_superior`).
4. Superfluous injury and indiscriminate weapons (008.43 (c)): a weapon that adds suffering for no military effect is
   rejected (every chooser, `superfluous_rejected`); a class whose every use fails the Hand rule allows no lawful use
   (`class_has_no_lawful_use`), so the class ban gives the same conduct without the cost of case-by-case review.
5. Reciprocity (008.43 (d)): in the repeated game a side complies when `(1 − δ)(g − σ) ≤ δ (R − P)`; individual
   liability `σ` widens compliance (`liability_widens`); a bad leader, who values mutual violation (malice), is not held
   by reciprocity at all (`reciprocity_fails_bad`) but is by liability (`liability_deters_bad`). Hence individual
   criminal liability (§8) where reciprocity fails; reprisals against protected beings are rejected (§1).
6. Combatants and command. The combatant privilege is marginal deterrence: if fighting at all is punished as much as a
   war crime, nothing deters the war crime (`no_privilege_no_marginal`); with the privilege, the sanction for the war
   crime deters (`privilege_deters`). Command responsibility: a commander that does not answer for crimes it fails to
   prevent tolerates them whenever tolerating pays (`unliable_commander_tolerates`); liability deters
   (`liable_commander_prevents`). Superior orders excuse only within duress (`orders_duress_excuse`,
   `order_alone_no_excuse`, `order_excuse_undeters`); a mistake about an order's lawfulness only if unavoidable
   (`order_learns_iff`).
7. Autonomous weapons, AI combatants, cyber operations (008.44, 006.63).
   (a) The controller answers: a controller that does not answer for its weapon deploys it whenever that pays
       (`delegation_undeters`). Expected misidentification harm is no worse than a human operator's exactly when the error
       rate is no worse (`misid_le_iff`); the better-discriminating system is superior and a rule requiring the worse one
       is not justified (`autonomy_superior`, a `Spares` reading), in either direction. Weapons review as verification:
       the slip of `N` deployments is at most `N σ` (`review_slip_le`); an independent reviewer is superior to the
       developer's own where `(1 − π p²) c < π p (1 − p) H` (`independent_review_superior`).
   (b) AI combatants: rules attaching to a combatant's kind rather than its conduct are not superior to their mirror
       (`combatant_rules_kind_blind`); quarter and the privilege hold for every being whatever its kind (the theorems
       above carry no hypothesis on kinds).
   (c) Cyber operations by effects: a rule that sanctions only kinetic means is evaded by the cyber route
       (`means_rule_evaded`); a rule on effects deters both (`effects_rule_deters`); two laws with the same effects on
       every being in every state get the same verdict (`same_effects_same_verdict`), so the classification follows the
       effects, and harm to the hardware of a being living in cyberspace is harm to the being.
8. International crimes (005.47, 008.35, 008.08 (c)).
   (a) Those who control a polity's force control its courts: their own polity's chance of sanction is nil and they are
       not deterred (`captured_court_undeters`); a court above the polity deters iff its chance reaches `g / (g + k)`
       (`level_above_deters_iff`). Complementarity: the polity's courts first where able deters at least as the court
       above alone and costs no more (`complementarity_deters`, `complementarity_cheaper`,
       `complementarity_keeps_deterrence`).
   (b) No immunity: an immune official is not deterred (`immune_undeterred`); at the veil, immunity is
       `Contract.Exception` with the negotiation it protects as honest use and the crimes it lets through as abuse:
       the rule "no immunity" is superior above the bound (`no_immunity_superior`, every chooser, deep losses) and for
       every chance of being bad once arrest of a sitting official needs an independent court's warrant, which removes
       the negotiation loss (`no_immunity_superior_of_warrant`). The warrant makes pretextual arrest need two bad
       offices, `p² < p` (`warrant_keeps_travel`, `warrant_strictly_widens`). Model IM. The rule of no immunity is confirmed and
       qualified.
   (c) Limitation: the limitation rule stands (no imprescriptible class), and is read for international crimes: a clock running from
       the act is defeated by holding power (`tenure_defeats_act_clock`); a clock running from the end of power, or from
       reach, keeps the sanction (`reach_clock_keeps_sanction`); disqualification from office and from control of force
       has lasting protective value and is never barred (`disqualification_never_barred`).
   (d) Superior orders: §6.
   (e) Aggression: the crime is the use of force barred by the ad bellum rule, which is Lex.Peace's.

PREMISES INTRODUCED, EACH CONSISTENT AND NEEDED
- S (`Spares`): consistent with G3 (`Models.restraint_model`); its clause "nothing else changes" needed
  (`Models.decisive_restraint_model`).
- `Contract.PairShift` read for quarter: consistent (`Models.quarter_model`); the cost clause needed
  (`Models.costly_quarter_model`).
- `Contract.Exception` read for incidental harm under review: consistent with the Hand law justified
  (`Models.incidental_model`); read for immunity: consistent with the rule superior (`Models.immunity_model`). Its bound
  needed: `PersonalRights.Models.bomb_model`; deep losses needed: `PersonalRights.Models.shallow_model`.
- Clean hypotheses are stated inline.

NOT DERIVABLE, AND THE SUGGESTED RANK
- The numbers: the value of military advantage in lives, the review's miss chance, the greatest admissible sanction, the
  periods. Forms derived; numbers DEFAULTs below the veil.
- Whether the sacrifice rule reaches incidental harm. Derived: the abuse argument behind it does not reach incidental harm to a
  verified objective (model IN). Read literally ("killing or gravely harming a being that is neither an attacker nor
  the source of the danger"), the rule bars every attack with expected incidental death, defence included. The
  code reads the sacrifice rule as covering harm as a means and attacks directed at non-combatants; no new rule is added.
- Occupation (008.43): [NOT YET DERIVED]; suggested route: the occupant as guardian of the occupied
  (Lex.Family's guardianship), bound by the code's rights.
- Universal jurisdiction is Lex.ConflictOfLaws' (005.46 (c)); aggression's definition is Lex.Peace's.
-/
import Lex.Defences
import Lex.AIGovernance

open Finset Filter

namespace Lex.WarLaw

open Contract (superior_irrefl superior_asymm not_superior_of_lt superior_of_paretoBetter Spares half_le_bound_iff)

/-! ## 1. Jus in bello as Pareto improvements (008.43 (a), (c)) -/

section Spares

variable {W : World} {C : Contract W}

/-- **(008.43 (a), (d)) Distinction, precaution and humane treatment (every chooser).** `lU` lets the war be fought
without the rule; `lR` with it, followed by both sides. Read `Spares C lU lR d`: the rule spares civilians, prisoners
and the wounded on either side the harm `d`, and changes nothing else (which side wins, what combatants get). Then the
rule is superior and fighting without it is not justified. Precaution (AP I 57) is the case of means of equal
advantage: choosing the one with the least incidental harm spares the difference. -/
theorem restraint_superior {lU lR : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lU lR d)
    (hR : lR ∈ C.feasible) : C.Superior lR lU ∧ ¬ C.Justified lU :=
  ⟨h.superior, h.not_justified hR⟩

/-- **(008.43 (c)) Superfluous injury (every chooser).** `lW` allows a weapon that puts combatants out of action no
better than another but adds suffering (`d`, borne by the beings it hits, on either side); `lB` bans it. Read
`Spares C lW lB d`: the ban is superior, and allowing the weapon is not justified. The suffering counts unweighted by
standing (P5), animals with standing included. -/
theorem superfluous_rejected {lW lB : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lW lB d)
    (hB : lB ∈ C.feasible) : C.Superior lB lW ∧ ¬ C.Justified lW :=
  ⟨h.superior, h.not_justified hB⟩

/-- **Reprisals against protected beings are rejected (every chooser).** `lRep` answers a violation by harming the
violating side's civilians or prisoners (a belligerent reprisal); `lInd` answers it by the individual liability of
those who decided it (§8), which deters as well (premise: the same conduct, so nothing else changes). Read
`Spares C lRep lInd d`, `d` the harm the reprisal does to beings who did not decide the violation: individual liability
is superior, reprisals against protected beings not justified. -/
theorem reprisals_rejected {lRep lInd : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lRep lInd d)
    (hI : lInd ∈ C.feasible) : C.Superior lInd lRep ∧ ¬ C.Justified lRep :=
  ⟨h.superior, h.not_justified hI⟩

/-- **Capture rather than kill (every chooser; the rule of least sufficient force, in war).** `lK` allows killing a combatant where capture would put
it out of action as well at no added risk to the capturing side; `lC` requires capture there. Read `Spares C lK lC d`,
`d` the life capture spares: the requirement is superior, and the permission is force beyond the least sufficient. -/
theorem capture_superior {lK lC : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lK lC d)
    (hC : lC ∈ C.feasible) : C.Superior lC lK ∧ ¬ C.Justified lK :=
  ⟨h.superior, h.not_justified hC⟩

/-- **(008.44 (a)) The better-discriminating weapon (every chooser), in either direction.** `lX` requires the system
that misidentifies more (an autonomous one whose verified error rate in distinction is worse than a human operator's,
or a human operator where the autonomous system's verified error rate is better), `lY` the one that misidentifies less,
with the same military effect. Read `Spares C lX lY d`, `d` the incidental harm of the extra misidentifications: `lY`
is superior and `lX` not justified. So neither "autonomy always" nor "a human always" is derived: the rule follows the
verified error rates (`misid_le_iff`). -/
theorem autonomy_superior {lX lY : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lX lY d)
    (hY : lY ∈ C.feasible) : C.Superior lY lX ∧ ¬ C.Justified lX :=
  ⟨h.superior, h.not_justified hY⟩

end Spares

/-! ## 2. Prisoners and quarter -/

section Quarter

/-- A combatant surrenders when what it expects in captivity, `uP`, is at least what it expects fighting on, `uF`. -/
def Surrenders (uP uF : ℝ) : Prop := uF ≤ uP

/-- **Humane treatment widens surrender (clean, I).** If captivity is worth more (`uP ≤ uP'`), every combatant that
would surrender still does, and more do: fewer fight to the end, and fewer die on both sides. -/
theorem humane_widens_surrender {uP uP' : ℝ} (h : uP ≤ uP') :
    {uF : ℝ | Surrenders uP uF} ⊆ {uF | Surrenders uP' uF} :=
  fun _ hu => le_trans hu h

/-- **No quarter, no surrender (clean, I).** Where a captive is killed (captivity worth the death `−D`), a combatant
surrenders only if fighting on is worth no more than certain death: any chance of surviving the fight keeps it
fighting. -/
theorem no_quarter_no_surrender {D uF : ℝ} (h : -D < uF) : ¬ Surrenders (-D) uF :=
  not_le.2 h

variable {W : World} {C : Contract W}

/-- **Quarter (every chooser weakly, the utilitarian strictly).** `lK` allows killing those who surrender or are hors de
combat; `lQ` requires that they be detained, the cost of detention paid by others (the detaining polity's members).
Read Lex.Defences' `PairShift C lK lQ pay pr`: in each state the prisoner `pr s` killed under `lK` ends no higher than
the payer `pay s` ends under `lQ`, the payer's cost is no greater than the life it spares, and every other being is no
worse off (detention puts the prisoner out of action as well). Then quarter is superior and denying it is not
justified. Nothing here depends on the prisoner's kind: for an AI prisoner, deleting its last copy is a killing,
and detention is control of its capability (network, actuators), not suspension. -/
theorem quarter_superior {lK lQ : C.Law} {pay pr : C.State → W.Being} (h : Contract.PairShift C lK lQ pay pr)
    (hQ : lQ ∈ C.feasible) : C.Superior lQ lK ∧ ¬ C.Justified lK :=
  ⟨h.superior, h.not_justified hQ⟩

/-- **Torture and coercive interrogation of prisoners: the torture rule (every chooser, deep losses).** Lex.PersonalRights' rule read
for prisoners of war: where an interrogator may torture when it judges this saves more, is bad with chance above the
bound, the information is wrong in a share `e` of the honest uses and the losses are deep, the rule "never" is
superior. Below the bound the rule ranks above the contract (the torture rule). -/
theorem prisoner_torture_rule {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e S D)
    (hu : 0 ≤ PersonalRights.useGain q e S D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e S D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior hE hB hlh hrel hu hA hp

end Quarter

/-! ## 3. Proportionality as the Hand rule, and its constraint by the sacrifice rule (008.43 (b)) -/

section Hand

/-- **(a) In doubt, civilian: the threshold is at least one half exactly when a mistake costs at least the advantage
(clean).** An attacker believes with chance `μ` that an object is a military objective; hitting it brings the
advantage `a > 0` (in the welfare of beings it spares), hitting a civilian object by mistake costs `d ≥ 0`. The Hand
threshold `d / (d + a)` (Lex.Defences' `handBelief`) is at least one half iff `a ≤ d`. -/
theorem half_le_handBelief_iff {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) : 1 / 2 ≤ Defences.handBelief d a ↔ a ≤ d := by
  unfold Defences.handBelief
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **(a) In doubt, civilian (AP I 50 (1); clean).** Where a mistaken strike costs at least the advantage, an attack on
an object believed with chance below one half to be a military objective is not warranted: the expected harm done
exceeds the expected harm averted. -/
theorem doubt_civilian {d a μ : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (had : a ≤ d) (hμ : μ < 1 / 2) :
    ¬ ((1 - μ) * d ≤ μ * a) := by
  rw [Defences.warranted_iff hd ha]
  have := (half_le_handBelief_iff hd ha).2 had
  intro h
  linarith

/-- **(b) Proportionality is the Hand rule (clean).** An attack is proportionate when its expected incidental harm `c`
is at most the advantage it brings. -/
abbrev Proportionate (a c : ℝ) : Prop := c ≤ a

/-- **(c) What the sacrifice rule lets the Hand rule count.** An attack's advantage splits into what it gains from the
military objective, `aObj`, and what it gains THROUGH the harm to non-combatants, `aMeans` (terror, coercion,
starvation as a method, the deaths themselves). Under the sacrifice rule only `aObj` counts (hence the Lean names
`B41Proportionate`, `b41_*`). -/
def counted (aObj _aMeans : ℝ) : ℝ := aObj

/-- **(c) Proportionality under the sacrifice rule**: the incidental harm at most the advantage from the objective
alone. -/
def B41Proportionate (aObj aMeans c : ℝ) : Prop := Proportionate (counted aObj aMeans) c

/-- **(c) The sacrifice rule makes the Hand rule stricter, never looser (clean).** An attack proportionate under it is
proportionate on its whole advantage; an attack whose advantage comes partly through the harm itself may pass the plain test and fail
the sacrifice rule's. -/
theorem b41_stricter {aObj aMeans c : ℝ} (hm : 0 ≤ aMeans) (h : B41Proportionate aObj aMeans c) :
    Proportionate (aObj + aMeans) c := by
  unfold B41Proportionate Proportionate counted at *
  linarith

/-- **(c) ... and strictly so where the advantage is all through the harm (clean).** An attack on non-combatants whose
only advantage is the harm itself (`aObj = 0`) with any incidental harm fails the sacrifice rule's test, whatever `aMeans`. -/
theorem b41_means_fails {aMeans c : ℝ} (hc : 0 < c) : ¬ B41Proportionate 0 aMeans c := by
  unfold B41Proportionate Proportionate counted
  linarith

/-- **(b) The bound falls as the abuse rises (clean).** The abuse bound `h / (h + A)` of Lex.PersonalRights is
antitone in the abuse: review that cuts the abuse that slips through to `A' ≤ A` raises the bound. -/
theorem bound_anti {h A A' : ℝ} (h0 : 0 ≤ h) (hA' : 0 < A') (hAA : A' ≤ A) : h / (h + A) ≤ h / (h + A') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **(b) Under review that verifies the objective, the derivation of "never" cannot reach G3's chances (clean).** A bad
commander's pretextual attack slips through review with chance `1 − v`; the abuse is `(1 − v) A`. If that is at most
the honest gain `h` per good state, the bound is at least one half, while G3 puts every chance of being bad below one
half: Lex.PersonalRights' derivation of an absolute rule does not apply. -/
theorem reviewed_bound_ge_half {h A v : ℝ} (h0 : 0 ≤ h) (hpos : 0 < (1 - v) * A) (hle : (1 - v) * A ≤ h) :
    1 / 2 ≤ h / (h + (1 - v) * A) :=
  (half_le_bound_iff h0 hpos).2 hle

variable {W : World} {C : Contract W}

/-- **(b) The utilitarian's account of the Hand rule under G (exact).** Read `Contract.Exception C lS lR o G A hon`
for attacks: `lS` lets the commander `o` attack where it judges the attack proportionate, under review; `lR` bans every
attack with incidental harm. In the states where `o` is good the honest use brings `hon s` (lives spared net of the
incidental harm); where it is bad, its pretextual attacks that slip through review cost `A`. The utilitarian prefers
the ban exactly when the abuse outweighs the honest use. -/
theorem hand_util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔
      Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

/-- **(b) Where the honest use outweighs the reviewed abuse, the ban is not superior to the Hand rule** (the
utilitarian strictly prefers the Hand rule). So the veil does not give "never attack with incidental harm" there. -/
theorem hand_not_beaten {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon)
    (hgt : Contract.pBad C o * A < Contract.honestTotal C o hon) : ¬ C.Superior lR lS :=
  not_superior_of_lt chooser_id (hE.netGain_eq.mono fun T hT => by
    have := Contract.value_id_sub (C := C) lS lR T
    linarith)

/-- **(b) An absolute ban on incidental harm makes shielding pay (clean, I).** If no attack may harm a civilian, an
aggressor that places civilians at its objectives faces no defence (chance 0), so its attack pays for every gain
`g > 0`: the ban rewards the bad actor (G) who shields. Proved by the core's `Lex.zero_chance_pays`. -/
theorem shielding_defeats_ban {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

/-- **(b) The Hand rule keeps deterrence (clean, I).** Where defence against shielded objectives stays lawful when
proportionate, and its chance `π` reaches `g / (g + k)`, the attack does not pay. -/
theorem hand_keeps_deterrence {π g k : ℝ} (hgk : 0 < g + k) (hπ : g / (g + k) ≤ π) :
    International.attackGain π g k ≤ 0 :=
  (International.deterred_iff_threshold hgk).2 hπ

/-- **(c) Attacks directed at non-combatants, and harm as a means: the sacrifice rule's case (every chooser, deep losses).** Read
Lex.Defences' `sacrifice_rule_superior` for war: an exception "attack non-combatants where you judge it saves more" is
unverifiable (the advantage is claimed to come through the harm itself, so there is no objective to verify), a bad
commander uses it for malice, and above the bound the rule "never" is superior for every chooser. Below the bound it
ranks above the contract (the sacrifice rule). -/
theorem means_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  Defences.sacrifice_rule_superior hE hB hlh hrel hu hA hp

end Hand

/-! ## 4. Indiscriminate classes of weapons (008.43 (c)) -/

section Classes

/-- **A class whose every use fails the Hand rule has no lawful use (clean).** If every use `i` of a weapon class
causes more expected incidental harm than its advantage (it cannot be aimed), no use passes case by case: a ban of the
class gives the same conduct without the cost of reviewing each use (Lex.Simplicity). -/
theorem class_has_no_lawful_use {ι : Type*} (U : Finset ι) (a c : ι → ℝ) (h : ∀ i ∈ U, a i < c i) :
    U.filter (fun i => Proportionate (a i) (c i)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro i hi hp
  unfold Proportionate at hp
  linarith [h i hi]

end Classes

/-! ## 5. Reciprocity and its limit (008.43 (d)) -/

section Reciprocity

/-- **Compliance in the repeated game.** A side gains `g` once by violating; the other side then reverts for good, so
it loses `R − P` per period (mutual compliance against mutual violation), discounted at `δ`; it bears the expected
individual sanction `σ` of its decision-makers. It complies when `(1 − δ)(g − σ) ≤ δ (R − P)`. -/
def Complies (δ g R P σ : ℝ) : Prop := (1 - δ) * (g - σ) ≤ δ * (R - P)

/-- **Individual liability widens compliance (clean).** -/
theorem liability_widens {δ g R P σ σ' : ℝ} (hδ : δ ≤ 1) (hσ : σ ≤ σ') (h : Complies δ g R P σ) :
    Complies δ g R P σ' := by
  unfold Complies at *
  nlinarith [mul_nonneg (sub_nonneg.2 hδ) (sub_nonneg.2 hσ)]

/-- **Reciprocity does not hold a bad leader (clean, G).** A bad leader's payoff counts its malice from the other
side's suffering, so it values mutual violation at least as much as mutual compliance (`R − P ≤ 0`): without
individual liability it violates for any gain. -/
theorem reciprocity_fails_bad {δ g R P : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hRP : R - P ≤ 0) (hg : 0 < g) :
    ¬ Complies δ g R P 0 := by
  unfold Complies
  intro h
  nlinarith [mul_pos (sub_pos.2 hδ) hg, mul_nonpos_of_nonneg_of_nonpos hδ0 hRP]

/-- **Individual liability holds it (clean).** A sanction with `(1 − δ) g + δ (P − R) ≤ (1 − δ) σ` makes even a bad
leader comply. -/
theorem liability_deters_bad {δ g R P σ : ℝ} (hσ : (1 - δ) * g + δ * (P - R) ≤ (1 - δ) * σ) :
    Complies δ g R P σ := by
  unfold Complies
  nlinarith

end Reciprocity

/-! ## 6. Combatants, command and orders -/

section Command

/-- **No combatant privilege, no marginal deterrence (clean).** A combatant who may be punished for fighting at all
with the greatest sanction `Smax` gains nothing by keeping to the law of war: the extra expected sanction for a war
crime, `p (S1 − S0)`, is at most zero, so it commits the war crime for any gain. -/
theorem no_privilege_no_marginal {p S0 S1 Smax g : ℝ} (hp : 0 ≤ p) (h0 : S0 = Smax) (h1 : S1 ≤ Smax)
    (hg : 0 < g) : p * (S1 - S0) < g := by
  subst h0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.2 h1)]

/-- **With the privilege the sanction for the war crime deters (clean).** Lawful fighting unsanctioned (`S0 = 0`), the
war crime is not committed where its expected sanction is at least its gain. -/
theorem privilege_deters {p S1 g : ℝ} (h : g ≤ p * S1) : ¬ p * (S1 - 0) < g := by
  rw [sub_zero]
  exact not_lt.2 h

/-- **A commander that does not answer tolerates (clean).** A commander saves the cost `k` of preventing and punishing
its subordinates' crimes and may gain `g` from them; with no liability for failing to prevent them its expected
sanction is nil, so it tolerates them whenever `0 < g + k`. -/
theorem unliable_commander_tolerates {p g k : ℝ} (h : 0 < g + k) : p * 0 < g + k := by
  rw [mul_zero]
  exact h

/-- **Command responsibility deters (clean).** Liable for crimes it knew or should have known of and failed to prevent
or punish, with `g + k ≤ p S`, the commander prevents them. -/
theorem liable_commander_prevents {p S g k : ℝ} (h : g + k ≤ p * S) : ¬ p * S < g + k :=
  not_lt.2 h

/-- **(008.35 (d)) Superior orders excuse only within duress (clean).** A threat `T` above what the greatest admissible
sanction deters cannot be deterred (Lex.Defences' `duress_undeterrable`), so punishing compliance under it is idle. -/
theorem orders_duress_excuse {T p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hT : p * Smax < T) : p * S < T :=
  Defences.duress_undeterrable hp hS hT

/-- **(008.35 (d)) An order alone is no excuse (clean).** Where the consequence of disobeying, `T`, is outweighed by
the sanction, the subordinate refuses (Lex.Defences' `minor_threat_deterred`). -/
theorem order_alone_no_excuse {T p S : ℝ} (h : T ≤ p * S) : ¬ p * S < T :=
  Defences.minor_threat_deterred h

/-- **(008.35 (d)) If orders excused, nothing would deter (clean).** A subordinate excused by the order alone faces no
sanction, so it obeys an unlawful order for any gain `g > 0` (career, approval); with the commander immune too (§8),
the chain of command would launder every crime. Proved by the core's `Lex.zero_chance_undeters`. -/
theorem order_excuse_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g :=
  Lex.zero_chance_undeters hg

/-- **(008.35 (d)) A mistake about an order's lawfulness (clean).** Unsure (with chance `u`) whether an order worth `g`
to obey is unlawful, a subordinate learns the law at cost `k` exactly when `k < u (p S − g)` (Lex.Defences'
`learns_iff`). Where an order is manifestly unlawful the cost of knowing is nil, so only an unavoidable mistake
excuses. -/
theorem order_learns_iff {g u k p S : ℝ} :
    g - u * (p * S) < (1 - u) * g - k ↔ k < u * (p * S - g) :=
  Defences.learns_iff

end Command

/-! ## 7. Autonomous weapons, AI combatants, cyber operations (008.44, 006.63) -/

section Autonomy

/-- **(a) Delegation to a machine is no immunity (clean).** A controller that does not answer for what its weapon does
faces no sanction, so it deploys a weapon that violates the law of war whenever that gains it anything; liability as
for its own act closes the route (Lex.Policing's `robot_route_closed`, domestic). Proved by the core's `Lex.zero_chance_undeters`. -/
theorem delegation_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g :=
  Lex.zero_chance_undeters hg

/-- **(a) Error rates decide (clean).** Over `n` engagements, each harming a non-combatant `h` when it misidentifies,
the expected incidental harm of a system with error rate `eA` is no worse than a human operator's (`eH`) exactly when
`eA ≤ eH`. -/
theorem misid_le_iff {eA eH n h : ℝ} (hnh : 0 < n * h) : eA * (n * h) ≤ eH * (n * h) ↔ eA ≤ eH := by
  constructor
  · intro hle
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hnh]
  · intro hle
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hnh.le]

/-- **(a) Weapons review as verification: the slip of `N` deployments (clean).** A review that misses a defect with
chance `σ` per deployment lets one slip in `N` deployments with chance at most `N σ` (Lex.AIGovernance's
`slip_le_runs`): every review regime states its miss chance, and the deployments it covers. -/
theorem review_slip_le {σ : ℝ} (h1 : σ ≤ 1) (N : ℕ) : 1 - (1 - σ) ^ N ≤ N * σ :=
  AIGovernance.slip_le_runs h1 N

variable {W : World} {C : Contract W}

/-- **(a) An independent reviewer is superior to the developer's own (every chooser; progressive cost).** Lex.AIGovernance's
`independent_evaluator_superior` read for AP I 36: a review by an office under different control lets a defect slip
with chance `π p²` instead of `π p`; where `(1 − π p²) c < π p (1 − p) H` the independent review is superior. -/
theorem independent_review_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  AIGovernance.independent_evaluator_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

open Classical in
/-- **(b) AI combatants: no rule by kind (every chooser; G2).** A rule whose outcome turns on the conduct of the
combatant `x` (an AI, say) and its mirror turning on `y` (a human) are not superior to each other: by G2 each is bad
with the same chance (Lex.AIGovernance's `ai_control_alike`). So an AI combatant with standing has the rights and
duties of any combatant (the privilege, quarter, liability); a robot without standing is an object, its controller the
combatant. -/
theorem combatant_rules_kind_blind {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx :=
  AIGovernance.ai_control_alike hx hy hlx hly

end Autonomy

section Cyber

/-- **(c) A rule on means is evaded (clean, I).** An attacker gains `g` from an effect it can reach kinetically at cost
`cK` or by a cyber operation at cost `cC`. A rule that sanctions only the kinetic route (expected sanction `p S`) leaves
the cyber route open: if `cC < g`, the attack pays whatever the sanction. -/
theorem means_rule_evaded {g cK cC p S : ℝ} (hC : cC < g) : 0 < max (g - cK - p * S) (g - cC) :=
  lt_max_of_lt_right (by linarith)

/-- **(c) A rule on effects deters both routes (clean, I).** Sanctioning the effect whatever the means, the attack does
not pay where `g ≤ cK + p S` and `g ≤ cC + p S`. -/
theorem effects_rule_deters {g cK cC p S : ℝ} (hK : g ≤ cK + p * S) (hC : g ≤ cC + p * S) :
    max (g - cK - p * S) (g - cC - p * S) ≤ 0 :=
  max_le (by linarith) (by linarith)

variable {W : World} {C : Contract W}

/-- **(c) The same effects, the same verdict (every chooser).** Two laws that give every being the same welfare in every
state are justified together (core `Contract.justified_congr`): the veil sees effects, not means. So a cyber operation
is a use of force, an attack or a war crime exactly when its effects on beings would make a kinetic one so; and harm
to the hardware of a being living in cyberspace is harm to that being (002.12). -/
theorem same_effects_same_verdict {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l' :=
  Contract.justified_congr hl hf h

end Cyber

/-! ## 8. International crimes (005.47, 008.35, 008.08 (c)) -/

section Crimes

/-- **(a) Those who control a polity's force escape its courts (clean, I).** An official who controls its own polity's
courts faces sanction there with chance 0, so its crime pays for every gain `g > 0`: the polity's check fails exactly
for the gravest crimes. Proved by the core's `Lex.zero_chance_pays`. -/
theorem captured_court_undeters {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

/-- **(a) A court above the polity deters iff it is credible enough (clean, I).** With chance `π` of sanction `k`, a
crime worth `g` does not pay exactly when `π ≥ g / (g + k)` (Lex.International's `deterred_iff_threshold`). -/
theorem level_above_deters_iff {π g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π :=
  International.deterred_iff_threshold hgk

/-- The chance of prosecution under complementarity: the polity's courts act where able (share `a`, chance `πN`), the
court above where they are not (chance `πI`). -/
def compChance (a πN πI : ℝ) : ℝ := a * πN + (1 - a) * πI

/-- The cost of prosecution under complementarity: `cN` where the polity's courts act, `cI` where the court above does. -/
def compCost (a cN cI : ℝ) : ℝ := a * cN + (1 - a) * cI

/-- **(a) Complementarity deters at least as the court above alone (clean).** Where the polity's courts, when able,
prosecute at least as surely (`πI ≤ πN`). -/
theorem complementarity_deters {a πN πI : ℝ} (ha0 : 0 ≤ a) (h : πI ≤ πN) : πI ≤ compChance a πN πI := by
  unfold compChance
  nlinarith

/-- **(a) ... and costs no more (clean).** Where the polity's courts, nearer the facts, prosecute at no greater cost
(`cN ≤ cI`): the smallest able level first (subsidiarity, Const. Art. 111). -/
theorem complementarity_cheaper {a cN cI : ℝ} (ha0 : 0 ≤ a) (h : cN ≤ cI) : compCost a cN cI ≤ cI := by
  unfold compCost
  nlinarith

/-- **(a) Whatever the court above deters, complementarity deters (clean).** -/
theorem complementarity_keeps_deterrence {a πN πI g k : ℝ} (ha0 : 0 ≤ a) (h : πI ≤ πN) (hgk : 0 ≤ g + k)
    (hd : International.attackGain πI g k ≤ 0) : International.attackGain (compChance a πN πI) g k ≤ 0 :=
  International.deterred_mono hgk (complementarity_deters ha0 h) hd

/-- **(b) An immune official is not deterred (clean).** Lex.Treaties' `immunity_undeters`, restated: with immunity the
chance of sanction is 0 and the crime pays for every gain. -/
theorem immune_undeterred {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  captured_court_undeters hg

/-- **(b) A warrant from an independent court keeps official travel (clean).** An official travels to negotiate when
`q (N + H) ≤ N`, `q` the chance of a pretextual arrest (Lex.Treaties' `envoy_sent_iff`). Where an arrest needs a
warrant of an independent court, a pretext needs both the host and the court bad: `q = p²`. Whatever travel happens
without the warrant (`p (N + H) ≤ N`) happens with it. -/
theorem warrant_keeps_travel {p N H : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hNH : 0 ≤ N + H)
    (h : p * (N + H) ≤ N) : p ^ 2 * (N + H) ≤ N := by
  have : p ^ 2 ≤ p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hNH]

/-- **(b) ... and strictly more travel (clean).** With `p = 1/2`, `N = 1`, `H = 2` an official would not travel
without the warrant (`p (N + H) > N`) and does with it (`p² (N + H) ≤ N`). -/
theorem warrant_strictly_widens :
    ∃ p N H : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ N < p * (N + H) ∧ p ^ 2 * (N + H) ≤ N :=
  ⟨1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

variable {W : World} {C : Contract W}

/-- **(b) No immunity for international crimes, above the bound (every chooser, deep losses).** Read
`Contract.Exception C lI lN o G A hon`: `lI` gives the official `o` (a sitting head of state included) immunity
from prosecution for international crimes; `lN` does not. Where `o` is good, immunity brings what it protects, the
negotiation that travel allows (`hon s ≤ h`); where `o` is bad, the crimes it no longer deters cost `A`. With deep
losses and a chance of being bad above `h / (h + A)`, "no immunity" is superior. Since mass crimes dwarf a
negotiation's gain (`h < A`), the bound is below one half, within G3 (`Contract.bound_lt_half_iff`). -/
theorem no_immunity_superior {lI lN : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lI lN o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lI lN lo hi)
    (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) : C.Superior lN lI :=
  hE.rule_superior_above_bound hB hlh hh h0 hA hp

/-- **(b) With the warrant, no immunity for every chance of being bad (every chooser, deep losses).** Where arrest of a
sitting official needs an independent court's warrant, immunity protects no negotiation that the warrant does not
(`hon s ≤ 0`), so "no immunity" is superior whatever the official's chance of being bad. This confirms the rule of no immunity,
with the procedural qualification. -/
theorem no_immunity_superior_of_warrant {lI lN : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lI lN o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lI lN lo hi) (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) :
    C.Superior lN lI :=
  hE.rule_superior_of_useless hB hlh hh hA

/-- **(c) Holding power defeats a clock that runs from the act (clean).** Lex.CriminalProcedure's `power_undeterred`:
an offender who can keep prosecution off beyond the period, by holding power or sanctuary, offends for any gain. -/
theorem tenure_defeats_act_clock {Lim δ : ℕ} {S g : ℝ} (h : Lim < δ) (hg : 0 < g) :
    CriminalProcedure.sanctionAt Lim δ S < g :=
  CriminalProcedure.power_undeterred h hg

/-- **(c) A clock that runs from the end of power, or from reach, keeps the sanction (clean).** Lex.CriminalProcedure's
`discovery_clock`. -/
theorem reach_clock_keeps_sanction (Lim δ : ℕ) (S : ℝ) : CriminalProcedure.sanctionAt (δ + Lim) δ S = S :=
  CriminalProcedure.discovery_clock Lim δ S

/-- **(c) Disqualification from office and from control of force is never barred (clean).** Lex.CriminalProcedure's
`open_of_protection`: where proceedings bring a lasting protective value `Pr` above the cost of their errors at every
age (an offender who may regain control of a polity's force stays dangerous while it lives), they pay at every age,
whatever the discounting. -/
theorem disqualification_never_barred {Er D H β Pr : ℝ} {err : ℕ → ℝ} (hPr : ∀ τ, Er * err τ < Pr)
    (hDH : 0 ≤ D * H) (hβ : 0 ≤ β) (τ : ℕ) : Er * err τ < Pr + D * H * β ^ τ :=
  CriminalProcedure.open_of_protection hPr hDH hβ τ

end Crimes

/-! ## M. Models: three persons, one bad actor per state (G3)

Built with Lex.Worlds' `mk3`: every axiom of `Lex.Axioms` holds and bad actors are a minority
(`Worlds.mk3_badMinority`); the persons' kinds are a parameter (no animals). -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### Model RS: restraint, consistent -/

/-- Model RS: persons 0 and 1 are combatants of the two sides, person 2 a civilian. Without the rule (`false`) the
civilian loses 2; with it (`true`) nothing; the combatants get 1 under either law (the rule does not decide the war). -/
noncomputable def wRS (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then 0 else -2) else 1

/-- **Premise S is consistent, with G3 (model RS).** Whatever the kinds of the three persons, the rule spares the
civilian and changes nothing else; it is justified and fighting without it is not. -/
theorem restraint_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lR : C.Law) (d : C.State → Fin 3 → ℝ),
      BadMinority C ∧ Spares C lU lR d ∧ C.Justified lR ∧ ¬ C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Spares C false true (fun s b => wRS true s b - wRS false s b) := by
    refine ⟨fun s b => ?_, fun s b => ?_, ⟨((0 : Fin 3), ()), 2, ?_⟩⟩
    · show wRS false s b = wRS true s b - (wRS true s b - wRS false s b)
      ring
    · show 0 ≤ wRS true s b - wRS false s b
      fin_cases b <;> norm_num [wRS]
    · show 0 < wRS true ((0 : Fin 3), ()) 2 - wRS false ((0 : Fin 3), ()) 2
      norm_num [wRS]
  exact ⟨C, false, true, _, mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior), hS.not_justified (Set.mem_univ _)⟩

/-! ### Model RN: a restraint that decides the war -/

/-- Model RN: the "restraint" (`true`) spares the civilian 2 its loss of 2 but costs side 0 the war (from 1 to −3). -/
noncomputable def wRN (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then 0 else -2) else if b = 0 then (if l then -3 else 1) else 1

/-- **The clause "nothing else changes" is needed (model RN; G3).** The rule spares the civilian (better for it in
every state), yet it changes which side wins; the utilitarian strictly prefers fighting without it, so that law is
justified and the rule is not superior. A restraint that decides the war is not derived from the veil (whether one side
may fight at all is Lex.Peace's question). -/
theorem decisive_restraint_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lR : C.Law), BadMinority C ∧
      (∀ s, C.welfare lU s 2 < C.welfare lR s 2) ∧ C.Justified lU ∧ ¬ C.Superior lR lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRN (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wRN])
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  show wRN false s 2 < wRN true s 2
  norm_num [wRN]

/-! ### Model Q: quarter -/

/-- Model Q: denying quarter (`false`) kills the prisoner, person 1 (−4); quarter (`true`) detains it at a cost of 1 to
person 2 (a member of the detaining polity). -/
noncomputable def wQ (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -1 else 0) else (if b = 1 then -4 else 0)

/-- **Quarter as a pair shift is consistent, with G3 (model Q).** Whatever the kinds (an AI prisoner as much as a human
one), quarter is justified and denying it is not. -/
theorem quarter_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lK lQ : C.Law) (pay pr : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lK lQ pay pr ∧ C.Justified lQ ∧ ¬ C.Justified lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wQ (fun _ _ _ => ()) (fun _ _ => True)
  have hP : Contract.PairShift C false true (fun _ => 2) (fun _ => 1) := by
    refine ⟨fun _ => (by decide : (2 : Fin 3) ≠ 1), fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inl ?_⟩⟩
    · show wQ false s 1 ≤ wQ true s 2 ∧ wQ false s 1 ≤ wQ true s 1 ∧
        wQ false s 2 + wQ false s 1 ≤ wQ true s 2 + wQ true s 1
      norm_num [wQ]
    · show wQ false s b ≤ wQ true s b
      fin_cases b
      · norm_num [wQ]
      · exact absurd rfl h2
      · exact absurd rfl h1
    · show wQ false ((0 : Fin 3), ()) 2 + wQ false ((0 : Fin 3), ()) 1 <
        wQ true ((0 : Fin 3), ()) 2 + wQ true ((0 : Fin 3), ()) 1
      norm_num [wQ]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hP,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hP.superior), hP.not_justified (Set.mem_univ _)⟩

/-- Model Q1: as model Q, but detention costs the payer 5, more than the prisoner's life (4). -/
noncomputable def wQ1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -5 else 0) else (if b = 1 then -4 else 0)

/-- **The cost clause is needed (model Q1; G3).** The prisoner is spared and nobody else is affected, but the payer's
cost exceeds the life spared: the utilitarian strictly prefers denying quarter, which is then justified. In the real
cases the clause holds (detention costs far less than a life), so quarter is derived; the model shows the derivation
rests on it. -/
theorem costly_quarter_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lK lQ : C.Law), BadMinority C ∧
      (∀ s, C.welfare lK s 1 < C.welfare lQ s 1) ∧ C.Justified lK ∧ ¬ C.Superior lQ lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wQ1 (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wQ1])
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  show wQ1 false s 1 < wQ1 true s 1
  norm_num [wQ1]

/-! ### Model IN: incidental harm to a verified objective -/

/-- Model IN: person 0 commands. In state 0 it is bad: under the Hand rule with review (`true`) a pretextual attack
slips through review and costs person 1 one; under the ban (`false`) nothing happens. In states 1 and 2 it is good and
an enemy attack threatens person `j` with 3: under the ban it is borne; under the Hand rule the objective is struck, at
an incidental cost of 1 to the third person. -/
noncomputable def wIN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -1 else 0)
  else if l then (if b ≠ 0 ∧ b ≠ s.1 then -1 else 0) else (if b = s.1 then -3 else 0)

/-- The honest use of the Hand rule in model IN: 2 in each state in which person 0 is good (3 spared, 1 incidental). -/
noncomputable def honIN (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 2

/-- **Incidental harm under review: the ban is not derived (model IN; G3).** The exception premise holds with the
reviewed abuse 1 and an honest gain of 2 per good state; the bound `2 / (2 + 1)` exceeds the chance of being bad (one
third, as G3 allows); the utilitarian strictly prefers the Hand rule, so the ban is not superior and the Hand rule is
justified. Set beside Lex.Defences' model AB (abuse 3 against an honest gain of 1, the rule derived), it shows that
what the sacrifice rule rests on, unverifiable abuse, is what review of the objective removes. -/
theorem incidental_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 1 hon ∧
      Contract.honestTotal C 0 hon = 4 ∧ Contract.pBad C 0 = 1 ∧
      ¬ C.Superior lR lS ∧ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wIN (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 1 honIN := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIN true s b - wIN false s b) = -1
      simp [wIN, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIN true s b - wIN false s b) = honIN s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wIN, honIN]
        norm_num
      · simp [Fin.sum_univ_three, wIN, honIN]
        norm_num
  have e1 : Contract.honestTotal C 0 honIN = 4 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honIN, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hJ : ¬ C.Superior false true := hand_not_beaten hE (by rw [e1, e2]; norm_num)
  exact ⟨C, true, false, univ, honIN, mk3_badMinority _ _ _, hE, e1, e2, hJ,
    (mk3_justified_iff _ _ _ true).2 hJ⟩

/-! ### Model IM: immunity -/

/-- Model IM: person 0 is an official. In state 0 it is bad: with immunity (`true`) it commits a crime against person
1 (−4), which without immunity (`false`) it is deterred from. In states 1 and 2 it is good, and immunity lets it travel
to negotiate, which gains person `j` one. -/
noncomputable def wIM (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -4 else 0) else (if l ∧ b = s.1 then 1 else 0)

/-- The honest use of immunity in model IM: 1 in each state in which person 0 is good. -/
noncomputable def honIM (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1

/-- **No immunity, derived (model IM; every chooser, G3).** The exception premise holds with abuse 4 and an honest gain
of 1 per good state; the losses are deep (banded at `−4, 0`); the chance of being bad (one third) exceeds the bound
`1 / (1 + 4)`; so "no immunity" is superior for every chooser, immunity is not justified, and the rule is. -/
theorem immunity_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lI lN : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lI lN 0 G 4 hon ∧ Contract.Banded C lI lN (-4) 0 ∧
      C.Superior lN lI ∧ ¬ C.Justified lI ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wIM (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 4 honIM := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIM true s b - wIM false s b) = -4
      simp [wIM, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIM true s b - wIM false s b) = honIM s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [wIM, honIM]
      · simp [wIM, honIM]
  have hB : Contract.Banded C true false (-4) 0 := by
    intro s b
    show (wIM true s b < wIM false s b → wIM true s b ≤ -4 ∧ wIM false s b ≤ 0) ∧
      (wIM false s b < wIM true s b → -4 ≤ wIM false s b ∧ 0 ≤ wIM true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wIM]
  have e1 : Contract.honestTotal C 0 honIM = 2 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honIM, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hlt : Contract.honestTotal C 0 honIM < Contract.pBad C 0 * 4 := by
    rw [e1, e2]
    norm_num
  have hsup : C.Superior false true := hE.rule_superior hB (by norm_num) hlt
  exact ⟨C, true, false, univ, honIM, mk3_badMinority _ _ _, hE, hB, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

end Models


/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Spares := Contract.Spares
@[deprecated (since := "2026-12-11")] alias Spares.paretoBetter := Contract.Spares.paretoBetter
@[deprecated (since := "2026-12-11")] alias Spares.superior := Contract.Spares.superior
@[deprecated (since := "2026-12-11")] alias Spares.not_justified := Contract.Spares.not_justified
@[deprecated (since := "2026-12-11")] alias Spares.toWar := Contract.Spares.toWar
@[deprecated (since := "2026-12-11")] alias half_le_bound_iff := Contract.half_le_bound_iff
@[deprecated (since := "2026-12-11")] alias ban_not_derived_G3 := Contract.ban_not_derived_G3

end Lex.WarLaw
