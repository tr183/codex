/-
Lex.Peace: non-intervention and its limits, self-defence of a polity, the causes of war and their remedies, the
credibility of collective security under the caps on force, and economic sanctions.
`maj3` and `maj3_lt` are `Lex.Majority`'s, premise `Harms` the core's (`Contract.Harms`), and the model
builder Lex.Treaties' `mk3` is `Worlds.Tab3.mk3`; the old names remain as deprecated aliases.
Articles 008.03, 008.39, 008.40, 008.41, 008.42.

Imports `Lex.Treaties` (premise `Harms`, the captured enforcer, countermeasures, the
tribunal; it brings `Lex.International`, `Lex.PublicDebt`, `Lex.Checks`, `Lex.ContractsII`), `Lex.Defences` (`PairShift`, the Hand threshold of belief, step 1 against a law; it brings
`Lex.CriminalProcedure`, `Lex.PersonalRights`, `Lex.Evidence`, `Lex.CriminalGeneral`, `Lex.Proportionality`) and
`Lex.Concentration`. Jus in bello is
Lex.WarLaw's; armed forces, conscription and resistance are Lex.Defence's.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (bad actors, governments, interveners, guarantors
and commanders included, each bad with the same chance, not identifiable ex ante); G3 in every model (three actors, one
bad per state: `Worlds.Tab3.badMinority_mk3`); I (self-interest, governments included). Polities have no standing of
their own (`International.justified_iff_of_welfare`): every rule here is judged by what it gives beings. "Every chooser"
means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says which.
"Clean" means hypotheses on real numbers, under I.

**What is derived.**

§1 (008.03) **Non-intervention and its limits.** Clean model: a decider (a government, or a body) that is bad with
chance `q` uses a licence to intervene as a pretext (harm `H ≥ 0` to the target polity's beings) and, when bad, blocks
a rescue; when good it intervenes exactly where an atrocity occurs, with expected net rescue `aR` (the atrocity's chance
times what it averts less the collateral harm). Relative to non-intervention the licence is worth `ivalue q aR H =
(1 - q) aR - q H`. `nonintervention_default`: with no net rescue to be had, a licence is worth nothing or less: under G
non-intervention is the default. `intervention_pays_iff`, `rescue_threshold`: it pays exactly above the atrocity
threshold `R > q H / ((1 - q) a)`. `ivalue_anti`, `ivalue_strictAnti`: a decider less often bad is worth more.
`maj3`, `maj3_lt`, `body_beats_unilateral` (G3): a body of three independently chosen members deciding by majority is
bad with chance `3p² - 2p³ < p`, so it beats the intervener alone for every size of atrocity. `concur2_sub`, `veto_iff`:
a body in which each of two must agree (a veto) beats the intervener alone only where the pretext harm exceeds the
expected rescue (`aR < H`): the veto blocks rescues; hence majority, not unanimity. `no_G_no_gain`: without bad actors
the body adds nothing (G is needed). In the veil (premise `Contract.Harms`, every chooser weakly, the utilitarian
strictly): `unilateral_not_justified` (a licence for one government to intervene alone is rejected against the same
rescues decided by a body that is not bad where the intervener is), `atrocity_not_tolerated` (non-intervention is
rejected where the body can stop an atrocity at a collateral cost below it), `same_control_adds_nothing` (a "body"
under the intervener's control checks nothing; `Treaties.self_judging_not_superior`). Models: `intervention_model`
(G3: the body's law is justified, unilateral intervention and non-intervention are not), `rescue_needs_net_gain`
(where the collateral harm exceeds the atrocity, non-intervention is justified and intervention is not: the threshold
is needed).

§2 (008.39) **Self-defence of a polity: the analog of 005.10.** `polity_defence_superior` (every chooser weakly, the
utilitarian strictly; `Contract.PairShift` read for a being of the aggressor polity and a being of the attacked
one): a law allowing defence against an armed attack with the least sufficient force beats one forbidding it;
`collective_defence` (`Defences.defence_of_others`): defence by other polities, at the victim's request, likewise.
`excess_force_not_justified` (premise `Harms`; `Treaties.countermeasure_excess`): force beyond what stops the attack
falls on the aggressor's beings and is rejected. Anticipatory defence: `anticipatory_iff` (`Defences.reasonable_defends_iff`):
under liability judged by the reasonable belief, a self-interested government strikes first exactly when its belief
that an attack is coming is at least the Hand threshold `d / (d + h)`; `handBelief_anti`, `remote_threshold`: when
striking now averts little more than defending later (`h ≤ ε d`), the threshold is at least `1 / (1 + ε)`, near
certainty: only an imminent attack warrants anticipatory force. `pretext_claim` (`Defences.subjective_claim_undeters`):
under G a self-judged standard deters no pretextual strike, so imminence is judged by what the evidence shows.
`preventive_war_not_justified` (`International.War.not_justified`): war against a shift of power that a guarantee can
settle is rejected (see §3(b)). Model: `defence_model` (G3).

§3 (008.40) **The causes of war (Fearon 1995; Powell 2006) and their remedies.**
(a) Private information. Clean: a government `A` facing a strong type (chance `r`, value of war `vS`) or a weak one
(`vW < vS`) and destruction `κ` prefers the screening offer, which the strong type refuses, to the safe one exactly when
`r κ < (1 - r)(vS - vW)` (`screen_identity`, `war_from_information_iff`): war with chance `r` although a settlement
both prefer exists (`International.bargaining_range_nonempty`). `misrepresent_pays`: the weak type gains `vS - vW` by
claiming strength, so talk is cheap. `verification_gain`, `verified_ge_safe`: with capabilities verified, `A` offers
each type its value, no war occurs, `A` gains `r κ` over screening and `(1 - r)(vS - vW)` over the safe offer, and each
type gets what it gets anyway: verification is a Pareto improvement. Numbers: `information_war_numbers`.
(b) Commitment. Clean: a declining polity whose rival's power rises from `p0` to `p1` can expect from peace at most
`1 - δ p1` whatever it is offered today (`best_peace`); it prefers preventive war (`1 - p0 - cB`) exactly when
`cB < δ p1 - p0` (`shift_war_iff`). `slow_shift_no_war`: if power shifts by no more than the cost of war per period,
there is no preventive war; `guarantee_no_war`: a guarantee that holds the rival to its present power removes the
cause. Numbers: `shift_war_numbers`.
(c) In the veil (`International.War`, `International.Security`; every chooser): a settlement reached through
verification, a guarantee or a slow shift is better for some and worse for none than the war it prevents
(`remedy_paretoBetter`, `war_not_justified`); an institution whose sure cost to each being is at most its expected loss
from war is preferred by every chooser (`remedy_prefers`, `remedy_superior`).

§4 (008.41) **Credibility of collective security under the caps on force.** `guarantor_credible_iff`
(`Treaties.self_enforcing_iff`): a guarantor acts in equilibrium exactly when its cost of acting is at most `δ / (1 - δ)`
times the deterrence it sustains. `single_cannot` (the cap `κ` on force, `Contract.Deconcentrated`): where stopping the
worst aggressor needs force above the cap, no single holder can; `pool_needs`: a pool of holders that does holds at
least `F / κ` members. `volunteers_less_credible`, `coalition_undeters` (`International.undeterred`): if each member of a
coalition of volunteers acts with its own credibility, the coalition acts only if all do, so its credibility is at most
any member's, and one weak member undoes deterrence. `pooled_more_credible`, `pooled_deters_iff`: a pooled force paid
for in advance, under a command of three independently chosen members deciding by majority, fails only when the
command's majority is bad (`maj3`): its credibility `1 - maj3 p` exceeds a single guarantor's `1 - p` (G3), and it deters
exactly when `g / (g + k) ≤ 1 - maj3 p`; sized against the worst government's gain it deters every government
(`International.deters_all`). In the veil: `pooled_security_superior` (`International.Security.superior`).

§5 (008.42) **Economic sanctions.** Clean: a comprehensive sanction of total weight `S` reaches the decision-makers only
in their share `σ`; to bear `D` on them it must impose `D / σ` in all (`comprehensive_multiplier`), the rest, `D (1 - σ)
/ σ`, on beings who did not decide (`bystander_burden`); a targeted sanction `D` deters exactly as much
(`targeted_same_deterrence`). In the veil: `targeted_sanctions_superior` (every chooser weakly, the utilitarian
strictly; `Treaties.targeted_countermeasure`): where the decision-makers can be identified, the comprehensive sanction
is rejected. `comprehensive_fails_step0` (step 1, P5 ex ante unweighted by standing; `Contract.not_protectsExAnte_of`)
and `comprehensive_not_in_cascade`: the bystanders' suffering is neither consented to, nor for their own good, nor to
spare equal suffering: the cascade drops the comprehensive sanction. `listing_review_superior`
(`Treaties.tribunal_superior`, `Checks.Remedy`): a listing (an asset freeze, a travel ban) is a coercive act on a being
and is reviewed by an independent court where the review is worth its cost. Model: `sanctions_model` (G3).

**Premises introduced or read anew**, each consistent in a model where every axiom of `Lex.Axioms` and G3 hold
(`Worlds.Tab3.mk3`): `Contract.Harms` read for the intervener, the perpetrator of an atrocity and an excessive
defender (`Models.intervention_model`); `Contract.PairShift` read for polities (`Models.defence_model`); the clean
models' hypotheses (stated inline; numeric instances `information_war_numbers`, `shift_war_numbers`); `International.War`
and `International.Security` keep their models (`International.Models.war_consistent`,
`International.Models.security_consistent`). Needed: the net rescue (`Models.rescue_needs_net_gain`), the least force
(`Defences.Models.least_force_needed`), G for concurrence (`no_G_no_gain`), the independence of the body
(`same_control_adds_nothing`), identifiable decision-makers (`targeted_sanctions_superior`'s `hne`: if every being of
the target polity decided, the two sanctions coincide).

**Not derivable, and the rank proposed (all below the veil; no rule added above it).**
1. Where no body reaching all affected is feasible (it is paralysed), unilateral intervention against non-intervention
   turns on the numbers and the chooser (`rescue_threshold` with `q = p`; the choosers split as in
   `Treaties.Models.captured_model`). DEFAULT: no unilateral intervention; the code keeps the body feasible (a majority
   of independently chosen members, no veto).
2. The size of the atrocity threshold and of the force: their forms are derived; the numbers are DEFAULTs.
3. Self-defence against beings acting for no polity, and the duty to retreat: not modelled.
4. Comprehensive sanctions where the decision-makers cannot be identified: the veil alone does not decide. DEFAULT:
   never on goods whose denial causes suffering (food, medicine, the means of survival), which step 1 drops anyway.

**Rules above the veil.** None added. Neither intuitive absolute is adopted: not "never intervene" (non-intervention is
rejected above the threshold where a body can act), nor "intervene whenever one can" (a licence for any government to
act alone is rejected). The rule against torture and the rule against killing an innocent to save others
bind every use of force here; collateral harm in an intervention is Lex.WarLaw's (jus in bello), not derived here.

**Choices made**. PE1 non-intervention is the default; PE2
intervention only above the atrocity threshold, decided by the body reaching all affected by a majority of
independently chosen members, never unilaterally; the body is bound to act above the threshold; PE3 self-defence with
the least sufficient force, collective on request, anticipatory only against an attack shown imminent by the evidence,
never preventive, and only until the body acts; PE4 verification, guarantees and caps that slow shifts of power, as
the remedies of the causes of war; PE5 collective security by a pooled force paid in advance under a checked command,
not by coalitions of volunteers; PE6 sanctions targeted at identified decision-makers, listings reviewed by a court, no
sanction on the means of survival.
-/
import Lex.Treaties
import Lex.Defences
import Lex.Concentration

open Finset Filter

namespace Lex.Peace

open Majority (maj3 maj3_lt)

variable {W : World} {C : Contract W}

/-! ## 1. (008.03) Non-intervention and its limits -/

section Intervention

/-- **The worth of a licence to intervene, relative to non-intervention** (clean). The decider holding the licence is
bad with chance `q`: then it uses the licence as a pretext, doing the harm `H` to the target polity's beings, and it
blocks any rescue. When good, it intervenes exactly where an atrocity occurs, bringing the expected net rescue `aR`
(the atrocity's chance times the harm it averts, less the collateral harm of the intervention). -/
def ivalue (q aR H : ℝ) : ℝ := (1 - q) * aR - q * H

/-- **A licence pays exactly when the expected rescue outweighs the expected pretext harm** (clean). -/
theorem intervention_pays_iff {q aR H : ℝ} : 0 < ivalue q aR H ↔ q * H < (1 - q) * aR := by
  unfold ivalue
  constructor <;> intro h <;> linarith

/-- **Non-intervention is the default** (clean, G). Where there is no net rescue to be had (no atrocity, or a rescue
that costs as much as it averts), a licence to intervene is worth nothing or less: a decider that may be bad turns it
into a pretext. -/
theorem nonintervention_default {q aR H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : aR ≤ 0) (hH : 0 ≤ H) :
    ivalue q aR H ≤ 0 := by
  unfold ivalue
  have h1 : (1 - q) * aR ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hR
  have h2 : 0 ≤ q * H := mul_nonneg hq0 hH
  linarith

/-- **The atrocity threshold** (clean). With an atrocity of chance `a > 0` and a decider bad with chance `q < 1`, a
licence pays exactly when the net rescue `R` (the harm averted less the collateral harm) exceeds `q H / ((1 - q) a)`.
Non-intervention yields only above this threshold, and the threshold rises with the chance that the decider is bad. -/
theorem rescue_threshold {q a R H : ℝ} (hq1 : q < 1) (ha : 0 < a) :
    0 < ivalue q (a * R) H ↔ q * H / ((1 - q) * a) < R := by
  have hpos : 0 < (1 - q) * a := mul_pos (by linarith) ha
  have e : (1 - q) * (a * R) = R * ((1 - q) * a) := by ring
  rw [intervention_pays_iff, e, div_lt_iff₀ hpos]

/-- **A decider less often bad is worth more** (clean): where the rescue and the pretext harm do not cancel
(`aR + H ≥ 0`), lowering the chance of a bad decider from `q` to `q'` never lowers the licence's worth. -/
theorem ivalue_anti {q q' aR H : ℝ} (hq : q' ≤ q) (h : 0 ≤ aR + H) : ivalue q aR H ≤ ivalue q' aR H := by
  unfold ivalue
  nlinarith [mul_nonneg (sub_nonneg.2 hq) h]

/-- **... strictly**, where `aR + H > 0`. -/
theorem ivalue_strictAnti {q q' aR H : ℝ} (hq : q' < q) (h : 0 < aR + H) : ivalue q aR H < ivalue q' aR H := by
  unfold ivalue
  nlinarith [mul_pos (sub_pos.2 hq) h]

/-- The chance that a majority of three is bad is a chance: never negative for `0 ≤ p ≤ 1`. -/
theorem maj3_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ maj3 p := by
  unfold maj3
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 3 - 2 * p)]

/-- **A body beats the intervener alone, for every size of atrocity** (clean, G3). A body of three independently
chosen members deciding by majority, each bad with the chance `p < 1/2` of any actor (G2, G3), is a decider bad with
chance `maj3 p < p`: wherever the rescue and the pretext harm do not cancel, a licence held by the body is worth
strictly more than one held by a single government. -/
theorem body_beats_unilateral {p aR H : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) (h : 0 < aR + H) :
    ivalue p aR H < ivalue (maj3 p) aR H :=
  ivalue_strictAnti (maj3_lt h0 h1) h

/-- **The worth of a licence when two must agree** (clean): a pretext needs both deciders bad (chance `p²`, chosen
independently); a rescue needs both good (chance `(1 - p)²`), since a bad one vetoes it. -/
def concur2 (p aR H : ℝ) : ℝ := (1 - p) ^ 2 * aR - p ^ 2 * H

/-- **A veto trades blocked rescues for blocked pretexts** (clean): requiring two to agree changes the licence's
worth by exactly `p (1 - p)(H - aR)`. -/
theorem concur2_sub (p aR H : ℝ) : concur2 p aR H - ivalue p aR H = p * (1 - p) * (H - aR) := by
  unfold concur2 ivalue
  ring

/-- **A veto helps only where the pretext harm exceeds the expected rescue** (clean, `0 < p < 1`): unanimity of two
beats the intervener alone exactly when `aR < H`. Against grave atrocities (`H ≤ aR`) the veto blocks more good than it
prevents harm; a majority (`body_beats_unilateral`) does not. Hence a body deciding by majority, with no veto. -/
theorem veto_iff {p aR H : ℝ} (h0 : 0 < p) (h1 : p < 1) : ivalue p aR H < concur2 p aR H ↔ aR < H := by
  have e := concur2_sub p aR H
  have hp : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  · intro h
    nlinarith [mul_pos hp (sub_pos.2 h)]

/-- **Without bad actors the body adds nothing** (clean): G is what makes concurrence worth having. With `p = 0` the
majority of three is never bad either, and the two licences are worth the same. -/
theorem no_G_no_gain (aR H : ℝ) : ivalue (maj3 0) aR H = ivalue 0 aR H := by
  unfold maj3
  norm_num

/-- **Unilateral intervention is rejected (every chooser weakly, the utilitarian strictly).** Read premise H
(`Contract.Harms C i t lU lB`): `lU` licenses the government `i` (an actor) to intervene alone; `lB` licenses the same
rescues, decided by a body reaching all affected that is not bad where `i` is (G3: a majority of independently chosen
members). The target polity's being `t` is never better off under `lU`, and strictly worse off where `i` is bad (the
pretext), and no other being is better off under `lU`. Then `lB` is superior and `lU` not justified. -/
theorem unilateral_not_justified {i t : W.Being} {lU lB : C.Law} (h : Contract.Harms C i t lU lB)
    (hi : W.actor i) (hB : lB ∈ C.feasible) : C.Superior lB lU ∧ ¬ C.Justified lU :=
  ⟨h.superior hi, h.not_justified hi hB⟩

/-- **Non-intervention against an atrocity is rejected (every chooser weakly, the utilitarian strictly).** Read
premise H (`Contract.Harms C g t lN lB`): `g` is a government (an actor) that, when bad, inflicts an atrocity on its
own being `t`; `lN` forbids intervention; `lB` lets the body stop the atrocity at a collateral cost below the harm
averted (so `t` is strictly better off under `lB` where `g` is bad), and nobody is worse off under `lB`. Then
non-intervention is not justified: the body is bound to act above the threshold. -/
theorem atrocity_not_tolerated {g t : W.Being} {lN lB : C.Law} (h : Contract.Harms C g t lN lB)
    (hg : W.actor g) (hB : lB ∈ C.feasible) : C.Superior lB lN ∧ ¬ C.Justified lN :=
  ⟨h.superior hg, h.not_justified hg hB⟩

/-- **A body under the intervener's control checks nothing** (`Treaties.self_judging_not_superior`): read
`Checks.Remedy` with the intervening government as the acting office and the body as the checking one; where both are
held by one being (one controller), the check is not superior. Concurrence must be independent. -/
theorem same_control_adds_nothing {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  Treaties.self_judging_not_superior R h

end Intervention

/-! ## 2. (008.39) Self-defence of a polity: the analog of 005.10 -/

section SelfDefence

/-- **Self-defence of a polity (every chooser weakly, the utilitarian strictly).** Read `Contract.PairShift C lN lD
att vic` for polities: in state `s` a being `att s` of the aggressor polity (its government's agent, bad there) attacks
a being `vic s` of the attacked polity; `lN` forbids defence, `lD` allows it with the least sufficient force. The
attacker's welfare counts; its gain from the attack is malice and does not. Then allowing defence is superior and
forbidding it is not justified. -/
theorem polity_defence_superior {lN lD : C.Law} {att vic : C.State → W.Being} (h : Contract.PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨Defences.defence_superior h, Defences.no_defence_not_justified h hD⟩

/-- **Collective self-defence, on request (every chooser weakly, the utilitarian strictly)**
(`Defences.defence_of_others`): defence of an attacked polity by other polities, which act by their own choice (I1)
and so are among the beings no worse off, is superior to forbidding it. The request matters because the defenders act
on the victims' behalf: without it, the "defence" is an intervention (§1). -/
theorem collective_defence {lN lD : C.Law} {att vic : C.State → W.Being} (h : Contract.PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  Defences.defence_of_others h hD

/-- **Force beyond what stops the attack is rejected (every chooser weakly, the utilitarian strictly)**
(`Treaties.countermeasure_excess`). Read premise H with `k` the aggressor government (an actor that attacks where it is
bad), `t` a being of the aggressor polity, `lX` the law allowing excessive force, `lD` the law allowing the least
sufficient force: the excess falls on `t` where `k` is bad and stops nothing more. Necessity and proportion. -/
theorem excess_force_not_justified {k t : W.Being} {lX lD : C.Law} (h : Contract.Harms C k t lX lD)
    (hk : W.actor k) (hD : lD ∈ C.feasible) : C.Superior lD lX ∧ ¬ C.Justified lX :=
  Treaties.countermeasure_excess h hk hD

/-- **Anticipatory defence: the Hand threshold** (`Defences.reasonable_defends_iff`). A government believes with
chance `μ` that an attack is coming; striking first averts the harm `h` if it is, and does the harm `d` to the other
polity's beings if it is not. Liable for `d` whenever its belief, judged by what the evidence shows, was below the
threshold `d / (d + h)`, a self-interested government strikes first exactly when its belief reaches the threshold. -/
theorem anticipatory_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defences.Defends (Defences.reasonableLiab d h μ) μ h ↔ Defences.handBelief d h ≤ μ :=
  Defences.reasonable_defends_iff hd hh hμ

/-- **The less a first strike averts, the more certain the threat must be** (clean): the Hand threshold falls as the
harm averted grows, and rises as it shrinks. -/
theorem handBelief_anti {d h h' : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hh' : h ≤ h') :
    Defences.handBelief d h' ≤ Defences.handBelief d h := by
  unfold Defences.handBelief
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hd (sub_nonneg.2 hh')]

/-- **Only an imminent attack warrants anticipatory force** (clean). Where the attack is not imminent, a polity can
still defend when it comes, so striking now averts little more than defending later: if that extra is at most `ε d`,
the threshold of belief is at least `1 / (1 + ε)`, near certainty for small `ε`. A remote threat never meets it; an
imminent one, which leaves no later defence, can. -/
theorem remote_threshold {d h ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hh : 0 < h) (hsmall : h ≤ ε * d) :
    1 / (1 + ε) ≤ Defences.handBelief d h := by
  unfold Defences.handBelief
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Under G a self-judged standard deters no pretextual strike** (`Defences.subjective_claim_undeters`): if liability
turned on the belief a government claims, a bad government striking for malice `g > 0` would claim certainty and
answer for nothing. Imminence is judged by what the evidence shows, before an independent body. -/
theorem pretext_claim {d h g : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hg : 0 < g) :
    Defences.reasonableLiab d h 1 = 0 ∧ 0 < g - Defences.reasonableLiab d h 1 :=
  Defences.subjective_claim_undeters hd hh hg

/-- **Preventive war is rejected where a settlement is feasible (every chooser)** (`International.War.not_justified`).
A war started against a shift of power, not an attack, destroys what a settlement secured by a guarantee or a slower
shift would keep (§3(b)): read `International.War C lW lP d` with `lP` that settlement. -/
theorem preventive_war_not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified hP

end SelfDefence

/-! ## 3. (008.40) The causes of war and their remedies (Fearon 1995; Powell 2006) -/

section Causes

/-- **What screening gains over the safe offer** (clean). `A` faces a strong type with chance `r` (value of war `vS`)
or a weak one (`vW`); war destroys `κ`. The safe offer `vS` is accepted by both and leaves `A` with `1 - vS`; the
screening offer `vW` is refused by the strong type, which fights. -/
def screenGain (r κ vS vW : ℝ) : ℝ := (1 - r) * (vS - vW) - r * κ

/-- The screening offer's payoff less the safe offer's is `screenGain`. -/
theorem screen_identity (r κ vS vW : ℝ) :
    (1 - r) * (1 - vW) + r * (1 - vS - κ) - (1 - vS) = screenGain r κ vS vW := by
  unfold screenGain
  ring

/-- **War from private information** (clean; Fearon's first cause): `A` prefers the offer that brings war with chance
`r` exactly when the information rent it saves exceeds the expected destruction, `r κ < (1 - r)(vS - vW)`, although a
settlement both sides prefer to war exists (`International.bargaining_range_nonempty`). -/
theorem war_from_information_iff {r κ vS vW : ℝ} :
    0 < screenGain r κ vS vW ↔ r * κ < (1 - r) * (vS - vW) := by
  unfold screenGain
  constructor <;> intro h <;> linarith

/-- **Talk is cheap** (clean): a weak type claiming to be strong would be offered `vS` instead of `vW`, so a claim of
strength cannot be believed without verification. -/
theorem misrepresent_pays {vS vW : ℝ} (h : vW < vS) : 0 < vS - vW := sub_pos.2 h

/-- **Verification removes the cause** (clean). With capabilities verified, `A` offers each type its value of war:
both accept, no war occurs, and `A` gains exactly the expected destruction `r κ` over screening. -/
theorem verification_gain (r κ vS vW : ℝ) :
    ((1 - r) * (1 - vW) + r * (1 - vS)) - ((1 - r) * (1 - vW) + r * (1 - vS - κ)) = r * κ := by
  ring

/-- **... and loses nothing against the safe offer** (clean): it gains `(1 - r)(vS - vW) ≥ 0`. Each type of `B` gets
its value of war either way, so verification is better for some and worse for none. -/
theorem verified_ge_safe {r vS vW : ℝ} (hr : r ≤ 1) (h : vW ≤ vS) :
    1 - vS ≤ (1 - r) * (1 - vW) + r * (1 - vS) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h)]

/-- **Numbers** (`r = 1/4`, `κ = 1/10`, `vS = 1/2`, `vW = 1/4`): screening pays, so war occurs with chance `1/4`,
although war destroys something and a settlement both prefer exists. -/
theorem information_war_numbers :
    0 < screenGain (1 / 4) (1 / 10) (1 / 2) (1 / 4) ∧ ∃ x : ℝ, 1 / 2 - 1 / 20 < x ∧ x < 1 / 2 + 1 / 20 := by
  refine ⟨by unfold screenGain; norm_num, International.bargaining_range_nonempty (by norm_num)⟩

/-- **The most peace can offer a declining polity** (clean; Fearon's second cause). Its rival's power rises from `p0`
today to `p1` from tomorrow on, with tomorrow weighted `δ`; the rival cannot commit to give tomorrow more than the
declining polity could then win, `1 - p1`. Whatever it is offered today (`x0 ≤ 1`), peace is worth at most
`1 - δ p1`. -/
theorem best_peace {δ x0 p1 : ℝ} (hδ1 : δ ≤ 1) (hx : x0 ≤ 1) :
    (1 - δ) * x0 + δ * (1 - p1) ≤ 1 - δ * p1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hδ1) (sub_nonneg.2 hx)]

/-- **War from a shift of power** (clean): fighting now, at today's odds, is worth `1 - p0 - cB`; it beats the best
peace exactly when `cB < δ p1 - p0`. -/
theorem shift_war_iff {δ p0 p1 cB : ℝ} : 1 - δ * p1 < 1 - p0 - cB ↔ cB < δ * p1 - p0 := by
  constructor <;> intro h <;> linarith

/-- **Slow shifts remove the cause** (clean): if power shifts by no more than the cost of war per period
(`p1 - p0 ≤ cB`), preventive war never pays. Caps on force that slow the growth of power (C-72) are this remedy. -/
theorem slow_shift_no_war {δ p0 p1 cB : ℝ} (hδ1 : δ ≤ 1) (hp1 : 0 ≤ p1) (hslow : p1 - p0 ≤ cB) :
    ¬ (1 - δ * p1 < 1 - p0 - cB) := by
  rw [shift_war_iff, not_lt]
  nlinarith [mul_le_mul_of_nonneg_right hδ1 hp1]

/-- **A guarantee removes the cause** (clean): a third-party guarantee that holds the rival to its present power
(`p1 = p0`) leaves no preventive war, whatever the weight of the future, wherever war costs something. -/
theorem guarantee_no_war {δ p0 cB : ℝ} (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p0) (hc : 0 ≤ cB) :
    ¬ (1 - δ * p0 < 1 - p0 - cB) :=
  slow_shift_no_war hδ1 hp0 (by linarith)

/-- **Numbers** (`p0 = 1/5`, `p1 = 9/10`, `δ = 9/10`, `cB = 1/10`): the fast shift brings preventive war; held to
`p1 - p0 ≤ 1/10` it would not. -/
theorem shift_war_numbers :
    (1 : ℝ) - 9 / 10 * (9 / 10) < 1 - 1 / 5 - 1 / 10 ∧ ¬ ((1 : ℝ) - 9 / 10 * (3 / 10) < 1 - 1 / 5 - 1 / 10) := by
  constructor <;> norm_num

/-- **The remedies in the veil (every chooser).** A settlement reached through verification, a guarantee or a slow
shift, with the same transfer as the war it prevents and none of its destruction, is better for some and worse for
none (`International.War.paretoBetter`). -/
theorem remedy_paretoBetter {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d) :
    C.ParetoBetter lP lW :=
  h.paretoBetter

/-- **... so the war is not justified** wherever the remedy is feasible (every chooser). -/
theorem war_not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified hP

/-- **An institution that costs each being no more than its expected loss from war is preferred by every chooser**
(`International.Security.prefers`): read `International.Security C lN lS w V c` with `lS` the law with the
institution (a verification regime, a guarantee, caps that slow shifts), `c` its sure cost, `V` the loss from war. -/
theorem remedy_prefers {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c) :
    C.Prefers lS lN :=
  h.prefers

/-- **... and is superior** (every chooser weakly, the utilitarian strictly) where for some being the expected loss
exceeds the cost. -/
theorem remedy_superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN :=
  h.superior hstrict

end Causes

/-! ## 4. (008.41) Credibility of collective security under the caps on force -/

section Credibility

/-- **A guarantor is credible exactly when acting costs it less than the deterrence it sustains** (clean, the repeated
game; `Treaties.self_enforcing_iff`): with patience `δ < 1`, acting at cost `c` is an equilibrium exactly when
`c ≤ δ / (1 - δ) · v`, `v` the per-period value to it of the deterrence that acting keeps alive. -/
theorem guarantor_credible_iff {c v δ : ℝ} (hδ1 : δ < 1) :
    c ≤ δ / (1 - δ) * v ↔ (1 - δ) * c ≤ δ * v :=
  Treaties.self_enforcing_iff hδ1

/-- **Under the cap no single holder can stop the worst aggressor** (the cap `κ` on force, `Contract.Deconcentrated`):
where stopping it takes force `F > κ`, no holder, a polity's government included, has that much in any state. -/
theorem single_cannot {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) {F : ℝ} (hF : κ .force < F)
    (s : C.State) (x : W.Being ⊕ W.Entity) : C.power l s .force x < F :=
  lt_of_le_of_lt (h s .force x) hF

/-- **A pool that can stop it needs at least `F / κ` members**: under the cap, holders that together hold force `F` are
at least `F / κ` in number (`F ≤ |S| κ`). -/
theorem pool_needs {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (S : Finset (W.Being ⊕ W.Entity)) {F : ℝ} (hF : F ≤ ∑ x ∈ S, C.power l s .force x) :
    F ≤ S.card * κ .force := by
  have := Finset.sum_le_card_nsmul S (fun x => C.power l s .force x) (κ .force) (fun x _ => h s .force x)
  rw [nsmul_eq_mul] at this
  linarith

/-- **A coalition of volunteers is no more credible than its least credible member** (clean). If the coalition acts
only when every member does, each with its own chance `π i ∈ [0, 1]`, chosen independently, its credibility, the
product, is at most any member's. -/
theorem volunteers_less_credible {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) : ∏ i ∈ S, π i ≤ π j := by
  rw [← Finset.mul_prod_erase S π hj]
  have hle : ∏ i ∈ S.erase j, π i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi)) fun i hi => h1 i (Finset.mem_of_mem_erase hi)
  nlinarith [h0 j hj]

/-- **One weak volunteer undoes deterrence** (clean; `International.undeterred`): if some member's credibility is below
the threshold `g / (g + k)`, so is the coalition's, and attacking pays. -/
theorem coalition_undeters {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {g k : ℝ} (hgk : 0 < g + k)
    (hw : π j < g / (g + k)) : 0 < International.attackGain (∏ i ∈ S, π i) g k :=
  International.undeterred hgk (lt_of_le_of_lt (volunteers_less_credible h0 h1 hj) hw)

/-- **A pooled force under a checked command is more credible than a single guarantor** (clean, G3). The force is paid
for in advance, so acting costs the command nothing of its own; it fails to act only when the command is bad. With a
command of three independently chosen members deciding by majority, that happens with chance `maj3 p < p`. -/
theorem pooled_more_credible {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 1 - p < 1 - maj3 p := by
  linarith [maj3_lt h0 h1]

/-- **The pooled force deters exactly above the threshold** (`International.deterred_iff_threshold`): an attack does not
pay exactly when `g / (g + k) ≤ 1 - maj3 p`. Sized against the worst government's gain `M`, it deters every government
in every state (`International.deters_all`). -/
theorem pooled_deters_iff {p g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain (1 - maj3 p) g k ≤ 0 ↔ g / (g + k) ≤ 1 - maj3 p :=
  International.deterred_iff_threshold hgk

/-- **Collective security by the pooled force is superior** (every chooser weakly, the utilitarian strictly;
`International.Security.superior`) where its sure cost to each being is at most the being's expected loss from
aggression, and below it for some being. -/
theorem pooled_security_superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN :=
  h.superior hstrict

end Credibility

/-! ## 5. (008.42) Economic sanctions -/

section Sanctions

/-- **A comprehensive sanction must be larger to reach the decision-makers** (clean): if the decision-makers bear only
the share `σ ∈ (0, 1]` of a comprehensive sanction, putting the burden `D ≥ 0` on them takes `D / σ ≥ D` in all. -/
theorem comprehensive_multiplier {σ D : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 ≤ D) : D ≤ D / σ := by
  rw [le_div_iff₀ hσ0]
  nlinarith

/-- **... and the excess falls on beings who did not decide** (clean): `D / σ - D = D (1 - σ) / σ`. -/
theorem bystander_burden {σ D : ℝ} (hσ0 : 0 < σ) : D / σ - D = D * (1 - σ) / σ := by
  field_simp

/-- **A targeted sanction deters as much** (clean, I): a government whose decision-makers gain `g` from the conduct and
bear `D` with chance `π` is deterred exactly when `g ≤ π D`, whether `D` comes as their share of a comprehensive
sanction `σ (D / σ)` or as a targeted one. -/
theorem targeted_same_deterrence {σ D g π : ℝ} (hσ0 : 0 < σ) : g ≤ π * (σ * (D / σ)) ↔ g ≤ π * D := by
  rw [mul_div_cancel₀ D hσ0.ne']

/-- **Targeted sanctions are superior (every chooser weakly, the utilitarian strictly)** (`Treaties.targeted_countermeasure`).
`lP` sanctions the whole polity `H`; `lT` puts the same burden on the decision-makers `R` alone (asset freezes, travel
bans), with the same deterrence; every being of `H` outside `R` bears `σ > 0` more under `lP` for nothing. Where the
decision-makers can be identified (`hne`: some being of `H` did not decide), the comprehensive sanction is not
justified. -/
theorem targeted_sanctions_superior [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP :=
  Treaties.targeted_countermeasure hP hsame hσ hne hlT

/-- **Comprehensive sanctions fail step 1** (P5 ex ante, unweighted by standing; `Contract.not_protectsExAnte_of`). A
bystander `b` suffers more under the comprehensive sanction `lP` than under the targeted one `lT`, does not consent,
can expect more under `lT` (the suffering is not for its own good), and no being can expect to suffer under `lT` as much
as `b` does under `lP` (it spares nobody equal suffering). -/
theorem comprehensive_fails_step0 {lP lT : C.Law} (hT : lT ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering lT s b < C.suffering lP s b) (hnc : ¬ C.consents lP s b)
    (hexp : C.expWelfare lP b < C.expWelfare lT b)
    (hno : ∀ b', Contract.expSuffering C lT b' < Contract.expSuffering C lP b) : ¬ C.ProtectsExAnte lP :=
  Contract.not_protectsExAnte_of hT hless hnc hexp hno

/-- **... so the cascade drops them** (`Contract.not_mem_cascade_of_not_protects`), wherever some justified law protects
ex ante. -/
theorem comprehensive_not_in_cascade (I : Institutions C) (t : ℝ) (hex : ∃ l', C.Justified l' ∧ C.ProtectsExAnte l')
    {lP : C.Law} (hl : ¬ C.ProtectsExAnte lP) : lP ∉ Contract.Cascade C I t :=
  Contract.not_mem_cascade_of_not_protects I t hex hl

/-- **A listing is reviewed by a court** (every chooser weakly, the utilitarian strictly; `Treaties.tribunal_superior`).
Read `Checks.Remedy` with the listing authority as the acting office and an independent court as the checking one:
where the review's cost is progressive and below the harm of wrongful listings it prevents, the law with review is
superior. -/
theorem listing_review_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  Treaties.tribunal_superior R hp hw

end Sanctions

/-! ## 6. Models: every premise consistent, and the needed ones needed

The model builder of `Lex.Treaties` (`Worlds.Tab3.mk3`): three individuals of the present generation on Earth, all
actors, one bad actor in each of three equally likely states (G3: `Worlds.Tab3.badMinority_mk3`), welfare given by
a table of values at most 0. Every axiom of `Lex.Axioms` holds by construction. -/

namespace Models

open Worlds.Tab3

/-! ### Intervention -/

/-- **Model I.** Laws: `0` non-intervention, `1` unilateral intervention by being 0's government, `2` intervention
decided by a body (a majority of independently chosen members: with one bad actor per state its majority is never
bad). Being 1 is the perpetrator government: where it is bad (state 1) it inflicts an atrocity on being 2 (welfare −4
without intervention); an intervention stops it at a collateral cost (−2). Being 0, where bad (state 0), uses a
unilateral licence as a pretext against being 2 (−3). Otherwise every being gets −1. -/
def wI (l s b : Fin 3) : ℝ :=
  if b = 2 ∧ s = 1 ∧ l = 0 then -4 else if b = 2 ∧ s = 1 then -2 else if b = 2 ∧ s = 0 ∧ l = 1 then -3 else -1

theorem wI_le (l s b : Fin 3) : wI l s b ≤ 0 := by
  unfold wI; split_ifs <;> norm_num

/-- **Premise H is consistent in both readings (the intervener, the perpetrator), and the body's law is the one
justified** (G3): unilateral intervention and non-intervention are both rejected. -/
theorem intervention_model :
    Contract.Harms (mk3 (Fin 3) wI wI_le) 0 2 1 2 ∧ Contract.Harms (mk3 (Fin 3) wI wI_le) 1 2 0 2 ∧
      (mk3 (Fin 3) wI wI_le).Justified 2 ∧ ¬ (mk3 (Fin 3) wI wI_le).Justified 1 ∧
      ¬ (mk3 (Fin 3) wI wI_le).Justified 0 := by
  have hU : Contract.Harms (mk3 (Fin 3) wI wI_le) 0 2 1 2 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wI]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wI]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wI]
  have hN : Contract.Harms (mk3 (Fin 3) wI wI_le) 1 2 0 2 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wI]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wI]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wI]
  refine ⟨hU, hN, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    (hU.not_justified trivial (Set.mem_univ _)), (hN.not_justified trivial (Set.mem_univ _))⟩
  rw [welfare_mk3, welfare_mk3]
  fin_cases l' <;> fin_cases s <;> fin_cases b <;> norm_num [wI]

/-- **Model I'.** Laws: `false` non-intervention, `true` intervention by the body. In state 1 the atrocity costs being 2
one unit (−2), and the intervention would cost it two (−3): the collateral harm exceeds the harm averted. -/
def wK (l : Bool) (s b : Fin 3) : ℝ := if b = 2 ∧ s = 1 then (if l = true then -3 else -2) else -1

theorem wK_le (l : Bool) (s b : Fin 3) : wK l s b ≤ 0 := by
  unfold wK; split_ifs <;> norm_num

/-- **The net rescue is needed.** Where the intervention costs more than the atrocity it stops, non-intervention is
justified and intervention is not, even by a body that is never bad. -/
theorem rescue_needs_net_gain : (mk3 Bool wK wK_le).Justified false ∧ ¬ (mk3 Bool wK wK_le).Justified true := by
  refine ⟨justified_bool (φ := id) chooser_id ?_, Contract.not_justified_of_better (Set.mem_univ false)
    (fun s b => ?_) ⟨1, 2, ?_⟩⟩
  · norm_num [Fin.sum_univ_three, wK]
  · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases b <;> norm_num [wK]
  · rw [welfare_mk3, welfare_mk3]; norm_num [wK]

/-! ### Self-defence -/

/-- **Model D.** In state `s` the bad being `s` (the aggressor's agent) attacks being `s + 1`. Without defence
(`false`) the victim falls to −3 and the attacker stays at −1 (its gain is malice, not counted); with defence by the
least sufficient force (`true`) the victim stays at −1 and the attacker, hit, falls to −2. -/
def wD (l : Bool) (s b : Fin 3) : ℝ := if l = true then (if b = s then -2 else -1) else (if b = s + 1 then -3 else -1)

theorem wD_le (l : Bool) (s b : Fin 3) : wD l s b ≤ 0 := by
  unfold wD; split_ifs <;> norm_num

/-- **Premise SD is consistent for polities, and forbidding defence is not justified** (G3). -/
theorem defence_model :
    Contract.PairShift (mk3 Bool wD wD_le) false true (fun s => s) (fun s => s + 1) ∧
      ¬ (mk3 Bool wD wD_le).Justified false := by
  have h : Contract.PairShift (mk3 Bool wD wD_le) false true (fun s => s) (fun s => s + 1) := by
    refine ⟨fun s => ?_, fun s => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_, ⟨0, Or.inl ?_⟩⟩
    · fin_cases s <;> decide
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      fin_cases s <;> simp (config := {decide := true}) [wD] <;> norm_num
    · rw [welfare_mk3, welfare_mk3]
      simp [wD, h1, h2]
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wD]
  exact ⟨h, (polity_defence_superior h (Set.mem_univ _)).2⟩

/-! ### Sanctions -/

/-- **Model S.** Beings 1 and 2 form the target polity; being 1 decided the conduct sanctioned. Under the targeted
sanction (`false`) every being is at −1 (being 1 bears the sanction it bears either way); under the comprehensive one
(`true`) being 2, a bystander, falls to −2 in every state. -/
def wS (l : Bool) (_s b : Fin 3) : ℝ := if l = true ∧ b = 2 then -2 else -1

theorem wS_le (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; split_ifs <;> norm_num

/-- **The sanctions premises are consistent** (G3): the comprehensive sanction is not justified, and it fails step 1
(the bystander's suffering is neither consented to, nor for its own good, nor to spare equal suffering). -/
theorem sanctions_model :
    ¬ (mk3 Bool wS wS_le).Justified true ∧ ¬ (mk3 Bool wS wS_le).ProtectsExAnte true := by
  refine ⟨(targeted_sanctions_superior (C := mk3 Bool wS wS_le) (H := {1, 2}) (R := {1}) (lP := true) (lT := false)
    (σ := 1) (fun s b hb hR => ?_) (fun s b hb => ?_) one_pos ⟨2, by simp, by simp⟩ (Set.mem_univ _)).2, ?_⟩
  · rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hR
    rcases hb with rfl | rfl
    · exact absurd rfl hR
    · norm_num [wS]
  · rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    unfold wS
    split_ifs with h1 h2 <;> simp_all
  · refine comprehensive_fails_step0 (lT := false) (Set.mem_univ _) (s := 0) (b := 2) ?_ (fun h => h) ?_ fun b' => ?_
    · show -wS false 0 2 < -wS true 0 2
      norm_num [wS]
    · show ∑ s : Fin 3, 1 * -(-wS true s 2) < ∑ s : Fin 3, 1 * -(-wS false s 2)
      norm_num [Fin.sum_univ_three, wS]
    · show ∑ s : Fin 3, 1 * -wS false s b' < ∑ s : Fin 3, 1 * -wS true s 2
      fin_cases b' <;> norm_num [Fin.sum_univ_three, wS]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias maj3 := Majority.maj3
@[deprecated (since := "2026-12-11")] alias maj3_lt := Majority.maj3_lt

end Lex.Peace
