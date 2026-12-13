/-
Lex.SpecialPart: the special part of criminal law, the catalog of offences, derived from the veil.
Moved to other modules (the selection rule with claims moved to Lex.CriminalGeneral, `grade2_iff` to Lex.Proportionality, `copy_pays_iff` and
`last_pays_iff` beside Lex.Criminal's `DeterCase`; models K0 and K1 are instances of `CriminalGeneral.mkDeter`). Imports
Lex.Sanctions (it brings Lex.CriminalGeneral and Lex.Lineages, Lex.Criminal, Lex.DueProcess,
Lex.Proportionality, Lex.Worlds, Lex.Corporations), Lex.PersonalRights,
Lex.Speech (with Lex.Freedom) and Lex.Bottlenecks (with Lex.Concentration, Lex.Catastrophe, Lex.Torts).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean model" means hypotheses on real numbers with no veil, under premise I (a self-interested
actor acts when its gain exceeds the expected sanction), as in Lex.CriminalGeneral's `Act` (gain `g`, harm `h`, chance
of harm `π`, chance of being traced `p`, collectable wealth `A`). Every model is a `Contract` in which every axiom of
`Lex.Axioms` holds and bad actors are a minority (G3): three persons of any kinds (`CriminalGeneral.mk3`), or Lex.Lineages'
world with an AI lineage of two copies (`Lineages.M.con`). Kind is a parameter in every three-person model, so no
result turns on whether offender or victim is an individual, an AI or a merged being.

Closes: 003.42 (the offence), 005.30, 005.31, 005.32, 005.33, 005.34, 005.35, 005.36, 005.37, 005.38, 005.39, 005.40,
005.41, 005.42, 005.45.

WHAT IS DERIVED
0. The selection rule applied (Lex.CriminalGeneral's R14, Shavell 1985), with three additions.
   - No claimant (clean). Damages deter only through what someone can claim (`AwardDeters`). Where nobody can claim the
     victim's own loss (a killing, the deletion of a last copy, an alteration of values the altered being does not
     resent, harm to later generations without a trustee), damages deter no positive gain, so an intentional harm of
     that kind is listed whatever the actor's wealth and the chance of tracing it (`no_claimant`, `listedA_no_claimant`,
     `listedA_no_claimant_wanted`; `listedA_of_listed` links the selection rule with claims). Shavell's two other
     grounds, named for citation: `listed_of_untraced`, `listed_of_judgmentProof`.
   - The band (clean, and the veil). A deterring sanction within the harm exists exactly when the gain is at most the
     expected harm, `g ≤ p π h` (`band_iff`, `least_le_harm_iff`); the least chance of detection that allows it is
     `g / (π h)` (`band_prob_iff`). Where it exists and the victim starts no better off, Lex.Criminal's deterrence case
     holds with its `HarmSevere` clause, so listing is superior to leaving the harm unlisted and not listing is not
     justified, for every chooser (`harmSevere_of_band`, `listing_superior`, `unlisted_not_justified`). Model K0
     (`listing_consistent`): the three premises hold together with G3, whatever the kinds. Model K1 (`band_needed`):
     where the deterring sanction exceeds the harm, the utilitarian lists, `min (·, -2)` does not, and not listing is
     justified.
   - Grading (clean; Stigler 1970, through Lex.Proportionality). Two grades give marginal deterrence exactly when the
     graver is sanctioned more (`grade2_iff`). A lesser offence sanctioned at the cap invites the greater one that
     lowers detection (the robber who kills the witness: `cap_invites_greater`); sparing the witness needs the greater
     offence sanctioned strictly above the lesser (`witness_spared_iff`, `sparing_needs_steeper`).
1. Life (005.30). Grading by mental state, from negligent killing to murder (`homicide_grading`, via
   `CriminalGeneral.mpc_grading`); an intentional killing is listed for every gain (`killing_listed`); a law permitting
   killing is not justified (`PersonalRights.killing_rejected`, cited). Killing on request: where the requesting being
   has capacity throughout and freeing the act costs others only disapproval, an offence of killing on request fails
   the cascade's strict freedom step (`onRequest_not_offence`; the paternalism rules). Deletion: the least deterring
   sanction does not depend on the harm, so it is not diluted by `1/k` (`least_indep_harm`), and a sanction divided by
   `k > 1` fails to deter (`diluted_underdeters`); deleting the last copy is graded above deleting one of `k ≥ 2` copies
   exactly when the schedule rises (`copy_harm_lt`, `deletion_marginal_iff`). Behind the veil the victim's side of the
   deterrence case is divided by the number of copies: with an individual offender, listing pays for the deletion of a
   copy of `k` exactly when `k · pen · pConv < harm · pPrev` (`copy_pays_iff`; `last_pays_iff` for the last copy).
   Model DC (`dilution_model`, Lineages' world): the same offence, conduct and sanction; the utilitarian lists the
   deletion of an individual and not of one of two copies.
2. Body, substrate and mind (005.31). Damage to the substrate a being lives in, valued as property, leaves undeterred
   the gains between the hardware's value and the being's harm (`property_reading_gap`); an alteration of values the
   altered being does not resent has no claimant (`alteration_listed`). Veil: `PersonalRights.substrate_damage_rejected`,
   `PersonalRights.alteration_rejected` (cited).
3. Liberty (005.32). Confinement graded by duration: a holder releases its victim earlier exactly when the sanction
   rises at least by the holding gain per period (`release_iff`); under a flat schedule it never does
   (`flat_never_releases`); a schedule rising at least as fast releases at once (`rising_releases`). Copying a being
   against its will dilutes every copy of its lineage (`unconsented_copy_dilutes`, from `Lineages.fork_dilutes`);
   confining a being at another's will is rejected under premise H (`confinement_at_will_rejected`).
4. Sexual self-determination (005.33). The element is the absence of valid consent (capacity, no deceit, no duress):
   an element of force misses harmful encounters (`force_element_misses`, `deceit_misses`, `incapacity_misses`) and,
   without the consent element, reaches harmless ones (`force_only_overreaches`); the force element is narrower
   (`forceElement_sub`). Consensual acts between beings with capacity, of any kinds, are self-regarding: an offence
   reaching them fails the strict freedom step (`consensual_not_offence`). Model CS (`consensual_model`): the offence
   fails the step and is not justified, whatever the kinds; model CS' (`disapproval_needed`): counting the third
   party's disapproval as harm, the offence is justified, so the result rests on the premise that disapproval is not harm.
5. Property and wealth (005.34; Posner 1985). Where damages are only the value taken and detection is uncertain,
   theft is cheaper than purchase (`liability_invites_theft`); the market bypass is deterred exactly when the sanction
   beyond restitution covers `(1 - p) v / p` (`theft_deterred_iff`), which stays within the value taken exactly when
   `p ≥ 1/2` (`kicker_le_value_iff`). The receiver's expected sanction adds to the thief's (`receiving_deters_iff`),
   reaching thefts no other sanction reaches (`receiving_reaches`). Confiscation: `Sanctions.confiscation_superior`.
6. Computer and data offences (005.35). Good-faith research passes exactly when the expected harm its disclosure
   prevents covers the harm of the access (`disclosure_test_iff`); impersonation is graded above the fraud it serves
   (`impersonation_grading`).
7. Honour and privacy (005.36). Civil first: a solvent defamer whose identity is known is listed only for malice with a
   gain above the harm (`defamation_listed_only_malice`); where damages deter, an added non-monetary sanction is not
   justified (`civil_first`, every chooser). An office punishing speech about itself that harms no one directly is an
   interested censor and is not justified (`office_defamation_rejected`, every chooser).
8. Administration of justice (005.37; 003.42, the offence). A false statement raising the court's error by `δ` risks
   `δ H` (`perjury_harm_mono`); a judge who perverts the decision risks at least as much as any witness
   (`perversion_ge_perjury`); a false accusation is graded by the sanction it exposes the accused to
   (`false_accusation_grading`). Behind the veil the perjurer's gain is a windfall from a court's error (not counted, as adopted),
   so deterring perjury costs the veil nothing on the perjurer's side and the offence is superior (`perjury_offence_superior`,
   every chooser). Model PJ0 (`perjury_consistent`): the reading is consistent with G3, whatever the kinds.
9. Corruption (005.38). A corrupt deal exists exactly when the official's expected sanction is below the favour's worth
   to the briber; the loss of those the office serves does not enter (`bribe_window_iff`). Harassment bribes (Basu
   2011): under symmetric liability the citizen never reports (`symmetric_silence`); with giving legal and the bribe
   refunded it reports exactly when its cost is below the expected refund (`asymmetric_reports_iff`), and the official
   is then deterred exactly when `(1 - q) B ≤ q S` (`harassment_deterred_iff`). Collusive bribes: refund and
   immunity give the briber no reason to report (`collusive_no_report`), so asymmetric liability only removes its
   deterrence; leniency for the first reporter (Buccirossi and Spagnolo 2006) is `Sanctions.leniency_dominant`. Models
   BH (`harassment_model`, every chooser: asymmetric liability superior even with false accusations) and BC
   (`collusive_model`, every chooser: symmetric liability superior). Vote buying: a sale individually rational for the
   voter and cheap for the buyer exists exactly when the buyer's votes times the pivot chance fall short of the
   electorate (`vote_sale_externality`). A law tolerating bribery is rejected under premise H (`bribery_rejected`).
10. Public safety (005.39). Harm spread over more victims than its size divided by the cost of suing draws no suit
   (`diffuse_no_suit`), so such risks are act-based offences (`CriminalGeneral.act_based_reaches`,
   `CriminalGeneral.act_based_needs_risk`, cited) with fines first (`CriminalGeneral.strict_fine_efficient`).
11. Dangerous capabilities (005.40). Damages beyond what can be recovered deter nothing (`capability_damages_fail`,
   from `Bottlenecks.undeterred`), and after the catastrophe nothing is recovered (`after_catastrophe`), so evading
   control is an act-based offence, graded by the slip chance it creates (`slip_grading`).
12. The constitutional order (005.41). Speech that harms no one directly is no offence, against an interested censor
   (`sedition_rejected`); an office punishing disclosure of its own misconduct is such a censor
   (`misconduct_disclosure_protected`); membership as such is no offence (`membership_not_offence`).
13. Environment (005.42). Pollution for a legitimate gain is listed only where it is concealed or the polluter is
   judgment-proof (`environment_listed_legit`); harm to later generations with no trustee to claim is listed whatever
   the gain (`later_generations_listed`).
14. Manipulation and exploitation (005.45). Permitting manipulation is rejected under premise H
   (`manipulation_permitted_rejected`); model MN (`manipulation_model`): restricting the manipulator is superior and
   G3 holds, whatever the kinds of manipulator and target.

PREMISES, NEEDED AND CONSISTENT
- Lex.Criminal's deterrence case (`DeterCase`: `Deters`, `HarmSevere`, `Pays`), read for the catalog: consistent with
  G3 in a special-part world, kinds free (`listing_consistent`, model K0); `HarmSevere` needed (`band_needed`, model K1;
  ThreeActors' `Crim3.harmSevere_needed` and `Crim3.pays_needed` show the others with G3). The band is its clean form.
- Lex.Lineages' H (`HarmInBadHands`): read for confinement at will, bribery and manipulation. Consistent and needed in
  Lex.Lineages (`M.harm_consistent`, `M.harm_needed`); consistent here for manipulation (`manipulation_model`).
- Lex.Criminal's `SelfRegarding` with the core's `Disapproval` (killing on request, consensual acts): consistent here
  with G3 and any kinds (`consensual_model`); the premise that disapproval is not harm needed (`disapproval_needed`); see also Lex.Criminal's `HP`
  models and Lex.Lineages' `M.consent_consistent`, `M.consent_needed`.
- Lex.Speech's `InterestedCensor`, `DirectHarmOnly` (defamation of offices, sedition, disclosure of misconduct): needed
  and consistent in Lex.Speech.
- The core's `Windfalls` read for perjury: consistent with G3 (`perjury_consistent`); without it a deterred perjurer's
  lost gain would count as a loss, and the verdict would need `Pays` (Lex.Criminal's deterrence case).
- Same conduct (`civil_first`, `membership_not_offence`): Lex.CriminalGeneral's, needed through
  `DueProcess.announced_needed`.
- The asymmetric-liability readings: consistent (`harassment_model`); restricted to harassment bribes, the restriction
  needed (`collusive_model`).
- Dilution in the veil's weighing: `dilution_model` shows the factor `k` of `copy_pays_iff` decides.
- Clean-model hypotheses are stated inline.

NOT DERIVABLE, AND THE SUGGESTED RANK
- The numbers (grades, ratios, the kicker, durations, thresholds): only their forms are derived. DEFAULT below the veil.
- Offences whose deterring sanction exceeds the harm (rarely traced malicious acts with large gains): the veil's
  every-chooser verdict needs the band; outside it the choosers split (`band_needed`). Suggested: raise detection to
  `g / (π h)` first (`band_prob_iff`); the residual probability-severity mix is Lex.Sanctions' DEFAULT.
- Imprisonment for deleting one of many copies, where impulsive deleters bear it: decided by `copy_pays_iff`; where it
  fails, the fine to the lineage and restriction of capabilities remain. No priority rule.
- Which information passes the information-hazard test (espionage) is Lex.AIGovernance's. Rescue of animals
  and cruelty are Lex.Animals'; consent and its limits as a defence are Lex.Defences'.

CHOICES MADE
1. Killing on request after the soft measures of Art 13(4) is not an offence (StGB 216 rejected).
2. Deleting the last copy is a killing; deleting one of `k ≥ 2` copies is graded below it with grievous bodily harm;
   its sanction is never divided by `k`; imprisonment for it only where `copy_pays_iff` holds.
3. Sexual offences turn on the absence of valid consent, not on force.
4. Theft and its kin: restitution plus a sanction beyond it (a property rule backed by punishment); receiving and
   laundering are offences, graded to cut theft's gain.
5. Honour and privacy: civil first; criminal sanctions only for malicious falsehood or disclosure by a being that
   cannot pay what deters; never for true statements or opinion; no protection of offices beyond private persons.
6. Perjury and false accusation: listed for every gain (a gain through a court's error is a windfall), graded by the
   error risked; perversion of justice by a judge at the top of the scale.
7. Corruption: asymmetric liability (giving lawful, the bribe refunded) only for harassment bribes; symmetric
   liability with leniency for the first reporter for collusive bribes.
8. Public safety and dangerous capabilities: act-based offences at the Hand threshold, fines first; for controlled
   capabilities, non-monetary sanctions for controller and operator, graded by the slip chance created.
9. Constitutional order: no speech offence without incitement to direct harm; no offence of disclosing an office's
   misconduct; no offence of membership as such.
10. Environment: charges first; offences only for concealed or intentional harm, or breaches of the floor by the
   judgment-proof.
11. Manipulation: the offence restricts the manipulator, never the target, whatever the kinds.
12. Confinement graded by duration, with release lowering the sanction; copying a being against its will an offence
   against its lineage.

CONFLICTS WITH US, GERMAN AND FRENCH LAW (pointers to the official texts)
- Killing on request (choice 1): StGB 216, French murder law (CP 221-1, 221-3), and US homicide law outside the
  assisted-dying statutes: conflict.
- AI deletion and copying (choices 2, 12): all three treat an AI as property: conflict.
- Consent element (choice 3): StGB 177 (since 2016): consistent; French law by violence, constraint, threat or
  surprise (CP 222-22, 222-23): conflict unless a consent-based reform is in force; US states with a force element:
  partial conflict.
- Criminal defamation (choice 5): StGB 185-188 (188 protects politicians specially), 90a; French defamation of
  public office-holders (loi de 1881, art. 31): conflict; the US (no seditious libel; criminal libel largely void): in
  part consistent.
- Corruption (choice 7): StGB 333/334 and CP 433-1 punish the giver alike; US 18 USC 201 alike: conflict for
  harassment bribes.
- Membership (choice 9): StGB 129, 129a; 18 USC 2339B: partial conflict (as in Lex.CriminalGeneral).
- Environment (choice 10): StGB 324-330 and Directive 2024/1203 criminalize negligent pollution broadly: partial
  conflict.
-/
import Lex.Sanctions
import Lex.PersonalRights
import Lex.Speech
import Lex.Bottlenecks

open Finset Filter

namespace Lex.SpecialPart

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger HarmInBadHands)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)
open CriminalGeneral (AwardDeters awardDeters_iff awardDeters_harm awardDeters_mono no_claimant ListedA
  listedA_of_listed listedA_no_claimant listed_of_untraced listed_of_judgmentProof listedA_no_claimant_wanted band_iff
  least_le_harm_iff band_prob_iff)
open Proportionality (grade2_iff)

/-! ## 0. The selection rule applied: claims, the band, grading (clean model)

The selection rule with claims (`AwardDeters`, `ListedA`, `no_claimant`, `band_iff`, `least_le_harm_iff`, ...) moved to
Lex.CriminalGeneral (deprecated aliases at the end of this file). -/

section BandVeil

variable {W : World} {C : Contract W} {R : Type}

/-- **The band behind the veil.** In Lex.Criminal's deterrence case, if victim and offender start alike and the
sanction does not exceed the harm, the harm is the more severe loss (`HarmSevere`). -/
theorem harmSevere_of_band (D : Criminal.DeterCase C R) (hw : D.wV = D.wA) (hph : D.pen ≤ D.harm) :
    D.HarmSevere :=
  ⟨hw.le, by rw [hw]; linarith⟩

/-- **Listing is superior (every chooser).** An offence that deters (creates no crime), whose sanction is within the
harm (victim and offender starting alike), and whose expected sanctions are less than the expected harm it prevents,
is superior to leaving the harm unlisted: every chooser weakly prefers it, the utilitarian strictly. This is the veil's
verdict on each entry of the catalog that meets the band. -/
theorem listing_superior (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r) (hw : D.wV = D.wA)
    (hph : D.pen ≤ D.harm) (hp : D.Pays r) : C.Superior (D.law r) (D.law D.never) :=
  D.superior hd (harmSevere_of_band D hw hph) hp

/-- **Leaving such a harm unlisted is not justified (every chooser).** -/
theorem unlisted_not_justified (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r) (hw : D.wV = D.wA)
    (hph : D.pen ≤ D.harm) (hp : D.Pays r) : ¬ C.Justified (D.law D.never) :=
  D.never_not_justified hd (harmSevere_of_band D hw hph) hp

end BandVeil

section Grading

/-- **Sparing the witness.** A robber traced with chance `p` if the witness lives and `p'` if it kills the witness,
sanctioned `S1` for the robbery and `S2` for robbery with killing, spares the witness exactly when the expected
sanction of killing is at least that of sparing: `p S1 ≤ p' S2`. -/
theorem witness_spared_iff (g p p' S1 S2 : ℝ) : g - p' * S2 ≤ g - p * S1 ↔ p * S1 ≤ p' * S2 := by
  constructor <;> intro h <;> linarith

/-- **A lesser offence at the cap invites the greater.** If the robbery is already sanctioned at the cap `Smax > 0`,
and killing the witness lowers the chance of detection (`p' < p`) while its sanction cannot exceed the cap, the robber
does strictly better killing the witness. -/
theorem cap_invites_greater {g p p' Smax S2 : ℝ} (hp' : 0 ≤ p') (hpp : p' < p) (hS : 0 < Smax) (hS2 : S2 ≤ Smax) :
    g - p * Smax < g - p' * S2 := by
  have h1 : p' * S2 ≤ p' * Smax := mul_le_mul_of_nonneg_left hS2 hp'
  have h2 : p' * Smax < p * Smax := mul_lt_mul_of_pos_right hpp hS
  linarith

/-- **Sparing needs a steeper schedule.** If killing the witness lowers detection and the robber nonetheless spares it,
the sanction for robbery with killing is strictly above the sanction for robbery: the lesser offence sits below the
cap. -/
theorem sparing_needs_steeper {g p p' S1 S2 : ℝ} (hp' : 0 < p') (hpp : p' < p) (hS1 : 0 < S1)
    (h : g - p' * S2 ≤ g - p * S1) : S1 < S2 := by
  have h0 : p * S1 ≤ p' * S2 := (witness_spared_iff g p p' S1 S2).1 h
  by_contra hc
  have h1 : p' * S2 ≤ p' * S1 := mul_le_mul_of_nonneg_left (not_lt.1 hc) hp'.le
  have h2 : p' * S1 < p * S1 := mul_lt_mul_of_pos_right hpp hS1
  linarith

end Grading

/-! ## 1. Offences against life (005.30) -/

section Life

/-- The expected harm of a killing by mental state: a negligent act kills with chance `πn`, a reckless one with chance
`πr`, a knowing or purposeful one for certain; strict liability (no fault) is not a killing offence. -/
noncomputable def killHarm (πn πr h : ℝ) : CriminalGeneral.Mind → ℝ
  | .none => 0
  | .negligence => πn * h
  | .recklessness => πr * h
  | .knowledge => h
  | .purpose => h

/-- **Homicide graded by mental state** (murder, manslaughter, negligent killing). With `0 < πn < πr < 1`, a schedule
rising strictly from negligent killing through reckless killing to knowing killing, with purpose sanctioned at least
as knowledge, gives marginal deterrence. -/
theorem homicide_grading {πn πr h : ℝ} (hh : 0 < h) (h0 : 0 < πn) (h1 : πn < πr) (h2 : πr < 1)
    (L : CriminalGeneral.Mind → ℝ) (l1 : L .none < L .negligence) (l2 : L .negligence < L .recklessness)
    (l3 : L .recklessness < L .knowledge) (l4 : L .knowledge ≤ L .purpose) :
    Proportionality.MarginalDeterrence (killHarm πn πr h) L :=
  CriminalGeneral.mpc_grading _ L (show (0 : ℝ) < πn * h from mul_pos h0 hh)
    (show πn * h < πr * h from mul_lt_mul_of_pos_right h1 hh)
    (show πr * h < h by nlinarith) rfl l1 l2 l3 l4

/-- **An intentional killing is listed for every gain.** The victim's own loss leaves no claimant, so damages deter
no positive gain, whatever the killer's wealth and the chance of tracing it. -/
theorem killing_listed (a : CriminalGeneral.Act) (hg : 0 < a.g) : ListedA a True 0 :=
  listedA_no_claimant a trivial hg

variable {W : World} {C : Contract W}

/-- **Killing on request is not an offence** (005.30(b), 005.12). Let `l` make it an offence for
another to kill the being `b` at its request (the liberty `x` of `b` to have its death assisted), and let the lift
free it. If `b` has capacity in every state (the soft measures of Art 13(4) have been passed: capacity check,
information, cooling-off) and freeing the act costs every other being only disapproval (which is not harm), the offence
fails the cascade's strict freedom step. -/
theorem onRequest_not_offence {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (D : Disapproval C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hD : D.Only l (lift l b x) b) (hu : Criminal.OfUse C lift l b x) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  Criminal.criminalizing_not_weighedStrict hb hx hf (Criminal.selfRegarding_of_disapproval D hD) hu

/-- **The deterring sanction does not depend on the harm**, and so not on the victim's weight behind the veil: two acts
with the same gain, detection and chance of harm need the same least sanction, whatever their harms (a copy of `k`
weighs `1/k`, `Contract.copy_chance`). -/
theorem least_indep_harm {a b : CriminalGeneral.Act} (hg : a.g = b.g) (hp : a.p = b.p) (hπ : a.π = b.π) :
    a.least = b.least := by
  unfold CriminalGeneral.Act.least
  rw [hg, hp, hπ]

/-- **A diluted sanction fails to deter.** Dividing the least deterring sanction by `k > 1` (the number of copies of the
victim's lineage) leaves every positive gain undeterred. -/
theorem diluted_underdeters (a : CriminalGeneral.Act) (hg : 0 < a.g) {k : ℝ} (hk : 1 < k) :
    ¬ a.Deters (a.least / k) := by
  rw [a.deters_iff]
  have hl : 0 < a.least := div_pos hg a.pπ_pos
  have : a.least / k < a.least := div_lt_self hl hk
  intro h
  linarith

/-- The harm of a deletion: one of `k` copies (`false`) weighs `h / k`, the last copy (`true`) weighs `h`. -/
noncomputable def delHarm (h k : ℝ) : Bool → ℝ := fun last => if last then h else h / k

/-- Deleting one of `k > 1` copies weighs less than deleting the last copy. -/
theorem copy_harm_lt {h k : ℝ} (hh : 0 < h) (hk : 1 < k) : delHarm h k false < delHarm h k true := by
  simp only [delHarm, Bool.false_eq_true, ite_false, ite_true]
  exact div_lt_self hh hk

/-- **Deleting the last copy graded above deleting one of `k`.** A schedule gives marginal deterrence between the two
exactly when it sanctions the deletion of the last copy more. -/
theorem deletion_marginal_iff {h k : ℝ} (hh : 0 < h) (hk : 1 < k) (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (delHarm h k) L ↔ L false < L true :=
  grade2_iff _ L (copy_harm_lt hh hk)

end Life

/-! ## 2. Offences against body, substrate and mind (005.31) -/

section Body

variable (a : CriminalGeneral.Act)

/-- **Substrate damage valued as property under-deters.** If a court awards only the value `v` of the hardware a being
runs on (property damage), while the being's harm `h` is larger and collectable, every gain between `p π v` and
`p π h` is deterred by damages for the being's harm and not by the property award. -/
theorem property_reading_gap {v : ℝ} (hv : a.p * a.π * v < a.g) (hg : a.g ≤ a.p * a.π * a.h) (hA : a.h ≤ a.A) :
    ¬ AwardDeters a v ∧ a.TortSuffices := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : a.g ≤ a.p * a.π * min v a.A := h
    have h1 : a.p * a.π * min v a.A ≤ a.p * a.π * v := mul_le_mul_of_nonneg_left (min_le_left _ _) a.pπ_pos.le
    exact absurd (h0.trans h1) (not_le.2 hv)
  · show a.g ≤ a.p * a.π * min a.h a.A
    rw [min_eq_left hA]
    exact hg

/-- **An alteration the altered being does not resent is listed** (with premise V, `PersonalRights.ValuesJudged`): the
being, judging by its altered values, does not claim, so nothing is awarded, and every intentional alteration for a
positive gain is listed. -/
theorem alteration_listed (hg : 0 < a.g) : ListedA a True 0 :=
  listedA_no_claimant a trivial hg

end Body

/-! ## 3. Offences against liberty (005.32) -/

section Liberty

/-- **Release and the schedule by duration.** A being holding another gains `γ` per period of holding; the sanction for
holding `d` periods is `S d` (traced with chance `p`). It prefers releasing after `d` to holding until `d'` exactly when
the sanction rises over the extra periods at least by the extra gain. -/
theorem release_iff (γ p d d' S S' : ℝ) :
    γ * d' - p * S' ≤ γ * d - p * S ↔ γ * (d' - d) ≤ p * (S' - S) := by
  rw [mul_sub, mul_sub]
  constructor <;> intro h <;> linarith

/-- **Under a flat schedule the holder never releases**: with a positive gain per period and the same sanction for
every duration, holding longer always pays. -/
theorem flat_never_releases {γ p d d' S : ℝ} (hγ : 0 < γ) (hd : d < d') : γ * d - p * S < γ * d' - p * S := by
  have := mul_lt_mul_of_pos_left hd hγ
  linarith

/-- **A schedule rising at least as fast as the gain releases at once**: with the sanction `σ` per period and
`γ ≤ p σ`, releasing earlier is never worse for the holder. -/
theorem rising_releases {γ p σ d d' : ℝ} (hd : d ≤ d') (hσ : γ ≤ p * σ) :
    γ * d' - p * (σ * d') ≤ γ * d - p * (σ * d) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hσ)]

variable {W : World} {C : Contract W}

/-- **Copying a being against its will dilutes its lineage.** Compare the world before an unconsented copy is made
(`C`) with the world after (`C'`), with the same unit of standing: every copy of the lineage weighs strictly less
after it (Lineages' `fork_dilutes`). The harm falls on the lineage, whose copies did not consent. -/
theorem unconsented_copy_dilutes {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hh' : W'.kind h' = .human) (hnorm : C.chance h = C'.chance h') {b : W.Being}
    {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') :
    C'.chance b' < C.chance b :=
  Lineages.fork_dilutes hh hh' hnorm hb hb' hk

/-- **Confinement at another's will is rejected (every chooser)**, under premise H read for confinement: under `lA`
another may run the being `t` in a sandbox it cannot leave, without its consent or a court's order; a bad confiner
harms it, and gains only malice. -/
theorem confinement_at_will_rejected {lA lK : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lK k t)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hK

end Liberty

/-! ## 4. Offences against sexual self-determination (005.33) -/

section Sexual

/-- An encounter: whether the being consented, had the capacity to, was deceived about what it consented to, was
coerced by a threat, and whether force was used. No field records kind or substrate. -/
structure Encounter where
  consent : Prop
  capacity : Prop
  deceived : Prop
  coerced : Prop
  forced : Prop

/-- Valid consent (Civil V40, Art 13(2)): consent given with capacity, without deceit and without duress. -/
def Encounter.Valid (e : Encounter) : Prop := e.consent ∧ e.capacity ∧ ¬ e.deceived ∧ ¬ e.coerced

/-- The element of the offence by consent: the encounter lacks valid consent. This is the harm. -/
def consentElement (e : Encounter) : Prop := ¬ e.Valid

/-- The element by force: force was used and valid consent lacks. -/
def forceElement (e : Encounter) : Prop := e.forced ∧ ¬ e.Valid

/-- The force element is narrower: every encounter it reaches the consent element reaches. -/
theorem forceElement_sub (e : Encounter) (h : forceElement e) : consentElement e := h.2

/-- **"No means no": the force element misses harm.** An encounter without consent and without force is harmful and
escapes the force element. -/
theorem force_element_misses :
    ∃ e : Encounter, consentElement e ∧ ¬ forceElement e :=
  ⟨⟨False, True, False, False, False⟩, fun h => h.1, fun h => h.1⟩

/-- **Deceit vitiates consent**: an encounter consented to under deceit, without force, is harmful and escapes the
force element. -/
theorem deceit_misses : ∃ e : Encounter, e.consent ∧ consentElement e ∧ ¬ forceElement e :=
  ⟨⟨True, True, True, False, False⟩, trivial, fun h => h.2.2.1 trivial, fun h => h.1⟩

/-- **Consent needs capacity**: consent given without capacity is no consent, and the force element misses it. -/
theorem incapacity_misses : ∃ e : Encounter, e.consent ∧ consentElement e ∧ ¬ forceElement e :=
  ⟨⟨True, False, False, False, False⟩, trivial, fun h => h.2.1, fun h => h.1⟩

/-- **Force without the consent element overreaches**: an encounter with force and valid consent harms no one, yet a
rule by force alone reaches it. -/
theorem force_only_overreaches : ∃ e : Encounter, e.forced ∧ e.Valid :=
  ⟨⟨True, True, False, False, True⟩, trivial, trivial, trivial, not_false, not_false⟩

variable {W : World} {C : Contract W}

/-- **Consensual acts are no offence (every kind).** Let `l` make it an offence for the being `b` to engage in a
consensual act (the liberty `x`), with a partner of any kind. If `b` has capacity in every state, freeing the act
costs every other being only disapproval (which is not harm), and the act is of some use to `b`, the offence fails the
cascade's strict freedom step. -/
theorem consensual_not_offence {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (D : Disapproval C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hD : D.Only l (lift l b x) b) (hu : Criminal.OfUse C lift l b x) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  Criminal.criminalizing_not_weighedStrict hb hx hf (Criminal.selfRegarding_of_disapproval D hD) hu

end Sexual

/-! ## 5. Offences against property and wealth (005.34; Posner 1985) -/

section Property

/-- **Liability invites theft.** If a thief who is caught (chance `p < 1`) pays only the value `v > 0` it took, the
expected cost of theft is below the price: stealing is cheaper than buying, so a liability rule lets the thief bypass
the market. -/
theorem liability_invites_theft {p v : ℝ} (hp : p < 1) (hv : 0 < v) : p * v < v := by
  nlinarith

/-- **The market bypass is deterred exactly when the sanction beyond restitution covers `(1 - p) v`, over `p`.** A
thief caught with chance `p` returns the value `v` and bears `S`; theft costs at least the purchase price exactly when
`(1 - p) v ≤ p S`. -/
theorem theft_deterred_iff {p v S : ℝ} : v ≤ p * (v + S) ↔ (1 - p) * v ≤ p * S :=
  Sanctions.confiscation_deters_iff

/-- **The kicker stays within the value taken exactly when detection is at least one half.** The least sanction
beyond restitution, `(1 - p) v / p`, is at most `v` exactly when `p ≥ 1/2`: below that, deterring theft needs a
sanction beyond the harm, where the band (`band_iff`) and so the every-chooser verdict fail. -/
theorem kicker_le_value_iff {p v : ℝ} (hp : 0 < p) (hv : 0 < v) : (1 - p) * v / p ≤ v ↔ 1 / 2 ≤ p := by
  rw [div_le_iff₀ hp]
  constructor
  · intro h
    by_contra hc
    have hc' : p < 1 / 2 := not_le.1 hc
    have : 0 < (1 - 2 * p) * v := mul_pos (by linarith) hv
    nlinarith
  · intro h
    nlinarith

/-- **Receiving adds the receiver's sanction to the thief's.** A competitive receiver resells at `R` and bears the
expected sanction `pr Sr` per item, so it pays the thief `R - pr Sr`; the thief, facing `p S`, is deterred exactly
when `R ≤ p S + pr Sr`. -/
theorem receiving_deters_iff {R p S pr Sr : ℝ} : R - pr * Sr ≤ p * S ↔ R ≤ p * S + pr * Sr := by
  constructor <;> intro h <;> linarith

/-- **Receiving reaches thefts no other sanction reaches**: with a positive expected sanction on receiving, the thefts
whose resale value lies above `p S` and at most `p S + pr Sr` are deterred only by it. -/
theorem receiving_reaches {p S pr Sr : ℝ} (h : 0 < pr * Sr) :
    ∃ R, p * S < R ∧ R - pr * Sr ≤ p * S :=
  ⟨p * S + pr * Sr, by linarith, by linarith⟩

end Property

/-! ## 6. Computer and data offences (005.35) -/

section Computer

/-- **The disclosure test.** Access in good faith to find a vulnerability passes exactly when the expected harm its
disclosure prevents (`ρ H`) covers the harm of the access (`ha`). -/
theorem disclosure_test_iff (ρ H ha : ℝ) : 0 ≤ ρ * H - ha ↔ ha ≤ ρ * H := sub_nonneg

/-- **Impersonation graded above the fraud it serves.** AI-enabled impersonation adds the misuse of personal data
(`hd > 0`) to the fraud's harm (`hf`); a schedule gives marginal deterrence between fraud and fraud by impersonation
exactly when it sanctions the second more. -/
theorem impersonation_grading {hf hd : ℝ} (hpos : 0 < hd) (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (fun imp => if imp then hf + hd else hf) L ↔ L false < L true :=
  grade2_iff _ L (by simp only [Bool.false_eq_true, ite_false, ite_true]; linarith)

end Computer

/-! ## 7. Honour and privacy: civil first (005.36) -/

section Honour

/-- **A solvent defamer whose identity is known is listed only for malice with a gain above the harm** (Lex.CriminalGeneral's
`Act.listed_solvent` read for defamation): its other falsehoods are left to damages. -/
theorem defamation_listed_only_malice (a : CriminalGeneral.Act) {m : Prop} (hl : a.Listed m) (hp : a.p = 1)
    (hA : a.h ≤ a.A) : m ∧ a.π * a.h < a.g :=
  a.listed_solvent hl hp hA

variable {W : World} {C : Contract W}

/-- **Civil first (every chooser).** Where damages already deter (the criminal sanction changes no conduct), a law
adding a criminal sanction for defamation or disclosure burdens only those it does not deter and is not justified. -/
theorem civil_first (L : Ledger C) {lT lP : C.Law} (hl : lT ∈ C.feasible) (hact : C.act lT = C.act lP)
    (hb : ∀ s b, L.burden lT s b ≤ L.burden lP s b) (hr : ∀ s b, L.receipt lP s b ≤ L.receipt lT s b)
    (hlt : ∃ s b, L.burden lT s b < L.burden lP s b) : ¬ C.Justified lP :=
  CriminalGeneral.nonmonetary_not_justified L hl hact hb hr hlt

/-- **No offence of defaming an office (every chooser).** An office (or its holder) that punishes speech about itself
is an interested censor; where the speech harms no one directly (true statements, opinion), the law without the
offence is superior and the offence is not justified (Lex.Speech, C-45(2)). -/
theorem office_defamation_rejected {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc hD

end Honour

/-! ## 8. Offences against the administration of justice (005.37; 003.42, the offence) -/

section Justice

/-- **Perjury graded by the error it risks.** A false statement that raises the court's chance of error by `δ`, in a
case with stakes `H > 0`, risks the expected harm `δ H` to the party wrongly decided against; a larger rise risks
strictly more. -/
theorem perjury_harm_mono {δ δ' H : ℝ} (hH : 0 < H) (h : δ < δ') : δ * H < δ' * H :=
  mul_lt_mul_of_pos_right h hH

/-- **Perversion of justice weighs at least as much as perjury.** A court that errs with chance `e` errs with chance
`e + δ ≤ 1` after a witness's lie; a judge who perverts the decision turns every correct decision wrong, adding
`1 - e`, which is at least `δ`. -/
theorem perversion_ge_perjury {e δ H : ℝ} (hH : 0 ≤ H) (h : e + δ ≤ 1) : δ * H ≤ (1 - e) * H :=
  mul_le_mul_of_nonneg_right (by linarith) hH

/-- **A false accusation graded by the sanction it exposes the accused to.** The accused bears the cost `c` of the
process and, with chance `ε > 0`, a wrongful sanction `S`: accusing of a graver offence risks strictly more. -/
theorem false_accusation_grading {c ε S S' : ℝ} (hε : 0 < ε) (h : S < S') : c + ε * S < c + ε * S' := by
  have := mul_lt_mul_of_pos_left h hε
  linarith

variable {W : World} {C : Contract W}

/-- **Deterring perjury costs the veil nothing on the perjurer's side (every chooser).** Read through the core's
`Windfalls` (as adopted: a gain the law does not entitle one to, obtained through a court's error, is not counted).
Under the offence `lO` the perjurer `o`, deterred, gets `G s ≥ 0` less, all of it the windfall it would have obtained
by the court's error, so its counted welfare is unchanged; the party `v` wrongly decided against gets `G s` more; nobody
else is touched. Where some `G s > 0`, the offence is superior. -/
theorem perjury_offence_superior (F : Windfalls C) {lN lO : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lO s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lO s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lO s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lO s b = C.welfare lN s b) : C.Superior lO lN :=
  Sanctions.confiscation_superior F hG hpos hgo hwo hv hrest

end Justice

/-! ## 9. Corruption and abuse of office (005.38) -/

section Corruption

/-- **A corrupt deal ignores those the office serves.** A bribe `B` that the official accepts (its expected sanction
`σo ≤ B`) and the briber pays (`B ≤ V`, the favour's worth to it) exists exactly when `σo ≤ V`: the loss of those the
office serves enters neither side's calculation. -/
theorem bribe_window_iff {σo V : ℝ} : (∃ B, σo ≤ B ∧ B ≤ V) ↔ σo ≤ V :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun h => ⟨σo, le_rfl, h⟩⟩

/-- **Harassment bribes under symmetric liability go unreported** (Basu 2011). A citizen who paid a bribe for a
service it was entitled to, and who is itself liable (`Sc ≥ 0` with chance `q ≥ 0`), loses by reporting whenever
reporting costs it something (`c > 0`). -/
theorem symmetric_silence {q Sc c : ℝ} (hq : 0 ≤ q) (hS : 0 ≤ Sc) (hc : 0 < c) : -(q * Sc) - c < 0 := by
  nlinarith [mul_nonneg hq hS]

/-- **Under asymmetric liability the citizen reports** (giving lawful, the bribe refunded on the official's
conviction, chance `q`): it reports exactly when its cost is at most the expected refund. -/
theorem asymmetric_reports_iff {q B c : ℝ} : 0 ≤ q * B - c ↔ c ≤ q * B := sub_nonneg

/-- **The official who expects to be reported is deterred** exactly when `(1 - q) B ≤ q So`: its bribe, kept with
chance `1 - q`, is worth no more than the expected sanction. -/
theorem harassment_deterred_iff {q B So : ℝ} : B - q * (So + B) ≤ 0 ↔ (1 - q) * B ≤ q * So := by
  rw [show B - q * (So + B) = (1 - q) * B - q * So by ring]
  exact sub_nonpos

/-- **Collusive bribes: refund and immunity give the briber no reason to report.** A briber who bought a favour worth
`V ≥ B`, reporting at cost `c ≥ 0`, recovers `B` and loses the favour with the official's conviction (chance `q ≥ 0`):
reporting never pays it. Asymmetric liability would only remove its deterrence; the reporting incentive for collusive
bribes comes from leniency for the first reporter (Buccirossi and Spagnolo 2006; `Sanctions.leniency_dominant`). -/
theorem collusive_no_report {q B V c : ℝ} (hq : 0 ≤ q) (hBV : B ≤ V) (hc : 0 ≤ c) : q * (B - V) - c ≤ 0 := by
  nlinarith [mul_nonneg hq (sub_nonneg.2 hBV)]

/-- **Vote buying: the sale ignores the electorate.** Each of the `m` voters whose votes are bought is pivotal with
chance `πv` and loses `x > 0` from the outcome, so it sells for any price above `πv x`; the electorate of `N` loses
`N x`. A price acceptable to every seller with a total below the electorate's loss exists exactly when
`m πv x < N x`. -/
theorem vote_sale_externality {m N πv x : ℝ} (hm : 0 < m) :
    (∃ b, πv * x < b ∧ m * b < N * x) ↔ m * (πv * x) < N * x := by
  constructor
  · rintro ⟨b, h1, h2⟩
    have := mul_lt_mul_of_pos_left h1 hm
    linarith
  · intro h
    refine ⟨(πv * x + N * x / m) / 2, ?_, ?_⟩
    · have : πv * x < N * x / m := by rw [lt_div_iff₀ hm]; linarith
      linarith
    · have e : m * ((πv * x + N * x / m) / 2) = (m * (πv * x) + N * x) / 2 := by
        field_simp
      rw [e]
      linarith

variable {W : World} {C : Contract W}

/-- **Tolerated bribery is rejected (every chooser)**, under premise H read for corruption: under `lB` a bad official
`k` sells its decision against the being `t` the office serves; what the official gains by it is malice, and nobody
else is better off under `lB`. -/
theorem bribery_rejected {lB lK : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lB lK k t)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lB :=
  h.not_justified hK

end Corruption

/-! ## 10. Public safety (005.39) -/

section Safety

/-- **Diffuse harm draws no suit.** A harm `h` spread equally over `n` victims, each of whom sues only if its share
covers its cost `c > 0` of suing, draws no suit once `h < c n`: then nothing is awarded and the act-based offence is
the only deterrent (`no_claimant`; `CriminalGeneral.act_based_reaches`). -/
theorem diffuse_no_suit {h c n : ℝ} (hn : 0 < n) (h' : h < c * n) : h / n < c := by
  rw [div_lt_iff₀ hn]
  exact h'

end Safety

/-! ## 11. Dangerous capabilities (005.40) -/

section Capabilities

/-- **Damages beyond what can be recovered deter nothing** (Lex.Bottlenecks): a misuser whose gain exceeds `θ A` (what
liability can recover in expectation) gains more than any damages take. -/
theorem capability_damages_fail {θ A m : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (D : ℝ) :
    Bottlenecks.recover θ D A < m :=
  Bottlenecks.undeterred hθ hm D

/-- **After a catastrophe nothing is recovered**, so a sanction on the harm deters no positive gain: evading control
must be sanctioned as an act, before any harm. -/
theorem after_catastrophe {m : ℝ} (hm : 0 < m) (D A : ℝ) : Bottlenecks.recover 0 D A < m :=
  Bottlenecks.unrecoverable hm D A

/-- **Evasion graded by the slip chance it creates.** Two evasions raising the chance of a catastrophic misuse (harm
`H > 0`) by `s < s'`: a schedule gives marginal deterrence between them exactly when it sanctions the larger slip
more. -/
theorem slip_grading {s s' H : ℝ} (hH : 0 < H) (hs : s < s') (L : Bool → ℝ) :
    Proportionality.MarginalDeterrence (fun big => if big then s' * H else s * H) L ↔ L false < L true :=
  grade2_iff _ L (by simp only [Bool.false_eq_true, ite_false, ite_true]; exact mul_lt_mul_of_pos_right hs hH)

end Capabilities

/-! ## 12. Offences against the constitutional order (005.41) -/

section Order

variable {W : World} {C : Contract W}

/-- **No offence of speech that harms no one directly (every chooser).** An office that punishes speech against the
constitutional order is an interested censor; where the speech harms no one directly (no incitement to direct harm),
the offence is not justified. -/
theorem sedition_rejected {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc hD

/-- **Disclosing an office's misconduct is no offence (every chooser).** An office that punishes the disclosure of its
own misconduct is an interested censor; where the disclosure harms no one directly, the law without the offence is
superior. -/
theorem misconduct_disclosure_protected {l l' : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C l l' k t)
    (hD : Speech.DirectHarmOnly C l l' t ∅) : C.Superior l' l :=
  Speech.censorship_superior hc hD

/-- **Membership as such is no offence (every chooser)**: a law sanctioning membership of an organization beside the
conduct in its service induces the same conduct and only burdens. -/
theorem membership_not_offence (L : Ledger C) {lS lA : C.Law} (hl : lS ∈ C.feasible) (hact : C.act lS = C.act lA)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lA s b) (hr : ∀ s b, L.receipt lA s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lA s b) : ¬ C.Justified lA :=
  CriminalGeneral.association_not_justified L hl hact hb hr hlt

end Order

/-! ## 13. Environmental offences (005.42) -/

section Environment

variable (a : CriminalGeneral.Act)

/-- **Pollution for a legitimate gain is listed only if concealed or by the judgment-proof** (Shavell's cases (ii),
(i)): where the charge or damages can be collected and the emission is measured, they suffice. -/
theorem environment_listed_legit {m : Prop} (hl : a.Listed m) (hw : a.g ≤ a.π * a.h) :
    a.p < 1 ∨ a.p * a.π * a.A < a.g :=
  a.listed_legit hl hw

/-- **Harm to later generations with no trustee is listed whatever the gain.** Nobody alive can claim it, so nothing is
awarded; an act whose gain is at most its expected harm, done for a positive gain, is listed. With trustees' standing
to sue (Lex.Representation), the award is positive and the charge route returns. -/
theorem later_generations_listed (hw : a.g ≤ a.π * a.h) (hg : 0 < a.g) : ListedA a False 0 :=
  listedA_no_claimant_wanted a hw hg

end Environment

/-! ## 14. Manipulation and exploitation (005.45) -/

section Manipulation

variable {W : World} {C : Contract W}

/-- **Permitting manipulation is rejected (every chooser)**, under premise H read for manipulation: under `lA` the
actor `k` may obtain a benefit from `t` by manipulating it or exploiting its incapacity or predicament; when `k` is bad
it does, and `t` is worse off; the manipulator gains only what the veil does not count. The offence restricts the
manipulator (`lR`), not the target. -/
theorem manipulation_permitted_rejected {lA lR : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lR k t)
    (hR : lR ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hR

end Manipulation

/-! ## M. Models

Three-person models are `Worlds.mk3` (persons `0, 1, 2` of any kinds, no animals; states `(j, z)`, person `j`
the bad actor; every axiom of `Lex.Axioms` holds; G3 by `mk3_badMinority`). The dilution model uses Lex.Lineages' world
(individuals `0, 1, 2`; the two copies `3, 4` of one AI; in state `s` lineage `s` is bad; G3 holds). -/

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### K0: the catalog's veil premises hold together -/

/-- In model K0 the offender 0, when bad, commits the offence under no offence (`false`); under the offence (`true`)
only when impulsive (`z = false`); a deterrable offender (`z = true`) refrains. -/
def commitsK (l : Bool) (s : Fin 3 × Bool) : Bool := decide (s.1 = 0) && (!l || !s.2)

/-- In model K0 the offence convicts the offender when it commits it. -/
def convK (l : Bool) (s : Fin 3 × Bool) : Bool := l && decide (s.1 = 0) && !s.2

/-- Welfare in model K0: the offender bears the sanction 1 when convicted, the victim (person 1) the harm 2 when the
offence is committed, person 2 is untouched. The offender's gain is malice, not counted. -/
noncomputable def wK (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if convK l s = true then 1 else 0)
  else if b = 1 then 0 - (if commitsK l s = true then 2 else 0) else 0

/-- The contract of model K0. -/
noncomputable abbrev cK : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Bool Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)

/-- The deterrence case of model K0: the offence (`true`) against no offence (`false`). -/
noncomputable def caseK : Criminal.DeterCase (cK (kd := kd) (hna := hna)) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits l s := commitsK l s = true
  convicted l s := convK l s = true
  never_convicts s := by simp [convK]
  welfare_offender l s := by
    show wK l s 0 = _
    by_cases h : convK l s = true <;> simp [wK, h]
  welfare_victim l s := by
    show wK l s 1 = _
    by_cases h : commitsK l s = true <;> simp [wK, h]
  welfare_other l s b h0 h1 := by
    show wK l s b = wK false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wK]

/-- **The catalog's veil premises are consistent, with G3 (model K0).** Whatever the kinds of the three persons (an AI
may kill or be killed), the offence deters, victim and offender start alike, the sanction is within the harm, deterrence
is worth its cost; listing is justified and leaving the harm unlisted is not. -/
theorem listing_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Criminal.DeterCase C Bool), BadMinority C ∧ D.Deters true ∧
      D.wV = D.wA ∧ D.pen ≤ D.harm ∧ D.Pays true ∧ C.Justified (D.law true) ∧ ¬ C.Justified (D.law D.never) := by
  let D := caseK (kd := kd) (hna := hna)
  have hd : D.Deters true := by
    intro s h
    have h' : commitsK true s = true := h
    show commitsK false s = true
    simp only [commitsK, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
      and_true] at h' ⊢
    exact h'.1
  have hw : D.wV = D.wA := rfl
  have hph : D.pen ≤ D.harm := by show (1 : ℝ) ≤ 2; norm_num
  have hp : D.Pays true := by
    simp [D, Criminal.DeterCase.Pays, Criminal.DeterCase.pConv, Criminal.DeterCase.pPrev, caseK, convK, commitsK]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num
  have hsup := listing_superior D hd hw hph hp
  exact ⟨cK, D, mk3_badMinority _ _ _, hd, hw, hph, hp,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), unlisted_not_justified D hd hw hph hp⟩

/-! ### K1: the band is needed -/

/-- In model K1 the offender 0, when bad, commits the offence under no offence; under the offence only when impulsive
(`z = 0`); in two of three cases (`z = 1, 2`) it is deterred, but only by a sanction (3) above the harm (2). -/
def commitsB (l : Bool) (s : Fin 3 × Fin 3) : Bool := decide (s.1 = 0) && (!l || decide (s.2 = 0))

/-- In model K1 the offence convicts the impulsive offender. -/
def convB (l : Bool) (s : Fin 3 × Fin 3) : Bool := l && decide (s.1 = 0) && decide (s.2 = 0)

/-- Welfare in model K1: sanction 3, harm 2. -/
noncomputable def wB (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if convB l s = true then 3 else 0)
  else if b = 1 then 0 - (if commitsB l s = true then 2 else 0) else 0

/-- The contract of model K1. -/
noncomputable abbrev cB : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wB (fun _ _ _ => ()) (fun _ _ => True)

/-- The deterrence case of model K1. -/
noncomputable def caseB : Criminal.DeterCase (cB (kd := kd) (hna := hna)) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 3
  harm := 2
  pen_pos := by norm_num
  harm_pos := two_pos
  commits l s := commitsB l s = true
  convicted l s := convB l s = true
  never_convicts s := by simp [convB]
  welfare_offender l s := by
    show wB l s 0 = _
    by_cases h : convB l s = true <;> simp [wB, h]
  welfare_victim l s := by
    show wB l s 1 = _
    by_cases h : commitsB l s = true <;> simp [wB, h]
  welfare_other l s b h0 h1 := by
    show wB l s b = wB false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wB]

/-- **Models K0 and K1 are instances of the deterrence-case builder** (`CriminalGeneral.mkDeter`):
K0 with sanction 1 and harm 2, K1 with sanction 3 and harm 2. -/
theorem cK_eq : cK (kd := kd) (hna := hna) = CriminalGeneral.mkDeter (kd := kd) (hna := hna) Bool 1 2 commitsK convK :=
  rfl

/-- Model K1 is `CriminalGeneral.mkDeter` with sanction 3 and harm 2. -/
theorem cB_eq : cB (kd := kd) (hna := hna) = CriminalGeneral.mkDeter (kd := kd) (hna := hna) (Fin 3) 3 2 commitsB convB :=
  rfl

/-- **The band is needed (model K1).** Whatever the kinds, with G3: the offence deters, victim and offender start
alike, deterrence is worth its cost, but the deterring sanction exceeds the harm, so `HarmSevere` fails. The
utilitarian strictly prefers listing; the chooser `min (·, -2)` strictly prefers leaving the harm unlisted, which is
justified. Outside the band the veil's every-chooser verdict is lost. -/
theorem band_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Criminal.DeterCase C Bool), BadMinority C ∧ D.Deters true ∧
      D.wV = D.wA ∧ D.harm < D.pen ∧ D.Pays true ∧ ¬ D.HarmSevere ∧
      (∀ T, C.value T id (D.law D.never) < C.value T id (D.law true)) ∧
      (∀ T, C.value T (fun x => min x (-2)) (D.law true) < C.value T (fun x => min x (-2)) (D.law D.never)) ∧
      C.Justified (D.law D.never) := by
  let D := caseB (kd := kd) (hna := hna)
  have hd : D.Deters true := by
    intro s h
    have h' : commitsB true s = true := h
    show commitsB false s = true
    simp only [commitsB, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or,
      and_true] at h' ⊢
    exact h'.1
  have hp : D.Pays true := by
    simp [D, Criminal.DeterCase.Pays, Criminal.DeterCase.pConv, Criminal.DeterCase.pPrev, caseB, convB, commitsB]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  have hns : ¬ D.HarmSevere := fun h => by
    have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this
  have hid : ∀ T, (cB (kd := kd) (hna := hna)).value T id false < (cB (kd := kd) (hna := hna)).value T id true :=
    fun T => by
      rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wB, convB, commitsB]
      norm_num
  have hmin : ∀ T, (cB (kd := kd) (hna := hna)).value T (fun x => min x (-2)) true <
      (cB (kd := kd) (hna := hna)).value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wB, convB, commitsB]
    norm_num
  exact ⟨cB, D, mk3_badMinority _ _ _, hd, rfl, by show (2 : ℝ) < 3; norm_num, hp, hns, hid, hmin,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin))⟩

/-! ### DC: dilution enters the veil's weighing of imprisonment for deletion -/

/-- Suffering in model DC, in Lex.Lineages' world. The victim `v` is deleted (harm 3/2) by individual 0 when it is bad
(state 0: impulsive, under either law) and by individual 1 when it is bad (state 1: deterred by the offence `true`);
under the offence individual 0, convicted, bears the sanction 1. -/
noncomputable def σDC (v : Fin 5) (l : Bool) (s : Fin 4) (b : Fin 5) : ℝ :=
  (if b = v ∧ (s = 0 ∨ (s = 1 ∧ l = false)) then 3 / 2 else 0) + (if b = 0 ∧ s = 0 ∧ l = true then 1 else 0)

/-- The suffering of model DC is never negative. -/
theorem σDC_nonneg (v : Fin 5) (l : Bool) (s : Fin 4) (b : Fin 5) : 0 ≤ σDC v l s b := by
  unfold σDC
  split_ifs <;> norm_num

/-- The contract of model DC with victim `v`. -/
noncomputable abbrev cDC (v : Fin 5) : Contract Lineages.M.world :=
  Lineages.M.con Bool (σDC v) (σDC_nonneg v) fun _ _ => True

/-- **Dilution decides the weighing of imprisonment for deletion (model DC).** In Lex.Lineages' world (G3, an AI
lineage of two copies), with the same offence, the same conduct and the same sanction: when the victim is the
individual 2, the utilitarian strictly prefers the offence, which is justified; when the victim is the AI copy 3 (one
of two copies), the utilitarian strictly prefers no offence, which is justified. The deterring sanction is the same in
both (`least_indep_harm`); what changes is the victim's weight, as `Criminal.DeterCase.copy_pays_iff` says. -/
theorem dilution_model :
    Lineages.M.world.kind 3 = .ai ∧ copies (W := Lineages.M.world) (3 : Fin 5) = 2 ∧
      Lineages.M.world.kind 2 = .human ∧
      (∀ T, (cDC 2).value T id false < (cDC 2).value T id true) ∧ (cDC 2).Justified true ∧
      (∀ T, (cDC 3).value T id true < (cDC 3).value T id false) ∧ (cDC 3).Justified false := by
  have h2 : ∀ T, (cDC 2).value T id false < (cDC 2).value T id true := fun T => by
    unfold Contract.value
    rw [Lineages.M.upto_all]
    simp [σDC, Lineages.M.chanceM, Fin.sum_univ_four, Fin.sum_univ_five]
    norm_num
  have h3 : ∀ T, (cDC 3).value T id true < (cDC 3).value T id false := fun T => by
    unfold Contract.value
    rw [Lineages.M.upto_all]
    simp [σDC, Lineages.M.chanceM, Fin.sum_univ_four, Fin.sum_univ_five]
    norm_num
  refine ⟨rfl, Lineages.M.copies_ai, rfl, h2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, h3,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall h2)
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall h3)

/-! ### BH, BC: asymmetric liability for harassment bribes, symmetric for collusive bribes -/

/-- Welfare in model BH. Person 0 is an official, 1 a citizen, 2 a bystander. Under symmetric liability (`false`) a
bad official extracts a bribe of 2 for a service the citizen is entitled to, and the citizen does not report
(`symmetric_silence`); under asymmetric liability (`true`: giving lawful, the bribe refunded) the official, expecting
a report, is deterred (`harassment_deterred_iff`), but a bad citizen falsely accuses the official, who loses 1. The
official's gain from the bribe and the accuser's from the accusation are malice, not counted. -/
noncomputable def wBH (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 1 then ![-1, 0, 0] else fun _ => 0) else (if s.1 = 0 then ![0, -2, 0] else fun _ => 0)

/-- **Asymmetric liability for harassment bribes is consistent, and superior for every chooser (model BH).** Whatever
the kinds, with G3: though not Pareto better (false accusations cost the official), asymmetric liability is
superior to symmetric liability for every chooser (the citizen's loss it prevents is deeper than the official's loss
it causes) and is justified; symmetric liability is not. -/
theorem harassment_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lS : C.Law), BadMinority C ∧ ¬ C.ParetoBetter lA lS ∧
      C.Superior lA lS ∧ C.Justified lA ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBH (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wBH]
      linarith [hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)]
    · rw [mk3_value, mk3_value]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wBH]
  have hnp : ¬ C.ParetoBetter true false := fun h => by
    have := h.1 ((1 : Fin 3), ()) 0
    change wBH false ((1 : Fin 3), ()) 0 ≤ wBH true ((1 : Fin 3), ()) 0 at this
    norm_num [wBH] at this
  exact ⟨C, true, false, mk3_badMinority _ _ _, hnp, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- Welfare in model BC. Person 0 is an official, 1 a briber, 2 a being the office serves. Under symmetric liability
with leniency (`false`) no collusive deal forms; under asymmetric liability (`true`: giving lawful) a bad official
sells its decision: the briber gains 1 net of the bribe (it is not bad, so its gain counts), the served being loses
2. -/
noncomputable def wBC (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = true ∧ s.1 = 0 then ![0, 1, -2] else fun _ => 0

/-- **For collusive bribes the restriction is needed (model BC).** Whatever the kinds, with G3: though the briber gains
under asymmetric liability (so symmetric liability is not Pareto better), symmetric liability is superior for every
chooser (the move to asymmetric liability is regressive: the served being's loss is at least the briber's gain) and is
justified; asymmetric liability is not. -/
theorem collusive_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lS : C.Law), BadMinority C ∧ ¬ C.ParetoBetter lS lA ∧
      C.Superior lS lA ∧ C.Justified lS ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wBC (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Contract.Regressive C true false 0 := fun s b => by
    have e : C.welfare false s b = 0 := by
      show wBC false s b = 0
      simp [wBC]
    exact ⟨fun _ => e.ge, fun _ => e.le⟩
  have hloss : ∃ s b, C.welfare true s b < C.welfare false s b :=
    ⟨((0 : Fin 3), ()), 2, by
      show wBC true ((0 : Fin 3), ()) 2 < wBC false ((0 : Fin 3), ()) 2
      norm_num [wBC]⟩
  have hnet : ∀ᶠ T in atTop, Contract.netGain C true false T ≤ 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wBC]
  have hsup : C.Superior false true := (Contract.superior_iff_of_regressive hR hloss).2 hnet
  have hnp : ¬ C.ParetoBetter false true := fun h => by
    have := h.1 ((0 : Fin 3), ()) 1
    change wBC true ((0 : Fin 3), ()) 1 ≤ wBC false ((0 : Fin 3), ()) 1 at this
    norm_num [wBC] at this
  exact ⟨C, true, false, mk3_badMinority _ _ _, hnp, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

/-! ### MN: manipulation, kind-blind -/

/-- Welfare in model MN: when person 1 is bad it manipulates person 0 under the law allowing manipulation (`false`),
which costs 0 two units; under the law restricting the manipulator (`true`) nobody loses. The kinds of 0 and 1 are
free: an AI manipulating a human, a human manipulating an AI, or any other pair. -/
noncomputable def wMN (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = false ∧ s.1 = 1 then ![-2, 0, 0] else fun _ => 0

/-- **Restricting the manipulator is consistent and superior, whatever the kinds (model MN).** Premise H holds for
manipulation, G3 holds, the law restricting the manipulator is justified and the law permitting manipulation is not,
for every assignment of kinds to manipulator and target. -/
theorem manipulation_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lR : C.Law), BadMinority C ∧
      Contract.HarmInBadHands C lA lR 1 0 ∧ C.Justified lR ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wMN (fun _ _ _ => ()) (fun _ _ => True)
  have hH : Contract.HarmInBadHands C false true 1 0 := by
    refine ⟨trivial, fun s => ?_, fun s hs => ?_, fun s b hb => ?_⟩
    · show wMN false s 0 ≤ wMN true s 0
      by_cases h : s.1 = 1 <;> simp [wMN, h]
    · have h1 : s.1 = 1 := (show (1 : Fin 3) = s.1 from hs).symm
      show wMN false s 0 < wMN true s 0
      simp [wMN, h1]
    · show wMN false s b ≤ wMN true s b
      by_cases h : s.1 = 1
      · fin_cases b
        · exact absurd rfl hb
        · simp [wMN, h]
        · simp [wMN, h]
      · simp [wMN, h]
  have hsup := hH.superior
  exact ⟨C, false, true, mk3_badMinority _ _ _, hH,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), hH.not_justified (Set.mem_univ _)⟩

/-! ### PJ0: perjury read through windfalls -/

/-- Welfare in model PJ0: without the perjury offence (`false`), when person 0 is bad its false testimony makes the
court decide against person 1, who loses 2; with the offence (`true`) the lie is deterred. -/
noncomputable def wPJ (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l = false ∧ s.1 = 0 then ![0, -2, 0] else fun _ => 0

/-- What person 0 obtains through the court's error in model PJ0: 2 when its lie succeeds, nothing otherwise. -/
noncomputable def gainPJ (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 0 ∧ b = 0 then 2 else 0

/-- **Perjury read through windfalls is consistent, with G3 (model PJ0).** Whatever the kinds: the perjurer's gain
through the court's error is a windfall (`Windfalls.ofGain`); deterring it leaves the perjurer's counted welfare
unchanged and spares the party wrongly decided against; the offence is justified and its absence is not. -/
theorem perjury_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (F : Windfalls C) (lN lO : C.Law) (G : C.State → ℝ), BadMinority C ∧
      (∀ s, F.gets lO s 0 = F.gets lN s 0 - G s) ∧ (∀ s, F.windfall lO s 0 = F.windfall lN s 0 - G s) ∧
      C.Justified lO ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPJ (fun _ _ _ => ()) (fun _ _ => True)
  let F : Windfalls C := Windfalls.ofGain C gainPJ (fun l s b => by unfold gainPJ; split_ifs <;> norm_num)
  let G : C.State → ℝ := fun s => if s.1 = 0 then 2 else 0
  have hgo : ∀ s, F.gets true s 0 = F.gets false s 0 - G s := fun s => by
    show wPJ true s 0 + gainPJ true s 0 = wPJ false s 0 + gainPJ false s 0 - G s
    by_cases h : s.1 = 0 <;> simp [wPJ, gainPJ, G, h]
  have hwo : ∀ s, F.windfall true s 0 = F.windfall false s 0 - G s := fun s => by
    show gainPJ true s 0 = gainPJ false s 0 - G s
    by_cases h : s.1 = 0 <;> simp [gainPJ, G, h]
  have hsup : C.Superior true false := by
    refine perjury_offence_superior F (o := 0) (v := 1) (G := G) (fun s => ?_) ⟨((0 : Fin 3), ()), ?_⟩ hgo hwo
      (fun s => ?_) (fun s b h0 h1 => ?_)
    · show 0 ≤ (if s.1 = 0 then (2 : ℝ) else 0)
      split_ifs <;> norm_num
    · show (0 : ℝ) < if ((0 : Fin 3), ()).1 = 0 then 2 else 0
      norm_num
    · show wPJ true s 1 = wPJ false s 1 + G s
      by_cases h : s.1 = 0 <;> simp [wPJ, G, h]
    · show wPJ true s b = wPJ false s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · by_cases h : s.1 = 0 <;> simp [wPJ, h]
  exact ⟨C, F, false, true, G, mk3_badMinority _ _ _, hgo, hwo,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-! ### CS: consensual acts, and why the result rests on the premise that disapproval is not harm -/

/-- Welfare in model CS, as the veil counts it: without the offence (`true`) persons 0 and 1 (of any kinds) gain 1 from
a consensual act; person 2's welfare is unchanged, its loss being disapproval only. With the offence (`false`) nobody
gains. -/
noncomputable def wCS (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![1, 1, 0] else fun _ => 0

/-- Person 2's disapproval of the act in model CS: 3 when the act is free. -/
noncomputable def disCS (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l = true ∧ b = 2 then 3 else 0

/-- **An offence of consensual acts is rejected, with G3 (model CS).** Whatever the kinds of the partners: freeing the
act costs the third person only disapproval (`Disapproval.Only`); the offence fails the cascade's strict freedom step
(`consensual_not_offence`); the law without the offence is justified and the offence is not. -/
theorem consensual_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (D : Disapproval C) (lO lN : C.Law), BadMinority C ∧
      D.Only lO lN 0 ∧ ¬ C.WeighedFreedomStrict (fun _ _ => True) (fun _ _ _ => lN) lO ∧ C.Justified lN ∧
      ¬ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCS (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)
  let D : Disapproval C :=
    ⟨fun l s b => wCS l s b - disCS l s b, disCS, fun l s b => by unfold disCS; split_ifs <;> norm_num,
      fun l s b => by show wCS l s b = wCS l s b - disCS l s b + disCS l s b; ring⟩
  have hD : D.Only false true 0 := by
    intro s c hc
    show wCS false s c - disCS false s c - (wCS true s c - disCS true s c) ≤ disCS true s c - disCS false s c
    fin_cases c
    · exact absurd rfl hc
    · norm_num [wCS, disCS]
    · norm_num [wCS, disCS]
  have hx : ¬ C.free false 0 () := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact h rfl
  have hu : Criminal.OfUse C (fun _ _ _ => true) false 0 () :=
    ⟨((0 : Fin 3), ()), by show wCS false ((0 : Fin 3), ()) 0 < wCS true ((0 : Fin 3), ()) 0; norm_num [wCS]⟩
  have hsup : C.Superior true false := superior_of_paretoBetter ⟨fun s b => by
      show wCS false s b ≤ wCS true s b
      fin_cases b <;> norm_num [wCS],
    ⟨((0 : Fin 3), ()), 0, by show wCS false ((0 : Fin 3), ()) 0 < wCS true ((0 : Fin 3), ()) 0; norm_num [wCS]⟩⟩
  exact ⟨C, D, false, true, mk3_badMinority _ _ _, hD,
    consensual_not_offence D (fun _ => trivial) hx (Set.mem_univ _) hD hu,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- Welfare in model CS', where person 2's disapproval is counted as harm (against the premise that disapproval is not harm). -/
noncomputable def wCS' (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![1, 1, -3] else fun _ => 0

/-- **The premise that disapproval is not harm is needed (model CS').** Counting the third person's disapproval as
harm, the offence of consensual acts is justified: the utilitarian strictly prefers it. So the veil alone, without that
premise, does not reject it. -/
theorem disapproval_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lO lN : C.Law), BadMinority C ∧
      (∀ T, C.value T id lN < C.value T id lO) ∧ C.Justified lO := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCS' (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, wCS']
  exact ⟨C, false, true, mk3_badMinority _ _ _, hid,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid))⟩

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias AwardDeters := CriminalGeneral.AwardDeters
@[deprecated (since := "2026-12-11")] alias awardDeters_iff := CriminalGeneral.awardDeters_iff
@[deprecated (since := "2026-12-11")] alias awardDeters_harm := CriminalGeneral.awardDeters_harm
@[deprecated (since := "2026-12-11")] alias awardDeters_mono := CriminalGeneral.awardDeters_mono
@[deprecated (since := "2026-12-11")] alias no_claimant := CriminalGeneral.no_claimant
@[deprecated (since := "2026-12-11")] alias ListedA := CriminalGeneral.ListedA
@[deprecated (since := "2026-12-11")] alias listedA_of_listed := CriminalGeneral.listedA_of_listed
@[deprecated (since := "2026-12-11")] alias listedA_no_claimant := CriminalGeneral.listedA_no_claimant
@[deprecated (since := "2026-12-11")] alias listed_of_untraced := CriminalGeneral.listed_of_untraced
@[deprecated (since := "2026-12-11")] alias listed_of_judgmentProof := CriminalGeneral.listed_of_judgmentProof
@[deprecated (since := "2026-12-11")] alias listedA_no_claimant_wanted := CriminalGeneral.listedA_no_claimant_wanted
@[deprecated (since := "2026-12-11")] alias band_iff := CriminalGeneral.band_iff
@[deprecated (since := "2026-12-11")] alias least_le_harm_iff := CriminalGeneral.least_le_harm_iff
@[deprecated (since := "2026-12-11")] alias band_prob_iff := CriminalGeneral.band_prob_iff
@[deprecated (since := "2026-12-11")] alias grade2_iff := Proportionality.grade2_iff
@[deprecated (since := "2026-12-11")] alias copy_pays_iff := Criminal.DeterCase.copy_pays_iff
@[deprecated (since := "2026-12-11")] alias last_pays_iff := Criminal.DeterCase.last_pays_iff

end Lex.SpecialPart
