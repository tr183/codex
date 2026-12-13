/-
Lex.ConflictOfLaws: which polity's law governs a case that touches several, which polity's courts hear it, when one
polity gives effect to another's judgments, how a child taken across a border is returned, which polity may prosecute,
and when a being is handed to another polity's courts.
`through_another_le` moved to the core as `Contract.through_another_le` (deprecated alias at the end of the
namespace); premise H is `Contract.Harms` (was `Treaties.Harms`), `HarmInBadHands` is `Contract.HarmInBadHands`, and
the models use `Worlds.mk3` over `Worlds.pers`.

Articles 003.57 (jurisdiction and recognition), 005.46 (criminal jurisdiction), 008.36 (extradition and mutual
legal assistance), 008.37 (private international law).

Imports: Lex.Cyberspace (the hardware rule, premises J and E, cooperation; it brings Lex.Subsidiarity, Lex.International, Lex.Lineages,
Lex.Courts, Lex.Checks, Lex.Criminal, Lex.Policing), Lex.Treaties (premise `Harms`, review by a tribunal;
it brings Lex.Contracts, Lex.ContractsII, Lex.Family), Lex.Litigation (arbitration and unread clauses),
Lex.HumanRights (step 1 against a return), Lex.CriminalProcedure (double jeopardy). Lex.Space is not
imported; what colonies need is restated from Lex.International and Lex.Subsidiarity (§8).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); "clean" means a statement about
real numbers or sets, with no veil; results stated in the general axiom system hold in every `Contract`. Polities have
no standing of their own: every rule is judged by what it gives beings (`International.justified_iff_of_welfare`).

**What is derived.**
1. Choice of law in contract (§1; 008.37 (a)). Informed parties agree on a governing law exactly when it gains one at
   least what it costs the other (`autonomy_agreed_iff`, clean): party autonomy, Chapter 3's V27. A choice in unread
   standard terms that strips the reader's protection is not enforced (`unread_choice_not_justified`, every chooser
   weakly, the utilitarian strictly; V43). The parties' choice ignores what it costs third parties
   (`choice_ignores_third`, clean), and a chosen law does not govern a third party's claims
   (`third_party_choice_rejected`, every chooser weakly, the utilitarian strictly, premise `Contract.Harms`).
2. Torts: the law of the place of harm (§2; 008.37 (b)). An injurer bearing more of the harm takes at least as much
   care (`more_liability_more_care`, clean); a polity counting only its own residents enforces less than one counting
   the victims (`act_place_underprotects`, clean, from Lex.Cyberspace). Where the law of the place of acting lets an
   injurer shift onto victims abroad a loss larger than its saving, that law is rejected (`loci_actus_rejected`, every
   chooser weakly, the utilitarian strictly; premise S, `LossyShift`): lex loci damni.
3. Jurisdiction (§3; 003.57, 008.37 (c)). With several forums open and different laws applied, a plaintiff picks the
   most generous (`forum_shopping`, clean); one choice-of-law rule applied in every forum removes the gain
   (`uniform_rules_neutral`, clean). A forum that cannot reach the defendant (no body, hardware or assets there) is
   rejected wherever, unreached, a bad defendant harms (`unreached_forum_rejected`, every chooser, Lex.Cyberspace's
   premise E); the forum of the defendant's body or hardware always reaches it (`defendant_forum_enforceable`).
4. Recognition of judgments (§4; 003.57, 008.37 (d)). Recognizing every judgment of a court that may be captured is
   rejected against recognition conditional on its independence and procedure (`unconditional_recognition_rejected`,
   every chooser weakly, the utilitarian strictly, `Contract.Harms`); review by a court of the recognizing polity is
   superior when worth its cost (`recognition_review_superior`, `Checks.Remedy`). Review of the merits of an
   independent court's judgment costs more and gains nothing (`merits_review_waste`, clean). Refusing recognition
   wholesale, or for want of reciprocity, is rejected (`refusal_rejected`, premise S). A judgment the recognizing
   polity could not itself give (a sanction it may not impose, a crime that harms no one) is not recognized
   (`no_recognition_through_another`, from §7's lemma): the public-policy exception, derived and narrowed.
5. Child abduction (§5; 008.37 (e)). Under prompt return the abductor's gain from a new forum is gone and abduction
   never pays (`return_removes_gain`, `return_deters`); without it abduction pays whenever the gain exceeds its cost
   (`keep_invites`, clean). The rule that keeps the child where it was taken is rejected (`keep_rule_rejected`, every
   chooser weakly, the utilitarian strictly, `Contract.Harms`). Return that would make the child suffer what a lesser
   measure spares fails step 1 (`grave_risk_exception`, from Lex.HumanRights). Custody is then decided by the child's
   interest (`custody_by_interest`, Lex.Family). Once the child is settled the return's cost passes its benefit for
   good (`return_window`, clean): a time limit, its length a DEFAULT.
6. Criminal jurisdiction (§6; 005.46). The level able to handle a cross-border offence reaches the offender and every
   victim (`effects_level`, from Lex.Cyberspace). Jurisdiction over members acting abroad raises the chance of a
   sanction where the place of the act does not prosecute (`membership_adds`, `membership_deters`, clean); a second
   jurisdiction raises it further (`universal_adds`, clean), and an offender no polity reaches is not deterred at all
   (`unreached_undeterred'`). Sanctions by several polities for one act add up beyond the proportionate one
   (`cumulative_excess`, clean); credit for what was served abroad restores it (`credit_restores`, clean). A cyber
   offender is tried where its hardware is (`cyber_offender_forum`, Lex.Cyberspace's hardware rule).
7. Extradition (§7; 008.36). A polity may not do through another what it may not do itself: a law handing a being to
   a treatment no better for anyone than a law the veil rejects is itself rejected (`Contract.through_another_le`,
   `through_another`, every chooser, whatever chooser rejects the domestic law). Hence double criminality from R1: no
   extradition for conduct that harms no other being (`double_criminality`, every chooser), and none to a sanction
   the requested polity may not impose (the death penalty: Lex.Sanctions' `ErrorSanction.irreversible_not_justified`).
   Extradition to a court that may be captured, without review of its independence, is rejected
   (`extradition_to_captured_rejected`, `Contract.Harms`); the decision by an independent court is superior when worth
   its cost (`extradition_review_superior`). Extradition to suffering that prosecution at home spares fails step 1
   (`extradition_fails_step0`, Lex.HumanRights). A polity that neither extradites nor prosecutes leaves the offender
   undeterred; either one restores deterrence (`aut_dedere_aut_judicare`, clean).
8. Colonies and cyberspace (§8; 008.37 (f), 005.46 (d)). A case on a colony that must be decided faster than a signal
   can reach Earth is decided at the colony (`colony_forum`, Lex.International); a craft in transit is governed by the
   polity it registered with before departure, since re-registration after the act lets the offender pick the laxest
   (`registry_fixes_forum`, clean, Lex.Cyberspace's `reregistration_escapes`).
9. Models (§M). Premise S (`LossyShift`, Contracts' `ExploitativeTerm` read generally) is consistent with G3 and its
   clause "the loss exceeds the gain" is needed (`shift_consistent`, `shift_needed`); premise `Contract.Harms`, read as a
   captured foreign court or an abducting parent, is consistent with G3 and needed (`capture_consistent`,
   `capture_needed`).

**Premises.** S (`LossyShift`): a law moves a gain `g` to an actor and a larger loss `h > g` to another being, who ends
no better off than the actor; nobody else gains. Lex.Treaties' H (`Harms`) in three readings: a captured court, an
abducting parent, a party choosing a law to escape its duties to a third party. Lex.Cyberspace's E (`Escape`), read for
forums. `Checks.Remedy` for review by the recognizing or requested polity's court. Everything else is clean.

**Not derivable here, and the suggested rank.** No rule above the veil is added (no fourth rule).
- The default law of a contract without a choice: the veil asks for the law the informed parties would have chosen;
  which connecting factor approximates it best is not derived (DEFAULT: the closest connection, presumed the
  habitual residence of the party whose performance characterizes the contract).
- Extradition to torture by the requesting polity. The rule against torture binds a polity's own officials; it does not, as written, bind a
  transfer. The derived verdict: step 1 drops the extradition wherever prosecution at home or elsewhere spares
  the suffering without imposing as much (`extradition_fails_step0`), and `Contract.through_another_le` rejects it
  wherever the veil itself rejects torture (Lex.PersonalRights above its bound). Below the bound, with no lesser
  measure, the veil does not give "never". The alternative is to read the rule against torture as covering
  transfers (CAT Art. 3, Soering).
- Members are extradited on the same terms as others (equal rights; no member exemption). This decides
  against a constitutional absolute in Germany (GG 16(2)) and a statutory one in France; aut dedere aut judicare is
  the alternative the code keeps beside it.
- The length of the settled-child window (`return_window` gives a threshold, not its value): DEFAULT one year.

**Choices made.** CL1 party autonomy limited by V43 and by
third parties' claims, default law by closest connection; CL2 lex loci damni; CL3 general jurisdiction where the
defendant's body, hardware or assets are, special jurisdiction at the place of harm enforced through cooperation;
CL4 recognition conditional on the foreign court's independence and procedure, no review of the merits, no
reciprocity requirement, public policy only as "no recognition of what we may not do"; CL5 prompt return of abducted
children, grave-risk exception by step 1 after protective measures, settled-child window one year; CL6 criminal
jurisdiction by territory and effects, membership subsidiary, universality for the gravest offences, credit across
polities; CL7 extradition only to courts meeting volumes 003 and 005, by an independent court, double criminality
read as "a harm to others", no extradition to a sanction we may not impose, members not exempt, aut dedere aut
judicare; CL8 colonies decide what cannot wait, craft governed by their registry, cyber beings by their hardware.
-/
import Lex.Cyberspace
import Lex.Treaties
import Lex.Litigation
import Lex.HumanRights
import Lex.CriminalProcedure

open Finset Filter

namespace Lex.ConflictOfLaws

/-! ## 0. Premise S: a lossy shift -/

section Shift

variable {W : World} {C : Contract W}

/-- **Premise S (a lossy shift).** Under `lA` the actor `x` gets `g` more and the being `y` gets `h` less, in every
state, than under `lT`; `y` ends no better off than `x` is under `lT`; no other being is better off under `lA`. This is
Lex.Contracts' `ExploitativeTerm` read generally: an unread choice-of-law clause (§1), a lax law of the place of acting
applied to harm abroad (§2), the refusal to recognize a judgment (§4). -/
abbrev LossyShift (C : Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law) : Prop :=
  Contracts.ExploitativeTerm C x y g h lA lT

/-- **A lossy shift is beaten (every chooser weakly, the utilitarian strictly).** If the loss exceeds the gain
(`0 ≤ g < h`) and the two beings have equal standing, `lT` is superior to `lA`. -/
theorem LossyShift.superior {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x) : C.Superior lT lA :=
  Contracts.ExploitativeTerm.superior hS hxy hch hg hgh hx

/-- **... and not justified** wherever `lT` is feasible. -/
theorem LossyShift.not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  Contracts.ExploitativeTerm.not_justified hS hxy hch hg hgh hx hf

end Shift

/-! ## 1. Choice of law in contract (008.37 (a)) -/

section ChoiceOfLaw

/-- **(a) Party autonomy** (clean; Chapter 3's V27, `Contracts.informed_agree`). Two informed parties agree to have
their contract governed by a law that gains one of them `g` and costs the other `h` (at some price `ρ` passed between
them) exactly when `h ≤ g`: the law they choose is the one of greater joint gain, and the veil enforces it. -/
theorem autonomy_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g := Contracts.informed_agree

/-- **(a) The parties' choice ignores third parties** (clean). Two parties choosing between two laws by their joint
gain choose the law that gains them `g > 0` whatever it costs a third party; where it costs that party `h > g`, the
choice lowers the total by `h - g`. -/
theorem choice_ignores_third {g h : ℝ} (hg : 0 < g) (hgh : g < h) : 0 < g ∧ g - h < 0 :=
  ⟨hg, by linarith⟩

variable {W : World} {C : Contract W}

/-- **(a) A choice of law in unread standard terms that strips the reader's protection is not enforced** (every
chooser weakly, the utilitarian strictly; Chapter 3's V43). Read premise S with the drafter `x` choosing a law that
gains it `g` and costs the reader `y` (a consumer, a worker, a hosted being) `h > g`: the law that enforces the choice
only where informed parties would have agreed to it (otherwise the reader keeps the protection of the law that would
apply without the choice) is superior, and enforcing the choice is not justified. -/
theorem unread_choice_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

/-- **(a) A chosen law does not govern a third party's claims** (every chooser weakly, the utilitarian strictly).
Read Lex.Treaties' premise H with `lF` the law under which the parties' choice also governs their duties to a third
party `t`, and `lM` the law under which `t`'s claims are governed by the law that would apply without the choice (the
choice still governs between the parties): a bad party `k` picks a law that strips `t`'s protection, `t` is never
better off under `lF`, and no one else is. Then `lF` is not justified. -/
theorem third_party_choice_rejected {k t : W.Being} {lF lM : C.Law} (h : Contract.Harms C k t lF lM)
    (hk : W.actor k) (hf : lM ∈ C.feasible) : ¬ C.Justified lF :=
  h.not_justified hk hf

end ChoiceOfLaw

/-! ## 2. Torts: the law of the place of harm (008.37 (b)) -/

section Torts

/-- **(b) Bearing more of the harm, an injurer takes at least as much care** (clean; I1). Care `x` minimizes the
injurer's cost `c + θ₁ H π` (it bears the share `θ₁` of the harm `H`, which happens with chance `π`), and care `y`
minimizes `c + θ₂ H π`. If `θ₁ < θ₂` and `H > 0`, the chance of harm under `y` is no larger. An injurer held to the
standard of the place where its harm lands, which counts the whole harm to the beings there, takes at least the care
it takes under a law that counts less of it. -/
theorem more_liability_more_care {X : Type*} {c π : X → ℝ} {H θ₁ θ₂ : ℝ} (hH : 0 < H) (hθ : θ₁ < θ₂) {x y : X}
    (hx : ∀ z, c x + θ₁ * H * π x ≤ c z + θ₁ * H * π z) (hy : ∀ z, c y + θ₂ * H * π y ≤ c z + θ₂ * H * π z) :
    π y ≤ π x := by
  have h1 := hx y
  have h2 := hy x
  have h3 : θ₂ * H * π y - θ₂ * H * π x ≤ θ₁ * H * π y - θ₁ * H * π x := by linarith
  have e : (θ₂ - θ₁) * H * (π y - π x) = (θ₂ * H * π y - θ₂ * H * π x) - (θ₁ * H * π y - θ₁ * H * π x) := by ring
  have hpos : 0 < (θ₂ - θ₁) * H := mul_pos (by linarith) hH
  by_contra hc
  have hc' : π x < π y := not_le.1 hc
  have : 0 < (θ₂ - θ₁) * H * (π y - π x) := mul_pos hpos (by linarith)
  linarith

/-- **(b) The polity of the act, counting only its residents, protects too little** (clean; Lex.Cyberspace's
`host_underenforces`). If the polity where the injurer acts sets its standard `x` to maximize the benefit to its own
residents (`β` per unit) less its cost, and the polity where the harm lands, counting the victims, would value the
standard at `β' > β`, then `x` is no higher than that polity's standard `y`. -/
theorem act_place_underprotects {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) : x ≤ y :=
  Cyberspace.host_underenforces hβ hx hy hxmax hymax

variable {W : World} {C : Contract W}

/-- **(b) Lex loci damni** (every chooser weakly, the utilitarian strictly). Read premise S with `lA` the law of the
place of acting applied to harm landing abroad (its laxer standard saves the injurer `x` the cost `g`) and `lT` the law
of the place of harm (the victim `y` is held harmless to its own polity's standard, and so is spared the loss `h`):
where the loss exceeds the saving and the victim, harmed, ends no better off than the injurer, the law of the place of
acting is not justified. -/
theorem loci_actus_rejected {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

end Torts

/-! ## 3. Jurisdiction (003.57, 008.37 (c)) -/

section Jurisdiction

/-- **(c) Forum shopping** (clean; I1). With the forums `D` open and each applying its own law, a plaintiff picks a
forum `d` with the largest award `a`; wherever some open forum `j` awards more than the forum `d₀` of the defendant's
domicile, the defendant faces more than `d₀` awards. -/
theorem forum_shopping {ι : Type*} {D : Set ι} {a : ι → ℝ} {d d₀ j : ι} (hmax : ∀ i ∈ D, a i ≤ a d) (hj : j ∈ D)
    (hgt : a d₀ < a j) : a d₀ < a d :=
  lt_of_lt_of_le hgt (hmax j hj)

/-- **(c) One choice-of-law rule in every forum removes the gain from shopping** (clean). If every open forum applies
the same governing law, and so awards the same `A`, the forum the plaintiff picks awards `A`. -/
theorem uniform_rules_neutral {ι : Type*} {D : Set ι} {a : ι → ℝ} {A : ℝ} (h : ∀ i ∈ D, a i = A) {d : ι}
    (hd : d ∈ D) : a d = A :=
  h d hd

variable {W : World}

/-- **(c) The forum where the defendant's body, hardware or assets are can always enforce** (clean; Lex.Cyberspace's
hardware rule read for every being). -/
theorem defendant_forum_enforceable {G : Cyberspace.Geography W} {pol : G.Site → G.Polity}
    (hP : G.Partition pol) {b : W.Being} {x : G.Site} (hx : x ∈ G.hw b) : G.Enforceable (pol x) b :=
  Cyberspace.Geography.enforceable_pol hP hx

variable {C : Contract W}

/-- **(c) A forum that cannot reach the defendant is rejected** (every chooser; Lex.Cyberspace's premise E read for
forums). A law that sends a case to a polity holding none of the defendant's body, hardware or assets is not justified
wherever, unreached, a bad defendant harms and the law sending it to a polity that holds some of them is feasible. -/
theorem unreached_forum_rejected {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {k t : W.Being} {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  Cyberspace.unreached_rule_rejected hP hjU hx harm hf

end Jurisdiction

/-! ## 4. Recognition of judgments (003.57, 008.37 (d)) -/

section Recognition

variable {W : World} {C : Contract W}

/-- **(d) Unconditional recognition is rejected** (every chooser weakly, the utilitarian strictly). Read Lex.Treaties'
premise H with `k` the holder of a foreign court, `lU` the law recognizing every judgment of it, and `lC` the law
recognizing its judgments only where it meets the independence and procedure of volume 003: where the court is bad
(captured: G), the judgment debtor `t` is harmed under `lU`; it is never better off under `lU`; and no other being is
(the judgments of an honest court are recognized alike). Then `lU` is not justified. -/
theorem unconditional_recognition_rejected {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC)
    (hk : W.actor k) (hf : lC ∈ C.feasible) : ¬ C.Justified lU :=
  h.not_justified hk hf

/-- **(d) Review by the recognizing polity's court is superior when worth its cost** (every chooser, progressive cost;
`Checks.Remedy.superior`, as Lex.Treaties' `tribunal_superior`). The acting office is the foreign court, the checking
office the court asked to recognize its judgment, held by a different being: it stops a captured court's judgment
unless it too is bad. -/
theorem recognition_review_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

/-- **(d) Review of the merits of an independent court's judgment is waste** (clean). If the foreign court errs no
more often than the recognizing court would (`eF ≤ eD`, the loss of an error `L ≥ 0`), recognizing its judgment gives
an expected loss `eF L` below that of trying the case again, `eD L + k`, whose cost is `k > 0`. -/
theorem merits_review_waste {eF eD L k : ℝ} (hk : 0 < k) (he : eF ≤ eD) (hL : 0 ≤ L) : eF * L < eD * L + k := by
  nlinarith [mul_le_mul_of_nonneg_right he hL]

/-- **(d) Refusal wholesale, or for want of reciprocity, is rejected** (every chooser weakly, the utilitarian
strictly). Read premise S with the judgment debtor `x`, who escapes the judgment of an independent court under `lA`
(the law refusing recognition, wholesale or because the foreign polity does not reciprocate) and so keeps `g`, and the
creditor `y`, who loses `h > g` (the sum owed and the cost of suing again). The refusal punishes a being for its
polity's policy; where the creditor ends no better off than the debtor, the law refusing recognition is not
justified. -/
theorem refusal_rejected {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

/-- **(d) Arbitral awards: the agreement to arbitrate abroad is a contract** (clean; Lex.Litigation's
`arbitration_agreed_iff`). Informed parties agree to send their dispute to a foreign arbitral seat exactly when it
gains one at least what it costs the other; an award made under such an agreement is recognized on the terms of a
judgment (an independent tribunal, a fair procedure). -/
theorem award_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  Litigation.arbitration_agreed_iff g h

/-- **(d) An arbitration clause abroad in unread standard terms is not enforced** (every chooser weakly, the
utilitarian strictly; Lex.Litigation's `unread_clause_not_justified`, V43): where it gains the drafter `g` and costs the
reader `h > g`, neither the clause nor an award resting on it binds the reader. -/
theorem unread_award_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  Litigation.unread_clause_not_justified hT hxy hch hg hgh hx hf

end Recognition

/-! ## 7 (first). A polity may not do through another what it may not do itself (008.36 (a)) -/

section Through

variable {W : World} {C : Contract W}

/-- **(a) The same, for a transfer equal in effect** (every chooser). If handing a being over gives every being in
every state what doing it at home gives, and doing it at home is feasible and not justified, handing it over is not
justified either. -/
theorem through_another {lX lD : C.Law} (hD : lD ∈ C.feasible) (heq : ∀ s b, C.welfare lX s b = C.welfare lD s b)
    (hn : ¬ C.Justified lD) : ¬ C.Justified lX :=
  fun hX => hn (Contract.justified_congr hX hD fun s b => (heq s b).symm)

/-- **(d) The public-policy exception, derived and narrowed** (every chooser). A foreign judgment whose recognition
leaves every being no better off than a domestic law the veil rejects (a sanction the polity may not impose, a
penalty for conduct that harms no one) is not recognized. Nothing else is refused on grounds of public policy. -/
theorem no_recognition_through_another {lR lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lD s b) : ¬ C.Justified lR :=
  Contract.through_another_le hB hsup hle

/-- **(008.36) Mutual legal assistance: no evidence through another that one could not gather oneself** (every
chooser). A request that another polity search, seize or copy (a being's home, its hardware, its weights) where the
requesting polity could not itself (without a judge's warrant), and that leaves every being no better off
than the domestic search the veil rejects, is not justified. -/
theorem evidence_through_another {lM lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lD s b) : ¬ C.Justified lM :=
  Contract.through_another_le hB hsup hle

end Through

/-! ## 5. Child abduction (008.37 (e)) -/

section Abduction

/-- What a parent gets from taking a child across a border, at a cost `e`, when the forum of the new place would
decide custody so as to give it `g`: under the return rule (`true`) the child is returned and custody decided where it
lived, so the parent gets only `-e`; under the rule that keeps the child where it was taken (`false`), `g - e`. -/
noncomputable def abductPay (ret : Bool) (g e : ℝ) : ℝ := if ret then -e else g - e

/-- **(e) Under prompt return the gain from abduction is gone** (clean): the parent's payoff from abducting does not
depend on what the new forum would give it. -/
theorem return_removes_gain (g g' e : ℝ) : abductPay true g e = abductPay true g' e := rfl

/-- **(e) Under prompt return abduction never pays** (clean; I1): with any cost `e > 0`, a self-interested parent does
better not abducting (payoff 0). -/
theorem return_deters {g e : ℝ} (he : 0 < e) : abductPay true g e < 0 := by
  simp only [abductPay, ite_true]
  linarith

/-- **(e) Without it, abduction pays whenever the forum gain exceeds its cost** (clean; I1). -/
theorem keep_invites {g e : ℝ} (hge : e < g) : 0 < abductPay false g e := by
  simp only [abductPay, Bool.false_eq_true, ite_false]
  linarith

/-- **(e) A settled child: the return window** (clean). If the cost to the child of being returned grows with the time
`τ` it has lived in the new place (`d` monotone) while the benefit `B` of deciding custody where the evidence is stays
fixed, then once `d τ₁ > B` the return costs more than it brings at every later time: the window for prompt return
closes for good. Its length is a DEFAULT (one year, as the Hague Convention's Art. 12). -/
theorem return_window {d : ℝ → ℝ} (hd : Monotone d) {B τ₁ τ : ℝ} (h1 : B < d τ₁) (hτ : τ₁ ≤ τ) : B < d τ :=
  lt_of_lt_of_le h1 (hd hτ)

variable {W : World} {C : Contract W}

/-- **(e) The rule that keeps an abducted child where it was taken is rejected** (every chooser weakly, the utilitarian
strictly). Read Lex.Treaties' premise H with `k` a parent and `t` the child: under `lK` (no return) a bad (or, by
`keep_invites`, merely self-interested) parent abducts and the child loses its home and the custody decision of the
forum that knows it; under `lR` (prompt return) abduction does not pay (`return_deters`), so the child is never worse
off, and no one else is better off under `lK`. Then `lK` is not justified. -/
theorem keep_rule_rejected {k t : W.Being} {lK lR : C.Law} (h : Contract.Harms C k t lK lR) (hk : W.actor k)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hk hf

/-- **(e) The grave-risk exception is step 1** (Lex.HumanRights' `return_fails_step0`). A law ordering the return,
where a lesser measure (protective arrangements in the place of return, or a custody decision without return) spares
the child some suffering it does not consent to, gives it more expected welfare, and gives no being as much expected
suffering, fails protection from suffering ex ante; the cascade drops it at step 1, whatever the child's standing. -/
theorem grave_risk_exception {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l :=
  HumanRights.return_fails_step0 hl' hless hnc hexp hno

/-- **(e) After the return, custody by the child's interest** (every chooser weakly, the cautious chooser strictly;
Lex.Family's `best_interest`, under its stake premise). The court of the habitual residence decides custody by the
arrangement best for the child, not by a parent's claim. -/
theorem custody_by_interest {lP lI : C.Law} {p c : W.Being} (hpc : p ≠ c) (hch : C.chance p = C.chance c)
    (hgive : ∀ s, C.welfare lP s c ≤ C.welfare lI s p) (hget : ∀ s, C.welfare lP s c ≤ C.welfare lI s c)
    (hstake : ∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b)
    (hs : ∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) : C.Superior lI lP :=
  Family.best_interest hpc hch hgive hget hstake hrest hs

end Abduction

/-! ## 6. Criminal jurisdiction (005.46) -/

section Criminal

/-- **(b) Jurisdiction over members abroad adds to the chance of a sanction** (clean). If the polity of the place of
the act sanctions with chance `p < 1` and the offender's own polity, prosecuting what the first does not, with chance
`q > 0`, the chance of a sanction rises from `p` to `p + (1 - p) q`. -/
theorem membership_adds {p q : ℝ} (hp : p < 1) (hq : 0 < q) : p < p + (1 - p) * q := by
  have := mul_pos (sub_pos.2 hp) hq
  linarith

/-- **(b) ... and so deters every offence the place of the act deters, and more** (clean; Lex.International's
`deterred_mono`). An offence with gain `g` and sanction `k` (`g + k ≥ 0`) deterred at chance `p ≤ 1` is deterred at
`p + (1 - p) q` for every `q ≥ 0`. -/
theorem membership_deters {p q g k : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q) (hgk : 0 ≤ g + k)
    (hd : International.attackGain p g k ≤ 0) : International.attackGain (p + (1 - p) * q) g k ≤ 0 :=
  International.deterred_mono hgk (by nlinarith [mul_nonneg (sub_nonneg.2 hp) hq]) hd

/-- **(c) A further jurisdiction raises the chance of a sanction** (clean). With two polities prosecuting
independently, with chances `a, b ∈ [0, 1]`, the chance that at least one sanctions, `1 - (1 - a)(1 - b)`, is at least
`a`: universal jurisdiction over the gravest offences reaches offenders whom no linked polity prosecutes. -/
theorem universal_adds {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a ≤ 1 - (1 - a) * (1 - b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) hb]

/-- **(c) Unreached, an offender is not deterred** (clean; Lex.Cyberspace's `unreached_undeterred`): a sanction that
reaches with chance 0 deters no offence with a positive gain. -/
theorem unreached_undeterred' {g f : ℝ} (hg : 0 < g) : 0 * f < g :=
  Cyberspace.unreached_undeterred hg

/-- **(e) Sanctions by several polities for one act add up beyond the proportionate one** (clean). If each of
`n ≥ 2` polities imposes the sanction `f > 0` proportionate to the act, the being bears `n f > f`. -/
theorem cumulative_excess {f : ℝ} (hf : 0 < f) {n : ℕ} (hn : 2 ≤ n) : f < n * f := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- **(e) Credit for the sanction served abroad restores proportion** (clean). If the second polity deducts the
sanction `f₁` served abroad from its own `f₂` (down to zero), the being bears the larger of the two, not their sum. -/
theorem credit_restores (f₁ f₂ : ℝ) : f₁ + max (f₂ - f₁) 0 = max f₁ f₂ := by
  rcases le_total f₁ f₂ with h | h
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]
    ring
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h]
    ring

variable {W : World} {C : Contract W}

/-- **(a) The territory of the harm and its effects: the level reaching all affected** (Lex.Cyberspace's
`cooperation_level`). A level able to handle a cross-border offence reaches the offender `k` and every victim `v`: the
place of the act and the places where its effects fall share the task at the level reaching both. -/
theorem effects_level {t : C.Task} {j : C.Level} (ha : C.able j t) {k v : W.Being} (hk : k ∈ C.affected t)
    (hv : v ∈ C.affected t) : k ∈ C.scope j ∧ v ∈ C.scope j :=
  Cyberspace.cooperation_level ha hk hv

/-- **(d) A cyber offender is tried where its hardware is** (every chooser; Lex.Cyberspace's `hardware_rule`). For an
offender whose hardware runs at one site, a law trying it in another polity is not justified wherever, unreached, a
bad offender harms and the law trying it in the polity of its hardware is feasible. -/
theorem cyber_offender_forum {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {k t : W.Being} {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  Cyberspace.hardware_rule hP hk hj harm hf

end Criminal

/-! ## 7. Extradition (008.36) -/

section Extradition

variable {W : World} {C : Contract W}

/-- **(b) Double criminality, from R1** (every chooser). Let `l` be a law under which the requested polity would
itself sanction the conduct `x` of `b`, conduct that harms no other being (`Criminal.SelfRegarding`), of some use to
`b`, and never bad for `b` to be free in. Lex.Criminal's harm principle makes the law lifting the bar superior to `l`.
An extradition `lX` for that conduct leaves every being no better off than `l`, so it is not justified: no extradition
for what is not a harm to others, whatever the requesting polity's law says. -/
theorem double_criminality {lift : C.Law → W.Being → W.Liberty → C.Law} {l lX : C.Law} {b : W.Being}
    {x : W.Liberty} (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) (hf : lift l b x ∈ C.feasible)
    (hsr : Criminal.SelfRegarding C lift l b x) (hu : Criminal.OfUse C lift l b x)
    (hle : ∀ s c, C.welfare lX s c ≤ C.welfare l s c) : ¬ C.Justified lX :=
  Contract.through_another_le hf (Criminal.criminalizing_not_justified (lift := lift) hsov hf hsr hu).1 hle

/-- **(a) Extradition to a court that may be captured, without review of its independence, is rejected** (every
chooser weakly, the utilitarian strictly). Read Lex.Treaties' premise H with `k` the holder of the requesting
polity's court (or its government, where the court is not independent of it), `lU` the law extraditing on request, and
`lC` the law extraditing only to courts meeting volumes 003 and 005: where `k` is bad, the requested being `t` is
harmed under `lU`; it is never better off under `lU`; nobody else is. Then `lU` is not justified. -/
theorem extradition_to_captured_rejected {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC)
    (hk : W.actor k) (hf : lC ∈ C.feasible) : ¬ C.Justified lU :=
  h.not_justified hk hf

/-- **(c) The decision by an independent court** (every chooser, progressive cost; `Checks.Remedy.superior`). The
acting office is the government granting the request, the checking office a court of the requested polity held by a
different being: where its expected cost is below the harm it prevents, the law requiring its concurrence is
superior. -/
theorem extradition_review_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

/-- **(a) Extradition to suffering that prosecution at home spares fails step 1** (Lex.HumanRights'
`return_fails_step0`). If prosecuting the being at home (or in another forum meeting volumes 003 and 005), `l'`,
spares it suffering it does not consent to, gives it more expected welfare, and gives no being as much expected
suffering as extradition gives it, the extraditing law fails protection from suffering ex ante, and the cascade drops
it at step 0. -/
theorem extradition_fails_step0 {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l :=
  HumanRights.return_fails_step0 hl' hless hnc hexp hno

/-- **(a) Aut dedere aut judicare** (clean; Lex.Cyberspace's `cooperation_deters_iff`). A polity that neither
extradites nor prosecutes leaves an offender who gains `g > 0` undeterred (chance 0); one that does either, reaching
it with chance `r > 0`, deters it exactly when the sanction is at least `g / r`. -/
theorem aut_dedere_aut_judicare {g f r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    0 * f < g ∧ (g ≤ r * f ↔ g / r ≤ f) :=
  ⟨Cyberspace.unreached_undeterred hg, Cyberspace.cooperation_deters_iff hr⟩

end Extradition

/-! ## 8. Colonies and cyberspace (008.37 (f), 005.46 (d)); restated, since Lex.Space is not imported -/

section Colonies

/-- **(f) A craft in transit is governed by the polity it registered with before departure** (clean; Lex.Cyberspace's
`reregistration_escapes`, the Outer Space Treaty's registry, Art. VIII, as the analog). If an offender could
re-register after the act among the polities `D` open to it, it would pick one with the least sanction `f`; wherever
one of them is laxer than the registry at the time of the act, it escapes part of that sanction. -/
theorem registry_fixes_forum {ι : Type*} {D : Set ι} {f : ι → ℝ} {d d₀ : ι} (hmin : ∀ j ∈ D, f d ≤ f j) {j : ι}
    (hj : j ∈ D) (hlax : f j < f d₀) : f d < f d₀ :=
  Cyberspace.reregistration_escapes hmin hj hlax

variable {W : World} {C : Contract W}

/-- **(f) A case on a colony that cannot wait is decided at the colony** (Lex.International's `colony_decides`). Under
the light-delay premise, a subsidiary law gives a task that must be answered faster than any other place can hear of
it to a level seated where it arises: the colony's courts decide it, and Earth's courts at most review it later. -/
theorem colony_forum (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : International.LightDelay C V delay site response) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} (hfast : International.Fast delay site response t) : V.seat (C.assigned l t) = site t :=
  International.colony_decides V hD hP4 hfast

end Colonies

/-! ## M. Models: every premise consistent and needed (three persons, G3)

`Worlds.mk3` (Lex.CriminalGeneral's, now in the core): persons 0, 1, 2 of any kinds but animals (in the instance of
Lex.Cyberspace, person 0 an AI in cyberspace), states `(j, z)` in which person `j` is the bad actor, so G3 holds. -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Model S: under `true` every person gets 2; under `false` person 0 gets 3 (a gain of 1) and person 1 gets 0 (a loss
of 2). -/
noncomputable def wS (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![2, 2, 2] else ![3, 0, 2]

/-- **Premise S is consistent, with G3 (model S).** Whatever the kinds of the three persons, the shift (a gain of 1 to
person 0, a loss of 2 to person 1) is premise S, the law without it is justified, and the law with it is not. -/
theorem shift_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lT : C.Law), BadMinority C ∧ LossyShift C 0 1 1 2 lA lT ∧
      C.Justified lT ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : LossyShift C 0 1 1 2 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_⟩
    · show wS false s 0 = wS true s 0 + 1
      norm_num [wS]
    · show wS false s 1 = wS true s 1 - 2
      norm_num [wS]
    · show wS true s 1 - 2 ≤ wS true s 0
      norm_num [wS]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wS false s 2 ≤ wS true s 2
        norm_num [wS]
  have hsup : C.Superior true false :=
    LossyShift.superior hS (show (0 : Fin 3) ≠ 1 by decide) rfl (by norm_num) (by norm_num) trivial
  exact ⟨C, false, true, mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

/-- Model S': under `true` every person gets 2; under `false` person 0 gets 4 (a gain of 2) and person 1 gets 1 (a
loss of 1). -/
noncomputable def wS' (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![2, 2, 2] else ![4, 1, 2]

/-- **The clause "the loss exceeds the gain" of premise S is needed (model S').** Every other clause holds (with
`g = 2`, `h = 1`), G3 holds, and the law with the shift is justified: the utilitarian strictly prefers it. -/
theorem shift_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lT : C.Law), BadMinority C ∧ LossyShift C 0 1 2 1 lA lT ∧
      C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wS' (fun _ _ _ => ()) (fun _ _ => True)
  have hS : LossyShift C 0 1 2 1 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_⟩
    · show wS' false s 0 = wS' true s 0 + 2
      norm_num [wS']
    · show wS' false s 1 = wS' true s 1 - 1
      norm_num [wS']
    · show wS' true s 1 - 1 ≤ wS' true s 0
      norm_num [wS']
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wS' false s 2 ≤ wS' true s 2
        norm_num [wS']
  refine ⟨C, false, true, mk3_badMinority _ _ _, hS, ?_⟩
  refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  norm_num [wS']

/-- Model K: under `false` (unconditional recognition, or no return of an abducted child) person 1 gets 0 in the
states in which person 0 (the holder of the foreign court, or the parent) is bad, and 1 otherwise; under `true`
everyone gets 1. -/
noncomputable def wK (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 0 ∧ b = 1 then 0 else 1

/-- **Premise H, read as a captured foreign court or an abducting parent, is consistent with G3 (model K).** Whatever
the kinds of the three persons, `Contract.Harms` holds with person 0 the court's holder (or the parent) and person 1 the
judgment debtor (or the child); the conditional law is justified and the unconditional one is not. -/
theorem capture_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lC : C.Law), BadMinority C ∧ Contract.Harms C 0 1 lU lC ∧
      C.Justified lC ∧ ¬ C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)
  have hH : Contract.Harms C 0 1 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · show wK false s 1 ≤ wK true s 1
      unfold wK
      split_ifs <;> simp_all
    · have h0 : s.1 = 0 := hs.symm
      show wK false s 1 < wK true s 1
      simp [wK, h0]
    · show wK false s c ≤ wK true s c
      simp [wK, hc]
  have hsup : C.Superior true false := hH.superior trivial
  exact ⟨C, false, true, mk3_badMinority _ _ _, hH,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    hH.not_justified trivial (Set.mem_univ _)⟩

/-- **The harm clause of premise H is needed (model N).** Where unconditional recognition harms no one (every person
gets 1 under both laws), G3 holds, premise H fails, and the unconditional law is justified. -/
theorem capture_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lC : C.Law), BadMinority C ∧ ¬ Contract.Harms C 0 1 lU lC ∧
      C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun h => ?_, ?_⟩
  · exact (lt_irrefl (1 : ℝ)) (h.lt_of_bad ((0 : Fin 3), ()) rfl)
  · exact (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_le fun _ _ => le_rfl)

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias through_another_le := Contract.through_another_le

end Lex.ConflictOfLaws
