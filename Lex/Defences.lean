/-
Lex.Defences: justifications and excuses, derived from the veil. Section 0's shared tools are in the core:
`Contract.PairShift`, `Contract.prefers_of_pairs`, `Contract.not_protectsExAnte_of`; the rule against killing an
innocent is the core's `Contract.SacrificeRule`, ranked third in `Contract.TRules`. Imports Lex.CriminalProcedure (which
brings Lex.CriminalGeneral, Lex.Criminal, Lex.Proportionality, Lex.Courts, Lex.DueProcess, Lex.Worlds), Lex.PersonalRights
(which brings Lex.Lineages, Lex.Corporations) and Lex.Evidence (which brings Lex.Speech).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean" means hypotheses on real numbers, no veil, under premise I (a self-interested being acts
when what it gains exceeds what it expects to bear). Every model is a `Contract` over three persons of any kinds but
animals, one bad actor per state, so bad actors are a minority (G3, `Worlds.mk3_badMinority`); every theorem
about a model holds whatever the persons' kinds (human, AI in cyberspace or as a robot, merged being).

Articles: 005.10, 005.11, 005.12, 005.14, 005.15.

WHAT IS DERIVED
0. Tools (in the core). Pairs that change with the state (`Contract.prefers_of_pairs`,
   `Contract.value_id_lt_of_pairs`, `Contract.sum_pair_lt_rest`): the core's pair lemma with the pair chosen state by
   state. Premise `PairShift` (in each state a pair of equal standing
   gets, under one law, a transfer between them that gains nothing) and its verdict (`Contract.PairShift.superior`,
   `Contract.PairShift.not_justified`: every chooser weakly, the utilitarian strictly). Step 1 against a law
   (`Contract.not_protectsExAnte_of`, `Contract.not_mem_cascade_of_not_protects`).
1. Self-defence and defence of others (005.10).
   (a) Allowing defence with the least sufficient force is superior to forbidding it, and forbidding it is not
       justified (every chooser; premise SD, `PairShift` read for the attacker and the victim: `defence_superior`,
       `no_defence_not_justified`). The attacker's welfare counts; its gain from the attack is malice, not counted.
       Deterrence by the victim: `attack_deterred` (I1), `defence_lowers_attacks` (clean).
   (b) Force beyond the least sufficient is not justified (every chooser, same conduct: `idle_burden_not_justified`).
   (c) Mistaken defence: defence is warranted iff the defender's belief is at least the Hand threshold `d / (d + h)`
       (`handBelief`, `warranted_iff`); under the reasonable-belief standard a self-interested defender defends exactly
       then (`reasonable_defends_iff`); an honest-belief standard over-defends (`honest_overdefends`); liability for
       every mistake gives the same conduct (`strict_defends_iff`); under G a subjective standard is no check
       (`subjective_claim_undeters`), so the belief is judged by what the evidence shows.
   (d) Defence of others: the same verdict (`defence_of_others`).
   (e) Lethal force for property alone is rejected where the lives it costs are not repaid (every chooser, deep losses:
       `lethal_for_property_rejected`, model PD); step 1 drops it where the attacker gains nothing ex ante
       (`not_protectsExAnte_of`); its abuse by bad defenders is Lex.PersonalRights' `Exception`.
2. Necessity, the lesser evil (005.11 (a)). A lesser evil compensated in full by the being saved is superior to the
   prohibition (every chooser; premise N, `LesserEvil.superior`, `LesserEvil.prohibition_not_justified`). With
   compensation the saved being acts exactly when the harm it escapes exceeds the goods' worth
   (`acts_compensated_iff`); without it, it over-uses (`overuse_uncompensated`); the compensated rule is superior to
   the uncompensated one (every chooser; `compensation_superior`). Model NC.
3. Killing an innocent to save more (005.11 (b)). What each layer gives, exactly:
   - The veil, absent abuse. Killing those doomed anyway is a Pareto improvement (`doomed_anyway`); one life for more
     at an equal loss is preferred by every chooser (`lives_for_lives`, model LL): the veil REJECTS the prohibition. A
     deeper loss to one to spare several lesser ones splits the family: the utilitarian prefers the permission,
     `min (·, −2)` the prohibition, and both are justified (models SO and SI).
   - Step 1 (P5 ex ante, unweighted by standing) settles the split for the prohibition where the innocent is outside
     the endangered pool (model SO: the permission fails P5, the cascade admits exactly the prohibition), and for the
     permission where the innocent is drawn from the pool, as in the survival lottery (model SI: the prohibition fails
     P5, the cascade admits exactly the permission).
   - Step 2 (the strict freedom step): wherever the utilitarian weakly prefers the permission, the prohibition fails it
     (`prohibition_fails_freedom_step`). In model SO step 1 comes first and keeps the prohibition all the same.
   - Under G the exception "kill when you judge it saves more" is abused by bad actors. The rule against it is
     superior for every chooser above the bound `p > tortureBound q e (k S) D A` (deep losses;
     `sacrifice_rule_superior`, model AB), and for every `p` where the judgment is unreliable, `(1 − e) k S ≤ D`
     (`sacrifice_rule_superior_unreliable`). Absent abuse it is not (model LL).
   - The excuse: extreme peril above what the greatest admissible sanction deters cannot be deterred
     (`peril_undeterred`), so punishing it is an idle burden (`idle_burden_not_justified`).
4. Consent and its limits; killing on request (005.12). A ban on harm by another to a consenting
   being with capacity fails the strict freedom step and the rule against hard paternalism whenever lifting it protects
   no one (premise P0, `Lineages.ProtectsNoOne`: `Lineages.ban_fails`, the one home for `consent_ban_fails`); the
   order of decision and the cascade never admit it (`Lineages.ban_not_in_order`, `consent_ban_not_in_cascade`). Consent must be valid: given without capacity,
   or under fraud or duress, it counts for nothing and the being's losses count in full
   (`judged_self_of_not_competent`). Killing on request after the soft measures of Const. Art. 13(4) is the case of
   death (`request_ban_fails`): the soft measures are what make P0 hold. Model K1: the veil alone justifies StGB 216's
   ban, the rule against hard paternalism removes it, and the order of decision admits exactly the law that grants the request
   (`rules_override_veil`). Model K2: where the requester suffers, the veil and step 1 reject the ban as well
   (`request_suffering_model`, `request_ban_fails_P5`). Model K3: without the soft measures the ban meets the priority rules
   (`no_soft_measures`).
5. Incapacity and intoxication (005.14). (a) Punishing a being that could not be deterred is an idle burden
   (`idle_burden_not_justified`; Lex.CriminalProcedure's `punish_incapable_not_justified`). (b) Feigned incapacity pools
   with real incapacity (clean: `feign_offends_iff`, `claim_alone_undeters`, `deterrence_falls_with_feigning`); the
   burden of proving incapacity lies on the claimant where incapacity is the less likely state (every chooser weakly,
   the utilitarian strictly: `incapacity_burden`, through Lex.Evidence's `Burden`). (c) The replacing measures are
   guardianship and, for a dangerous being, incapacitation (Lex.CriminalProcedure; Lex.Sanctions). (d) Voluntary
   intoxication is no excuse: becoming intoxicated is the deterrable act (`prior_decision_excused_undeters`,
   `prior_decision_internalizes`); the drinking itself, harming no one, stays free.
6. Duress and mistake (005.15). (a) Duress above what the greatest admissible sanction deters cannot be deterred
   (`duress_undeterrable`); a threat the sanction outweighs is no excuse (`minor_threat_deterred`); self-induced duress
   is the earlier decision (`prior_decision_internalizes`). (b) A reasonable mistake of fact leaves every sanction idle
   (`mistake_idle`); a negligent one is the earlier decision not to check. A being learns the law exactly when
   `k < u (p S − g)` (`learns_iff`); excusing ignorance kills the incentive to learn (`ignorance_excuse_no_learning`),
   so only an unavoidable mistake of law excuses.

PREMISES INTRODUCED, EACH CONSISTENT AND NEEDED
- `PairShift` (read as SD, as compensation, as lives for lives): consistent with G3 (`Models.defence_model`,
  `Models.necessity_model`, `Models.lives_model`); its least-force clause needed (`Models.least_force_needed`).
- N (`LesserEvil`): consistent (`Models.necessity_model`); its clauses are Pareto's (core `superior_of_paretoBetter`;
  without a strict gain no law is superior, core `not_superior_of_le`).
- Deep losses for lethal force (`Contract.Banded`): consistent (`Models.property_model`); needed
  (`PersonalRights.Models.shallow_model`).
- The exception under G (`Contract.Exception` read for killing): consistent with G3 (`Models.abuse_model`); the
  abuse needed (`Models.lives_model`); the bound needed (`PersonalRights.Models.bomb_model`).
- P0 with the soft measures (`Lineages.ProtectsNoOne`): consistent (`Models.rules_override_veil`); the soft measures
  needed (`Models.no_soft_measures`).
- Same conduct (the ledger of `idle_burden_not_justified`): consistent (`CriminalProcedure.leastMeasure_consistent`);
  needed (`CriminalProcedure.sameConduct_needed`).
- The less likely claim of incapacity (`Evidence.Burden` with `PV < PN`): as Lex.Evidence shows
  (`Evidence.Models.burden_consistent`, `Evidence.Models.burden_needed`).
- Clean-model hypotheses are stated inline.

NOT DERIVABLE, AND THE SUGGESTED RANK
- The rule against killing the innocent below the abuse bound (verified emergencies, those doomed anyway, the survival
  lottery): the veil and the cascade give the permission there (models LL, SI; `doomed_anyway`). Choice 1 below:
  the code states the rule as absolute, and below the bound it ranks above the contract, a PRIORITY RULE: it is
  `Contract.SacrificeRule`, ranked third in `Contract.TRules`, after the paternalism rules and the torture rule
  of Lex.PersonalRights. It binds only where the derivation fails (`sacrifice_rank`,
  `sacrifice_rule_order`).
- The numbers (the inputs of the Hand threshold, the greatest admissible sanction, the cooling-off period, the
  gravity of duress): their forms are derived; the numbers are DEFAULTs below the veil.
- Defence against an animal: the pair argument needs equal standing, and an animal is no bad actor. Route: P5 (step
  1, unweighted by standing) and necessity. [NOT YET DERIVED]
- The burden of proof on self-defence: each side claims the other was the bad actor, so Lex.Evidence's
  `Burden.on_accusation` points both ways. Suggested: the defender bears the burden of production, the prosecution
  that of persuasion (K-36). [NOT YET DERIVED]
- Lethal defence of property where deterrence is strong and every being is as likely an owner as a thief: the family
  can split, step 1 can keep it (each being gains ex ante), and the strict freedom step then keeps it. Only G's abuse
  term rules it out (`Contract.Exception`).
- A duty to retreat before using force: not modelled.

CHOICES MADE
1. No lesser-evil justification for killing, or gravely harming, a being that is neither an attacker
   nor the source of the danger in order to save others. Derived above the abuse bound (every chooser, deep losses);
   stated as absolute; ranked above the contract below the bound, as the rule against torture is. The excuse remains for a being in
   extreme peril that no admissible sanction deters; its victims are compensated from the victims' fund.
2. After the soft measures (capacity checked, information given, a cooling-off period, no pressure by
   others) killing a being with capacity at its own request is no offence; StGB 216's ban is rejected as hard
   paternalism. It conflicts with German, US and French law (below).
3. Self-defence and defence of others with the least sufficient force; lethal force only against a threat to life or
   of grave bodily harm; property alone defended by non-lethal force.
4. A defender's belief is judged by what the evidence shows a reasonable being would believe (the Hand threshold).
5. Necessity justifies harm to goods to escape a greater harm, the saved being compensating the owner.
6. Duress excuses, killing included, where the threat exceeds what the greatest admissible sanction deters, unless the
   being exposed itself to it.
7. Incapacity excuses; the claimant bears the burden of proving it; voluntary intoxication does not excuse, and harm
   done while voluntarily intoxicated is sanctioned as of the decision to become intoxicated.
8. A reasonable mistake of fact excuses; a negligent one leaves liability for negligence; a mistake of law excuses only
   if unavoidable.

CONFLICTS WITH US, GERMAN AND FRENCH LAW (pointers from knowledge, to be checked against the official texts)
- Killing on request (choice 2): StGB 216 makes it a crime: CONFLICT. US: every state treats it as homicide; the
  assisted-dying statutes of a minority of states cover only self-administered medication (Washington v. Glucksberg,
  1997: no federal right): CONFLICT. France: homicide (CP 221-1), consent no defence: CONFLICT unless a reform has been
  enacted (the current texts must be checked).
- Consent to serious bodily harm: StGB 228 (the good-morals limit) and MPC 2.11(2) (consent no defence to serious
  injury outside sport and medicine): CONFLICT. French law admits no general defence of consent: CONFLICT.
- Killing the innocent (choice 1): matches Germany (BVerfG 1 BvR 357/05, 2006, Aviation Security Act; StGB 35 as the
  excuse). MPC 3.02 admits a lesser-evils justification that can reach killing to save more: CONFLICT with the MPC.
  French doctrine on CP 122-7 for homicide: to be checked.
- Lethal force for property: StGB 32 sets no proportionality between goods and the attacker's life (limited only for
  trivial values): PARTIAL CONFLICT. US castle and stand-your-ground statutes allowing deadly force against intruders
  or felonies against property: PARTIAL CONFLICT; MPC 3.06: consistent in the main. CP 122-5(2) excludes intentional
  homicide in defence of goods: consistent.
- Mistaken defence: MPC 3.04 and 3.09(2) (actual belief, liability for a reckless or negligent one): PARTIAL CONFLICT;
  most states (reasonable belief), German law on mistakes about justifying facts, and French légitime défense putative:
  consistent in effect.
- Duress: US common law (no defence to murder in most states): CONFLICT. StGB 35, MPC 2.09, CP 122-2: consistent.
- Burden of proving incapacity: 18 USC 17(b) places it on the defendant: consistent (the standard differs). German law
  (in dubio pro reo applied to StGB 20): CONFLICT. French law: to be checked.
- Voluntary intoxication: StGB 20 can excuse severe intoxication, and StGB 323a punishes the intoxication itself:
  CONFLICT in form. US (Montana v. Egelhoff, 1996; MPC 2.08) and French law: consistent.
- Mistake of law: StGB 17 and CP 122-3: consistent. US (ignorance no excuse, save reliance on an official statement,
  MPC 2.04(3)): PARTIAL CONFLICT.
- Necessity with compensation: BGB 904, StGB 34, MPC 3.02, Vincent v. Lake Erie (1910), CP 122-7: consistent.
-/
import Lex.CriminalProcedure
import Lex.PersonalRights
import Lex.Evidence

open Finset Filter

namespace Lex.Defences

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger PairShift not_protectsExAnte_of)

/-! ## 0. Tools (moved to the core: `Contract.PairShift`, `Contract.prefers_of_pairs`,
`Contract.not_protectsExAnte_of`; this module keeps one variant of the pair sum) -/

section Pairs

variable {W : World} {C : Contract W}

/-- A weighted sum is strictly lower if two members' values add up to no more, every other member's value is no
more, and one other member of positive weight has a strictly lower value (the core's `Contract.sum_pair_lt_rest`, with the third
member's hypotheses in another order). -/
theorem sum_pair_lt_rest {β : Type*} [DecidableEq β] {U : Finset β} {x y b₀ : β} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) (hb₀ : b₀ ∈ U) (hb₀x : b₀ ≠ x) (hb₀y : b₀ ≠ y) (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hwxy : w x = w y) (hw₀ : 0 < w b₀) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) (hlt : f b₀ < g b₀) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b :=
  Contract.sum_pair_lt_rest hx hy hb₀ hxy hb₀x hb₀y w f g hw hwxy hw₀ hpair hrest hlt

end Pairs

/-! ## 1. Self-defence and defence of others (005.10) -/

section SelfDefence

variable {W : World} {C : Contract W}

/-- **(a) Defence with the least sufficient force is justified (every chooser weakly, the utilitarian strictly).**
Read `PairShift C lN lD att vic` as follows. `lN` forbids defence (a being that repels an attack answers for the force
it uses); `lD` allows it, with the least force sufficient to stop the attack. In the state `s` the actor `att s` attacks
`vic s`; under G the attacker is an actor who is bad there, and behind the veil each being of equal standing may turn
out to be either. In each state either the defence is not used and nobody is worse off under `lD` (no attack, or an
attack deterred: a self-interested attacker expects the force, `attack_deterred`), or it is used: the victim, spared,
is no worse off; the attacker, hit by the force, ends no lower than the victim would have ended undefended (the force is
no greater than the harm it averts); and the force costs the attacker no more than it spares the victim. The attacker's
welfare counts; its gain from the attack is malice, which the veil leaves out (`Contract.malice`). Then allowing defence
is superior to forbidding it. -/
theorem defence_superior {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic) :
    C.Superior lD lN :=
  h.superior

/-- **(a) A law that forbids defence is not justified** (every chooser), wherever the law allowing the least sufficient
force is feasible. -/
theorem no_defence_not_justified {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hD

/-- **(d) Defence of others, by the same argument** (every chooser). `PairShift` names the attacker and the victim, not
who applies the force: a third being that intervenes does so by its own choice (I1), so it is among the others, no
worse off. Allowing the defence of others with the least sufficient force is superior, and forbidding it is not
justified. -/
theorem defence_of_others {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hD⟩

/-- **(a) Deterrence by the victim (I1).** Under a law that allows defence, a self-interested actor for which attacking
pays less than refraining (its malice from the attack below the defensive force it expects) does not attack. -/
theorem attack_deterred {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {attack refrain : C.Action} (hlt : C.payoffIf l s b attack < C.payoffIf l s b refrain) :
    C.act l s b ≠ attack :=
  Contract.act_ne_of_lt hb hs hlt

/-- **(a) Defence lowers the rate of attacks (clean).** An attacker with gain `g` attacks an undefended victim whenever
`0 < g`; facing defensive force `d ≥ 0` with chance `q ≥ 0`, only when `q d < g`. Every gain that attacks under
defence attacks without it, and where `q d > 0` some gain (`q d` itself) attacks only without it. -/
theorem defence_lowers_attacks {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) :
    {g : ℝ | q * d < g} ⊆ {g | 0 < g} ∧ (0 < q * d → q * d ∈ {g : ℝ | 0 < g} \ {g | q * d < g}) :=
  ⟨fun _ hg => lt_of_le_of_lt (mul_nonneg hq hd) hg, fun h => ⟨h, fun hh : q * d < q * d => lt_irrefl _ hh⟩⟩

/-- **(b) A burden that changes no conduct is not justified (every chooser).** Two laws induce the same conduct in
every state; one burdens no being more and gives none less, and burdens some being less: the heavier law is not
justified (`Contract.Ledger`). Its readings in this module:
- force beyond the least sufficient (the ledger's `burden` is what the force a law permits costs the being it hits;
  the attack is stopped, and deterred, alike);
- punishing a being that could not be deterred: incapacity (005.14), extreme peril and duress (005.11, 005.15), a
  reasonable mistake of fact or an unavoidable mistake of law (005.15); the conduct is the same with or without the
  sanction, and the law with only the protective measure is the lighter one (as Lex.CriminalProcedure's
  `punish_incapable_not_justified`). -/
theorem idle_burden_not_justified (L : Ledger C) {l lX : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act lX)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b) (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lX s b) : ¬ C.Justified lX :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

/-- **(c) The Hand threshold of belief.** A defender believes with chance `μ` that it is being attacked. Defending
spares it the harm `h` if it is, and does the harm `d` to an innocent if it is not. Defence is warranted when the
expected harm averted is at least the expected harm done: `(1 − μ) d ≤ μ h`, that is `μ ≥ d / (d + h)`. -/
noncomputable def handBelief (d h : ℝ) : ℝ := d / (d + h)

/-- **(c) Warranted defence is a belief above the Hand threshold.** -/
theorem warranted_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) : (1 - μ) * d ≤ μ * h ↔ handBelief d h ≤ μ := by
  unfold handBelief
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro <;> nlinarith

/-- **(c) The reasonable-belief standard**: a defender that harms an innocent answers for the harm `d` exactly when its
belief, judged by what the evidence shows a reasonable being in its place would believe, was below the Hand
threshold. -/
noncomputable def reasonableLiab (d h μ : ℝ) : ℝ := if μ < handBelief d h then d else 0

/-- A self-interested defender defends when what it expects to answer for, `(1 − μ) L`, is at most the harm it expects
to avert, `μ h` (ties go to defence). -/
def Defends (L μ h : ℝ) : Prop := (1 - μ) * L ≤ μ * h

/-- **(c) Under the reasonable-belief standard a self-interested defender defends exactly when defence is warranted**
(the negligence threshold of the Hand rule applied to the defender; Lex.Torts' `hand_iff`). -/
theorem reasonable_defends_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defends (reasonableLiab d h μ) μ h ↔ handBelief d h ≤ μ := by
  unfold Defends reasonableLiab
  split_ifs with hlt
  · exact warranted_iff hd hh
  · rw [mul_zero]
    exact ⟨fun _ => not_lt.1 hlt, fun _ => mul_nonneg hμ hh.le⟩

/-- **(c) The honest-belief standard over-defends.** With no liability for any belief honestly held, a defender
defends at every belief, below the Hand threshold too, where the expected harm it does an innocent exceeds the harm it
expects to avert. -/
theorem honest_overdefends {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) (hlow : μ < handBelief d h) :
    Defends 0 μ h ∧ μ * h < (1 - μ) * d := by
  refine ⟨by unfold Defends; rw [mul_zero]; exact mul_nonneg hμ hh.le, ?_⟩
  by_contra hc
  exact absurd ((warranted_iff hd hh).1 (not_lt.1 hc)) (not_le.2 hlow)

/-- **(c) Liability for every mistake gives the same conduct** as the reasonable-belief standard (it, too, makes the
defender weigh the harm it may do); it differs only in who bears the reasonable mistakes. -/
theorem strict_defends_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) : Defends d μ h ↔ handBelief d h ≤ μ :=
  warranted_iff hd hh

/-- **(c) Under G a subjective standard is no check.** If liability turned on the belief the defender claims, a bad
actor that strikes an innocent for malice `g > 0` would claim certainty (`μ = 1`), answer for nothing, and strike. So
the belief is judged by what the evidence shows a reasonable being would believe. -/
theorem subjective_claim_undeters {d h g : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hg : 0 < g) :
    reasonableLiab d h 1 = 0 ∧ 0 < g - reasonableLiab d h 1 := by
  have hle : handBelief d h ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h0 : reasonableLiab d h 1 = 0 := by simp [reasonableLiab, not_lt.2 hle]
  exact ⟨h0, by rw [h0]; linarith⟩

/-- **(e) Lethal force for property alone is rejected where the lives it costs are not repaid (every chooser, deep
losses).** `lL` allows lethal force to stop a theft; `lM` allows only non-lethal force. Moving from `lM` to `lL`, the
attackers killed fall to `lo` or below while the owners spared rise only to `hi` or above (the losses deep, the gains
shallow: `Contract.Banded`). Where the veil-weighted net gain of `lL` is negative (the deaths outweigh the
property spared, deterrence included), every chooser prefers `lM`, and `lL` is not justified. -/
theorem lethal_for_property_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Contract.not_justified_of_banded hM hB hlh hnet

end SelfDefence

/-! ## 2. Necessity: the lesser evil, with compensation (005.11 (a)) -/

section Necessity

variable {W : World} {C : Contract W}

/-- **Premise N (a lesser evil, compensated).** `lP` forbids the act of necessity (damaging another's goods to escape a
greater harm); `lN` allows it, the being saved compensating the owner in full. In each state the being `saved s` is no
worse off under `lN` (I1: it acts only when the harm it escapes exceeds the compensation it owes), every other being is
no worse off (the owner is made whole; nobody else is affected), and in some state the saved being is better off (a
real emergency). -/
structure LesserEvil (C : Contract W) (lP lN : C.Law) (saved : C.State → W.Being) : Prop where
  others : ∀ s b, b ≠ saved s → C.welfare lP s b ≤ C.welfare lN s b
  saved_le : ∀ s, C.welfare lP s (saved s) ≤ C.welfare lN s (saved s)
  gain : ∃ s, C.welfare lP s (saved s) < C.welfare lN s (saved s)

/-- **(a) The compensated lesser evil is what the veil chooses (every chooser).** Allowing it is better for some and
worse for none, so it is superior to the prohibition. -/
theorem LesserEvil.superior {lP lN : C.Law} {saved : C.State → W.Being} (h : LesserEvil C lP lN saved) :
    C.Superior lN lP := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, h.gain.imp fun s hs => ⟨saved s, hs⟩⟩
  by_cases hb : b = saved s
  · subst hb
    exact h.saved_le s
  · exact h.others s b hb

/-- **(a) ... and the prohibition is not justified** (every chooser). -/
theorem LesserEvil.prohibition_not_justified {lP lN : C.Law} {saved : C.State → W.Being}
    (h : LesserEvil C lP lN saved) (hN : lN ∈ C.feasible) : ¬ C.Justified lP :=
  fun hj => hj.2 lN hN h.superior

/-- **(a) With compensation the saved being uses another's goods exactly when the harm it escapes exceeds their worth
(clean).** Owing `c`, it acts iff `c < H`: the efficient choice. -/
theorem acts_compensated_iff {H c : ℝ} : 0 < H - c ↔ c < H := sub_pos

/-- **(a) Without compensation it over-uses (clean).** Owing nothing, it acts to escape any harm `H > 0`, also where
the goods it destroys are worth more (`H < c`). -/
theorem overuse_uncompensated {H c : ℝ} (hH : 0 < H) (hHc : H < c) : 0 < H - 0 ∧ H - c < 0 :=
  ⟨by linarith, by linarith⟩

/-- **(a) The saved party pays (every chooser weakly, the utilitarian strictly).** Read `PairShift C lU lC saved owner`:
`lU` justifies the act of necessity without compensation, `lC` with the saved being compensating the owner. In each
state either nothing is taken, or the owner left uncompensated ends no higher than either ends under `lC` and the two
get no more in total under `lU` (a transfer, or an over-use: goods worth more than the harm escaped destroyed). The
compensated law is superior, and the uncompensated one not justified. -/
theorem compensation_superior {lU lC : C.Law} {saved owner : C.State → W.Being} (h : PairShift C lU lC saved owner)
    (hC : lC ∈ C.feasible) : C.Superior lC lU ∧ ¬ C.Justified lU :=
  ⟨h.superior, h.not_justified hC⟩

end Necessity

/-! ## 3. Killing an innocent to save more (005.11 (b)) -/

section Innocent

variable {W : World} {C : Contract W}

/-- **(b1) Those doomed anyway (every chooser).** If the beings the permission `lK` kills are no worse off under it
than under the prohibition `lP` (they lose under `lP` what they lose under `lK`: the passengers of a hijacked aircraft
about to be flown into a crowd), nobody else is worse off, and some being is saved, then absent abuse the permission is
superior and the prohibition not justified: Pareto. -/
theorem doomed_anyway {lP lK : C.Law} (hK : lK ∈ C.feasible) (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lK s b)
    (hlt : ∃ s b, C.welfare lP s b < C.welfare lK s b) : C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨superior_of_paretoBetter ⟨hle, hlt⟩, Contract.not_justified_of_better hK hle hlt⟩

/-- **(b2) One life for more, absent abuse (every chooser weakly, the utilitarian strictly).** Read
`PairShift C lP lK inn sav`: `lK` lets a being kill the innocent `inn s` (neither an attacker nor the source of the
danger) to save others from a loss as deep; `lP` forbids it. In each state either nobody is worse off under `lK`, or
the saved being `sav s`, left to its fate under `lP`, ends no higher than the innocent killed under `lK` (an equal
loss); every other being is no worse off under `lK` (the others saved); and some being gains. Then the veil prefers the
permission, for every chooser: with equal standing, one loss instead of several is a smaller spread of the same
losses. Absent abuse the veil does not give the rule against killing the innocent. -/
theorem lives_for_lives {lP lK : C.Law} {inn sav : C.State → W.Being} (h : PairShift C lP lK inn sav)
    (hK : lK ∈ C.feasible) : C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨h.superior, h.not_justified hK⟩

/-- **(b3) Under G the exception is abused: the rule against killing the innocent, above a bound (every chooser, deep
losses).** Read `Contract.Exception C lS lR o G A hon` for killing: `lS` lets the actor `o` kill (or gravely
harm) a being that is neither an attacker nor the source of the danger whenever `o` judges that this saves more; `lR`
never lets it. When `o` is bad (G: with chance `p`, the same for every actor, G2) it kills for malice and claims the
saving (the abuse `A`); when good, its honest use brings `hon s`. If the honest use per good state is at most
`useGain q e (k S) D` (it acts in a share `q` of the good states, its judgment is wrong in a share `e`, a right
judgment saves `k` beings `S` each, the innocent loses `D`), the losses are deep (`Banded`), and `p` exceeds
`PersonalRights.tortureBound q e (k S) D A`, the rule "never" is superior to the exception. -/
theorem sacrifice_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior hE hB hlh hrel hu hA hp

/-- **(b3) Where the judgment is unreliable, for every chance of being bad** (every chooser, deep losses): if even a
right judgment does not repay the life taken on average (`(1 − e) k S ≤ D`), the rule is superior whatever `p`. -/
theorem sacrifice_rule_superior_unreliable {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D) (hq : 0 ≤ q)
    (he : (1 - e) * (k * S) ≤ D) (hA : 0 < A) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior_unreliable hE hB hlh hrel hq he hA

/-- **(b3) Above the bound the rule changes nothing if stated as absolute** (Lex.PersonalRights'
`justifiedWithin_iff_of_dominated`): where every feasible law outside the rule is beaten by one inside it, being
justified within the rule is being justified. So a priority rule stating it binds only where the derivation fails. -/
theorem sacrifice_rank {S : Set C.Law}
    (hdom : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  Contract.justifiedWithin_iff_of_dominated hdom

/-- **(b3) The rule against killing an innocent in the order of decision: it binds only where the derivation fails**.
The priority rules in rank order are the paternalism rules, the rule against torture, and the
rule against killing an innocent to save others (`Contract.TRules`, with `kills l`: `l` lets a being kill, or gravely
harm, a being that is neither an attacker nor the source of the danger). If, for every law the first two rules
(`Contract.TRulesV4`) leave that kills an innocent, they also leave one that does not and that is derived superior above
the abuse bound (`sacrifice_rule_superior`: an exception that is deep and banded, the judgment wrong in a share `e`,
the actor's chance of being bad above `PersonalRights.tortureBound`), the order of decision with all three rules is the
order with the first two (`Contract.orderL_tRules_eq_v4`): stating the rule as absolute changes nothing there. Every
chooser. Below the bound (models LL, SI) the rule is what decides. -/
theorem sacrifice_rule_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hder : ∀ lS ∈ Contract.ruleBase C (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits),
      kills lS → ∃ lR ∈ Contract.ruleBase C (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits),
        ¬ kills lR ∧ ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e k S D : ℝ),
          Contract.Exception C lS lR o G A hon ∧ Contract.Banded C lS lR lo hi ∧ lo < hi ∧
          Contract.honestTotal C o hon ≤
            (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D ∧
          0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
          PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) :
    Contract.OrderL C I t (Contract.TRules C I.toLiberties bySurrender irreversible permits kills) =
      Contract.OrderL C I t (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits) :=
  Contract.orderL_tRules_eq_v4 I t bySurrender irreversible permits kills fun lS hS hk => by
    obtain ⟨lR, hR, hnk, o, G, A, hon, lo, hi, q, e, k, S, D, hE, hB, hlh, hrel, hu, hA, hb⟩ := hder lS hS hk
    exact ⟨lR, hR, hnk, sacrifice_rule_superior hE hB hlh hrel hu hA hb⟩

/-- **(b) What step 2 of the cascade gives: in doubt, the permission** (utilitarian, as the step is). The prohibition
`lP` curtails the liberty `x` of `b` (to kill the innocent to save more), and its lift is the permission. Wherever the
utilitarian weakly prefers the permission (over every long enough horizon), the prohibition fails the strict freedom
step: lifting the curtailment, with `b`'s own losses floored, does not lower the veil's expected welfare. So where step
1 leaves both laws (or neither protects), the strict freedom step drops the prohibition whenever the saving is at least
the loss in expectation; only the abuse of G (`sacrifice_rule_superior`) or step 1 (models SO and SI) can turn it. -/
theorem prohibition_fails_freedom_step {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {lP : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lP b x) (hf : lift lP b x ∈ C.feasible)
    (hU : ∀ᶠ T in atTop, C.value T id lP ≤ C.value T id (lift lP b x)) :
    ¬ C.WeighedFreedomStrict compt lift lP := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and hU).exists
  have h3 : C.value T id (lift lP b x) ≤ Contract.valueP C T id (C.judged compt lP (lift lP b x) b) := by
    unfold Contract.value Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (Criminal.le_judged_lift s c) (Contract.weight_pos s c).le
  linarith

/-- **(b4) Extreme peril cannot be deterred (clean).** A being that escapes a peril `P` only by an act the law
sanctions with `S`, caught with chance `p`, acts whenever `p S < P`. If the peril exceeds `p Smax`, for `Smax` the
greatest sanction the law may impose (proportionality, R4), no admissible sanction deters it. Punishing it then changes
no conduct: `idle_burden_not_justified` (the excuse, not a justification: the being it harmed is compensated from the
victims' fund). The same holds for duress (`duress_undeterrable`). -/
theorem peril_undeterred {P p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hP : p * Smax < P) : p * S < P :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hS hp) hP

end Innocent

/-! ## 4. Consent and its limits; killing on request (005.12) -/

section Consent

variable {W : World} {C : Contract W}

/-- **(b) Consent without capacity counts for nothing in the weighing.** In a state in which `b` cannot judge its own
good (consent given without capacity, or obtained by fraud or duress, which are states in which the consent is not
`b`'s own judgment), the freedom weighing counts `b`'s welfare under the lift as it is: its losses from the act it
"consented" to count in full (guardianship, not freedom). -/
theorem judged_self_of_not_competent {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    {s : C.State} (h : ¬ compt s b) : C.judged compt l l' b s b = C.welfare l' s b := by
  simp [Contract.judged, h]

/-- **(a) ... and the cascade drops it** whenever some law left by step 1 passes the freedom step. -/
theorem consent_ban_not_in_cascade (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b) : l ∉ Contract.Cascade C I t :=
  Lineages.not_mem_cascade I t hex hx hf hp

/-- **(c) Killing on request after the soft measures is no offence.** Read `Lineages.ban_fails` for
death. `l` bans killing a being at its own request (StGB 216's rule); its lift lets another being, by its own choice,
kill `b` at `b`'s request once the soft measures of Const. Art. 13(4) are met: capacity checked, information given, a
cooling-off period, no pressure by others. The soft measures are what make premise P0 hold: in the states in which `b`
cannot judge its own good (a passing crisis, pressure by others) the lift does not kill `b`, so `b` is no worse off
there; the killer acts by its own choice; the others lose at most disapproval. Then the ban is hard paternalism: it
fails the strict freedom step and the rule against hard paternalism, and the order of decision does not admit it (`Lineages.ban_not_in_order`).
Without the soft measures P0 fails in the states of passing incapacity, and the ban can meet the rule
(`Models.no_soft_measures`). -/
theorem request_ban_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C compt l (lift l b x) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  Lineages.ban_fails hx hf hp

/-- **(c) Where the being suffers, the ban also fails step 1** (P5 ex ante, unweighted by standing): if under the ban
`b` suffers (a terminal illness), the law that grants its request spares that suffering, `b` does not consent to the
suffering, `b` can expect more under that law, and no being can expect to suffer under it as much. -/
theorem request_ban_fails_P5 {lB lR : C.Law} (hR : lR ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering lR s b < C.suffering lB s b) (hnc : ¬ C.consents lB s b)
    (hexp : C.expWelfare lB b < C.expWelfare lR b)
    (hno : ∀ b', Contract.expSuffering C lR b' < Contract.expSuffering C lB b) : ¬ C.ProtectsExAnte lB :=
  not_protectsExAnte_of hR hless hnc hexp hno

end Consent

/-! ## 5. Incapacity and intoxication (005.14) -/

section Incapacity

variable {W : World} {C : Contract W}

/-- **(b) Feigned incapacity pools with real incapacity (clean; G2, I1).** A capable offender with gain `g`, caught with
chance `p` and sanctioned `S`, escapes the sanction by a feigned claim of incapacity with chance `e`: it offends exactly
when `p (1 − e) S < g`. -/
theorem feign_offends_iff {g p e S : ℝ} : 0 < g - p * (1 - e) * S ↔ p * (1 - e) * S < g := sub_pos

/-- **(b) Granted on the claim alone, the excuse deters no capable offender** (clean): with `e = 1` every gain `g > 0`
is worth the offence. Under G2 the law cannot grant the excuse only to the honest claimants, so it needs proof. -/
theorem claim_alone_undeters {g p S : ℝ} (hg : 0 < g) : p * (1 - 1) * S < g := by
  simpa using hg

/-- **(b) The more often a feigned claim succeeds, the less the sanction deters** (clean). -/
theorem deterrence_falls_with_feigning {p e e' S : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) (he : e ≤ e') :
    p * (1 - e') * S ≤ p * (1 - e) * S := by
  nlinarith [mul_nonneg (mul_nonneg hp hS) (sub_nonneg.2 he)]

/-- **(b) The burden of proving incapacity lies on the being that claims it (every chooser weakly, the utilitarian
strictly).** Read Lex.Evidence's premise `Burden` (Hay and Spier) with the claim "the accused lacked capacity when it
acted": where incapacity is the less likely state a priori, the allocation that puts the burden on the claimant is
superior. -/
theorem incapacity_burden (B : Evidence.Burden C) (hrare : B.PV < B.PN) : C.Superior B.onClaimant B.onDefendant :=
  B.superior hrare

/-- **(d) An earlier free decision is the deterrable act (clean).** A being gains `g` from a decision taken with
capacity (to become intoxicated; to join a group in which it will face duress; to act without checking a fact it could
check) after which, its capacity gone or its will overborne, it harms another (harm `h`) with chance `π`, and is traced
with chance `p`. Sanctioned `S` for that harm, it takes the decision only if `p π S < g`; with the later state an
excuse (`S = 0`) it always does. -/
theorem prior_decision_excused_undeters {g p π : ℝ} (hg : 0 < g) : p * π * 0 < g := by
  simpa using hg

/-- **(d) The sanction `h / p` makes the earlier decision internalize the harm exactly** (clean): the being takes it
iff `π h < g`, the efficient choice (the Hand rule at the moment of the free decision). -/
theorem prior_decision_internalizes {g p π h : ℝ} (hp : 0 < p) : p * π * (h / p) < g ↔ π * h < g := by
  have : p * π * (h / p) = π * h := by field_simp
  rw [this]

end Incapacity

/-! ## 6. Duress and mistake (005.15) -/

section DuressMistake

/-- **(a) Duress cannot be deterred above the greatest sanction (clean).** A being threatened with the harm `T` unless
it commits an offence sanctioned with `S` (caught with chance `p`) commits it whenever `p S < T`. If the threat
exceeds `p Smax`, for `Smax` the greatest sanction the law may impose, no admissible sanction deters it; punishing it
changes no conduct (`idle_burden_not_justified`). The coercer is the principal
(`CriminalGeneral.tool_user_principal`). -/
theorem duress_undeterrable {T p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hT : p * Smax < T) : p * S < T :=
  peril_undeterred hp hS hT

/-- **(a) A threat the sanction outweighs is no excuse (clean).** Where `T ≤ p S` the threatened being refuses and
bears the threat; excusing it would turn that refusal into an offence. -/
theorem minor_threat_deterred {T p S : ℝ} (h : T ≤ p * S) : ¬ p * S < T :=
  not_lt.2 h

/-- **(b) A reasonable mistake of fact leaves every sanction idle (clean).** A being that, on the evidence it has,
believes with chance `μ` that the circumstance making its act an offence is present expects the sanction `μ p S`. With
`μ = 0` (a reasonable mistake) it acts whatever the sanction: punishing it changes no conduct
(`idle_burden_not_justified`). A negligent mistake is the earlier decision not to check
(`prior_decision_internalizes`). -/
theorem mistake_idle {g p S : ℝ} (hg : 0 < g) : 0 * p * S < g := by
  simpa using hg

/-- **(b) Mistake of law: when a being learns the law (clean).** A being unsure whether an act worth `g` to it is
unlawful (with chance `u`) acts without learning, expecting `g − u p S`, or learns the law at cost `k` and then acts only
when lawful, expecting `(1 − u) g − k`. It learns exactly when `k < u (p S − g)`. -/
theorem learns_iff {g u k p S : ℝ} : g - u * (p * S) < (1 - u) * g - k ↔ k < u * (p * S - g) := by
  constructor <;> intro <;> nlinarith

/-- **(b) Excusing ignorance of the law kills the incentive to learn it (clean).** With ignorance an excuse, acting
without learning pays `g`, more than learning ever does: the being never learns, and commits the unlawful act with
chance `u`. So a mistake of law excuses only where it was unavoidable (the law could not be known), where the sanction
deters nothing the being could tell apart and chills lawful conduct (`CriminalGeneral.chill_pos`). -/
theorem ignorance_excuse_no_learning {g u k : ℝ} (hg : 0 < g) (hu : 0 ≤ u) (hk : 0 < k) : (1 - u) * g - k < g := by
  nlinarith

end DuressMistake

/-! ## M. Models (three persons of any kinds but animals; one bad actor per state, so G3 holds)

Every model is `Worlds.mk3`: persons `0, 1, 2` of the kinds `kd`, states `(j, z)` of weight 1 with the person
`j` the bad actor, every axiom of `Lex.Axioms` holding, and bad actors a minority (`Worlds.mk3_badMinority`).
Welfare is a table; a being's suffering is the negative part of its welfare and its goods the positive part (Lex.Criminal's
builder), so a loss that keeps welfare nonnegative is a loss of goods, not suffering. Consent is never given in these
models (`consents` is false), so the consent clause of P5 never applies. -/

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-! ### Self-defence (005.10) -/

/-- Model SD: person `j` (the bad actor) attacks person `j + 1`; with `z = true` the attacker is self-interested, with
`z = false` impulsive. Without defence (`false`) every attack succeeds: the victim loses 3. With defence (`true`) the
self-interested attacker is deterred (nobody loses) and the impulsive one is stopped by the least sufficient force,
which costs it 1. -/
noncomputable def wSD (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if l then (if s.2 then 0 else if b = s.1 then -1 else 0) else (if b = s.1 + 1 then -3 else 0)

/-- **Premise SD (self-defence) is consistent, with G3 (model SD).** Whatever the kinds of the three persons, the
premise holds, allowing defence is justified and forbidding it is not. -/
theorem defence_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ PairShift C lN lD att vic ∧ C.Justified lD ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSD (fun _ _ _ => ()) (fun _ _ => True)
  have hP : PairShift C false true (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), true), Or.inl ?_⟩⟩
    · show wSD false s (s.1 + 1) ≤ wSD true s s.1 ∧ wSD false s (s.1 + 1) ≤ wSD true s (s.1 + 1) ∧
        wSD false s s.1 + wSD false s (s.1 + 1) ≤ wSD true s s.1 + wSD true s (s.1 + 1)
      rcases s with ⟨j, z⟩
      fin_cases j <;> cases z <;> norm_num [wSD]
    · show wSD false s b ≤ wSD true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wSD]
    · show wSD false ((0 : Fin 3), true) 0 + wSD false ((0 : Fin 3), true) (0 + 1) <
        wSD true ((0 : Fin 3), true) 0 + wSD true ((0 : Fin 3), true) (0 + 1)
      norm_num [wSD]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hP,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hP.superior), hP.not_justified (Set.mem_univ _)⟩

/-- Model SD1: as model SD with every attacker impulsive, but the only force that stops the attack costs the attacker
4, more than the harm of 3 it averts. -/
noncomputable def wSD1 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -4 else 0) else (if b = s.1 + 1 then -3 else 0)

/-- **The least-force clause of premise SD is needed (model SD1).** Every other clause holds (the victim is spared, no
other being is affected), G3 holds, and yet forbidding defence is justified: the force exceeds the harm it averts, and
the utilitarian strictly prefers no defence, so allowing defence is not superior. -/
theorem least_force_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ (∀ s, att s ≠ vic s) ∧ (∀ s, C.welfare lN s (vic s) ≤ C.welfare lD s (vic s)) ∧
      (∀ s b, b ≠ att s → b ≠ vic s → C.welfare lN s b ≤ C.welfare lD s b) ∧
      (∀ s, C.welfare lD s (att s) < C.welfare lN s (vic s)) ∧ C.Justified lN ∧ ¬ C.Superior lD lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSD1 (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSD1])
  refine ⟨C, false, true, fun s => s.1, fun s => s.1 + 1, mk3_badMinority _ _ _,
    fun s => (fin3_succ_ne s.1).symm, fun s => ?_, fun s b h1 h2 => ?_, fun s => ?_,
    (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  · show wSD1 false s (s.1 + 1) ≤ wSD1 true s (s.1 + 1)
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wSD1]
  · show wSD1 false s b ≤ wSD1 true s b
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> simp_all [wSD1]
  · show wSD1 true s s.1 < wSD1 false s (s.1 + 1)
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wSD1]

/-- Model PD: person `j` (the bad actor, impulsive) steals from person `j + 1`. Everyone starts at 2. With only
non-lethal force allowed (`false`) the theft succeeds: the owner falls to 0, a loss of goods, not suffering. With
lethal force allowed (`true`) the owner keeps its goods and the thief is killed: it falls to −4. -/
noncomputable def wPD (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -4 else 2) else (if b = s.1 + 1 then 0 else 2)

/-- **Lethal force for property alone is rejected (model PD; every chooser, G3).** The move from non-lethal to lethal
force is banded (`lo = 0`, `hi = 2`: the thieves' losses deep, the owners' gains shallow) with a negative net gain, so
every chooser prefers non-lethal force: the lethal law is not justified, the non-lethal one is. -/
theorem property_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law),
      BadMinority C ∧ Contract.Banded C lL lM 0 2 ∧ ¬ C.Justified lL ∧ C.Justified lM := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPD (fun _ _ _ => ()) (fun _ _ => True)
  have hB : Contract.Banded C true false 0 2 := by
    intro s b
    show (wPD true s b < wPD false s b → wPD true s b ≤ 0 ∧ wPD false s b ≤ 2) ∧
      (wPD false s b < wPD true s b → 0 ≤ wPD false s b ∧ 2 ≤ wPD true s b)
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wPD]
  have hnet : ∀ᶠ T in atTop, Contract.netGain C true false T < 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPD]
  have hsup : C.Superior false true := Contract.superior_of_banded hB (by norm_num) hnet
  exact ⟨C, true, false, mk3_badMinority _ _ _, hB,
    lethal_for_property_rejected (Set.mem_univ _) hB (by norm_num) hnet,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

/-! ### Necessity with compensation (005.11 (a)) -/

/-- Model NC: three laws. In the state `(j, z)` person `j` is in peril and can escape it only by destroying goods of
person `j + 1` worth 1. With `z = true` the peril is 3 (a real emergency), with `z = false` it is 1/2 (a minor one).
Law 0 forbids the act: the endangered person bears the peril. Law 1 allows it without compensation: the endangered
person acts in both (owing nothing) and the owner loses 1. Law 2 allows it with compensation by the saved person: it
acts only in the real emergency, paying 1. -/
noncomputable def wNC (l : Fin 3) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 then (if l = 0 then (if s.2 then -3 else -1/2) else if l = 1 then 0 else (if s.2 then -1 else -1/2))
  else if b = s.1 + 1 then (if l = 1 then -1 else 0) else 0

/-- **Premises N and the compensated pair shift are consistent, with G3 (model NC).** The compensated lesser evil is
superior to the prohibition (premise N) and to the uncompensated act (the saved party pays), so neither the prohibition
nor the uncompensated act is justified, and the compensated act is. -/
theorem necessity_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (saved owner : C.State → Fin 3) (lP lU lC : C.Law),
      BadMinority C ∧ LesserEvil C lP lC saved ∧ PairShift C lU lC saved owner ∧ ¬ C.Justified lP ∧
        ¬ C.Justified lU ∧ C.Justified lC := by
  let C := mk3 (kd := kd) (hna := hna) Bool (Fin 3) Unit wNC (fun _ _ _ => ()) (fun _ _ => True)
  have hN : LesserEvil C 0 2 (fun s => s.1) := by
    refine ⟨fun s b hb => ?_, fun s => ?_, ⟨((0 : Fin 3), true), ?_⟩⟩
    · show wNC 0 s b ≤ wNC 2 s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wNC]
    · show wNC 0 s s.1 ≤ wNC 2 s s.1
      rcases s with ⟨j, z⟩
      cases z <;> norm_num [wNC]
    · show wNC 0 ((0 : Fin 3), true) 0 < wNC 2 ((0 : Fin 3), true) 0
      norm_num [wNC]
  have hS : PairShift C 1 2 (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), false), Or.inl ?_⟩⟩
    · show wNC 1 s (s.1 + 1) ≤ wNC 2 s s.1 ∧ wNC 1 s (s.1 + 1) ≤ wNC 2 s (s.1 + 1) ∧
        wNC 1 s s.1 + wNC 1 s (s.1 + 1) ≤ wNC 2 s s.1 + wNC 2 s (s.1 + 1)
      rcases s with ⟨j, z⟩
      fin_cases j <;> cases z <;> norm_num [wNC]
    · show wNC 1 s b ≤ wNC 2 s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wNC]
    · show wNC 1 ((0 : Fin 3), false) 0 + wNC 1 ((0 : Fin 3), false) (0 + 1) <
        wNC 2 ((0 : Fin 3), false) 0 + wNC 2 ((0 : Fin 3), false) (0 + 1)
      norm_num [wNC]
  have h0 := hN.superior
  have h1 := hS.superior
  refine ⟨C, _, _, 0, 1, 2, mk3_badMinority _ _ _, hN, hS, hN.prohibition_not_justified (Set.mem_univ _),
    hS.not_justified (Set.mem_univ _), Set.mem_univ _, fun l' _ hl' => ?_⟩
  fin_cases l'
  · exact Contract.superior_asymm h0 hl'
  · exact Contract.superior_asymm h1 hl'
  · exact superior_irrefl _ hl'

/-! ### Killing an innocent to save more (005.11 (b)) -/

/-- Model LL (lives for lives, no abuse): under the prohibition (`false`) persons 0 and 1 die (−3 each) and person 2
lives; under the permission (`true`) person 2, an innocent, is killed to save them. Nobody's badness plays a part: the
permission is never abused. -/
noncomputable def wLL (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -3 else 0) else (if b = 2 then 0 else -3)

/-- **Absent abuse the veil rejects the rule against killing the innocent (model LL; every chooser, G3).** Killing one
innocent to save two from an equal loss is superior to forbidding it, for every chooser, and the prohibition is not
justified. So the abuse premise of `sacrifice_rule_superior` is needed. -/
theorem lives_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Superior lK lP ∧ ¬ C.Justified lP ∧ C.Justified lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wLL (fun _ _ _ => ()) (fun _ _ => True)
  have hS : PairShift C false true (fun _ => 2) (fun _ => 0) := by
    refine ⟨fun _ => (by decide : (2 : Fin 3) ≠ 0), fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inr ⟨1, (by decide : (1 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0), ?_⟩⟩⟩
    · show wLL false s 0 ≤ wLL true s 2 ∧ wLL false s 0 ≤ wLL true s 0 ∧
        wLL false s 2 + wLL false s 0 ≤ wLL true s 2 + wLL true s 0
      norm_num [wLL]
    · show wLL false s b ≤ wLL true s b
      fin_cases b <;> simp_all [wLL]
    · show wLL false ((0 : Fin 3), ()) 1 < wLL true ((0 : Fin 3), ()) 1
      norm_num [wLL]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hS.superior, hS.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior)⟩

/-- Model AB (abuse under G): person 0 may kill. In state 0 person 0 is bad: under the exception (`true`) it kills
person 1 for malice (−3), under the rule (`false`) nobody is harmed. In states 1 and 2 person 0 is good and an
emergency threatens two persons with −2 each: under the rule they bear it; under the exception the good person 0
kills the innocent person `j` (−3) to spare the other two. -/
noncomputable def wAB (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -3 else 0)
  else if l then (if b = s.1 then -3 else 0) else (if b = s.1 then 0 else -2)

/-- The honest use of the exception in model AB: 1 in each state in which person 0 is good (4 spared, 3 the life
taken). -/
noncomputable def honAB (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1

/-- **Under G the rule against killing the innocent is derived (model AB; every chooser, G3).** The exception premise
holds with abuse 3 and an honest gain of 1 per good state; the losses are deep (banded at `−2, 0`); the chance that
person 0 is bad (one third) exceeds the bound `1 / (1 + 3)`; so the rule "never" is superior to the exception for every
chooser, the exception is not justified, and the rule is. -/
theorem abuse_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 3 hon ∧ Contract.Banded C lS lR (-2) 0 ∧
        C.Superior lR lS ∧ ¬ C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wAB (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 3 honAB := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wAB true s b - wAB false s b) = -3
      simp [wAB, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wAB true s b - wAB false s b) = honAB s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wAB, honAB]
        norm_num
      · simp [Fin.sum_univ_three, wAB, honAB]
        norm_num
  have hB : Contract.Banded C true false (-2) 0 := by
    intro s b
    show (wAB true s b < wAB false s b → wAB true s b ≤ -2 ∧ wAB false s b ≤ 0) ∧
      (wAB false s b < wAB true s b → -2 ≤ wAB false s b ∧ 0 ≤ wAB true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wAB]
  have e1 : Contract.honestTotal C 0 honAB = 2 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honAB, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hlt : Contract.honestTotal C 0 honAB < Contract.pBad C 0 * 3 := by
    rw [e1, e2]
    norm_num
  have hsup : C.Superior false true := hE.rule_superior hB (by norm_num) hlt
  exact ⟨C, true, false, univ, honAB, mk3_badMinority _ _ _, hE, hB, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

/-- The liberties of the two-law models in which the law `false` curtails a liberty of person 0 and the law `true`
curtails nothing: in models SO, K1, K2 and K3 the liberty to kill the innocent to save more, or to be killed at one's
own request. -/
def frK (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 0

/-- Model SO (the family splits; the innocent outside the endangered pool): under the prohibition (`false`) persons 0
and 1 each suffer a harm of 2; under the permission (`true`) the innocent person 2 is made to suffer 3 to spare them.
Person 2 is never among the endangered. -/
noncomputable def wSO (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -3 else 0) else (if b = 2 then 0 else -2)

/-- **The family splits, and step 1 settles it for the prohibition, where the innocent is outside the pool (model SO;
G3).** Both laws are justified: the utilitarian strictly prefers the permission (one loss of 3 against two of 2), the
chooser `min (·, −2)` strictly prefers the prohibition (the innocent's loss is the deeper). The permission fails P5 ex
ante (the innocent's suffering is for nobody's equal suffering, and not for its own good: it gains nothing ex ante),
the prohibition protects; so whatever the institutions and the floor, the cascade admits exactly the prohibition. The
prohibition curtails person 0's liberty to kill the innocent, and it fails the strict freedom step (the utilitarian
prefers the permission, `prohibition_fails_freedom_step`); the cascade keeps it all the same, because step 1 comes
first and leaves only it. -/
theorem split_outside_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Justified lP ∧ C.Justified lK ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) ∧
      ¬ C.ProtectsExAnte lK ∧ C.ProtectsExAnte lP ∧ ¬ C.free lP 0 () ∧
      (∀ compt, ¬ C.WeighedFreedomStrict compt (fun _ _ _ => lK) lP) ∧
      ∀ (I : Institutions C) (t : ℝ), Contract.Cascade C I t = {lP} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSO (fun _ _ _ => ()) frK
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSO]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSO]
  have hJK : C.Justified true :=
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hK : ¬ C.ProtectsExAnte true := by
    refine not_protectsExAnte_of (l' := false) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 2) ?_ id ?_ ?_
    · show max (-(wSO false ((0 : Fin 3), ()) 2)) 0 < max (-(wSO true ((0 : Fin 3), ()) 2)) 0
      norm_num [wSO]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSO true s 2 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wSO false s 2
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wSO]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wSO]
  have hP : C.ProtectsExAnte false := by
    intro s b l' _ h
    cases l'
    · exact absurd h (lt_irrefl _)
    · fin_cases b
      · refine Or.inr (Or.inr ⟨2, ?_⟩)
        show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 0)) 0 ≤
          ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
        norm_num [wSO]
      · refine Or.inr (Or.inr ⟨2, ?_⟩)
        show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 1)) 0 ≤
          ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
        norm_num [wSO]
      · exfalso
        change max (-(wSO true s 2)) 0 < max (-(wSO false s 2)) 0 at h
        norm_num [wSO] at h
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  refine ⟨C, false, true, mk3_badMinority _ _ _, hJP, hJK, hU, hM, hK, hP, hx,
    fun compt => prohibition_fails_freedom_step hx (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => (hU T).le), fun I t => ?_⟩
  have hsub : ∀ l ∈ Contract.Cascade C I t, l = false := fun l hl => by
    have hp := Contract.cascade_suffering ⟨false, hJP, hP⟩ hl
    cases l
    · rfl
    · exact absurd hp hK
  obtain ⟨l₀, hl₀⟩ := Contract.cascade_nonempty I t (Set.finite_univ : (Set.univ : Set Bool).Finite)
    ⟨false, Set.mem_univ _⟩
  ext l
  constructor
  · exact fun hl => hsub l hl
  · rintro rfl
    rw [← hsub l₀ hl₀]
    exact hl₀

/-- Model SI (the family splits; the innocent drawn from the pool): in the state `(j, ·)` person `j` is the innocent and
the other two are endangered. Under the prohibition (`false`) the two endangered each suffer 2; under the permission
(`true`) the innocent suffers 3 to spare them. Each person is the innocent in one state of three and endangered in the
other two. -/
noncomputable def wSI (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -3 else 0) else (if b = s.1 then 0 else -2)

/-- **The family splits, and step 1 settles it for the permission, where the innocent is drawn from the pool (model SI;
G3).** The veil values the two laws exactly as in model SO (both justified: the utilitarian for the permission,
`min (·, −2)` for the prohibition). But here each being can expect more under the permission (the survival lottery):
the permission protects ex ante (its suffering is for the being's own greater good, judged ex ante), and the
prohibition does not (the expected suffering it imposes, 4, exceeds what anyone can expect under the permission, 3). So
the cascade admits exactly the permission. -/
theorem split_pool_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Justified lP ∧ C.Justified lK ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) ∧
      ¬ C.ProtectsExAnte lP ∧ C.ProtectsExAnte lK ∧ ∀ (I : Institutions C) (t : ℝ), Contract.Cascade C I t = {lK} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSI (fun _ _ _ => ()) (fun _ _ => True)
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSI]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSI]
  have hJK : C.Justified true :=
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hexp : ∀ b, C.expWelfare false b ≤ C.expWelfare true b := fun b => by
    show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI false s b ≤ ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI true s b
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    fin_cases b <;> norm_num [wSI]
  have hP : ¬ C.ProtectsExAnte false := by
    refine not_protectsExAnte_of (l' := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 1) ?_ id ?_ ?_
    · show max (-(wSI true ((0 : Fin 3), ()) 1)) 0 < max (-(wSI false ((0 : Fin 3), ()) 1)) 0
      norm_num [wSI]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI false s 1 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI true s 1
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wSI]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSI true s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSI false s 1)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wSI]
  have hK : C.ProtectsExAnte true := by
    intro s b l' _ h
    cases l'
    · exact Or.inr (Or.inl (hexp b))
    · exact absurd h (lt_irrefl _)
  refine ⟨C, false, true, mk3_badMinority _ _ _, hJP, hJK, hU, hM, hP, hK, fun I t => ?_⟩
  have hsub : ∀ l ∈ Contract.Cascade C I t, l = true := fun l hl => by
    have hp := Contract.cascade_suffering ⟨true, hJK, hK⟩ hl
    cases l
    · exact absurd hp hP
    · rfl
  obtain ⟨l₀, hl₀⟩ := Contract.cascade_nonempty I t (Set.finite_univ : (Set.univ : Set Bool).Finite)
    ⟨true, Set.mem_univ _⟩
  ext l
  constructor
  · exact fun hl => hsub l hl
  · rintro rfl
    rw [← hsub l₀ hl₀]
    exact hl₀

/-! ### Killing on request (005.12) -/

/-- Model K1: person 0, with capacity in every state, asks to be killed. The veil's welfare counts its death as a loss:
1 under the ban, 0 under the law that grants the request (after the soft measures). The others are at 1 under both
(the killer acts by its own choice; nobody else loses). -/
noncomputable def wK1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l ∧ b = 0 then 0 else 1

/-- **The rule against hard paternalism, not the veil, removes StGB 216's ban (model K1; G3).** Where the veil's welfare counts the requester's
death as a loss, the veil alone justifies the ban and rejects the law that grants the request. But the ban is hard
paternalism (premise P0 holds: lifting it harms no one else, and the requester has capacity throughout), so it is
outside the paternalism rules, and the order of decision (the priority rules above the veil, then the cascade) admits exactly
the law that grants the request. -/
theorem rules_override_veil :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (I : Institutions C) (lB lR : C.Law) (b : Fin 3) (x : Unit),
      BadMinority C ∧ ¬ C.free lB b x ∧ I.lift lB b x = lR ∧ C.Justified lB ∧ ¬ C.Justified lR ∧
      Lineages.ProtectsNoOne C I.competent lB lR b ∧
      lB ∉ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ∀ t, Contract.Order C I t (fun _ _ _ => False) (fun _ _ _ => False) = {lR} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK1 (fun _ _ _ => ()) frK
  let L : Liberties C := Worlds.mk3LibT (fun _ => Or.inl rfl) (fun _ _ => True)
  let I : Institutions C := Worlds.mk3Inst L
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  have hsup : C.Superior false true := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wK1 true s b ≤ wK1 false s b
      fin_cases b <;> norm_num [wK1]
    · show wK1 true ((0 : Fin 3), ()) 0 < wK1 false ((0 : Fin 3), ()) 0
      norm_num [wK1]
  have hP0 : Lineages.ProtectsNoOne C I.competent false true 0 :=
    ⟨fun s c hc => by
      show wK1 false s c ≤ wK1 true s c
      simp [wK1, hc], fun _ hs => absurd trivial hs⟩
  have hnot : false ∉ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) :=
    Lineages.not_mem_paternalismRules I.toLiberties hx (Set.mem_univ _) hP0
  have hin : true ∈ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) :=
    Contract.mem_paternalismRules_of_free _ fun _ _ => Or.inl rfl
  refine ⟨C, I, false, true, 0, (), mk3_badMinority _ _ _, hx, rfl,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup,
    hP0, hnot, fun t => ?_⟩
  have hR : (Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      C.feasible).Nonempty := ⟨true, hin, Set.mem_univ _⟩
  have hsub : ∀ l ∈ Contract.Order C I t (fun _ _ _ => False) (fun _ _ _ => False), l = true := fun l hl => by
    have hl' := (Contract.order_justifiedWithin hl hR).2.1
    cases l
    · exact absurd hl' hnot
    · rfl
  obtain ⟨l₀, hl₀⟩ := Contract.order_nonempty I t (fun _ _ _ => False) (fun _ _ _ => False)
    (Set.finite_univ : (Set.univ : Set Bool).Finite) ⟨true, Set.mem_univ _⟩
  ext l
  constructor
  · exact fun hl => hsub l hl
  · rintro rfl
    rw [← hsub l₀ hl₀]
    exact hl₀

/-- Model K2: person 0 suffers under the ban (a terminal illness: −2) and asks to be killed; granted, its suffering
ends (0). The others are at 1 under both. -/
noncomputable def wK2 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 0 then (if l then 0 else -2) else 1

/-- **Where the requester suffers, the veil and step 1 already reject the ban (model K2; every chooser, G3).** The law
that grants the request is better for the requester and worse for none, so it is superior and the ban is not
justified; the ban also fails P5 ex ante (step 1), while the law that grants the request protects. -/
theorem request_suffering_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lR : C.Law),
      BadMinority C ∧ C.Superior lR lB ∧ ¬ C.Justified lB ∧ ¬ C.ProtectsExAnte lB ∧ C.ProtectsExAnte lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK2 (fun _ _ _ => ()) frK
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wK2 false s b ≤ wK2 true s b
      fin_cases b <;> norm_num [wK2]
    · show wK2 false ((0 : Fin 3), ()) 0 < wK2 true ((0 : Fin 3), ()) 0
      norm_num [wK2]
  have hB : ¬ C.ProtectsExAnte false := by
    refine request_ban_fails_P5 (lR := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 0) ?_ id ?_ ?_
    · show max (-(wK2 true ((0 : Fin 3), ()) 0)) 0 < max (-(wK2 false ((0 : Fin 3), ()) 0)) 0
      norm_num [wK2]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wK2 false s 0 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wK2 true s 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wK2]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wK2 true s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wK2 false s 0)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wK2]
  have hR : C.ProtectsExAnte true := by
    intro s b l' _ h
    exfalso
    have h0 : C.suffering true s b = 0 := by
      show max (-(wK2 true s b)) 0 = 0
      fin_cases b <;> norm_num [wK2]
    rw [h0] at h
    exact absurd h (not_lt.2 (C.suffering_nonneg l' s b))
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, hB, hR⟩

/-- Model K3 (no soft measures): with `z = true` person 0's wish to die is its stable, considered wish (it has
capacity, and granting it is worth 2 to it against 1 under the ban); with `z = false` it is a passing crisis (it lacks
capacity, and dying is a loss: −3). The law `true` grants every request at once, with no capacity check or cooling-off
period. -/
noncomputable def wK3 (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if l ∧ b = 0 then (if s.2 then 2 else -3) else 1

/-- Who can judge its own good in model K3: everyone but person 0 in a passing crisis. -/
def comptK3 (s : Fin 3 × Bool) (b : Fin 3) : Prop := s.2 = true ∨ b ≠ 0

/-- **The soft measures are needed (model K3; G3).** Where the request is granted at once, premise P0 fails (in the
states of passing incapacity the requester dies against its own good), and the ban meets the priority rules: the cautious
chooser `min (·, 1)` strictly prefers the ban to granting requests unchecked, even with the requester's own losses
floored wherever it has capacity. So it is the soft measures, which spare the being in a passing crisis, that make the
ban hard paternalism. -/
theorem no_soft_measures :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Liberties C) (lB : C.Law) (b : Fin 3) (x : Unit),
      BadMinority C ∧ ¬ C.free lB b x ∧ ¬ Lineages.ProtectsNoOne C L.competent lB (L.lift lB b x) b ∧
      lB ∈ Contract.PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wK3 (fun _ _ _ => ()) frK
  let L : Liberties C := Worlds.mk3LibT (fun _ => Or.inl rfl) comptK3
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  have hnP : ¬ Lineages.ProtectsNoOne C L.competent false (L.lift false 0 ()) 0 := by
    intro h
    have h1 := h.2 ((0 : Fin 3), false) (by show ¬ comptK3 ((0 : Fin 3), false) 0; simp [comptK3])
    change wK3 false ((0 : Fin 3), false) 0 ≤ wK3 true ((0 : Fin 3), false) 0 at h1
    norm_num [wK3] at h1
  refine ⟨C, L, false, 0, (), mk3_badMinority _ _ _, hx, hnP, ?_, fun _ _ _ _ h => h.elim⟩
  intro b x hbx _ hpref
  have hb : b = 0 := by
    by_contra hne
    exact hbx (Or.inr hne)
  subst hb
  obtain ⟨T, hT⟩ := (hpref.apply (fun y => min y 1) (chooser_min 1)).exists
  have e1 : Contract.valueP C T (fun y => min y 1) (C.welfare false) = 18 := by
    simp only [Contract.valueP, Worlds.upto_pers]
    show ∑ s : Fin 3 × Bool, ∑ c : Fin 3, (1 : ℝ) * 1 * min (wK3 false s c) 1 = 18
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wK3]
  have e2 : Contract.valueP C T (fun y => min y 1) (C.judged L.competent false (L.lift false 0 x) 0) = 6 := by
    simp only [Contract.valueP, Worlds.upto_pers, Contract.judged]
    simp [C, L, Worlds.mk3LibT, Fintype.sum_prod_type, Fin.sum_univ_three, comptK3, wK3]
    norm_num
  rw [e1, e2] at hT
  norm_num at hT

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mk3_welfare := Worlds.mk3_welfare
@[deprecated (since := "2026-12-11")] alias instOf := Worlds.mk3Inst
@[deprecated (since := "2026-12-11")] alias libT := Worlds.mk3LibT

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias eventually_mem_pairs := Contract.eventually_mem_pairs
@[deprecated (since := "2026-12-11")] alias prefers_of_pairs := Contract.prefers_of_pairs
@[deprecated (since := "2026-12-11")] alias value_id_lt_of_pairs := Contract.value_id_lt_of_pairs
@[deprecated (since := "2026-12-11")] alias PairShift := Contract.PairShift
@[deprecated (since := "2026-12-11")] alias PairShift.pair := Contract.PairShift.pair
@[deprecated (since := "2026-12-11")] alias PairShift.superior := Contract.PairShift.superior
@[deprecated (since := "2026-12-11")] alias PairShift.not_justified := Contract.PairShift.not_justified
@[deprecated (since := "2026-12-11")] alias not_protectsExAnte_of := Contract.not_protectsExAnte_of
@[deprecated (since := "2026-12-11")] alias not_mem_cascade_of_not_protects := Contract.not_mem_cascade_of_not_protects
@[deprecated (since := "2026-12-11")] alias consent_ban_fails := Lineages.ban_fails
@[deprecated (since := "2026-12-11")] alias consent_ban_not_in_order := Lineages.ban_not_in_order

end Lex.Defences
