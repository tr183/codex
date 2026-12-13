/-
Lex.CriminalGeneral: the general part of criminal law, derived from the veil. Imports Lex.Criminal
(with Lex.DueProcess and Lex.Worlds) and Lex.Proportionality.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean model" means hypotheses on real numbers with no veil, under premise I (a self-interested
actor acts when its gain exceeds the expected sanction; ties go to the lawful course); the veil's verdicts on them are
cited. Every model is a `Contract` over three persons of any kinds but animals, one bad actor per state, so bad actors
are a minority (G3, `mk3_badMinority`) and every theorem about a model holds whatever the persons' kinds.

Closes: 005.02, 005.04, 005.05, 005.06, 005.07, 005.08, 005.09, 005.28, and the duty half of 004.28.

WHAT IS DERIVED
1. The ledger (vocabulary: every contract has one, `Ledger.trivial`). Welfare is what conduct brings, less the
   sanctions borne, plus the fines received. Same conduct with lighter sanctions is superior, and the heavier law is
   not justified (every chooser; `Ledger.superior_of_same_conduct`, `not_justified_of_same_conduct`); a fine paid to
   the victim beats imprisonment of the same weight (`Ledger.transfer_superior`).
2. Legality (005.02).
   - No analogy (every chooser; Lex.DueProcess's premises `Announced` and `CostOnly`): `no_analogy`,
     `analogy_superior`.
   - Strict construction (every chooser; same premises): where one text admits two readings, the narrow reading is
     superior and the wide one is not justified (`lenity_superior`, `wide_not_justified`).
   - Certainty, clean model (Calfee and Craswell 1986): vagueness costs a lawful actor `min v (q S)` (`chill_eq`); it
     forgoes lawful conduct when `v ≤ q S` (`forgoes_iff`); the cost is nil under a precise rule (`chill_certain`),
     positive under a vague one (`chill_pos`), and rises with the sanction (`chill_mono_sanction`,
     `chill_strictMono_sanction`, `chill_sum_mono`) and with the vagueness (`chill_mono_vague`); a vague standard also
     under-deters (`vague_underdeters`).
   - Certainty behind the veil (Kaplow's trade-off, `Precision`): the utilitarian prefers a precise definition exactly
     when its expected saving covers its expected cost (`Precision.util_iff`, `util_lt_iff`); every chooser does when
     each being's saving covers its cost (`Precision.superior_of_le`, `vague_not_justified`); where precision pays in
     tort it pays in crime (`Precision.crime_of_tort`, utilitarian).
3. Omissions and easy rescue (005.04; 004.28, the duty).
   - Every chooser, premise R (`EasyRescue`): a duty of easy rescue is superior to none, and no duty is not justified
     (`EasyRescue.superior`, `noDuty_not_justified`): the Hand rule with the roles drawn by the veil.
   - The cascade's freedom step (utilitarian, as the step is): a duty's weighing is the holder's chance times expected
     cost less expected harm (`duty_weighing`); a duty whose expected cost is at least the harm it prevents fails the
     strict step (`costly_duty_not_strict`); an easy one passes at its curtailment (`easy_duty_weighs`). Model D1:
     the veil alone admits a costly duty, the step drops it (`costly_duty_model`).
   - Clean: the least sanction that makes a bystander rescue is `c / p` (`rescues_iff`, `least_rescue_mono`);
     counting the impulsive who bear it, a duty pays exactly when `(σ + ρ) c < σ H` (`duty_pays_iff`); a being that
     created a danger chooses as society would under a duty to avert it (`creator_duty_efficient`) and leaves the
     peril without one (`creator_no_duty_loss`).
4. Mental states and the boundary of criminal law (005.05, 005.28), clean model `Act` (gain `g`, harm `h`, chance of
   harm `π`, chance of being traced `p`, collectable wealth `A`).
   - The least deterring sanction is `g / (p π)` (`Act.deters_iff`), rising with the gain (`Act.least_mono_gain`).
   - Shavell (1985): damages fail to deter exactly when `p π h < g` or `p π A < g` (`Act.not_tortSuffices_iff`,
     `Act.tortSuffices_iff`); a fine can deter exactly when `g ≤ p π A`, so non-monetary sanctions are needed exactly
     for the judgment-proof (`Act.fine_deters_iff`, `Act.nonmonetary_needed_iff`); the veil's verdict is Lex.Criminal's
     (`becker_prison_listed`).
   - (b) Negligence by a solvent actor whose harm is traced: damages deter exactly the acts with `g ≤ π h`, the Hand
     rule (`Act.tort_exact`). (a) Intent with a gain above the harm: damages fail and the least deterring sanction
     exceeds the harm (`Act.intent_large_gain`).
   - The selection rule for the special part (`Act.Listed`): an act is listed exactly when deterrence is wanted
     (malice, or a gain at most the expected harm) and damages fail (`Act.listed_iff`); a legitimate gain only when the
     harm is rarely traced or the actor judgment-proof (`Act.listed_legit`); a solvent actor whose harm is traced only
     for malice (`Act.listed_solvent`). Every chooser: where damages already deter, an added non-monetary sanction is
     not justified (`nonmonetary_not_justified`).
   - (c) Strict liability: a sanction the actor cannot affect changes no choice (`best_unchanged`) and only chills the
     activity (`strict_chill`); its derived form is the fine `h / p`, which prices the harm (`strict_fine_efficient`;
     MPC 2.05).
   - (d) Grading by mental state is marginal deterrence (`grading_iff`, `mpc_grading`, `flat_grading_fails`).
5. Causation; act-based against harm-based sanctions (005.06; Shavell 1993): `act_based_reaches`,
   `harm_based_calibrates`, `act_based_needs_risk`; every chooser: `causation_required`.
6. Attempt (005.07; Shavell 1990). (a) `try_deterred_iff`, `attempt_lowers_try`, `attempt_deters_more` (bounded
   sanctions). (b) Below the completed offence: `attempt_marginal_iff`, `stop_margin_iff`. (c) Abandonment:
   `defence_completes_le`, `defence_some_desist`, `defence_raises_start`; every chooser under premise S:
   `SameStarts.superior`, `SameStarts.noDefence_not_justified`. (d) Preparation, utilitarian:
   `preparation_pays_iff`, `preparation_threshold_mono`.
7. Conspiracy and organizations (005.08): `conspiracy_threshold_le`; membership is not badness (G2,
   `member_good_somewhere`); no sanction for association as such (every chooser, `association_not_justified`).
8. Complicity (005.09): each participant answers for its own gain (`shared_needs_total`, `own_sanction_deters`);
   aiders graded below principals (`aider_grading_iff`); perpetration through a tool or an incapable being
   (`tool_user_principal`, `tool_sanction_idle`; every chooser, `tool_sanction_not_justified`); a responsive agent, a
   competent AI with standing among them, answers for its own act (`agent_answers`).

PREMISES INTRODUCED, NEEDED AND CONSISTENT
- R (`EasyRescue`): consistent (`rescue_consistent`, model R0); "the rescue costs no more than it saves" needed
  (`cost_le_harm_needed`, R1); "the victim in peril is no better off than the rescuer" needed (`victim_worse_needed`,
  R2).
- S (`SameStarts`): consistent (`sameStarts_consistent`, model A0, incentives `A0_incentives`); needed
  (`sameStarts_needed`, model A1, incentives `A1_incentives`).
- `Ledger` and `Precision` are readings. The per-being clause of `Precision.superior_of_le` is needed for every
  chooser (`precision_pareto_needed`, model P1).
- `Readings`, with `Announced` and `CostOnly`: consistent (`lenity_consistent`, model L0); `Announced` and `CostOnly`
  are needed as Lex.DueProcess shows (`announced_needed`, `costOnly_needed`). The same-conduct hypotheses of the
  ledger's corollaries (`causation_required`, `association_not_justified`, `tool_sanction_not_justified`,
  `nonmonetary_not_justified`) are premise I through announced rules, needed likewise.
- Clean-model hypotheses are stated inline.

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULES
- The numbers: the attempt discount, the grading ratios, the thresholds for preparation and agreement, the cost bound
  of an easy rescue. The module derives their form (strictly below; strictly rising; above a threshold; cost below
  harm). Suggested: BELOW the veil, a default for the legislature within the derived forms, not a cascade step.
- Where the per-being conditions fail (precision whose cost falls on those it spares nothing, the rescue of a
  better-off victim, a defence that changes who starts), the veil admits both laws. Suggested: below the veil, the
  utilitarian's choice; for duties to act the cascade's strict freedom step already decides (`costly_duty_model`).
- Guardians' duties to act: not derived here; they rest on the undertaking (Lex.Contracts) and on guardianship
  (Lex.Family).
- Rescue of an animal: `EasyRescue` needs equal chances behind the veil; an animal's lower standing breaks it. Such a
  duty goes through P5 (step 1 of the cascade, unweighted by standing), not derived here.
- `becker_prison_listed` rests on Lex.Criminal's two-person Becker class, which G3 excludes;
  Lex.ThreeActors re-proves it.

CHOICES MADE
1. An attempt is sanctioned strictly below the completed offence (`attempt_marginal_iff`, `stop_margin_iff`).
2. Voluntary and complete abandonment: no sanction for the attempt itself; sanctions for harm already done stay
   (derived under premise S, `SameStarts.superior`).
3. Preparation and agreements are punishable only for listed grave offences (`preparation_pays_iff`).
4. The duty of easy rescue is enforced by a fine at the least deterring level; imprisonment only for the judgment-proof
   (`rescues_iff`, Lex.Criminal's Becker class).
5. Strict criminal liability only as fines, for harms the actor can control (`best_unchanged`,
   `strict_fine_efficient`).
6. Aiders are sanctioned below principals; instigators and responsive agents each answer for their own act.
7. Negligent harm by a solvent actor whose harm is traced is left to tort law (`Act.listed_solvent`).
8. Membership is punished only for conduct in the organization's service (`association_not_justified`).

CONFLICTS WITH US, GERMAN AND FRENCH LAW
- Easy rescue: US common law has no general duty to rescue (a few states, Vermont, Minnesota and Rhode Island, impose
  one with small fines): conflict. StGB 323c and CP 223-6 impose the duty but allow imprisonment (up to one and five
  years): conflict as to the sanction.
- Attempt below completion: CP 121-4 (the attempter is punished as the perpetrator) and MPC 5.05(1) (the same grade,
  save capital crimes and first-degree felonies) conflict; StGB 23(2) makes mitigation optional: partial conflict.
- Aiders below principals: CP 121-7, 18 USC 2 and MPC 2.06 punish accomplices as principals: conflict. StGB 27(2):
  consistent.
- Agreements only for grave offences: 18 USC 371 and state conspiracy law (any offence; Pinkerton liability):
  conflict. StGB 30(2) and CP 450-1: consistent in substance.
- Membership only for conduct in service: StGB 129 (membership as such) and 18 USC 2339B (material support): partial
  conflict. CP 450-1 requires material acts: consistent.
- Strict liability as fines only: US strict-liability crimes that carry imprisonment conflict. German law admits no
  strict criminal or administrative liability (Schuldprinzip; OWiG 10) and uses civil Gefährdungshaftung: conflict in
  form, not in effect. French contraventions (strict, fines): consistent.
- Negligent harm left to tort law: StGB 229 and CP 222-19 make negligent bodily harm a crime: conflict. US law, which
  requires gross negligence (MPC 2.02(2)(d)), is consistent.
- Strict construction: German courts may take the wider reading within the wording (in dubio pro reo covers facts, not
  law): partial conflict. CP 111-4 and the US rule of lenity: consistent.
- Omission by the creator of a danger: StGB 13 and US law (a duty from creating the peril) are consistent; French law
  recognizes no general commission by omission (only specific offences and CP 223-6): partial conflict.
- No analogy, certainty, causation: consistent with all three.
-/
import Lex.Criminal
import Lex.Proportionality
import Lex.Simplicity

open Finset Filter

namespace Lex.CriminalGeneral

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger)
open Worlds (fin3_succ_ne badJ card_badJ mk3 mk3_value mk3_badMinority mk3_justified_iff)
open DueProcess (Sanctions Announced CostOnly)

variable {W : World} {C : Contract W}

/-! ## 1. The sanction ledger (general axiom system)

The ledger (`Contract.Ledger`, with `trivial`, `welfare_sub`, `superior_of_same_conduct`,
`not_justified_of_same_conduct`, `transfer_superior`; `Contract.Ledger.ofCostOnly` is in Lex.DueProcess) moved to the
core; the old names remain as deprecated aliases at the end of this file. -/

/-! ## 2. Legality: no analogy, strict construction, certainty (005.02) -/

section Legality

variable {S : Sanctions C}

/-- **An analogical extension.** In the state `s` the law `l` sanctions `b` although the rules it announced in
advance prescribe no sanction for `b`'s conduct: an offence has been extended by analogy to conduct the actor could
not know was covered. -/
def Analogy (S : Sanctions C) (l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  S.prescribed l s b = 0 ∧ 0 < S.sanction l s b

/-- An analogical extension sanctions beyond the announced rules: it is a retroactive sanction in the sense of
Lex.DueProcess. -/
theorem Analogy.retroactive {l : C.Law} {s : C.State} {b : W.Being} (h : Analogy S l s b) : S.Retroactive l :=
  ⟨s, b, by rw [h.1]; exact h.2⟩

/-- **No analogy to the actor's detriment** (every chooser; premise I as announced rules, `Announced`, and sanctions
as pure costs, `CostOnly`; GG 103(2), StGB 1, CP 111-3). A justified law never sanctions conduct its announced rules
do not cover. -/
theorem no_analogy (hA : Announced S) (hC : CostOnly S) {l : C.Law} (h : C.Justified l) (s : C.State)
    (b : W.Being) : ¬ Analogy S l s b := fun ha => by
  have := DueProcess.nulla_poena hA hC h s b
  linarith [ha.1, ha.2]

/-- **The extension deters nothing and only costs** (every chooser weakly, the utilitarian strictly): the law cut
back to its announced rules is superior to the law that extends an offence by analogy. -/
theorem analogy_superior (hA : Announced S) (hC : CostOnly S) {l : C.Law} {s : C.State} {b : W.Being}
    (ha : Analogy S l s b) : C.Superior (S.prosp l) l :=
  DueProcess.prosp_superior hA hC ha.retroactive

/-- **Two readings of one announced text.** `narrow l` and `wide l` are the law `l` with an ambiguous offence read
narrowly and widely. Both announce the same text (`same_text`): the actor cannot know in advance which reading the
court will take, so the reading is not part of the rules it acts on. The wide reading sanctions at least as much,
in every state. -/
structure Readings (S : Sanctions C) where
  narrow : C.Law → C.Law
  wide : C.Law → C.Law
  narrow_feasible : ∀ l, wide l ∈ C.feasible → narrow l ∈ C.feasible
  same_text : ∀ l, S.ann (narrow l) = S.ann (wide l)
  narrow_le : ∀ l s b, S.sanction (narrow l) s b ≤ S.sanction (wide l) s b

/-- **Strict construction (the rule of lenity)** (every chooser weakly, the utilitarian strictly; premises
`Announced` and `CostOnly`; CP 111-4; the US rule of lenity). Where an announced text admits two readings, the
narrow reading is superior to the wide one wherever they differ: the actors act on the text, so the wide reading
changes no conduct and only adds sanctions. -/
theorem lenity_superior (hA : Announced S) (hC : CostOnly S) (R : Readings S) {l : C.Law}
    (hlt : ∃ s b, S.sanction (R.narrow l) s b < S.sanction (R.wide l) s b) :
    C.Superior (R.narrow l) (R.wide l) := by
  refine (Contract.Ledger.ofCostOnly hC).superior_of_same_conduct (hA.conduct _ _ (R.same_text l))
    (fun s b => R.narrow_le l s b) (fun _ _ => le_rfl) ?_
  obtain ⟨s, b, h⟩ := hlt
  exact ⟨s, b, Or.inl h⟩

/-- **The wide reading is not justified** (every chooser) wherever it sanctions more than the narrow one. -/
theorem wide_not_justified (hA : Announced S) (hC : CostOnly S) (R : Readings S) {l : C.Law}
    (hf : R.wide l ∈ C.feasible) (hlt : ∃ s b, S.sanction (R.narrow l) s b < S.sanction (R.wide l) s b) :
    ¬ C.Justified (R.wide l) :=
  fun hj => hj.2 _ (R.narrow_feasible l hf) (lenity_superior hA hC R hlt)

end Legality

/-! ### Certainty (Calfee and Craswell 1986), in a clean model

A self-interested actor (premise I) weighs lawful conduct worth `v ≥ 0` to it. A vague standard makes a court count
that conduct as the offence with chance `q`, and miss the offence with chance `r`; the sanction is `S`. A precise
definition has `q = r = 0`. Hypotheses on real numbers, stated inline; no veil. -/

section Certainty

/-- What lawful conduct worth `v` is worth to a self-interested actor under a vague standard: it goes ahead when that
pays (`v - q * S`) and forgoes the conduct otherwise. -/
noncomputable def lawfulValue (v q S : ℝ) : ℝ := max (v - q * S) 0

/-- **The cost of vagueness to a lawful actor**: what its lawful conduct is worth under a precise definition, less
what it is worth under the vague standard. -/
noncomputable def chill (v q S : ℝ) : ℝ := v - lawfulValue v q S

/-- **The cost of vagueness is `min v (q S)`**: the whole value of the conduct when the actor forgoes it
(over-compliance), the expected wrongful sanction when it goes ahead. -/
theorem chill_eq (v q S : ℝ) : chill v q S = min v (q * S) := by
  unfold chill lawfulValue
  rcases le_total (q * S) v with h | h
  · rw [max_eq_left (by linarith), min_eq_right h]; ring
  · rw [max_eq_right (by linarith), min_eq_left h]; ring

/-- **Over-compliance (Calfee–Craswell).** A self-interested actor forgoes lawful conduct exactly when its value is
at most the expected wrongful sanction. -/
theorem forgoes_iff (v q S : ℝ) : lawfulValue v q S = 0 ↔ v ≤ q * S := by
  unfold lawfulValue
  rw [max_eq_right_iff]
  constructor <;> intro h <;> linarith

/-- **A precise definition chills nothing**: with `q = 0` lawful conduct costs its actor nothing. -/
theorem chill_certain {v : ℝ} (hv : 0 ≤ v) (S : ℝ) : chill v 0 S = 0 := by
  rw [chill_eq, zero_mul, min_eq_right hv]

/-- **Vagueness always costs lawful actors something**: with a positive chance of a wrongful conviction and a
positive sanction, lawful conduct of positive value loses value. -/
theorem chill_pos {v q S : ℝ} (hv : 0 < v) (hq : 0 < q) (hS : 0 < S) : 0 < chill v q S := by
  rw [chill_eq]
  exact lt_min hv (mul_pos hq hS)

/-- **The heavier the sanction, the more vagueness chills** (`q ≥ 0`). Criminal sanctions, scaled to the offender's
gain over the chance of detection and destroying welfare, exceed tort damages, so a vague criminal standard costs
lawful actors at least as much as a vague tort standard. -/
theorem chill_mono_sanction {v q S S' : ℝ} (hq : 0 ≤ q) (h : S ≤ S') : chill v q S ≤ chill v q S' := by
  rw [chill_eq, chill_eq]
  exact min_le_min_left v (mul_le_mul_of_nonneg_left h hq)

/-- **Strictly more**, as long as the actor still goes ahead under the lighter sanction. -/
theorem chill_strictMono_sanction {v q S S' : ℝ} (hq : 0 < q) (h : S < S') (hv : q * S < v) :
    chill v q S < chill v q S' := by
  rw [chill_eq, chill_eq, min_eq_right hv.le]
  exact lt_min hv (mul_lt_mul_of_pos_left h hq)

/-- **The vaguer the standard, the more it chills** (`S ≥ 0`). -/
theorem chill_mono_vague {v q q' S : ℝ} (hS : 0 ≤ S) (h : q ≤ q') : chill v q S ≤ chill v q' S := by
  rw [chill_eq, chill_eq]
  exact min_le_min_left v (mul_le_mul_of_nonneg_right h hS)

/-- **Over a population of lawful actors** the cost of vagueness rises with the sanction. -/
theorem chill_sum_mono {ι : Type*} (I : Finset ι) (v : ι → ℝ) {q S S' : ℝ} (hq : 0 ≤ q) (h : S ≤ S') :
    ∑ i ∈ I, chill (v i) q S ≤ ∑ i ∈ I, chill (v i) q S' :=
  Finset.sum_le_sum fun _ _ => chill_mono_sanction hq h

/-- **Under-deterrence (Calfee–Craswell).** A vague standard that misses the offence with chance `r > 0` leaves
undeterred some offender a precise definition with the same sanction deters: one whose gain lies between `(1 - r) S`
and `S`. -/
theorem vague_underdeters {r S : ℝ} (hr : 0 < r) (hS : 0 < S) : ∃ g, g ≤ S ∧ (1 - r) * S < g :=
  ⟨S, le_rfl, by nlinarith⟩

end Certainty

/-! ### Certainty behind the veil: Kaplow's trade-off for offence definitions (general axiom system) -/

section Precision

/-- The chance-weighted expectation of a profile over the beings of `G`: what the utilitarian chooser counts of it. -/
noncomputable def wsum (C : Contract W) (G : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * f s b

/-- A profile no higher on `G` has a weighted sum no higher. -/
theorem wsum_le (G : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, b ∈ G → f s b ≤ g s b) :
    wsum C G f ≤ wsum C G g :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (h s b hb) (Contract.weight_pos s b).le

/-- **A precise offence definition against a vague standard** (a reading, Kaplow 1992). `lP` defines the offence
precisely, `lV` by a standard; they differ only for the beings of the finite set `G`. For those, the precise law
spares `spared` (the chilling of lawful conduct and the wrongful sanctions the standard brings: `chill` of the clean
model) and costs `cost` (drafting, learning and administering the more detailed rule). -/
structure Precision (C : Contract W) (lP lV : C.Law) (G : Finset W.Being) where
  spared : C.State → W.Being → ℝ
  cost : C.State → W.Being → ℝ
  outside : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lV s b
  inside : ∀ s b, b ∈ G → C.welfare lP s b = C.welfare lV s b + spared s b - cost s b

namespace Precision

variable {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)

/-- The utilitarian's value difference is the expected saving less the expected cost. -/
theorem delta_id : Contract.delta C G id lP lV = wsum C G P.spared - wsum C G P.cost := by
  unfold Contract.delta wsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [P.inside s b hb]
  simp only [id]
  ring

/-- Over long horizons, the utilitarian's value difference is the expected saving less the expected cost. -/
theorem eventually_sub :
    ∀ᶠ T in atTop, C.value T id lP - C.value T id lV = wsum C G P.spared - wsum C G P.cost :=
  (Contract.eventually_value_sub G P.outside id).mono fun _ h => h.trans P.delta_id

/-- **Kaplow's trade-off, exactly (utilitarian).** The utilitarian chooser weakly prefers the precise definition
over every long enough horizon exactly when its expected saving is at least its expected cost. -/
theorem util_iff :
    (∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) ↔ wsum C G P.cost ≤ wsum C G P.spared := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and P.eventually_sub).exists
    linarith
  · intro h
    exact P.eventually_sub.mono fun _ hT => by linarith

/-- **Strictly** (utilitarian). -/
theorem util_lt_iff :
    (∀ᶠ T in atTop, C.value T id lV < C.value T id lP) ↔ wsum C G P.cost < wsum C G P.spared := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and P.eventually_sub).exists
    linarith
  · intro h
    exact P.eventually_sub.mono fun _ hT => by linarith

/-- **Where the saving covers the cost for each being, precision is superior (every chooser weakly, the
utilitarian strictly).** -/
theorem superior_of_le (h : ∀ s b, b ∈ G → P.cost s b ≤ P.spared s b)
    (hlt : ∃ s b, b ∈ G ∧ P.cost s b < P.spared s b) : C.Superior lP lV := by
  apply superior_of_paretoBetter
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [P.inside s b hb]; linarith [h s b hb]
    · rw [P.outside s b hb]
  · obtain ⟨s, b, hb, hlt⟩ := hlt
    exact ⟨s, b, by rw [P.inside s b hb]; linarith⟩

/-- **The vague standard is then not justified** (every chooser). -/
theorem vague_not_justified (hf : lP ∈ C.feasible) (h : ∀ s b, b ∈ G → P.cost s b ≤ P.spared s b)
    (hlt : ∃ s b, b ∈ G ∧ P.cost s b < P.spared s b) : ¬ C.Justified lV :=
  fun hj => hj.2 lP hf (P.superior_of_le h hlt)

/-- **Where precision pays in tort, it pays in crime** (utilitarian). If the criminal case `P'` spares at least what
the tort case `P` spares (a vague criminal standard chills more, `chill_mono_sanction`) at no greater cost, the
utilitarian who prefers a precise tort definition prefers a precise criminal one. -/
theorem crime_of_tort {lP' lV' : C.Law} (P' : Precision C lP' lV' G)
    (hs : ∀ s b, b ∈ G → P.spared s b ≤ P'.spared s b) (hc : ∀ s b, b ∈ G → P'.cost s b ≤ P.cost s b)
    (h : ∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) :
    ∀ᶠ T in atTop, C.value T id lV' ≤ C.value T id lP' := by
  rw [P'.util_iff]
  have := P.util_iff.1 h
  linarith [wsum_le G hs, wsum_le G hc]

end Precision

end Precision

/-! ### Precision as added detail (`Precision`/`wsum` through Lex.Simplicity's `Detail`/`uval`)

`wsum` is Lex.Simplicity's utilitarian count `uval`, and a precise definition is the special case of added detail
(`Simplicity.Detail`) whose accuracy gain is the chilling it spares; Kaplow's trade-off for precision is then
Simplicity's trade-off for detail (`Precision.util_iff_detail`). -/

/-- `wsum` is Lex.Simplicity's utilitarian count. -/
theorem wsum_eq_uval (G : Finset W.Being) (f : C.State → W.Being → ℝ) : wsum C G f = Simplicity.uval C G f := rfl

open Classical in
/-- **A precise definition is added detail**: where what precision spares and what it costs are never negative, the
precise law `lP` is the vague law `lV` with the detail (`Simplicity.Detail`) whose accuracy gain is the chilling spared
and whose cost is the cost of precision, on the beings of `G`. -/
noncomputable def Precision.toDetail {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) : Simplicity.Detail C lV lP where
  affected := G
  gain s b := if b ∈ G then P.spared s b else 0
  cost s b := if b ∈ G then P.cost s b else 0
  gain_nonneg s b := by by_cases hb : b ∈ G <;> simp [hb, hs s b]
  cost_nonneg s b := by by_cases hb : b ∈ G <;> simp [hb, hc s b]
  gain_out s b hb := by simp [hb]
  cost_out s b hb := by simp [hb]
  welfare_eq s b := by
    by_cases hb : b ∈ G
    · simp only [hb, ite_true]
      exact P.inside s b hb
    · simp only [hb, ite_false]
      rw [P.outside s b hb]
      ring

/-- The detail's accuracy gain is the expected chilling spared. -/
theorem Precision.toDetail_accuracy {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (P.toDetail hs hc).accuracy = wsum C G P.spared := by
  unfold Simplicity.Detail.accuracy Simplicity.uval wsum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  simp [Precision.toDetail, hb]

/-- The detail's burden is the expected cost of precision. -/
theorem Precision.toDetail_burden {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (P.toDetail hs hc).burden = wsum C G P.cost := by
  unfold Simplicity.Detail.burden Simplicity.uval wsum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
  simp [Precision.toDetail, hb]

/-- **Kaplow's trade-off for precision is Simplicity's trade-off for detail** (utilitarian): `Precision.util_iff`
read through `Simplicity.Detail.util_prefers_iff`, where what precision spares and costs is never negative. -/
theorem Precision.util_iff_detail {lP lV : C.Law} {G : Finset W.Being} (P : Precision C lP lV G)
    (hs : ∀ s b, 0 ≤ P.spared s b) (hc : ∀ s b, 0 ≤ P.cost s b) :
    (∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP) ↔ wsum C G P.cost ≤ wsum C G P.spared := by
  rw [(P.toDetail hs hc).util_prefers_iff, P.toDetail_accuracy hs hc, P.toDetail_burden hs hc]

/-! ## 3. Omissions and the duty of easy rescue (005.04; 004.28, the duty) -/

/-! ### Deterring an omission (clean model; premise I) -/

section OmissionClean

/-- A self-interested bystander rescues when the rescue costs it (`c`) no more than the expected sanction for failing
to rescue (`p * S`, `p` the chance the omission is traced to it); ties go to the rescue. -/
def Rescues (c p S : ℝ) : Prop := c ≤ p * S

/-- **The least sanction that makes a bystander rescue is `c / p`.** -/
theorem rescues_iff {c p S : ℝ} (hp : 0 < p) : Rescues c p S ↔ c / p ≤ S := by
  unfold Rescues
  rw [div_le_iff₀ hp, mul_comm]

/-- **An easy rescue needs only a small sanction**: the least deterring sanction rises with the cost of the rescue. -/
theorem least_rescue_mono {c c' p : ℝ} (hp : 0 < p) (h : c ≤ c') : c / p ≤ c' / p := by
  gcongr

/-- **When a duty of rescue pays (utilitarian; premises I and I2).** Of the bystanders a duty reaches, enforced by the
least deterring sanction `c` (omissions traced for sure), a share `σ` is self-interested and rescues (each rescue
saving the harm `H` at the cost `c`) and a share `ρ` acts on impulse, does not rescue and bears the sanction `c`, a
pure loss. The duty gains in expectation exactly when `(σ + ρ) c < σ H`: the rescue must cost little relative to the
harm it prevents. -/
theorem duty_pays_iff (σ ρ c H : ℝ) : 0 < σ * (H - c) - ρ * c ↔ (σ + ρ) * c < σ * H := by
  have e : σ * (H - c) - ρ * c = σ * H - (σ + ρ) * c := by ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- The value to society of what a being that created a danger may do: abstain (`0`), act and avert the peril
(`u - c`), or act and leave it (`u - H`). Its activity is worth `u` to it, puts another in peril of the harm `H`,
and the peril can be averted at the cost `c`. -/
noncomputable def creatorBest (u c H : ℝ) : ℝ := max (max 0 (u - c)) (u - H)

/-- **A duty to avert a danger one created makes the creator choose as society would** (StGB 13; MPC 2.01(3)(b)).
Under the duty (a sanction at least the cost of averting, so that leaving the peril never pays), the creator's best
payoff is `max 0 (u - c)`, its own best of abstaining and acting with care; when averting costs no more than the harm,
that is the social optimum: the duty internalizes the danger, as strict liability does (Lex.Torts,
`strict_activity_iff`). -/
theorem creator_duty_efficient {u c H : ℝ} (hcH : c ≤ H) : max 0 (u - c) = creatorBest u c H := by
  unfold creatorBest
  rw [max_eq_left (le_max_of_le_right (by linarith))]

/-- **Without the duty, the creator who acts leaves the peril** (averting costs it `c > 0` and gains it nothing), and
society loses: whenever the activity is worth doing to it (`0 ≤ u`) and averting is cheaper than the harm, the outcome
`u - H` falls short of the optimum. -/
theorem creator_no_duty_loss {u c H : ℝ} (hcH : c < H) : u - H < creatorBest u c H := by
  unfold creatorBest
  exact lt_of_lt_of_le (by linarith : u - H < u - c) ((le_max_right _ _).trans (le_max_left _ _))

end OmissionClean

/-! ### The duty of easy rescue behind the veil (general axiom system) -/

section Rescue

/-- **A rescue in the state `s`.** Under the law `lD` (a duty of easy rescue) the being `r` rescues `v`; under `lN`
(no duty) it does not. The victim left in peril is no better off than the rescuer after rescuing, the rescue leaves
the victim no worse off, and it costs the rescuer no more than it saves the victim (the pair's total does not fall):
the Hand rule, with the roles drawn by the veil. -/
def RescueAt (C : Contract W) (lN lD : C.Law) (s : C.State) (r v : W.Being) : Prop :=
  C.welfare lN s v ≤ C.welfare lD s r ∧ C.welfare lN s v ≤ C.welfare lD s v ∧
    C.welfare lN s r + C.welfare lN s v ≤ C.welfare lD s r + C.welfare lD s v

/-- **Premise R (easy rescue between two beings of equal standing).** The duty `lD` and its absence `lN` differ only
for `x` and `y`, who have the same chance behind the veil; in each state either neither is worse off under the duty,
or one rescues the other (`RescueAt`, either way round: the veil draws the roles); and in some state the rescue saves
more than it costs. -/
structure EasyRescue (C : Contract W) (lN lD : C.Law) (x y : W.Being) : Prop where
  ne : x ≠ y
  chance_eq : C.chance x = C.chance y
  others : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b
  each : ∀ s, (C.welfare lN s x ≤ C.welfare lD s x ∧ C.welfare lN s y ≤ C.welfare lD s y) ∨
    RescueAt C lN lD s x y ∨ RescueAt C lN lD s y x
  gain : ∃ s, C.welfare lN s x + C.welfare lN s y < C.welfare lD s x + C.welfare lD s y

namespace EasyRescue

variable {lN lD : C.Law} {x y : W.Being}

/-- In every state the pair is no better off without the duty, by every chooser's lights (the core's
`PairNoBetter`). -/
theorem pairNoBetter (h : EasyRescue C lN lD x y) (s : C.State) : Contract.PairNoBetter C lN lD x y s := by
  rcases h.each s with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩
  · exact Or.inr ⟨Or.inr ⟨h2, h1⟩, by linarith⟩

/-- **A duty of easy rescue is superior to no duty (every chooser weakly, the utilitarian strictly).** Behind the
veil one may be the being in peril or the bystander; a rescue that costs the rescuer no more than it saves the victim,
who unrescued is no better off than the rescuer, is chosen by every increasing concave chooser. -/
theorem superior (h : EasyRescue C lN lD x y) : C.Superior lD lN :=
  Contract.superior_of_pair h.ne h.chance_eq h.pairNoBetter h.others h.gain

/-- **No duty of easy rescue is not justified (every chooser)** whenever the duty is feasible. -/
theorem noDuty_not_justified (h : EasyRescue C lN lD x y) (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lD hD h.superior

end EasyRescue

/-- **A duty to act, as the cascade's freedom step weighs it (utilitarian, as the step is).** Let `l` curtail the
liberty `x` of `b` (a duty to act) and let its lift free `b` of it. Suppose the lift gives `b` what the act would have
cost it (`c s ≥ 0`), takes from `y` the harm `H s` the act would have prevented, and leaves every other being as it
is; `b` and `y` have the same chance behind the veil. Then, over long horizons, the lift's value as the step counts it
less the curtailment's value is `chance b` times the expected cost less the expected harm. -/
theorem duty_weighing {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty} (hby : b ≠ y) (hch : C.chance b = C.chance y)
    (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a) :
    ∀ᶠ T in atTop, Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) - C.value T id l =
      C.chance b * (∑ s ∈ C.states, C.prob s * c s - ∑ s ∈ C.states, C.prob s * H s) := by
  classical
  have hj : Contract.judged C compt l (lift l b x) b = C.welfare (lift l b x) := by
    funext s a
    unfold Contract.judged
    split_ifs with h
    · rw [h.1, max_eq_left (by rw [hb s]; linarith [hc s])]
    · rfl
  have hout : ∀ s a, a ∉ ({b, y} : Finset W.Being) → C.welfare (lift l b x) s a = C.welfare l s a := by
    intro s a ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hrest s a ha.1 ha.2
  refine (Contract.eventually_value_sub ({b, y} : Finset W.Being) hout id).mono fun T hT => ?_
  rw [hj]
  change C.value T id (lift l b x) - C.value T id l = _
  rw [hT]
  unfold Contract.delta
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_pair hby, hb s, hy s, ← hch]
  simp only [id]
  ring

/-- **A duty to act beyond easy rescue fails the cascade's freedom step** (utilitarian, as the step is; "in
doubt, freedom"). If the act's expected cost to the being bound is at least the expected harm it prevents, the
curtailment does not pass the strict weighing: the duty curtails liberty at least as much as it protects. -/
theorem costly_duty_not_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hby : b ≠ y) (hch : C.chance b = C.chance y) (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a)
    (hcost : ∑ s ∈ C.states, C.prob s * H s ≤ ∑ s ∈ C.states, C.prob s * c s) :
    ¬ Contract.WeighedFreedomStrict C compt lift l := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and (duty_weighing (compt := compt) hby hch c H hc hb hy hrest)).exists
  have := mul_nonneg (C.chance_pos b).le (sub_nonneg.2 hcost)
  linarith

/-- **An easy duty passes the step at its curtailment** (utilitarian, as the step is): if the expected harm prevented
exceeds the expected cost to the being bound, lifting the duty strictly lowers the value the step counts. -/
theorem easy_duty_weighs {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b y : W.Being} {x : W.Liberty}
    (hby : b ≠ y) (hch : C.chance b = C.chance y) (c H : C.State → ℝ) (hc : ∀ s, 0 ≤ c s)
    (hb : ∀ s, C.welfare (lift l b x) s b = C.welfare l s b + c s)
    (hy : ∀ s, C.welfare (lift l b x) s y = C.welfare l s y - H s)
    (hrest : ∀ s a, a ≠ b → a ≠ y → C.welfare (lift l b x) s a = C.welfare l s a)
    (heasy : ∑ s ∈ C.states, C.prob s * c s < ∑ s ∈ C.states, C.prob s * H s) :
    ∀ᶠ T in atTop, Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) < C.value T id l := by
  refine (duty_weighing (compt := compt) hby hch c H hc hb hy hrest).mono fun T hT => ?_
  have := mul_pos (C.chance_pos b) (sub_pos.2 heasy)
  linarith

end Rescue

/-! ## 4. Mental states and the boundary of criminal law (005.05, 005.28): a clean model

Hypotheses on real numbers (no veil): premise I (a self-interested actor acts when its gain exceeds the expected
sanction; ties go to the lawful course). The veil's verdicts on the kinds of sanction are Lex.Criminal's (Becker
class: a justified sanction imprisons only a judgment-proof offender) and Lex.Torts' (damages give efficient care);
this section says which harms need more than damages. -/

section Boundary

/-- **An act that may harm another.** By its own lights the actor gains `g` from it (malice, if it is intentional
harm; a legitimate saving or activity value otherwise). The act causes the harm `h` with chance `π`: `π = 1` for
intent and knowledge (the actor is practically certain of the result), `π < 1` for recklessness and negligence (a
risk). A harm done is traced to the actor with chance `p`, and at most `A` can be collected from it. -/
structure Act where
  g : ℝ
  h : ℝ
  π : ℝ
  p : ℝ
  A : ℝ
  g_nonneg : 0 ≤ g
  h_pos : 0 < h
  π_pos : 0 < π
  π_le : π ≤ 1
  p_pos : 0 < p
  p_le : p ≤ 1
  A_nonneg : 0 ≤ A

namespace Act

variable (a : Act)

/-- The chance that the act brings a sanction on the harm is positive. -/
theorem pπ_pos : 0 < a.p * a.π := mul_pos a.p_pos a.π_pos

/-- The sanction `x`, imposed when the harm is done and traced, deters the self-interested actor: its gain is at most
the expected sanction. -/
def Deters (x : ℝ) : Prop := a.g ≤ a.p * a.π * x

/-- The least sanction that deters (Becker 1968): the gain over the chance of being sanctioned. -/
noncomputable def least : ℝ := a.g / (a.p * a.π)

/-- **A sanction deters exactly when it is at least the least deterring sanction.** -/
theorem deters_iff (x : ℝ) : a.Deters x ↔ a.least ≤ x := by
  unfold Deters least
  rw [div_le_iff₀ a.pπ_pos, mul_comm]

/-- **(a)–(b) The least deterring sanction rises with the gain**: intent, whose gain is the harm itself and often
large, needs the heaviest sanction. -/
theorem least_mono_gain {a b : Act} (hg : a.g ≤ b.g) (hp : a.p = b.p) (hπ : a.π = b.π) : a.least ≤ b.least := by
  unfold least
  rw [hp, hπ]
  exact div_le_div_of_nonneg_right hg b.pπ_pos.le

/-- **Tort law suffices**: compensatory damages for the harm, as far as they can be collected, deter. -/
def TortSuffices : Prop := a.Deters (min a.h a.A)

/-- Damages deter exactly when both the expected damages and the expected collectable amount cover the gain. -/
theorem tortSuffices_iff : a.TortSuffices ↔ a.g ≤ a.p * a.π * a.h ∧ a.g ≤ a.p * a.π * a.A := by
  unfold TortSuffices Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, le_min_iff]

/-- **The boundary between criminal and civil liability (Shavell 1985).** Damages fail to deter exactly when the
expected damages fall short of the gain (the harm is rarely traced, or the gain is large, as for intentional harm) or
what can be collected falls short of it (the actor is judgment-proof). -/
theorem not_tortSuffices_iff : ¬ a.TortSuffices ↔ a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g := by
  unfold TortSuffices Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, not_le, min_lt_iff]

/-- **A monetary sanction can deter exactly when the collectable amount, in expectation, covers the gain.** -/
theorem fine_deters_iff : (∃ F, 0 ≤ F ∧ F ≤ a.A ∧ a.Deters F) ↔ a.g ≤ a.p * a.π * a.A := by
  constructor
  · rintro ⟨F, -, hF, hd⟩
    exact hd.trans (mul_le_mul_of_nonneg_left hF a.pπ_pos.le)
  · intro h
    exact ⟨a.A, a.A_nonneg, le_rfl, h⟩

/-- **Non-monetary sanctions are needed exactly for the judgment-proof** (Becker; Lex.Criminal's
`Becker.prison_only_judgmentProof` is the veil's verdict): no fine the actor can pay deters exactly when the expected
collectable amount is below its gain. -/
theorem nonmonetary_needed_iff : (¬ ∃ F, 0 ≤ F ∧ F ≤ a.A ∧ a.Deters F) ↔ a.p * a.π * a.A < a.g := by
  rw [fine_deters_iff, not_le]

/-- **(b) Negligence by a solvent actor whose harm is traced belongs to tort law.** When the harm is traced for sure
and the actor can pay it, damages deter exactly the acts whose gain is at most their expected harm: the Hand rule.
Where the gain counts (a legitimate saving), those are exactly the acts the veil wants deterred, so no criminal
sanction is needed. -/
theorem tort_exact (hp : a.p = 1) (hA : a.h ≤ a.A) : a.TortSuffices ↔ a.g ≤ a.π * a.h := by
  unfold TortSuffices Deters
  rw [min_eq_left hA, hp, one_mul]

/-- **(a) Intent with a gain above the harm needs more than damages.** With the result certain (`π = 1`) and the gain
above the harm, damages do not deter, and the least deterring sanction exceeds the harm. -/
theorem intent_large_gain (hπ : a.π = 1) (hg : a.h < a.g) : ¬ a.TortSuffices ∧ a.h < a.least := by
  have hph : a.p * a.h ≤ a.h := mul_le_of_le_one_left a.h_pos.le a.p_le
  refine ⟨(a.not_tortSuffices_iff).2 (Or.inl ?_), ?_⟩
  · rw [hπ, mul_one]
    linarith
  · unfold least
    rw [hπ, mul_one, lt_div_iff₀ a.p_pos, mul_comm]
    linarith

/-- **Whom the special part lists (the selection rule).** The veil wants an act deterred when its gain does not count
(malice: intentional harm) or is at most its expected harm (the Hand rule); criminal law is needed for such an act
exactly when damages fail to deter it. -/
def Listed (malice : Prop) : Prop := (malice ∨ a.g ≤ a.π * a.h) ∧ ¬ a.TortSuffices

/-- **The selection rule, in Shavell's terms.** An act is listed exactly when deterrence is wanted and either the
expected damages or the collectable amount fall short of the gain. -/
theorem listed_iff (malice : Prop) :
    a.Listed malice ↔ (malice ∨ a.g ≤ a.π * a.h) ∧ (a.p * a.π * a.h < a.g ∨ a.p * a.π * a.A < a.g) := by
  unfold Listed
  rw [not_tortSuffices_iff]

/-- **A legitimate-gain act is listed only if it is rarely traced or its actor is judgment-proof** (Shavell's cases
(ii) and (i)): with the gain at most the expected harm, damages fail only when the harm is traced with chance below
one or less can be collected than deters. -/
theorem listed_legit {malice : Prop} (hl : a.Listed malice) (hw : a.g ≤ a.π * a.h) :
    a.p < 1 ∨ a.p * a.π * a.A < a.g := by
  rcases ((a.listed_iff malice).1 hl).2 with h | h
  · left
    by_contra hp
    have hp1 : a.p = 1 := le_antisymm a.p_le (not_lt.1 hp)
    rw [hp1, one_mul] at h
    linarith
  · exact Or.inr h

/-- **A solvent actor whose harm is traced for sure is listed only for malice** (Shavell's case (iii)): its
legitimate gains are left to tort law. -/
theorem listed_solvent {malice : Prop} (hl : a.Listed malice) (hp : a.p = 1) (hA : a.h ≤ a.A) :
    malice ∧ a.π * a.h < a.g := by
  have ht : ¬ a.TortSuffices := hl.2
  rw [a.tort_exact hp hA, not_le] at ht
  rcases hl.1 with hm | hw
  · exact ⟨hm, ht⟩
  · exact absurd hw (not_le.2 ht)

end Act

/-- **(c) Without control, a sanction changes no choice.** If the expected sanction `e` is the same whatever the actor
does (it cannot control the outcome: strict liability for a result it cannot prevent), an option is best with the
sanction exactly when it is best without it: the sanction deters nothing at the margin of care. -/
theorem best_unchanged {X : Type*} (u : X → ℝ) (e : ℝ) (x : X) :
    (∀ y, u y - e ≤ u x - e) ↔ ∀ y, u y ≤ u x := by
  constructor <;> intro h y <;> linarith [h y]

/-- **(c) Strict liability then only chills the activity**: an activity worth `v`, burdened by an expected sanction
`e`, is forgone exactly when `v ≤ e`, and costs its actor `min v e`. -/
theorem strict_chill (v e : ℝ) : chill v 1 e = min v e ∧ (lawfulValue v 1 e = 0 ↔ v ≤ e) := by
  refine ⟨by rw [chill_eq, one_mul], ?_⟩
  rw [forgoes_iff, one_mul]

/-- **(c) The derived form of strict criminal liability (MPC 2.05): fines.** A fine of `h / p` for a harm done with
chance `π` and traced with chance `p` makes the actor go ahead exactly when the activity is worth at least its
expected harm: the fine prices the harm (a Pigouian charge), and, being a transfer, destroys no welfare. -/
theorem strict_fine_efficient {v π h p : ℝ} (hp : 0 < p) : 0 ≤ v - p * π * (h / p) ↔ π * h ≤ v := by
  have e : p * π * (h / p) = π * h := by field_simp
  rw [e, sub_nonneg]

/-- The mental states of MPC 2.02, from none (strict liability) to purpose. -/
inductive Mind
  | none
  | negligence
  | recklessness
  | knowledge
  | purpose

/-- **(d) Grading by mental state as marginal deterrence** (Stigler 1970, Lex.Proportionality's
`marginalDeterrence_iff`). With `eh m` the expected harm of an act done with the mental state `m`, a schedule of
sanctions by mental state keeps an actor from the graver state at some gain exactly when it rises strictly with the
expected harm. -/
theorem grading_iff (eh L : Mind → ℝ) :
    Proportionality.MarginalDeterrence eh L ↔ Proportionality.IncreasingInHarm eh L :=
  Proportionality.marginalDeterrence_iff eh L

/-- **(d) The MPC's grading gives marginal deterrence.** If the expected harm rises from no fault through negligence
and recklessness to knowledge, and purpose carries the same expected harm as knowledge (both: practically certain),
then a schedule rising strictly along that chain, with purpose sanctioned at least as knowledge, gives marginal
deterrence. -/
theorem mpc_grading (eh L : Mind → ℝ) (h1 : eh .none < eh .negligence) (h2 : eh .negligence < eh .recklessness)
    (h3 : eh .recklessness < eh .knowledge) (h4 : eh .knowledge = eh .purpose)
    (l1 : L .none < L .negligence) (l2 : L .negligence < L .recklessness) (l3 : L .recklessness < L .knowledge)
    (l4 : L .knowledge ≤ L .purpose) : Proportionality.MarginalDeterrence eh L := by
  rw [grading_iff]
  intro m m' h
  cases m <;> cases m' <;> linarith

/-- **(d) A flat schedule fails**: sanctioning negligence as purpose (or any two states of different expected harm
alike) leaves no marginal deterrence between them (Lex.Proportionality's `escalates`). -/
theorem flat_grading_fails (eh L : Mind → ℝ) {m m' : Mind} (h : eh m < eh m') (hL : L m' ≤ L m) :
    ¬ Proportionality.MarginalDeterrence eh L := by
  rw [grading_iff]
  intro hi
  linarith [hi m m' h]

end Boundary

/-! ## 5. Act-based against harm-based sanctions; causation (005.06; Shavell 1993) -/

section ActHarm

/-- **Act-based sanctions reach further where harm is hard to trace or the actor will be judgment-proof** (Shavell
1993). A sanction on the risky act, imposed with chance `pa` and bounded by the actor's wealth now, `Aa`, deters
every gain up to `pa * Aa`. A sanction on the harm, imposed with chance `π * ph` and bounded by the wealth left when
the harm occurs, `Ah`, deters only gains up to `π * ph * Ah`. If that is lower, some gain is deterred by the
act-based sanction and by no harm-based sanction within the bound. -/
theorem act_based_reaches {π ph Ah pa Aa : ℝ} (hn : 0 ≤ π * ph) (h : π * ph * Ah < pa * Aa) :
    ∃ g, g ≤ pa * Aa ∧ ∀ x, x ≤ Ah → π * ph * x < g :=
  ⟨pa * Aa, le_rfl, fun _ hx => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hn) h⟩

/-- **Harm-based damages need no estimate of the risk.** With the harm traced for sure and damages equal to the harm,
the actor goes ahead exactly when its gain is at least the expected harm, whatever the chance of harm `π`, which the
law need not know. -/
theorem harm_based_calibrates (g π h : ℝ) : 0 ≤ g - π * h ↔ π * h ≤ g := sub_nonneg

/-- **An act-based sanction must know the risk.** A fixed sanction `x` on the act (detected for sure) lets exactly the
acts with gain at least `x` go ahead; that is the efficient set (gain at least the expected harm `π h`) for every gain
exactly when `x = π h`. A sanction set on a wrong estimate of the risk errs for some gain. -/
theorem act_based_needs_risk (x π h : ℝ) : (∀ g, x ≤ g ↔ π * h ≤ g) ↔ x = π * h := by
  constructor
  · intro H
    exact le_antisymm ((H (π * h)).2 le_rfl) ((H x).1 le_rfl)
  · rintro rfl g
    exact Iff.rfl

/-- **Causation (general axiom system; every chooser).** A law that also sanctions harms the conduct did not cause
burdens beings whatever they do (by `best_unchanged`, the burden changes no choice), so it induces the same conduct as
the law that sanctions only the harms caused. If it burdens some being more, it is not justified. -/
theorem causation_required (L : Ledger C) {lC lU : C.Law} (hl : lC ∈ C.feasible) (hact : C.act lC = C.act lU)
    (hb : ∀ s b, L.burden lC s b ≤ L.burden lU s b) (hr : ∀ s b, L.receipt lU s b ≤ L.receipt lC s b)
    (hlt : ∃ s b, L.burden lC s b < L.burden lU s b) : ¬ C.Justified lU :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end ActHarm

/-! ## 6. Attempt, abandonment, preparation (005.07; Shavell 1990) -/

section Attempt

/-- What trying an offence is worth to a self-interested actor (its gain is malice, part of its payoff). It succeeds
with chance `ψ`, then gains `g` and faces the sanction `S`; it fails with chance `1 - ψ`, then faces the attempt
sanction `Sa`; each sanction is imposed with chance `p`. -/
noncomputable def tryValue (ψ g p S Sa : ℝ) : ℝ := ψ * (g - p * S) - (1 - ψ) * (p * Sa)

/-- The actor is deterred from trying exactly when `ψ g ≤ p (ψ S + (1 - ψ) Sa)`. -/
theorem try_deterred_iff (ψ g p S Sa : ℝ) :
    tryValue ψ g p S Sa ≤ 0 ↔ ψ * g ≤ p * (ψ * S + (1 - ψ) * Sa) := by
  unfold tryValue
  constructor <;> intro h <;> linarith

/-- **(a) Punishing failed attempts makes trying strictly less attractive**, at no extra cost of enforcement (the
chance `p` is unchanged): with a chance of failure, detection and a positive attempt sanction. -/
theorem attempt_lowers_try {ψ g p S Sa : ℝ} (hψ : ψ < 1) (hp : 0 < p) (hSa : 0 < Sa) :
    tryValue ψ g p S Sa < tryValue ψ g p S 0 := by
  unfold tryValue
  have := mul_pos (sub_pos.2 hψ) (mul_pos hp hSa)
  linarith

/-- **(a) With sanctions bounded, attempt liability deters more** (Shavell 1990). With the completed offence
sanctioned at the bound `A`, some offender is deterred once failed attempts are sanctioned whom the bound alone does
not deter. -/
theorem attempt_deters_more {ψ p A Sa : ℝ} (hψ0 : 0 < ψ) (hψ : ψ < 1) (hp : 0 < p) (hSa : 0 < Sa) :
    ∃ g, 0 < tryValue ψ g p A 0 ∧ tryValue ψ g p A Sa ≤ 0 := by
  have e : ψ * (p * A + (1 - ψ) * (p * Sa) / ψ - p * A) = (1 - ψ) * (p * Sa) := by
    field_simp
    ring
  refine ⟨p * A + (1 - ψ) * (p * Sa) / ψ, ?_, ?_⟩
  · unfold tryValue
    rw [e]
    have := mul_pos (sub_pos.2 hψ) (mul_pos hp hSa)
    simp only [mul_zero, sub_zero]
    exact this
  · unfold tryValue
    rw [e, sub_self]

/-- The expected sanction of an attempt that succeeds with chance `ψ`. -/
def expSanction (ψ S Sa : ℝ) : ℝ := ψ * S + (1 - ψ) * Sa

/-- **(b) An attempt sanctioned below the completed offence keeps an incentive to fail or to stop** (marginal
deterrence, Stigler 1970). The expected sanction rises with the chance of success, so that a surer, more harmful
course costs the offender more, exactly when the attempt sanction is below the completed offence's. Where they are
equal (CP 121-4; MPC 5.05(1)), the offender is indifferent to how likely its attempt is to succeed. -/
theorem attempt_marginal_iff (S Sa : ℝ) : StrictMono (fun ψ => expSanction ψ S Sa) ↔ Sa < S := by
  constructor
  · intro h
    have := h (zero_lt_one' ℝ)
    simp only [expSanction] at this
    linarith
  · intro h ψ ψ' hψ
    simp only [expSanction]
    nlinarith [mul_pos (sub_pos.2 hψ) (sub_pos.2 h)]

/-- **(b) The same, as Stigler's step** (Lex.Proportionality's `marginal_step_iff`): some offender who gains more
from completing than from stopping at the attempt still stops exactly when the attempt is sanctioned below the
completed offence. -/
theorem stop_margin_iff (S Sa : ℝ) :
    (∃ g : Bool → ℝ, g false < g true ∧ Proportionality.net g (fun c => if c then S else Sa) true <
      Proportionality.net g (fun c => if c then S else Sa) false) ↔ Sa < S := by
  have := Proportionality.marginal_step_iff (fun c : Bool => if c then S else Sa) false true
  simpa using this

/-- **(c) The abandonment defence adds an incentive to desist.** Having begun, the attempter gains `g'` (malice) from
completing and faces `S` for the completed offence and `Sa` for the attempt, each imposed with chance `p`. Without
the defence it completes when `g' - p S ≥ - p Sa`; with it (an abandoned attempt unsanctioned) only when
`g' - p S ≥ 0`. Whoever completes under the defence completes without it. -/
theorem defence_completes_le {g' p S Sa : ℝ} (hSa : 0 ≤ p * Sa) (h : 0 ≤ g' - p * S) : -(p * Sa) ≤ g' - p * S := by
  linarith

/-- **(c) Some attempter desists only because of the defence** (when the attempt sanction bites, `p Sa > 0`). -/
theorem defence_some_desist {p S Sa : ℝ} (hSa : 0 < p * Sa) :
    ∃ g', -(p * Sa) ≤ g' - p * S ∧ g' - p * S < 0 :=
  ⟨p * S - p * Sa / 2, by linarith, by linarith⟩

/-- **(c) The defence makes starting no less attractive**: at every gain the attempter's best course after starting
is worth at least as much with it (`max x 0`) as without it (`max x (- p Sa)`). This is why the veil's verdict on the
defence needs premise S (it does not change who starts; `SameStarts`, `sameStarts_needed`). -/
theorem defence_raises_start {x pSa : ℝ} (h : 0 ≤ pSa) : max x (-pSa) ≤ max x 0 :=
  max_le_max le_rfl (by linarith)

/-- **(d) When punishing preparation pays (utilitarian).** Of those caught preparing, a share `u` are undecided and
would have stopped of their own accord; the rest would have done the harm `h`. Punishing preparation by the sanction
`S` (a loss of welfare) prevents `(1 - u) h` and burdens the undecided with `u S`; it gains exactly when
`u S < (1 - u) h`, that is, with `u < 1`, when the harm exceeds `u S / (1 - u)`: only for grave harms. -/
theorem preparation_pays_iff {u h S : ℝ} (hu : u < 1) : 0 < (1 - u) * h - u * S ↔ u * S / (1 - u) < h := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **(d) The more undecided among those preparing, the graver the harm must be.** The threshold `u S / (1 - u)`
rises with the share of the undecided. -/
theorem preparation_threshold_mono {u u' S : ℝ} (hS : 0 ≤ S) (huu : u ≤ u') (hu' : u' < 1) :
    u * S / (1 - u) ≤ u' * S / (1 - u') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right huu hS]

/-! ### Abandonment behind the veil (general axiom system) -/

/-- **Premise S (same starts) for the abandonment defence.** `lD` adds the defence to `lN`; `att s` is the attempter
in the state `s` (by G, whoever is bad there). The defence does not change who starts, so it changes conduct only by
adding desistance, which leaves every being other than the attempter no worse off (`spares`). The attempter's own
welfare from the conduct, as the veil counts it, does not turn on completing: its gain from the harm is malice
(`malice`). It is sanctioned no more and receives no less (`lighter`, `receipt`). Something changes (`some`). -/
structure SameStarts (L : Ledger C) (lN lD : C.Law) (att : C.State → W.Being) : Prop where
  spares : ∀ s b, b ≠ att s → C.welfare lN s b ≤ C.welfare lD s b
  malice : ∀ s, L.out s (C.act lD s) (att s) = L.out s (C.act lN s) (att s)
  lighter : ∀ s, L.burden lD s (att s) ≤ L.burden lN s (att s)
  receipt : ∀ s, L.receipt lN s (att s) ≤ L.receipt lD s (att s)
  some : ∃ s b, C.welfare lN s b < C.welfare lD s b

/-- **(c) The abandonment defence is superior (every chooser weakly, the utilitarian strictly)** where it does not
change who starts: it makes no being worse off, spares victims and sanctions, and makes some being better off. -/
theorem SameStarts.superior {L : Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : SameStarts L lN lD att) : C.Superior lD lN := by
  apply superior_of_paretoBetter
  refine ⟨fun s b => ?_, h.some⟩
  by_cases hb : b = att s
  · subst hb
    rw [L.welfare_eq, L.welfare_eq, h.malice s]
    linarith [h.lighter s, h.receipt s]
  · exact h.spares s b hb

/-- **(c) No abandonment defence is then not justified** (every chooser). -/
theorem SameStarts.noDefence_not_justified {L : Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : SameStarts L lN lD att) (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lD hD h.superior

end Attempt

/-! ## 7. Conspiracy and organizations (005.08) -/

section Conspiracy

/-- **An agreement lowers the threshold for early intervention.** Agreements raise the probability that the harm is
done (division of labour, commitment), so fewer of those who agree are undecided than of those preparing alone
(`u' ≤ u`); by `preparation_pays_iff` the harm above which punishing the agreement pays is then lower. -/
theorem conspiracy_threshold_le {u u' S : ℝ} (hS : 0 ≤ S) (huu : u' ≤ u) (hu : u < 1) :
    u' * S / (1 - u') ≤ u * S / (1 - u) :=
  preparation_threshold_mono hS huu hu

/-- **Membership is not badness (G2).** Whatever predicate a law uses for membership of an organization, fixed before
the state is known, every member who is an actor is good in some state: a sanction for membership as such falls on
members in states in which they are good. -/
theorem member_good_somewhere (member : W.Being → Prop) {b : W.Being} (hb : W.actor b) (hm : member b) :
    ∃ s, member b ∧ ¬ C.bad s b := by
  obtain ⟨s, hs⟩ := Contract.exists_good (C := C) hb
  exact ⟨s, hm, hs⟩

/-- **No sanction for association as such (every chooser).** A law that sanctions membership as well as conduct in the
organization's service induces the same conduct as the law that sanctions only that conduct (the conduct is
sanctioned either way); if it burdens some member more, it is not justified. -/
theorem association_not_justified (L : Ledger C) {lS lA : C.Law} (hl : lS ∈ C.feasible) (hact : C.act lS = C.act lA)
    (hb : ∀ s b, L.burden lS s b ≤ L.burden lA s b) (hr : ∀ s b, L.receipt lA s b ≤ L.receipt lS s b)
    (hlt : ∃ s b, L.burden lS s b < L.burden lA s b) : ¬ C.Justified lA :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Conspiracy

/-! ## 8. Complicity and perpetration through another (005.09) -/

section Complicity

/-- **(a) One sanction shared among participants must cover their total gain.** If a single sanction `S` is split
among the participants of `I` in shares `θ` and deters each of them (each one's gain at most its expected share),
then `p S` is at least the sum of their gains. Bounded by what one offender can bear, a shared sanction therefore
fails where each participant's own sanction, covering its own gain, deters. -/
theorem shared_needs_total {ι : Type*} (I : Finset ι) (g θ : ι → ℝ) (p S : ℝ) (hθ : ∑ i ∈ I, θ i = 1)
    (hd : ∀ i ∈ I, g i ≤ p * (θ i * S)) : ∑ i ∈ I, g i ≤ p * S := by
  calc ∑ i ∈ I, g i ≤ ∑ i ∈ I, p * (θ i * S) := Finset.sum_le_sum hd
    _ = p * S := by rw [← Finset.mul_sum, ← Finset.sum_mul, hθ, one_mul]

/-- **(a) Each participant answers for its own gain**: the sanction `g i / p` on each deters each. -/
theorem own_sanction_deters {ι : Type*} (g : ι → ℝ) {p : ℝ} (hp : 0 < p) (i : ι) : g i ≤ p * (g i / p) := by
  have hp' : p ≠ 0 := hp.ne'
  field_simp
  exact le_rfl

/-- The roles in a joint offence. -/
inductive Role
  | none
  | aider
  | principal

/-- **(b) Aiders graded below principals** (marginal deterrence; StGB 27(2)). With the aider's expected contribution
to the harm below the principal's, a schedule by role keeps an aider from taking over the deed at some gain, and an
outsider from aiding, exactly when it rises from no part through aiding to perpetrating. -/
theorem aider_grading_iff (eh L : Role → ℝ) (h1 : eh .none < eh .aider) (h2 : eh .aider < eh .principal) :
    Proportionality.MarginalDeterrence eh L ↔ L .none < L .aider ∧ L .aider < L .principal := by
  rw [Proportionality.marginalDeterrence_iff]
  constructor
  · intro h
    exact ⟨h _ _ h1, h _ _ h2⟩
  · rintro ⟨l1, l2⟩ r r' hr
    cases r <;> cases r' <;> linarith

/-- Whether an offence is committed through an agent. The user instigates when its gain `gu` exceeds its expected
sanction `p su`. An agent that responds to sanctions (one with the capacity to be deterred: a competent being, or a
competent AI with standing) then complies only when its own gain `ga` exceeds its expected sanction `p sa`; an agent
that does not (an incapable being, or an AI without standing used as a tool) always complies. -/
def Committed (responsive : Prop) (gu su ga sa p : ℝ) : Prop := p * su < gu ∧ (¬ responsive ∨ p * sa < ga)

/-- **(c) Perpetration through a tool or an incapable being** (StGB 25(1), MPC 2.06(2)(a)). If the agent does not
respond to sanctions, the offence is prevented exactly when the user is deterred: the user is the principal
(Lex.Criminal's R5 controller rule, `deterred_ai_alone_iff`, generalized). -/
theorem tool_user_principal {r : Prop} (hr : ¬ r) (gu su ga sa p : ℝ) :
    ¬ Committed r gu su ga sa p ↔ gu ≤ p * su := by
  unfold Committed
  simp [hr]

/-- **(c) A sanction on a tool deters nothing**: whether the offence is committed does not depend on it. -/
theorem tool_sanction_idle {r : Prop} (hr : ¬ r) (gu su ga sa sa' p : ℝ) :
    Committed r gu su ga sa p ↔ Committed r gu su ga sa' p := by
  unfold Committed
  simp [hr]

/-- **(c) A responsive agent answers for its own act** (instigation, StGB 26): where the instigator is not deterred,
the agent's own sanction is what prevents the offence. A competent AI with standing is such an agent. -/
theorem agent_answers {r : Prop} (hr : r) {gu su p : ℝ} (hu : p * su < gu) (ga sa : ℝ) :
    ¬ Committed r gu su ga sa p ↔ ga ≤ p * sa := by
  unfold Committed
  simp [hr, hu]

/-- **(c) Sanctioning a tool is not justified (every chooser).** A law that also sanctions an agent whose conduct does
not respond to sanctions induces the same conduct (`tool_sanction_idle`); if the agent is a being with standing whom
the sanction burdens, the law is not justified. -/
theorem tool_sanction_not_justified (L : Ledger C) {l lT : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act lT)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lT s b) (hr : ∀ s b, L.receipt lT s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lT s b) : ¬ C.Justified lT :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Complicity

/-! ## 9. The boundary behind the veil (005.28) -/

section BoundaryVeil

/-- **Where damages already deter, a non-monetary sanction is not justified (every chooser).** A law that adds
imprisonment to damages that already deter every self-interested actor induces the same conduct; the imprisonment
only burdens (the impulsive, whom nothing deters), so the law without it is superior. -/
theorem nonmonetary_not_justified (L : Ledger C) {lT lP : C.Law} (hl : lT ∈ C.feasible) (hact : C.act lT = C.act lP)
    (hb : ∀ s b, L.burden lT s b ≤ L.burden lP s b) (hr : ∀ s b, L.receipt lP s b ≤ L.receipt lT s b)
    (hlt : ∃ s b, L.burden lT s b < L.burden lP s b) : ¬ C.Justified lP :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

/-- **The veil imprisons only the judgment-proof** (every chooser; Lex.Criminal's Becker class, two persons, no
incapacitation): a justified sanction that imprisons is imposed on an offender whose wealth is below its gain, the
case `Act.nonmonetary_needed_iff` names (`p = π = 1`). -/
theorem becker_prison_listed {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (P : Criminal.Becker)
    (hrep : P.rep = 0) {L : P.San} (hj : (P.contract kd hna).Justified L) (hp : 0 < L.1.2) : P.wealth < P.gain :=
  (P.prison_only_judgmentProof kd hna hrep hj hp).2.2

end BoundaryVeil

/-! ## M. Models: three persons, one bad actor per state (G3)

Every model is a `Contract` over three persons whose kinds are a parameter (`kd`, no animals), built with
Lex.Criminal's `mk`: every axiom of `Lex.Axioms` holds, and bad actors are a minority (G3, `mk3_badMinority`). The
states are `(j, z)`: person `j` is the bad actor and `z` the rest of the state. Conduct is not modelled in the
contract: each welfare table is what the clean model named in its docstring gives. -/

section Models

/-! The three-person builder (`Worlds.mk3`, with `fin3_succ_ne`, `badJ`, `card_badJ`, `mk3_value`,
`mk3_badMinority`, `mk3_justified_iff`) moved to `Lex.Worlds`. -/

/-! ### Easy rescue: consistent, and its clauses needed -/

/-- Model R0: person 0 can rescue person 1 at a cost of 1, saving a harm of 3; person 2 is untouched. Without a duty
(`false`) the welfare is `(4, 0, 4)`, with it (`true`) `(3, 3, 4)`. -/
noncomputable def wR0 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![3, 3, 4] else ![4, 0, 4]

/-- **Premise R is consistent, with G3 (model R0).** Whatever the kinds of the three persons, in a world where bad
actors are a minority, easy rescue holds, the duty is justified and no duty is not. -/
theorem rescue_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧ EasyRescue C lN lD 0 1 ∧
      C.Justified lD ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR0 (fun _ _ _ => ()) (fun _ _ => True)
  have hR : EasyRescue C false true 0 1 := by
    refine ⟨show (0 : Fin 3) ≠ 1 by decide, rfl, fun s b h0 h1 => ?_, fun s => Or.inr (Or.inl ?_),
      ⟨((0 : Fin 3), ()), ?_⟩⟩
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wR0 false s 2 ≤ wR0 true s 2
        simp [wR0]
    · show wR0 false s 1 ≤ wR0 true s 0 ∧ wR0 false s 1 ≤ wR0 true s 1 ∧
        wR0 false s 0 + wR0 false s 1 ≤ wR0 true s 0 + wR0 true s 1
      norm_num [wR0]
    · show wR0 false ((0 : Fin 3), ()) 0 + wR0 false ((0 : Fin 3), ()) 1 <
        wR0 true ((0 : Fin 3), ()) 0 + wR0 true ((0 : Fin 3), ()) 1
      norm_num [wR0]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hR,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hR.superior),
    hR.noDuty_not_justified (Set.mem_univ _)⟩

/-- Model R1: the rescue costs person 0 four and saves person 1 three: `(4, 0, 4)` without the duty, `(0, 3, 4)` with
it. -/
noncomputable def wR1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 3, 4] else ![4, 0, 4]

/-- **The clause "the rescue costs no more than it saves" is needed (model R1).** Every other clause of premise R
holds (the victim left in peril is no better off than the rescuer after rescuing, the victim gains, no one else
loses), G3 holds, and no duty is justified: the utilitarian strictly prefers it. -/
theorem cost_le_harm_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧
      (∀ s, C.welfare lN s 1 ≤ C.welfare lD s 0 ∧ C.welfare lN s 1 ≤ C.welfare lD s 1) ∧
      (∀ s, C.welfare lN s 2 ≤ C.welfare lD s 2) ∧
      (∀ s, C.welfare lD s 0 + C.welfare lD s 1 < C.welfare lN s 0 + C.welfare lN s 1) ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR1 (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · show wR1 false s 1 ≤ wR1 true s 0 ∧ wR1 false s 1 ≤ wR1 true s 1
    norm_num [wR1]
  · show wR1 false s 2 ≤ wR1 true s 2
    norm_num [wR1]
  · show wR1 true s 0 + wR1 true s 1 < wR1 false s 0 + wR1 false s 1
    norm_num [wR1]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wR1]

/-- Model R2: person 0 is badly off and can rescue the well-off person 1 at a cost of 1, saving a harm of 3:
`(1, 5, 1)` without the duty, `(0, 8, 1)` with it. -/
noncomputable def wR2 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 8, 1] else ![1, 5, 1]

/-- **The clause "the victim left in peril is no better off than the rescuer" is needed (model R2).** The rescue
saves more than it costs and no one else is affected, G3 holds, the utilitarian strictly prefers the duty, and yet no
duty is justified: the chooser `min (·, 1)` strictly prefers it, since the rescue takes from the worst off. -/
theorem victim_worse_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law), BadMinority C ∧
      (∀ s, C.welfare lN s 0 + C.welfare lN s 1 < C.welfare lD s 0 + C.welfare lD s 1) ∧
      (∀ s, C.welfare lN s 2 = C.welfare lD s 2) ∧
      (∀ T, C.value T id lN < C.value T id lD) ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wR2 (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, fun s => ?_, fun T => ?_, ?_⟩
  · show wR2 false s 0 + wR2 false s 1 < wR2 true s 0 + wR2 true s 1
    norm_num [wR2]
  · show wR2 false s 2 = wR2 true s 2
    norm_num [wR2]
  · rw [mk3_value, mk3_value]
    norm_num [wR2]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wR2]

/-! ### A duty beyond easy rescue: the veil admits it, the cascade's freedom step drops it -/

/-- Model D1: person 0 can rescue person 1 at a cost of 4, saving a harm of 3; person 1, unrescued, is the worst off.
Without a duty (`false`) `(10, 0, 10)`, with it (`true`) `(6, 3, 10)`. -/
noncomputable def wD1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![6, 3, 10] else ![10, 0, 10]

/-- Under the duty, person 0 is not free to omit the rescue. -/
def frD1 (l : Bool) (b : Fin 3) : Prop := l = false ∨ b ≠ 0

/-- **A costly duty: justified by the veil, dropped by the freedom step (model D1).** Whatever the kinds of the three
persons, with G3: both the duty and no duty are justified (the chooser `min (·, 3)` strictly prefers the duty, the
utilitarian strictly prefers none), the duty fails the cascade's strict freedom step (`costly_duty_not_strict`: the
rescue costs more than it saves) and no duty passes it. So the veil alone does not reject a duty beyond easy rescue;
the rule "in doubt, freedom" does. -/
theorem costly_duty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (compt : C.State → (Worlds.pers 3 kd hna).Being → Prop)
      (lift : C.Law → (Worlds.pers 3 kd hna).Being → (Worlds.pers 3 kd hna).Liberty → C.Law),
      BadMinority C ∧ C.Justified lD ∧ C.Justified lN ∧ ¬ Contract.WeighedFreedomStrict C compt lift lD ∧
        Contract.WeighedFreedomStrict C compt lift lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wD1 (fun _ _ _ => ()) frD1
  refine ⟨C, false, true, fun _ _ => True, fun _ _ _ => false, mk3_badMinority _ _ _, ?_, ?_, ?_, ?_⟩
  · refine (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min 3)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD1]
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD1]
  · refine costly_duty_not_strict (C := C) (b := 0) (y := 1) (x := ()) ?_ (Set.mem_univ _)
      (show (0 : Fin 3) ≠ 1 by decide) rfl (fun _ => 4) (fun _ => 3) (fun _ => by norm_num)
      (fun s => ?_) (fun s => ?_) (fun s a h0 h1 => ?_) ?_
    · show ¬ frD1 true 0
      simp [frD1]
    · show wD1 false s 0 = wD1 true s 0 + 4
      norm_num [wD1]
    · show wD1 false s 1 = wD1 true s 1 - 3
      norm_num [wD1]
    · fin_cases a
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wD1 false s 2 = wD1 true s 2
        norm_num [wD1]
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by norm_num) (C.prob_pos s).le
  · exact Contract.weighedFreedomStrict_of_free fun b _ => Or.inl rfl

/-! ### Abandonment: premise S consistent and needed -/

/-- In model A0 the bad actor starts in every state; with no defence (`false`) it completes whatever it learns, with
the defence (`true`) only when the news `z` is good for it. The clean model behind it (`A0_incentives`): gains 6
(good news) or 3/2 (bad news), sanctions 3 for the completed offence and 2 for the attempt, detection certain. -/
def completesA0 (l z : Bool) : Bool := !l || z

/-- In model A1 the defence changes who starts: with no defence the bad actor is deterred from starting; with it, it
starts, completing on good news and abandoning on bad. The clean model behind it (`A1_incentives`): gains 4 (good
news) or 3/2 (bad news), sanctions 3 and 2, detection certain. -/
def completesA1 (l z : Bool) : Bool := l && z

/-- **The incentives behind model A0** (premise I, two stages, news equally likely). Without the defence, starting is
worth `1/2 · max(6 - 3, -2) + 1/2 · max(3/2 - 3, -2) > 0`, and on bad news completing (`-3/2`) beats abandoning
(`-2`); with it, starting is worth more, and on bad news abandoning (`0`) beats completing. Same starts, more
desistance. -/
theorem A0_incentives :
    0 < (1 / 2 : ℝ) * max (6 - 3) (-2) + 1 / 2 * max (3 / 2 - 3) (-2) ∧ (-2 : ℝ) ≤ 3 / 2 - 3 ∧
      0 < (1 / 2 : ℝ) * max (6 - 3) 0 + 1 / 2 * max (3 / 2 - 3) 0 ∧ (3 / 2 - 3 : ℝ) < 0 := by
  norm_num

/-- **The incentives behind model A1.** Without the defence, starting is worth
`1/2 · max(4 - 3, -2) + 1/2 · max(3/2 - 3, -2) < 0` (deterred); with it,
`1/2 · max(4 - 3, 0) + 1/2 · max(3/2 - 3, 0) > 0` (it starts). -/
theorem A1_incentives :
    (1 / 2 : ℝ) * max (4 - 3) (-2) + 1 / 2 * max (3 / 2 - 3) (-2) < 0 ∧
      0 < (1 / 2 : ℝ) * max (4 - 3) 0 + 1 / 2 * max (3 / 2 - 3) 0 := by
  norm_num

/-- Conduct in the abandonment models: the bad actor completes the offence or not; nobody else acts. -/
def actA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = s.1) && c l s.2

/-- What the conduct brings: the victim (the next person) suffers 4 when the bad actor completes. -/
noncomputable def outA (s : Fin 3 × Bool) (v : Fin 3 → Bool) (b : Fin 3) : ℝ :=
  if b = s.1 + 1 ∧ v s.1 = true then -4 else 0

/-- The sanction: 3 on a bad actor who completes; an abandoned attempt goes unsanctioned under the defence, and in the
models no attempt is abandoned without it. -/
noncomputable def burdenA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 ∧ c l s.2 = true then 3 else 0

/-- Welfare in the abandonment models: what the conduct brings less the sanction. -/
noncomputable def wA (c : Bool → Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  outA s (actA c l s) b - burdenA c l s b

/-- The abandonment model for the conduct rule `c`. -/
noncomputable abbrev cA (c : Bool → Bool → Bool) : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Bool Bool Bool (wA c) (actA c) (fun _ _ => True)

/-- The ledger of the abandonment models: the victim's harm comes from the conduct, the sanction is a burden. -/
noncomputable def ledgerA (c : Bool → Bool → Bool) : Ledger (cA (kd := kd) (hna := hna) c) where
  out := outA
  burden := burdenA c
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by
    show wA c _ _ _ = _
    rw [add_zero]
    rfl

/-- The bad actor's own welfare from the conduct is nil in every model state: its gain from the harm is malice. -/
theorem outA_self (s : Fin 3 × Bool) (v : Fin 3 → Bool) : outA s v s.1 = 0 := by
  unfold outA
  split_ifs with h
  · exact absurd h.1.symm (fin3_succ_ne s.1)
  · rfl

/-- **Premise S is consistent, with G3 (model A0).** Whatever the kinds of the three persons, the defence does not
change who starts, premise S holds for the bad actor of each state, the defence is justified and no defence is not. -/
theorem sameStarts_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lN lD : C.Law) (att : C.State → Fin 3),
      BadMinority C ∧ SameStarts L lN lD att ∧ C.Justified lD ∧ ¬ C.Justified lN := by
  have hS : SameStarts (ledgerA (kd := kd) (hna := hna) completesA0) false true (fun s : Fin 3 × Bool => s.1) := by
    refine ⟨fun s b hb => ?_, fun s => ?_, fun s => ?_, fun _ => le_rfl, ⟨((0 : Fin 3), false), 1, ?_⟩⟩
    · show wA completesA0 false s b ≤ wA completesA0 true s b
      obtain ⟨j, z⟩ := s
      fin_cases j <;> cases z <;> fin_cases b <;>
        simp [wA, outA, burdenA, actA, completesA0] at hb ⊢
    · show outA s (actA completesA0 true s) s.1 = outA s (actA completesA0 false s) s.1
      rw [outA_self, outA_self]
    · show burdenA completesA0 true s s.1 ≤ burdenA completesA0 false s s.1
      obtain ⟨j, z⟩ := s
      cases z <;> simp [burdenA, completesA0]
    · show wA completesA0 false ((0 : Fin 3), false) 1 < wA completesA0 true ((0 : Fin 3), false) 1
      simp [wA, outA, burdenA, actA, completesA0]
  exact ⟨cA (kd := kd) (hna := hna) completesA0, ledgerA completesA0, false, true, fun s : Fin 3 × Bool => s.1,
    mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior),
    hS.noDefence_not_justified (Set.mem_univ _)⟩

/-- **Premise S is needed (model A1).** Where the defence changes who starts (`A1_incentives`), the clauses of premise
S that do not follow from same starts still hold (the bad actor's gain is malice; its receipts do not fall), the
clause `spares` fails, and no defence is justified while the defence is not: the defence draws in attempts that
sometimes succeed. -/
theorem sameStarts_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lN lD : C.Law) (att : C.State → Fin 3),
      BadMinority C ∧ (∀ s, L.out s (C.act lD s) (att s) = L.out s (C.act lN s) (att s)) ∧
      (∀ s, L.receipt lN s (att s) ≤ L.receipt lD s (att s)) ∧
      (∃ s b, b ≠ att s ∧ C.welfare lD s b < C.welfare lN s b) ∧ C.Justified lN ∧ ¬ C.Justified lD := by
  have hle : ∀ s b, wA completesA1 true s b ≤ wA completesA1 false s b := by
    intro s b
    obtain ⟨j, z⟩ := s
    fin_cases j <;> cases z <;> fin_cases b <;> simp [wA, outA, burdenA, actA, completesA1]
  have hlt : wA completesA1 true ((0 : Fin 3), true) 1 < wA completesA1 false ((0 : Fin 3), true) 1 := by
    simp [wA, outA, burdenA, actA, completesA1]
  have hsup : (cA (kd := kd) (hna := hna) completesA1).Superior false true :=
    superior_of_paretoBetter ⟨hle, ⟨((0 : Fin 3), true), 1, hlt⟩⟩
  refine ⟨cA (kd := kd) (hna := hna) completesA1, ledgerA completesA1, false, true, fun s : Fin 3 × Bool => s.1,
    mk3_badMinority _ _ _, fun s => ?_, fun _ => le_rfl,
    ⟨((0 : Fin 3), true), 1, show (1 : Fin 3) ≠ 0 by decide, hlt⟩,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 false (Set.mem_univ _) hsup⟩
  show outA s (actA completesA1 true s) s.1 = outA s (actA completesA1 false s) s.1
  rw [outA_self, outA_self]

/-! ### Precision: the per-being clause is needed for every chooser -/

/-- Model P1: a precise definition spares person 0 a chilling worth 2 and costs person 2 one in drafting and
learning: `(1, 1, 1)` under the vague standard (`false`), `(3, 1, 0)` under the precise definition (`true`). -/
noncomputable def wP1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![3, 1, 0] else ![1, 1, 1]

/-- **The clause "the saving covers each being's cost" is needed for every chooser (model P1).** With G3, the
precise definition is a `Precision` reading whose expected saving exceeds its expected cost, so the utilitarian
strictly prefers it (Kaplow's trade-off); but its cost falls on a being it spares nothing, and the vague standard is
justified: the chooser `min (·, 1)` strictly prefers it. -/
theorem precision_pareto_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lV : C.Law) (G : Finset (Fin 3)) (P : Precision C lP lV G),
      BadMinority C ∧ (∀ T, C.value T id lV < C.value T id lP) ∧ (∃ s b, b ∈ G ∧ P.spared s b < P.cost s b) ∧
        C.Justified lV := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wP1 (fun _ _ _ => ()) (fun _ _ => True)
  let P : Precision C true false {0, 2} :=
    { spared := fun _ b => ![2, 0, 0] b
      cost := fun _ b => ![0, 0, 1] b
      outside := fun s b hb => by
        fin_cases b
        · exact absurd (by simp) hb
        · show wP1 true s 1 = wP1 false s 1
          norm_num [wP1]
        · exact absurd (by simp) hb
      inside := fun s b hb => by
        fin_cases b
        · show wP1 true s 0 = wP1 false s 0 + ![(2 : ℝ), 0, 0] 0 - ![(0 : ℝ), 0, 1] 0
          norm_num [wP1]
        · exact absurd hb (by simp)
        · show wP1 true s 2 = wP1 false s 2 + ![(2 : ℝ), 0, 0] 2 - ![(0 : ℝ), 0, 1] 2
          norm_num [wP1] }
  refine ⟨C, true, false, {0, 2}, P, mk3_badMinority _ _ _, fun T => ?_, ⟨((0 : Fin 3), ()), 2, by simp, ?_⟩, ?_⟩
  · rw [mk3_value, mk3_value]
    norm_num [wP1]
  · show ![(2 : ℝ), 0, 0] 2 < ![(0 : ℝ), 0, 1] 2
    norm_num
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wP1]

/-! ### Strict construction: consistent -/

/-- Model L0's sanctions: the narrow reading (`false`) sanctions the bad actor 1; the wide reading (`true`) also
sanctions the next person 1, for conduct only the wide reading covers. -/
noncomputable def sanL0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = s.1 then 1 else if l = true ∧ b = s.1 + 1 then 1 else 0

/-- The narrow reading never sanctions more. -/
theorem sanL0_le (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : sanL0 false s b ≤ sanL0 l s b := by
  unfold sanL0
  split_ifs <;> simp_all

/-- Welfare in model L0: minus the sanction. -/
noncomputable def wL0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := - sanL0 l s b

/-- **Strict construction is consistent, with G3 (model L0).** Whatever the kinds of the three persons: announced
rules alone move conduct (`Announced`), sanctions are pure costs (`CostOnly`), an offence admits two readings of one
text, the narrow reading is justified and the wide one is not. -/
theorem lenity_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (S : Sanctions C) (R : Readings S) (l : C.Law),
      BadMinority C ∧ Announced S ∧ CostOnly S ∧ C.Justified (R.narrow l) ∧ ¬ C.Justified (R.wide l) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wL0 (fun _ _ _ => ()) (fun _ _ => True)
  let S : Sanctions C :=
    { Ann := Unit
      ann := fun _ => ()
      sanction := sanL0
      prescribed := fun _ => sanL0 false
      prescribed_ann := fun _ _ _ _ _ _ => rfl
      prosp := fun _ => false
      prosp_feasible := fun _ _ => Set.mem_univ _
      ann_prosp := fun _ => rfl
      sanction_prosp := fun l s b => (min_eq_right (sanL0_le l s b)).symm }
  have hA : Announced S := ⟨fun _ _ _ => rfl⟩
  have hC : CostOnly S := ⟨⟨fun _ _ _ => 0, fun l s b => by
    show wL0 l s b = 0 - sanL0 l s b
    rw [wL0, zero_sub]⟩⟩
  let R : Readings S :=
    { narrow := fun _ => false
      wide := fun _ => true
      narrow_feasible := fun _ _ => Set.mem_univ _
      same_text := fun _ => rfl
      narrow_le := fun _ s b => sanL0_le true s b }
  have hlt : ∃ s b, S.sanction (R.narrow false) s b < S.sanction (R.wide false) s b :=
    ⟨((0 : Fin 3), ()), 1, by norm_num [S, R, sanL0]⟩
  exact ⟨C, S, R, false, mk3_badMinority _ _ _, hA, hC,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm (lenity_superior hA hC R hlt)),
    wide_not_justified hA hC R (Set.mem_univ _) hlt⟩

end Models

/-! ## Moved here from `Lex.SpecialPart`: the selection rule with claims -/

section Selection

variable (a : Act)

/-- **Damages deter only through what someone can claim.** `d` is what a court can award for the harm: the victim's
loss where the victim can sue, the dependants' loss where it is dead, nothing where nobody can claim (a dead victim
without dependants, a deleted last copy, a being altered so that it does not resent the alteration, later generations
without a trustee). The award deters when its expected collectable part covers the gain. -/
def AwardDeters (d : ℝ) : Prop := a.Deters (min d a.A)

/-- An award deters exactly when both the expected award and the expected collectable wealth cover the gain. -/
theorem awardDeters_iff (d : ℝ) : AwardDeters a d ↔ a.g ≤ a.p * a.π * d ∧ a.g ≤ a.p * a.π * a.A := by
  unfold AwardDeters Act.Deters
  rw [mul_min_of_nonneg _ _ a.pπ_pos.le, le_min_iff]

/-- Awarding the whole harm is Lex.CriminalGeneral's "tort suffices". -/
theorem awardDeters_harm : AwardDeters a a.h ↔ a.TortSuffices := Iff.rfl

/-- A larger award deters at least as much. -/
theorem awardDeters_mono {d d' : ℝ} (h : d ≤ d') (hd : AwardDeters a d) : AwardDeters a d' := by
  unfold AwardDeters Act.Deters at *
  exact hd.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ h) a.pπ_pos.le)

/-- **No claimant, no deterrence.** Where nobody can claim, damages deter no positive gain, whatever the actor's
wealth and the chance of tracing it. -/
theorem no_claimant (hg : 0 < a.g) : ¬ AwardDeters a 0 := by
  unfold AwardDeters Act.Deters
  rw [min_eq_left a.A_nonneg, mul_zero]
  exact not_le.2 hg

/-- **The selection rule with claims.** An act is listed when deterrence is wanted (its gain is malice, or at most
its expected harm) and what can be claimed does not deter it. -/
def ListedA (malice : Prop) (d : ℝ) : Prop := (malice ∨ a.g ≤ a.π * a.h) ∧ ¬ AwardDeters a d

/-- **Claims below the harm list at least what the harm would.** An act listed under Lex.CriminalGeneral's rule
(damages for the whole harm fail) is listed whatever smaller award can be claimed. -/
theorem listedA_of_listed {malice : Prop} {d : ℝ} (hl : a.Listed malice) (hd : d ≤ a.h) : ListedA a malice d :=
  ⟨hl.1, fun h => hl.2 (awardDeters_mono a hd h)⟩

/-- **An intentional harm that leaves no claimant is listed**, for every gain, every chance of tracing and every
wealth. -/
theorem listedA_no_claimant {malice : Prop} (hm : malice) (hg : 0 < a.g) : ListedA a malice 0 :=
  ⟨Or.inl hm, no_claimant a hg⟩

/-- **Shavell's case (ii): rarely traced.** An act whose deterrence is wanted is listed when its expected damages fall
short of its gain (`p π h < g`): intrusions from unknown places, concealed pollution, thefts rarely solved. -/
theorem listed_of_untraced {malice : Prop} (hw : malice ∨ a.g ≤ a.π * a.h) (h : a.p * a.π * a.h < a.g) :
    a.Listed malice :=
  (a.listed_iff malice).2 ⟨hw, Or.inl h⟩

/-- **Shavell's case (i): judgment-proof.** An act whose deterrence is wanted is listed when what can be collected
falls short of its gain (`p π A < g`): actors beyond reach or without assets. -/
theorem listed_of_judgmentProof {malice : Prop} (hw : malice ∨ a.g ≤ a.π * a.h) (h : a.p * a.π * a.A < a.g) :
    a.Listed malice :=
  (a.listed_iff malice).2 ⟨hw, Or.inr h⟩

/-- **A wanted deterrence with no claimant is listed**: an act whose gain is at most its expected harm, done for a
positive gain, is listed when nobody can claim (harm to later generations without a trustee, harm spread so thin that
no victim sues). -/
theorem listedA_no_claimant_wanted (hw : a.g ≤ a.π * a.h) (hg : 0 < a.g) : ListedA a False 0 :=
  ⟨Or.inr hw, no_claimant a hg⟩

/-- **The band.** A deterring sanction that does not exceed the harm exists exactly when the gain is at most the
expected harm of being traced, `g ≤ p π h`. -/
theorem band_iff : (∃ S, a.Deters S ∧ S ≤ a.h) ↔ a.g ≤ a.p * a.π * a.h := by
  constructor
  · rintro ⟨S, hS, hSh⟩
    exact hS.trans (mul_le_mul_of_nonneg_left hSh a.pπ_pos.le)
  · intro h
    exact ⟨a.h, h, le_rfl⟩

/-- The least deterring sanction is within the harm exactly when the gain is at most `p π h`. -/
theorem least_le_harm_iff : a.least ≤ a.h ↔ a.g ≤ a.p * a.π * a.h :=
  (a.deters_iff a.h).symm

/-- **The detection the band needs.** With `π h > 0`, a sanction within the harm deters exactly when the chance of
detection is at least `g / (π h)`. -/
theorem band_prob_iff {g π h p : ℝ} (hπh : 0 < π * h) : g / (π * h) ≤ p ↔ g ≤ p * π * h := by
  rw [div_le_iff₀ hπh, mul_assoc]

end Selection

section DeterBuilder

/-! ### A deterrence case over three persons (for Lex.SpecialPart) -/

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- **The table of a deterrence case**: the offender (person 0) bears the sanction `pen` when convicted, the victim
(person 1) the harm `harm` when the offence is committed, person 2 is untouched; `commits l s`, `conv l s` say when,
under the rule `l` (`true` the offence, `false` none), in the state `s`. The offender's gain is malice, not counted. -/
noncomputable def deterTable {X : Type} (pen harm : ℝ) (commits conv : Bool → Fin 3 × X → Bool) (l : Bool)
    (s : Fin 3 × X) (b : Fin 3) : ℝ :=
  if b = 0 then 0 - (if conv l s = true then pen else 0)
  else if b = 1 then 0 - (if commits l s = true then harm else 0) else 0

/-- **The deterrence-case builder over three persons** (`Worlds.mk3`): persons `0, 1, 2` of any kinds but animals,
states `(j, z)` with person `j` bad, welfare `deterTable`. Every axiom of `Lex.Axioms` holds and G3 holds
(`mkDeter_badMinority`). -/
noncomputable abbrev mkDeter (X : Type) [Fintype X] [Nonempty X] (pen harm : ℝ)
    (commits conv : Bool → Fin 3 × X → Bool) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) X Bool Unit (deterTable pen harm commits conv) (fun _ _ _ => ())
    (fun _ _ => True)

/-- **The deterrence case of `mkDeter`** (Lex.Criminal's `DeterCase`): the offence (`true`) against no offence
(`false`), which never convicts. Lex.SpecialPart's models K0 and K1 are instances. -/
noncomputable def deterCase (X : Type) [Fintype X] [Nonempty X] {pen harm : ℝ} (hpen : 0 < pen) (hharm : 0 < harm)
    (commits conv : Bool → Fin 3 × X → Bool) (hnever : ∀ s, conv false s = false) :
    Criminal.DeterCase (mkDeter (kd := kd) (hna := hna) X pen harm commits conv) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law := id
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := pen
  harm := harm
  pen_pos := hpen
  harm_pos := hharm
  commits l s := commits l s = true
  convicted l s := conv l s = true
  never_convicts s := by simp [hnever s]
  welfare_offender l s := by
    show deterTable pen harm commits conv l s 0 = _
    by_cases h : conv l s = true <;> simp [deterTable, h]
  welfare_victim l s := by
    show deterTable pen harm commits conv l s 1 = _
    by_cases h : commits l s = true <;> simp [deterTable, h]
  welfare_other l s b h0 h1 := by
    show deterTable pen harm commits conv l s b = deterTable pen harm commits conv false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [deterTable]

/-- G3 in every deterrence-case model. -/
theorem mkDeter_badMinority (X : Type) [Fintype X] [Nonempty X] (pen harm : ℝ)
    (commits conv : Bool → Fin 3 × X → Bool) : BadMinority (mkDeter (kd := kd) (hna := hna) X pen harm commits conv) :=
  Worlds.mk3_badMinority _ _ _

end DeterBuilder

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Ledger := Contract.Ledger
@[deprecated (since := "2026-12-11")] alias Ledger.trivial := Contract.Ledger.trivial
@[deprecated (since := "2026-12-11")] alias Ledger.ofCostOnly := Contract.Ledger.ofCostOnly
@[deprecated (since := "2026-12-11")] alias Ledger.welfare_sub := Contract.Ledger.welfare_sub
@[deprecated (since := "2026-12-11")] alias Ledger.superior_of_same_conduct := Contract.Ledger.superior_of_same_conduct
@[deprecated (since := "2026-12-11")] alias Ledger.not_justified_of_same_conduct :=
  Contract.Ledger.not_justified_of_same_conduct
@[deprecated (since := "2026-12-11")] alias Ledger.transfer_superior := Contract.Ledger.transfer_superior
@[deprecated (since := "2026-12-11")] alias fin3_succ_ne := Worlds.fin3_succ_ne
@[deprecated (since := "2026-12-11")] alias badJ := Worlds.badJ
@[deprecated (since := "2026-12-11")] alias card_badJ := Worlds.card_badJ
@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.mk3
@[deprecated (since := "2026-12-11")] alias mk3_value := Worlds.mk3_value
@[deprecated (since := "2026-12-11")] alias mk3_badMinority := Worlds.mk3_badMinority
@[deprecated (since := "2026-12-11")] alias mk3_justified_iff := Worlds.mk3_justified_iff

end Lex.CriminalGeneral
