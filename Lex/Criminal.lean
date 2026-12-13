/-
Lex.Criminal: the criminal-law chapter, derived from the veil. Imports Lex.DueProcess and Lex.Worlds.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once). Every model is a `Contract` over
a world of persons whose kinds are a parameter (`pers`): each theorem about a model holds whether a person is an
individual, an AI or a merged being, so kind is never the ground of a result.

WHAT IS DERIVED

(a) Deterrence and the standard of proof (closing Lex.DueProcess's gap: its trial model left deterrence out, and
there "never convict" was justified, model M3).
- General axiom system, premise `DeterCase` (a crime whose commission depends on the rule: premise I; the offender's
  gain is malice and does not count). `DeterCase.superior`, `DeterCase.never_not_justified` (every chooser): if a rule
  creates no crime (`Deters`), the harm is the more severe loss (`HarmSevere`; with equal starting points, the
  sanction does not exceed the harm), and deterrence is worth its cost (`Pays`: expected sanctions on the guilty it
  fails to deter and on the innocent it convicts, weighted by the chance of being the offender, below the expected
  harm prevented, weighted by the chance of being the victim), the rule is superior to never convicting, and never
  convicting is not justified. The core's `Contract.act_ne_of_lt` (formerly `not_act_of_payoff_lt` here): I1 at
  work, for every kind of actor.
- The class of deterrence models `DM` (person 0 may offend against person 1; a bad actor is self-interested with
  chance σ, impulsive with chance ρ; the court sees whether the crime was committed): never convicting is rejected and
  convicting on the evidence of the crime is justified, the utilitarian's strict optimum (`DM.superior_true`,
  `DM.true_justified`); rules that convict on innocent conduct deter nothing (`DM.not_deters_univ`,
  `DM.not_deters_false`, `DM.value_lt_of_false_mem`).
- The threshold, in a first-order model (the case mix held fixed at the margin; Png 1986, Kaplow 2011), stated on
  DueProcess's `Trial`: a rule's deterrence margin is P(convict | guilty) − P(convict | innocent) (`margin`), worth `δ ≥ 0`
  per unit to the chooser. Every chooser with positive costs: the best rule is a posterior threshold at
  `tD = c₁'/(c₁' + c₂')`, both error costs raised by deterrence (`thrD_best`, `netD_eq`, `netD_pos_iff`); with the
  prior below the chooser's threshold `tOf φ` (for the utilitarian, t*), deterrence lowers it strictly toward the
  prior and never to it (`tD_between`, `tD_lt`, `lt_tD`); no conviction the trial alone justified is lost
  (`thr_subset_thrD`); conviction still needs incriminating evidence (`thrD_incriminating`); with enough deterrence
  every incriminating piece of evidence convicts (`mem_thrD_of_large`). When the prior is above the threshold,
  deterrence raises it toward the prior (`tD_gt`).

(b) The harm principle. `SelfRegarding` (freeing the conduct leaves every other being, in every state, at least as
well off) and `OfUse` (it is of some use to its holder).
- Every chooser, competence the only premise: criminalizing self-regarding conduct of a being with capacity breaks
  the restated P7 (`criminalizing_not_exAnteFreedom`; Lex.Freedom's `not_exAnteFreedom_of_selfRegarding`, restated).
- Utilitarian, as the test is: it fails the ex ante weighing (`criminalizing_not_weighed`), hence its strict form, the
  cascade's freedom step ("in doubt, freedom": a curtailment stands only if the protection of others
  strictly exceeds the freedom's value; `criminalizing_not_weighedStrict`), so the freedom step drops it whatever
  earlier steps left (`criminalizing_not_kept` for the weak filter, `criminalizing_not_kept_strict` for the strict one,
  for any set). The core's cascade (step 1, protection from suffering, then the strict freedom step) admits no such law
  when some law left by step 1 passes the strict weighing (`criminalizing_not_in_cascade`), in particular when some
  justified law that protects ex ante does, or, if no justified law protects ex ante, some justified law does
  (`criminalizing_not_in_cascade_of_justified`).
- Disapproval is not harm: conduct whose only cost to other beings is their disapproval of it
  (the core's `Disapproval`) is self-regarding (`selfRegarding_of_disapproval`), so every result of (b) applies to it.
- Every chooser, under sovereignty for the liberty (the being is never worse off for having it): the veil itself
  rejects it (`criminalizing_not_justified`).

(c) Kinds of sanction (Becker 1968). The class `Becker` (a fine at most the offender's wealth, paid to the victim;
imprisonment, a pure loss of welfare; self-interested and impulsive bad actors; incapacitation `rep`).
- Every chooser, with no incapacitation (`rep = 0`): no imprisonment while the offender could pay a larger fine
  (`not_justified_of_fine_room`); none beyond what deters (`not_justified_of_excess`); none that does not deter
  (`not_justified_of_useless`). Hence a justified sanction imprisons only a judgment-proof offender, fining all it can
  pay and imprisoning for exactly the rest of its gain (`prison_only_judgmentProof`); a solvent offender is never
  imprisoned (`no_prison_of_solvent`).
- Premise D (`DeterrencePays`), wealth at most the gain: the sanction "whole wealth as fine, imprisonment for the
  rest" is justified, the only justified deterring sanction (every chooser), and the utilitarian's strict optimum
  (`veil_chooses`).
- Restitution: among deterring fines, every chooser weakly prefers a larger fine paid to the victim, up to half the
  harm (`prefers_larger_fine`, from the core's `Contract.spread_le`); so when the offender can pay more, the least
  fine that deters is not justified (`least_fine_not_justified`). Lex.Proportionality's "no sanction beyond the least
  that deters" holds for sanctions that destroy welfare, not for fines paid to victims.
- Kind is never the ground: every sanction is worth the same and is justified or not whatever the kinds of the persons
  (`value_kind_free`, `justified_kind_free`), so all of (c) holds for an AI offender.

(d) AIs and lineages.
- General axiom system: a copy's weight is its lineage's standing over its number of copies
  (`chance_eq_standing_div`); deleting one of k equally well-off copies costs the veil 1/k of the lineage's
  standing-weighted welfare (`copy_share`); a loss to one copy weighs no more than the same loss to a lineage of one
  of equal standing, strictly less with other copies (`copy_weight_le`, `copy_weight_lt`).
- A self-interested AI is deterred as any actor (I1, `Contract.act_ne_of_lt`); the least sanction that deters is its
  gain in its own payoff, and the Becker results apply to it unchanged (`Becker.justified_kind_free`,
  `Becker.ai_least`): transfers first, welfare-destroying sanctions (suspension, restriction of capabilities, deletion
  of a copy: the models' "imprisonment") only for the part it cannot pay or for incapacitation.
- The controller (clean model `Deterred`): a sanction the controller does not bear deters nothing
  (`deterred_ai_alone_iff`, `not_deterred_ai_alone`); `controller_insured_iff` restates Lex.Torts' result (strict
  liability of the controller with rated mandatory insurance makes its payoff the social welfare).

(e) Entity liability.
- General axiom system (W2): entities hold no position, so an entity sanction counts only through beings' welfare,
  and every entity has beings behind it (`entity_sanction_through_beings`); members bear the fine in their shares
  (`entity_fine_borne`).
- Clean model: an entity fine deters exactly when the controller's share covers its gain (`entity_fine_deters_iff`);
  an aligned controller (gaining only its share α > 0 of the entity's gain G) is deterred by an entity fine of at least
  G (`aligned_deterred_iff`), which only takes the gain back from every member (`disgorgement`); an unaligned one
  (a private gain) is not deterred by that fine (`unaligned_not_deterred`), and any entity fine that deters it alone
  exceeds G (`unaligned_fine_exceeds_gain`) and burdens the members who did not decide (`excess_burden`); a manager
  without a share is reached only individually (`no_share_individual`); with limited liability, if α·A < g no entity
  fine the entity can pay deters (`entity_fine_cannot_deter`) and an individual sanction of at least g − α·A on the
  controller is needed and suffices (`individual_needed`).

PREMISES INTRODUCED, NEEDED AND CONSISTENT
- `DeterCase.Deters`, `DeterCase.HarmSevere`, `DeterCase.Pays`: consistent (`deterrence_consistent`); HarmSevere needed
  (`harmSevere_needed`: sanction 3 above harm 2, Deters and Pays hold, never convicting justified); Pays needed
  (`pays_needed`); for general parameters `DM.never_justified_of_harm_lt_pen`, `DM.never_justified_of_not_pays`;
  Deters needed (`DN.deters_needed`: a law that moves the crime to another state instead of preventing it).
- Sovereignty (inline hypothesis of `criminalizing_not_justified`): needed (`HP.sovereignty_needed`: the veil keeps a
  ban on self-regarding conduct the restated P7 forbids); self-regard needed (`HP.selfRegarding_needed`: conduct that
  harms another may be a crime, and passes P7 and the weighing, in its strict form too,
  `HP.selfRegarding_needed_strict`); consistent (`HP.consistent`).
- No incapacitation (`rep = 0`): needed (`Becker.incapacitation_needed`: imprisonment justified for an offender that
  needs no deterring and could pay any fine that would); with D, consistent (`Becker.sanctions_consistent`, a
  judgment-proof and a solvent case).
- The first-order model of (a)'s threshold and the clean models of (d) and (e) are hypotheses on real numbers, stated
  inline.

NOT DERIVABLE, AND THE PRIORITY RULES SUGGESTED
- Whether to convict at all where the sanction is more severe than the harm, or deterrence does not pay: the veil
  admits never convicting (`harmSevere_needed`, `pays_needed`), and where it also admits convicting, it does not
  choose. Suggested: BELOW the veil, the tie-break DueProcess and Proportionality suggest (the utilitarian's choice);
  no rule above the veil.
- The number of the standard of proof: only its form and its movement with deterrence (first order).
- No crime of self-regarding conduct where sovereignty fails (the being may harm itself): not a theorem of the veil;
  it is the rule "no hard paternalism over competent beings", already ranked ABOVE the veil (`ExAnteFreedomStrict`,
  `JustifiedWithin`). Criminal law inherits it.
- The level of the fine above the least that deters: every chooser prefers moving towards half the harm, the
  utilitarian is indifferent; the exact level is not derived here.
- Entity fines against individual fines when both are transfers: not ranked here for every chooser (an entity fine
  moves welfare from members who did not decide to the victim); only when each deters is derived.
-/
import Lex.DueProcess
import Lex.Worlds

open Finset

namespace Lex.Criminal

open Contract (superior_irrefl)
open Worlds (home home_lives pers upto_pers mkPers)

/-! ## 0. Deterrence works only through payoffs

I1 at work, for every kind of actor (an individual, an AI, a merged being): a self-interested actor does not take an
act whose payoff to it is below that of some other act. Its kind, substrate and place do not enter: a self-interested AI
responds to sanctions as any actor does. This is the core's `Contract.act_ne_of_lt` (the copy here was
`not_act_of_payoff_lt`). -/

/-! ## 1. (a) Deterrence and the standard of proof -/

section Deterrence

variable {W : World}

open Classical in
/-- **A deterrence case** (premise I at work on one crime). The laws compared differ only in their rule of decision
`r : R` (for instance the evidence on which the court convicts); `never` is the rule that never convicts. Under the
rule `r`, in the state `s`, the potential offender (an actor) may commit the crime (`commits r s`): whether it does is
what self-interested actors do under the rule (I1), so it may change with the rule. It may be convicted
(`convicted r s`), guilty or not, and then bears the sanction `pen`; the victim bears the harm `harm` when the crime
is committed. Their welfare without the crime and the sanction is `wA` and `wV`. Nobody else is affected by the rule.
The offender's gain from the crime is malice, not welfare, so it does not appear. -/
structure DeterCase (C : Contract W) (R : Type) where
  offender : W.Being
  victim : W.Being
  offender_actor : W.actor offender
  offender_ne_victim : offender ≠ victim
  law : R → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  /-- The rule that never convicts. -/
  never : R
  wA : ℝ
  wV : ℝ
  pen : ℝ
  harm : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  commits : R → C.State → Prop
  convicted : R → C.State → Prop
  never_convicts : ∀ s, ¬ convicted never s
  welfare_offender : ∀ r s, C.welfare (law r) s offender = wA - if convicted r s then pen else 0
  welfare_victim : ∀ r s, C.welfare (law r) s victim = wV - if commits r s then harm else 0
  welfare_other : ∀ r s b, b ≠ offender → b ≠ victim → C.welfare (law r) s b = C.welfare (law never) s b

namespace DeterCase

variable {C : Contract W} {R : Type} (D : DeterCase C R)

open Classical in
/-- The chance that the rule `r` convicts (the guilty or the innocent). -/
noncomputable def pConv (r : R) : ℝ := ∑ s ∈ C.states, if D.convicted r s then C.prob s else 0

open Classical in
/-- The chance that the rule `r` prevents the crime: it is committed when nobody is ever convicted, and not under
`r`. -/
noncomputable def pPrev (r : R) : ℝ :=
  ∑ s ∈ C.states, if D.commits D.never s ∧ ¬ D.commits r s then C.prob s else 0

/-- **Premise: the rule deters and creates no crime.** Under the rule `r` the crime is committed only in states in
which it would be committed if nobody were ever convicted. Under I1 a sanction can only make the crime less
attractive, unless the rule convicts the innocent more readily than the guilty (Png 1986). -/
def Deters (r : R) : Prop := ∀ s, D.commits r s → D.commits D.never s

/-- **Premise: the harm is the more severe loss.** The victim starts no better off than the offender, and the crime
leaves it no better off than the sanction leaves the offender. With equal starting points this says that the sanction
does not exceed the harm. It is DueProcess's `VictimSevere` with a clause on where each ends. -/
structure HarmSevere : Prop where
  start : D.wV ≤ D.wA
  finish : D.wV - D.harm ≤ D.wA - D.pen

/-- **Premise: deterrence is worth its cost.** The expected sanctions the rule imposes (on the guilty it fails to
deter and on the innocent it convicts), weighted by the chance of being the offender, are less than the expected harm
it prevents, weighted by the chance of being the victim. -/
def Pays (r : R) : Prop :=
  C.chance D.offender * D.pen * D.pConv r < C.chance D.victim * D.harm * D.pPrev r

/-- The chance of a conviction is not negative. -/
theorem pConv_nonneg (r : R) : 0 ≤ D.pConv r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- The chance that the crime is prevented is not negative. -/
theorem pPrev_nonneg (r : R) : 0 ≤ D.pPrev r :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- What a rule is worth, against never convicting: only the offender and the victim are affected. -/
theorem value_sub (φ : ℝ → ℝ) {T : ℕ} (hA : W.gen D.offender ≤ T) (hV : W.gen D.victim ≤ T) (r : R) :
    C.value T φ (D.law r) - C.value T φ (D.law D.never) =
      ∑ s ∈ C.states, C.prob s * (C.chance D.offender * (φ (C.welfare (D.law r) s D.offender) -
        φ (C.welfare (D.law D.never) s D.offender)) + C.chance D.victim *
        (φ (C.welfare (D.law r) s D.victim) - φ (C.welfare (D.law D.never) s D.victim))) := by
  unfold Contract.value
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib, sum_eq_add_of_mem D.offender D.victim (W.mem_upto.2 hA) (W.mem_upto.2 hV)
    D.offender_ne_victim]
  · ring
  · intro b _ hb
    rw [D.welfare_other r s b hb.1 hb.2, sub_self]

/-- **The worth of a deterring rule**, to any chooser `φ`: the value of the prevented harm, weighted by the chance
of being the victim and the chance that the crime is prevented, less the value of the sanction, weighted by the
chance of being the offender and the chance of a conviction. -/
theorem value_sub_eq (φ : ℝ → ℝ) {T : ℕ} (hA : W.gen D.offender ≤ T) (hV : W.gen D.victim ≤ T) {r : R}
    (hd : D.Deters r) :
    C.value T φ (D.law r) - C.value T φ (D.law D.never) =
      C.chance D.victim * (φ D.wV - φ (D.wV - D.harm)) * D.pPrev r -
        C.chance D.offender * (φ D.wA - φ (D.wA - D.pen)) * D.pConv r := by
  classical
  rw [D.value_sub φ hA hV r, pPrev, pConv, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [D.welfare_offender, D.welfare_offender, D.welfare_victim, D.welfare_victim]
  have hn := D.never_convicts s
  by_cases hc : D.convicted r s <;> by_cases h1 : D.commits r s <;> by_cases h0 : D.commits D.never s
  all_goals first
    | exact absurd (hd s h1) h0
    | (simp [hc, h1, h0, hn]; ring)
    | simp [hc, h1, h0, hn]

/-- **(a) With deterrence, never convicting is rejected behind the veil whenever deterrence is worth its cost
(every chooser).** If a rule deters (it creates no crime), the harm is the more severe loss (with equal starting
points: the sanction does not exceed the harm), and the expected sanctions it imposes are less than the expected harm
it prevents, then the rule is superior to never convicting: every increasing concave chooser weakly prefers it, and
the utilitarian strictly. Lex.DueProcess left deterrence out, and there never convicting was justified (its model
M3). -/
theorem superior {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    C.Superior (D.law r) (D.law D.never) := by
  have hev : ∀ᶠ T in Filter.atTop, W.gen D.offender ≤ T ∧ W.gen D.victim ≤ T :=
    (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)
  have hC0 := D.pConv_nonneg r
  have hP0 := D.pPrev_nonneg r
  have hχA := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hh := D.harm_pos
  unfold Pays at hp
  refine ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
  · have e := D.value_sub_eq φ hT.1 hT.2 hd
    have hch := DueProcess.chord_le hφ D.harm_pos D.pen_pos hs.finish hs.start
    have hLV : 0 ≤ φ D.wV - φ (D.wV - D.harm) := sub_nonneg.2 (hφ.1 (by linarith))
    have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχA.le hC0)
    have h2 := mul_nonneg hLV (sub_nonneg.2 hp.le)
    have h3 : 0 ≤ D.harm * (C.value T φ (D.law r) - C.value T φ (D.law D.never)) := by
      rw [e]
      nlinarith
    have h4 := (mul_nonneg_iff_of_pos_left hh).1 h3
    linarith
  · have e := D.value_sub_eq id hT.1 hT.2 hd
    simp only [id, sub_sub_cancel] at e
    linarith

/-- **(a) Never convicting is not justified** where a rule deters, the harm is the more severe loss, and deterrence is
worth its cost (every chooser). -/
theorem never_not_justified {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r) :
    ¬ C.Justified (D.law D.never) :=
  fun h => h.2 _ (D.law_feasible r) (D.superior hd hs hp)

end DeterCase


/-! ## Moved here from `Lex.SpecialPart`: dilution in the deterrence
case -/

section Dilution

variable {C : Contract W} {R : Type}

/-- **Dilution enters the veil's weighing of a sanction for deletion.** In the deterrence case with an
individual offender and a victim that is not an animal, deterrence is worth its cost (`Pays`) exactly when the number
of copies of the victim's lineage times the expected sanctions is below the expected harm prevented. The victim's side
is divided by `k`; the deterring sanction is not (`least_indep_harm`). -/
theorem DeterCase.copy_pays_iff (D : DeterCase C R) (r : R) (hv : W.kind D.victim ≠ .animal)
    (ho : W.kind D.offender = .human) :
    D.Pays r ↔ (copies D.victim : ℝ) * D.pen * D.pConv r < D.harm * D.pPrev r := by
  unfold DeterCase.Pays
  rw [Contract.copy_chance (C := C) hv ho]
  have hk : (0 : ℝ) < copies D.victim := by exact_mod_cast copies_pos D.victim
  have hc := C.chance_pos D.offender
  rw [show C.chance D.offender * D.pen * D.pConv r = C.chance D.offender * (D.pen * D.pConv r) by ring,
    show C.chance D.offender / (copies D.victim : ℝ) * D.harm * D.pPrev r =
      C.chance D.offender * (D.harm * D.pPrev r) / copies D.victim by ring,
    lt_div_iff₀ hk,
    show C.chance D.offender * (D.pen * D.pConv r) * (copies D.victim : ℝ) =
      C.chance D.offender * ((copies D.victim : ℝ) * D.pen * D.pConv r) by ring]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩

/-- **The last copy weighs as an individual**: for a victim that is the only copy of its lineage, deterrence pays
exactly as for the killing of an individual. -/
theorem DeterCase.last_pays_iff (D : DeterCase C R) (r : R) (hv : W.kind D.victim ≠ .animal)
    (ho : W.kind D.offender = .human) (h1 : copies D.victim = 1) :
    D.Pays r ↔ D.pen * D.pConv r < D.harm * D.pPrev r := by
  rw [DeterCase.copy_pays_iff D r hv ho, h1, Nat.cast_one, one_mul]

end Dilution

end Deterrence

/-! ### How deterrence moves the standard of proof (first-order model)

Lex.DueProcess's `Trial` compares rules of decision by their gain over acquitting always, `∑ e ∈ r, net φ e`. With
deterrence (premise I: the crime rate falls with the expected sanction), a rule also changes how many crimes are
committed. Its deterrence margin is the difference it makes to an offender's chance of a sanction between committing
the crime and not: `P(convict | guilty) − P(convict | innocent)` (Png 1986; Kaplow 2011). At the margin the value of
a rule gains `δ` times its margin, where `δ ≥ 0` is what one unit of margin is worth to the chooser (the fall in the
crime rate per unit of margin, times the harm a crime does, weighted by the chance of being its victim). This
first-order model holds the mix of cases at the margin fixed; the exact veil result is `DeterCase.superior`. -/

section Threshold

/-- **The threshold with deterrence**: `c₁' / (c₁' + c₂')`, where deterrence adds `δ / P(innocent)` to the cost of a
wrongful conviction (it weakens deterrence) and `δ / P(guilty)` to the cost of a wrongful acquittal. With `δ = 0`
it is DueProcess's threshold `c₁ / (c₁ + c₂)`. -/
noncomputable def tD (c₁ c₂ δ PG PI : ℝ) : ℝ := (c₁ + δ / PI) / (c₁ + δ / PI + (c₂ + δ / PG))

/-- Without deterrence the threshold is DueProcess's `c₁ / (c₁ + c₂)`. -/
theorem tD_zero (c₁ c₂ PG PI : ℝ) : tD c₁ c₂ 0 PG PI = c₁ / (c₁ + c₂) := by
  simp [tD]

/-- **Deterrence lowers the threshold** when the prior chance of guilt is below it (the case of the presumption of
innocence): `tD < c₁ / (c₁ + c₂)`. -/
theorem tD_lt {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₂ * PG < c₁ * PI) : tD c₁ c₂ δ PG PI < c₁ / (c₁ + c₂) := by
  have hu : 0 < δ / PI := div_pos hδ hI
  have hv : 0 < δ / PG := div_pos hδ hG
  have key : c₂ * (δ / PI) < c₁ * (δ / PG) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hI hG]
    nlinarith [mul_lt_mul_of_pos_left hp hδ]
  unfold tD
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Deterrence never lowers the threshold to the prior**: `P(guilty) / (P(guilty) + P(innocent)) < tD`. So a rule
that is best with deterrence still convicts only on evidence that raises the chance of guilt. -/
theorem lt_tD {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 ≤ δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₂ * PG < c₁ * PI) : PG / (PG + PI) < tD c₁ c₂ δ PG PI := by
  have hu : 0 ≤ δ / PI := div_nonneg hδ hI.le
  have hv : 0 ≤ δ / PG := div_nonneg hδ hG.le
  have e1 : PG * (δ / PG) = δ := mul_div_cancel₀ δ hG.ne'
  have e2 : δ / PI * PI = δ := div_mul_cancel₀ δ hI.ne'
  unfold tD
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **When the prior is above the threshold, deterrence raises it** (toward the prior): convicting on evidence that
does not raise the chance of guilt weakens deterrence. -/
theorem tD_gt {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₁ * PI < c₂ * PG) : c₁ / (c₁ + c₂) < tD c₁ c₂ δ PG PI := by
  have hu : 0 < δ / PI := div_pos hδ hI
  have hv : 0 < δ / PG := div_pos hδ hG
  have key : c₁ * (δ / PG) < c₂ * (δ / PI) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hG hI]
    nlinarith [mul_lt_mul_of_pos_left hp hδ]
  unfold tD
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

/-- The total chance that the accused is guilty (summed over the evidence). -/
noncomputable def PG : ℝ := ∑ e, T.pG e

/-- The total chance that the accused is innocent. -/
noncomputable def PI : ℝ := ∑ e, T.pI e

/-- **The deterrence margin of a rule**: the chance it convicts the accused if guilty, less the chance it convicts it
if innocent. -/
noncomputable def margin (r : Finset E) : ℝ := ∑ e ∈ r, (T.pG e / PG T - T.pI e / PI T)

/-- **The net gain of convicting on `e`, with deterrence**, for the chooser `φ` with marginal value of deterrence
`δ`: DueProcess's net gain plus `δ` times what convicting on `e` adds to the margin. -/
noncomputable def netD (φ : ℝ → ℝ) (δ : ℝ) (e : E) : ℝ := T.net φ e + δ * (T.pG e / PG T - T.pI e / PI T)

/-- The value of a rule with deterrence (first order): its gain over acquitting always, plus `δ` times its margin, is
the sum of the net gains with deterrence over the evidence it convicts on. -/
theorem gain_add_margin (φ : ℝ → ℝ) (δ : ℝ) (r : Finset E) :
    T.gain φ r + δ * margin T r = ∑ e ∈ r, netD T φ δ e := by
  simp only [DueProcess.Trial.gain, margin, netD, mul_sum, sum_add_distrib]

/-- The rule a chooser with marginal value of deterrence `δ` finds best: convict exactly where the net gain with
deterrence is positive. -/
noncomputable def thrD (φ : ℝ → ℝ) (δ : ℝ) : Finset E := univ.filter fun e => 0 < netD T φ δ e

/-- **The best rule with deterrence** (every chooser, first order): convicting exactly where the net gain with
deterrence is positive is worth at least as much as any other rule. -/
theorem thrD_best (φ : ℝ → ℝ) (δ : ℝ) (r : Finset E) :
    T.gain φ r + δ * margin T r ≤ T.gain φ (thrD T φ δ) + δ * margin T (thrD T φ δ) := by
  rw [gain_add_margin, gain_add_margin]
  exact DueProcess.sum_le_sum_pos _ r

/-- With deterrence the costs of the two errors both rise: the net gain is `c₂' pG − c₁' pI` with
`c₁' = c₁ + δ / P(innocent)` and `c₂' = c₂ + δ / P(guilty)`. -/
theorem netD_eq (φ : ℝ → ℝ) (δ : ℝ) (e : E) :
    netD T φ δ e = (T.cost₂ φ + δ / PG T) * T.pG e - (T.cost₁ φ + δ / PI T) * T.pI e := by
  simp only [netD, DueProcess.Trial.net]
  ring

/-- **The best rule with deterrence is a threshold on the posterior chance of guilt, at `tD`** (every chooser with
positive costs): on possible evidence, the net gain with deterrence is positive exactly when the posterior exceeds
`tD`. -/
theorem netD_pos_iff {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) {e : E} (hp : 0 < T.pG e + T.pI e) :
    0 < netD T φ δ e ↔ tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) < T.post e := by
  rw [netD_eq]
  exact DueProcess.post_iff (by positivity) (by positivity) hp

/-- **Deterrence lowers each chooser's threshold, toward the prior and never below it** (every chooser with positive
costs; first order). If the prior chance of guilt is below the chooser's threshold without deterrence (DueProcess's
`tOf φ`; for the utilitarian, `t*`), and deterrence is worth something (`δ > 0`), the threshold with deterrence lies
strictly between the prior and `tOf φ`. Acquitting the guilty now also raises crime, so the standard of proof falls;
convicting the innocent also weakens deterrence, so it never falls to the prior. -/
theorem tD_between {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 < δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) :
    PG T / (PG T + PI T) < tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) ∧
      tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) < T.tOf φ :=
  ⟨lt_tD h₁ h₂ hδ.le hG hI hp, tD_lt h₁ h₂ hδ hG hI hp⟩

/-- **Deterrence never takes away a conviction the trial alone justified** (every chooser with positive costs; first
order). With the prior below the chooser's threshold, every piece of evidence on which convicting gains without
deterrence (DueProcess's threshold rule `thr φ`) is one on which it gains with deterrence. -/
theorem thr_subset_thrD {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) :
    T.thr φ ⊆ thrD T φ δ := by
  intro e he
  have hn : 0 < T.net φ e := (mem_filter.1 he).2
  have hpos := T.possible_of_pos h₁ h₂ hn
  rw [thrD, mem_filter, netD_pos_iff T h₁ h₂ hδ hG hI hpos]
  refine ⟨mem_univ e, ?_⟩
  have h0 := (DueProcess.post_iff h₁ h₂ hpos).1 hn
  rcases hδ.eq_or_lt with h | h
  · rw [← h, tD_zero]
    exact h0
  · exact (tD_lt h₁ h₂ h hG hI hp).trans h0

/-- **With deterrence, conviction still needs evidence** (every chooser with positive costs; first order). With the
prior below the chooser's threshold, the best rule with deterrence convicts only on evidence more likely under guilt
than under innocence: convicting on other evidence would weaken deterrence as well as wrong the innocent. -/
theorem thrD_incriminating {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ) (hδ : 0 ≤ δ)
    (hG : 0 < PG T) (hI : 0 < PI T) (hp : T.cost₂ φ * PG T < T.cost₁ φ * PI T) {e : E}
    (he : e ∈ thrD T φ δ) : T.pI e * PG T < T.pG e * PI T := by
  have hn : 0 < netD T φ δ e := (mem_filter.1 he).2
  rw [netD_eq] at hn
  set a := T.cost₁ φ + δ / PI T
  set c := T.cost₂ φ + δ / PG T
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have e1 : PG T * (δ / PG T) = δ := mul_div_cancel₀ δ hG.ne'
  have e2 : δ / PI T * PI T = δ := div_mul_cancel₀ δ hI.ne'
  have hcmp : c * PG T < a * PI T := by
    simp only [a, c]
    nlinarith
  have hgi := T.pI_nonneg e
  have hgg := T.pG_nonneg e
  rcases hgi.eq_or_lt with h0 | h0
  · rw [← h0] at hn ⊢
    have : 0 < T.pG e := by nlinarith
    nlinarith
  · by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hc.le, mul_lt_mul_of_pos_left hcmp h0,
      mul_lt_mul_of_pos_right hn hI]

/-- **Enough deterrence makes convicting on any incriminating evidence best** (every chooser; first order). For
evidence more likely under guilt than under innocence, there is a value of deterrence beyond which the chooser's best
rule convicts on it: never convicting is then never best. -/
theorem mem_thrD_of_large {φ : ℝ → ℝ} (hG : 0 < PG T) (hI : 0 < PI T) {e : E}
    (he : T.pI e * PG T < T.pG e * PI T) : ∃ δ₀, ∀ δ, δ₀ < δ → e ∈ thrD T φ δ := by
  have hk : 0 < T.pG e / PG T - T.pI e / PI T := by
    rw [sub_pos, div_lt_div_iff₀ hI hG]
    linarith
  refine ⟨-T.net φ e / (T.pG e / PG T - T.pI e / PI T), fun δ hδ => ?_⟩
  rw [thrD, mem_filter, netD]
  refine ⟨mem_univ e, ?_⟩
  rw [div_lt_iff₀ hk] at hδ
  linarith

end Threshold

/-! ## 2. The model builder

Every model below is a `Contract` over a world of persons whose kinds are a parameter: every theorem about a model
holds whichever of them is an individual, an AI (in cyberspace) or a merged being. Every axiom of `Lex.Axioms` holds
by construction. -/

section Builder

/-! `home`, `home_lives`, the world of persons `pers`, `upto_pers` and the general builder `mk` moved to
`Lex.Worlds` (`Worlds.home`, `Worlds.home_lives`, `Worlds.pers`, `Worlds.upto_pers`,
`Worlds.mkPers`); the old names remain as deprecated aliases at the end of this file. -/

open Classical in
/-- **Two persons.** The states are `(j, x)`: the person `j` is the bad actor (G1; each person is bad with the same
chance, G2) and `x` is the rest of the state, with chance `q x`. -/
noncomputable abbrev mk2 {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X A : Type) [Fintype X]
    [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 2 × X → Fin 2 → ℝ)
    (act : L → Fin 2 × X → Fin 2 → A) (pay : L → Fin 2 × X → Fin 2 → A → ℝ)
    (mal : L → Fin 2 × X → Fin 2 → ℝ) (sel : Fin 2 × X → Fin 2 → Prop)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b))
    (mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2)
    (fr : L → Fin 2 → Prop) : Contract (pers 2 kd hna) :=
  mkPers L (Fin 2 × X) A (fun s => q s.2) (fun s => hq s.2) (fun s b => b = s.1) (fun s => ⟨s.1, rfl⟩)
    (fun s => ⟨s.1 + 1, Worlds.fin2_succ_ne s.1⟩)
    (fun b => ⟨⟨(b, Classical.arbitrary X), rfl⟩, (b + 1, Classical.arbitrary X), Worlds.fin2_ne_succ b⟩)
    (fun b b' => by
      simp only [sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases b <;> fin_cases b' <;> simp)
    w act pay mal sel mal_nonneg mal_good pay_act self_int mostly fr

/-- Two persons with no incentives modelled (one action; everyone self-interested): for models in which conduct
plays no part. -/
noncomputable abbrev mk2T {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X : Type) [Fintype X] [Nonempty X]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 2 × X → Fin 2 → ℝ) (fr : L → Fin 2 → Prop) :
    Contract (pers 2 kd hna) :=
  mk2 L X Unit q hq w (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ s : Fin 2 × X, q s.2 := sum_pos (fun s _ => hq s.2) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

open Classical in
/-- In the two-person models, a law's worth to a chooser is its valuation summed over the states and the two
persons, at every horizon. -/
theorem mk2_value {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 2 × X → Fin 2 → ℝ}
    {act : L → Fin 2 × X → Fin 2 → A} {pay : L → Fin 2 × X → Fin 2 → A → ℝ}
    {mal : L → Fin 2 × X → Fin 2 → ℝ} {sel : Fin 2 × X → Fin 2 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 2 → Prop} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk2 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int mostly
      fr).value T φ l = ∑ s : Fin 2 × X, q s.2 * (φ (w l s 0) + φ (w l s 1)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_two]
  exact sum_congr rfl fun s _ => by ring

open Classical in
/-- The profile version of `mk2_value`. -/
theorem mk2_valueP {kd : Fin 2 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 2 × X → Fin 2 → ℝ}
    {act : L → Fin 2 × X → Fin 2 → A} {pay : L → Fin 2 × X → Fin 2 → A → ℝ}
    {mal : L → Fin 2 × X → Fin 2 → ℝ} {sel : Fin 2 × X → Fin 2 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 2 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 2 → Prop} (T : ℕ) (φ : ℝ → ℝ) (v : Fin 2 × X → Fin 2 → ℝ) :
    Contract.valueP (mk2 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act
      self_int mostly fr) T φ v = ∑ s : Fin 2 × X, q s.2 * (φ (v s 0) + φ (v s 1)) := by
  simp only [Contract.valueP, upto_pers, Fin.sum_univ_two]
  exact sum_congr rfl fun s _ => by ring

end Builder

/-! ## 3. (a) in a class of models: a crime, a court, and deterrence -/

/-- **The deterrence models.** Person `0` may commit a crime against person `1`; person `1` has no opportunity to
offend. In the state `(j, x)` the person `j` is the bad actor; a bad actor is self-interested when `x = true` (chance
`σ`; premise I1: it commits the crime only if it pays) and acts on impulse when `x = false` (chance `ρ`; I2 allows
it), committing the crime whatever the rule. The court sees whether the crime was committed (`true`) or not
(`false`), and the rules are the sets of observations on which it convicts person `0`, with the sanction `pen`. The
crime does `harm` to person `1`; it brings a bad offender `gain`, which is malice (not welfare). -/
structure DM where
  pen : ℝ
  harm : ℝ
  gain : ℝ
  σ : ℝ
  ρ : ℝ
  pen_pos : 0 < pen
  harm_pos : 0 < harm
  gain_pos : 0 < gain
  σ_pos : 0 < σ
  ρ_pos : 0 < ρ

namespace DM

variable (P : DM)

open Classical in
/-- The sanction the rule `r` imposes when the court sees `e`. -/
noncomputable def sanc (r : Finset Bool) (e : Bool) : ℝ := if e ∈ r then P.pen else 0

/-- The rule deters a self-interested bad actor: the crime does not pay (ties go to the lawful act). -/
def deters (r : Finset Bool) : Prop := P.gain + P.sanc r false ≤ P.sanc r true

/-- Person `0` commits the crime: it is the bad actor, and it acts on impulse or the crime pays. -/
def cm (r : Finset Bool) (s : Fin 2 × Bool) : Prop := s.1 = 0 ∧ (s.2 = false ∨ ¬ P.deters r)

open Classical in
/-- Welfare: person `0` bears the sanction on what the court sees; person `1` bears the harm of the crime. -/
noncomputable def wel (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = 0 then -P.sanc r (decide (P.cm r s)) else if P.cm r s then -P.harm else 0

/-- The chance of the rest of the state: `σ` for a self-interested bad actor, `ρ` for one acting on impulse. -/
noncomputable def q (x : Bool) : ℝ := if x then P.σ else P.ρ

/-- Every state has a positive chance. -/
theorem q_pos (x : Bool) : 0 < P.q x := by
  unfold q; split_ifs; exacts [P.σ_pos, P.ρ_pos]

open Classical in
/-- What each person does: person `0` commits the crime (`true`) or not. -/
noncomputable def act (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : Bool := decide (b = 0 ∧ P.cm r s)

open Classical in
/-- Payoffs: the bad person `0` gains `gain` from the crime and bears the sanction on what the court then sees; a
good person `0` gains nothing from it; person `1`'s payoff is its welfare. -/
noncomputable def pay (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (a : Bool) : ℝ :=
  if b = 0 then
    (if s.1 = 0 then (if a then P.gain - P.sanc r true else -P.sanc r false)
      else (if a then -P.sanc r false - 1 else -P.sanc r false))
  else P.wel r s b

open Classical in
/-- Malice: what person `0` gains from the crime when it commits it. -/
noncomputable def mal (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = 0 ∧ P.cm r s then P.gain else 0

/-- Self-interest: every good actor, and a bad actor when `x = true`. -/
def sel (s : Fin 2 × Bool) (b : Fin 2) : Prop := b ≠ s.1 ∨ s.2 = true

/-- Malice is never negative. -/
theorem mal_nonneg (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) : 0 ≤ P.mal r s b := by
  unfold mal; split_ifs; exacts [P.gain_pos.le, le_rfl]

/-- A good actor has no malice. -/
theorem mal_good (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (h : ¬ b = s.1) : P.mal r s b = 0 := by
  unfold mal cm
  split_ifs with h'
  · exact absurd (h'.1.trans h'.2.1.symm) h
  · rfl

/-- What an actor does pays it its welfare plus its malice. -/
theorem pay_act (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) :
    P.pay r s b (P.act r s b) = P.wel r s b + P.mal r s b := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      by_cases hc : P.cm r (0, x)
      · simp [pay, act, wel, mal, hc]; ring
      · simp [pay, act, wel, mal, hc]
    · have hc : ¬ P.cm r (j, x) := fun h => hj h.1
      simp [pay, act, wel, mal, hc, hj]
  · simp [pay, mal, hb]

/-- **I1 holds**: a self-interested actor could not do better for itself by acting otherwise. -/
theorem self_int (r : Finset Bool) (s : Fin 2 × Bool) (b : Fin 2) (hs : sel s b) (a : Bool) :
    P.pay r s b a ≤ P.pay r s b (P.act r s b) := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      have hx : x = true := hs.resolve_left (by simp)
      subst hx
      by_cases hd : P.deters r
      · have hc : ¬ P.cm r (0, true) := fun h => h.2.elim (by simp) (fun h' => h' hd)
        unfold deters at hd
        cases a <;> simp [pay, act, hc]
        linarith
      · have hc : P.cm r (0, true) := ⟨rfl, Or.inr hd⟩
        unfold deters at hd
        push Not at hd
        cases a <;> simp [pay, act, hc]
        linarith
    · have hc : ¬ P.cm r (j, x) := fun h => hj h.1
      cases a <;> simp [pay, act, hc, hj]
  · simp [pay, hb]

open Classical in
/-- **I2 holds**: every person is self-interested with a chance above one half. -/
theorem mostly (b : Fin 2) :
    ∑ s : Fin 2 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> linarith

/-- **The deterrence contract** (for persons of any kinds `kd`). -/
noncomputable abbrev contract (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2 (Finset Bool) Bool Bool P.q P.q_pos P.wel P.act P.pay P.mal sel P.mal_nonneg P.mal_good P.pay_act
    P.self_int P.mostly (fun _ _ => True)

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

open Classical in
/-- The deterrence models are deterrence cases: person `0` the offender, person `1` the victim, `∅` the rule that
never convicts. -/
noncomputable def case : DeterCase (P.contract kd hna) (Finset Bool) where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 2) ≠ 1 from by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  never := ∅
  wA := 0
  wV := 0
  pen := P.pen
  harm := P.harm
  pen_pos := P.pen_pos
  harm_pos := P.harm_pos
  commits := P.cm
  convicted r s := decide (P.cm r s) ∈ r
  never_convicts _ := Finset.notMem_empty _
  welfare_offender r s := by
    show P.wel r s 0 = _
    simp [wel, sanc]
  welfare_victim r s := by
    show P.wel r s 1 = _
    unfold wel
    split_ifs <;> simp_all
  welfare_other r s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

open Classical in
/-- The utilitarian value of a rule in the deterrence models. -/
theorem value_id (T : ℕ) (r : Finset Bool) :
    (P.contract kd hna).value T id r =
      P.σ * (if P.deters r then -P.sanc r false else -P.sanc r true - P.harm) +
        P.ρ * (-P.sanc r true - P.harm) + (P.σ + P.ρ) * (-P.sanc r false) := by
  rw [mk2_value]
  by_cases hd : P.deters r <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, wel, cm, q, hd] <;> ring

/-- Never convicting does not deter: the crime then always pays. -/
theorem not_deters_empty : ¬ P.deters ∅ := by
  simp only [deters, sanc, Finset.notMem_empty, ite_false]
  linarith [P.gain_pos]

/-- Convicting on the evidence of the crime deters exactly when the sanction is at least the gain. -/
theorem deters_true_iff : P.deters {true} ↔ P.gain ≤ P.pen := by
  simp [deters, sanc]

/-- Convicting whatever the court sees deters nothing: the sanction falls whether or not the crime is committed
(Png). -/
theorem not_deters_univ : ¬ P.deters univ := by
  simp only [deters, sanc, mem_univ, ite_true]
  linarith [P.gain_pos]

/-- Convicting only on the absence of the crime deters nothing either. -/
theorem not_deters_false : ¬ P.deters {false} := by
  unfold deters sanc
  simp
  linarith [P.gain_pos, P.pen_pos]

/-- The sanctions a rule imposes, by what it convicts on. -/
theorem sanc_of_mem {r : Finset Bool} {e : Bool} (h : e ∈ r) : P.sanc r e = P.pen := by simp [sanc, h]

/-- A rule imposes no sanction on what it does not convict on. -/
theorem sanc_of_not_mem {r : Finset Bool} {e : Bool} (h : e ∉ r) : P.sanc r e = 0 := by simp [sanc, h]

/-- A rule that convicts on the evidence of the crime and not on its absence is `{true}`. -/
theorem rule_eq_true {r : Finset Bool} (ht : true ∈ r) (hf : false ∉ r) : r = {true} :=
  Finset.ext fun e => by cases e <;> simp [ht, hf]

/-- A rule that convicts on nothing is `∅`. -/
theorem rule_eq_empty {r : Finset Bool} (ht : true ∉ r) (hf : false ∉ r) : r = ∅ :=
  Finset.ext fun e => by cases e <;> simp [ht, hf]

/-- **The utilitarian ranking of the rules.** Under a rule that convicts on the absence of the crime, the sanction
falls on innocent conduct, and the crime still pays: such a rule is worth strictly less, to the utilitarian, than the
same rule without that part. -/
theorem value_lt_of_false_mem (T : ℕ) {r : Finset Bool} (hf : false ∈ r) :
    (P.contract kd hna).value T id r < (P.contract kd hna).value T id (r.erase false) := by
  have hnd : ¬ P.deters r := by
    unfold deters
    rw [P.sanc_of_mem hf]
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht]; linarith [P.gain_pos]
    · rw [P.sanc_of_not_mem ht]; linarith [P.gain_pos, P.pen_pos]
  have hf' : false ∉ r.erase false := Finset.notMem_erase false r
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ht' : P.sanc (r.erase false) true = P.sanc r true := by
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht, P.sanc_of_mem (Finset.mem_erase.2 ⟨by decide, ht⟩)]
    · rw [P.sanc_of_not_mem ht, P.sanc_of_not_mem (fun h => ht (Finset.mem_of_mem_erase h))]
  rw [P.value_id, P.value_id, ite_eq_right hnd, P.sanc_of_mem hf, P.sanc_of_not_mem hf', ht']
  have hst : 0 ≤ P.sanc r true := by unfold sanc; split_ifs <;> linarith
  split_ifs with hd
  · unfold deters at hd
    rw [P.sanc_of_not_mem hf', ht'] at hd
    nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]
  · nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]

/-- In the deterrence models, the chance that convicting on the evidence of the crime convicts: the chance of an
impulsive offender, when the sanction deters the self-interested. -/
theorem pConv_true (hgp : P.gain ≤ P.pen) : (P.case kd hna).pConv {true} = P.ρ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  simp [DeterCase.pConv, case, Fintype.sum_prod_type, cm, hd, q]

/-- The chance that convicting on the evidence of the crime prevents it: the chance of a self-interested offender,
when the sanction deters. -/
theorem pPrev_true (hgp : P.gain ≤ P.pen) : (P.case kd hna).pPrev {true} = P.σ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hn := P.not_deters_empty
  simp [DeterCase.pPrev, case, Fintype.sum_prod_type, cm, hd, hn, q]

/-- Convicting on the evidence of the crime creates no crime. -/
theorem deters_case_true : (P.case kd hna).Deters {true} := fun _ h =>
  ⟨h.1, Or.inr P.not_deters_empty⟩

/-- **(a) in the deterrence models: never convicting is rejected (every chooser), for persons of every kind.** When
the sanction deters the self-interested (`gain ≤ pen`), does not exceed the harm, and deterrence is worth its cost
(`pen · ρ < harm · σ`: the sanctions on impulsive offenders cost less than the harm prevented), convicting on the
evidence of the crime is superior to never convicting, and never convicting is not justified. -/
theorem superior_true (hgp : P.gain ≤ P.pen) (hph : P.pen ≤ P.harm) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (P.contract kd hna).Superior ({true} : Finset Bool) ∅ ∧
      ¬ (P.contract kd hna).Justified (∅ : Finset Bool) := by
  have hs : (P.case kd hna).HarmSevere := ⟨le_rfl, by show (0 : ℝ) - P.harm ≤ 0 - P.pen; linarith⟩
  have hp : (P.case kd hna).Pays {true} := by
    unfold DeterCase.Pays
    rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
    show 1 * P.pen * P.ρ < 1 * P.harm * P.σ
    linarith
  exact ⟨(P.case kd hna).superior (P.deters_case_true kd hna) hs hp,
    (P.case kd hna).never_not_justified (P.deters_case_true kd hna) hs hp⟩

/-- Under the hypotheses of `superior_true`, convicting on the evidence of the crime is the utilitarian's strictly
best rule. -/
theorem value_lt_true (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) (T : ℕ) {r : Finset Bool}
    (hr : r ≠ {true}) : (P.contract kd hna).value T id r < (P.contract kd hna).value T id {true} := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have vt : (P.contract kd hna).value T id {true} = -(P.ρ * (P.pen + P.harm)) := by
    rw [P.value_id, ite_eq_left hd, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    ring
  have ve : (P.contract kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := by
    rw [P.value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  by_cases hf : false ∈ r
  · have h1 := P.value_lt_of_false_mem kd hna T hf
    have hf' : false ∉ r.erase false := Finset.notMem_erase false r
    by_cases ht : true ∈ r
    · rw [rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
      linarith
    · rw [rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf', ve] at h1
      rw [vt]
      nlinarith
  · by_cases ht : true ∈ r
    · exact absurd (rule_eq_true ht hf) hr
    · rw [rule_eq_empty ht hf, ve, vt]
      nlinarith

/-- **Convicting on the evidence of the crime is justified** in the deterrence models when the sanction deters, and
deterrence is worth its cost: the utilitarian strictly prefers it to every other rule. -/
theorem true_justified (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (P.contract kd hna).Justified ({true} : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact superior_irrefl _ hsup
  · exact Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => P.value_lt_true kd hna hgp hpays T hr) hsup

open Classical in
/-- **Where the sanction exceeds the harm, never convicting is justified** (in the deterrence models): the chooser
`min (·, -harm)` objects to every rule that convicts, since some person then ends below `-harm`, which never
convicting never does. -/
theorem never_justified_of_harm_lt_pen (h : P.harm < P.pen) :
    (P.contract kd hna).Justified (∅ : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_floor (t := -P.harm) (fun s b => ?_) ?_ hsup
    · show -P.harm ≤ P.wel ∅ s b
      have := P.harm_pos
      unfold wel
      rw [P.sanc_of_not_mem (Finset.notMem_empty _)]
      split_ifs <;> linarith
    · by_cases ht : true ∈ r
      · refine ⟨((0 : Fin 2), false), (0 : Fin 2), ?_⟩
        show P.wel r (0, false) 0 < -P.harm
        have hc : P.cm r (0, false) := ⟨rfl, Or.inl rfl⟩
        have e : P.wel r (0, false) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem ht]
        rw [e]
        linarith
      · have hf : false ∈ r := by
          by_contra hf
          exact hr (rule_eq_empty ht hf)
        refine ⟨((1 : Fin 2), true), (0 : Fin 2), ?_⟩
        show P.wel r (1, true) 0 < -P.harm
        have hc : ¬ P.cm r (1, true) := fun h => absurd h.1 (by decide)
        have e : P.wel r (1, true) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem hf]
        rw [e]
        linarith

/-- **Where deterrence is not worth its cost, never convicting is justified** (in the deterrence models): the
utilitarian strictly prefers it to every rule that convicts. -/
theorem never_justified_of_not_pays (h : P.harm * P.σ < P.pen * P.ρ) :
    (P.contract kd hna).Justified (∅ : Finset Bool) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ve : ∀ T, (P.contract kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := fun T => by
    rw [P.value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  have vt : ∀ T, (P.contract kd hna).value T id {true} < (P.contract kd hna).value T id ∅ := fun T => by
    rw [ve, P.value_id, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    split_ifs <;> nlinarith
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    by_cases hf : false ∈ r
    · have h1 := P.value_lt_of_false_mem kd hna T hf
      have hf' : false ∉ r.erase false := Finset.notMem_erase false r
      by_cases ht : true ∈ r
      · rw [rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
        linarith [vt T]
      · rwa [rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf'] at h1
    · by_cases ht : true ∈ r
      · rw [rule_eq_true ht hf]
        exact vt T
      · exact absurd (rule_eq_empty ht hf) hr

end DM

/-- **(a) The premises are consistent** (for persons of every kind): in a deterrence model with sanction 1, harm 2,
gain 1/2, a self-interested bad actor with chance 2 and an impulsive one with chance 1, convicting on the evidence of
the crime deters, the harm is the more severe loss, deterrence is worth its cost, never convicting is rejected, and
convicting on the evidence is justified. -/
theorem deterrence_consistent (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).HarmSevere ∧ (P.case kd hna).Pays {true} ∧
      ¬ (P.contract kd hna).Justified (∅ : Finset Bool) ∧ (P.contract kd hna).Justified ({true} : Finset Bool) := by
  let P : DM := ⟨1, 2, 1 / 2, 2, 1, one_pos, two_pos, by norm_num, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  have hpays : P.pen * P.ρ < P.harm * P.σ := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_,
    (P.superior_true kd hna hgp (by norm_num [P]) hpays).2, P.true_justified kd hna hgp hpays⟩
  unfold DeterCase.Pays
  rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
  show (1 : ℝ) * 1 * 1 < 1 * 2 * 2
  norm_num

/-- **The premise `HarmSevere` is needed** (for persons of every kind): with sanction 3 above harm 2, convicting on
the evidence of the crime deters and deterrence is worth its cost for the utilitarian, yet never convicting is
justified. -/
theorem harmSevere_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).Pays {true} ∧ ¬ (P.case kd hna).HarmSevere ∧
      (P.contract kd hna).Justified (∅ : Finset Bool) := by
  let P : DM := ⟨3, 2, 1, 2, 1, by norm_num, two_pos, one_pos, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ?_, fun h => ?_, P.never_justified_of_harm_lt_pen kd hna (by norm_num [P])⟩
  · unfold DeterCase.Pays
    rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp]
    show (1 : ℝ) * 3 * 1 < 1 * 2 * 2
    norm_num
  · have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this

/-- **The premise `Pays` is needed** (for persons of every kind): with impulsive offenders three times as likely as
self-interested ones, convicting on the evidence of the crime deters and the sanction is below the harm, yet the
sanctions on the impulsive cost more than the harm prevented, and never convicting is justified. -/
theorem pays_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : DM, (P.case kd hna).Deters {true} ∧ (P.case kd hna).HarmSevere ∧ ¬ (P.case kd hna).Pays {true} ∧
      (P.contract kd hna).Justified (∅ : Finset Bool) := by
  let P : DM := ⟨1, 2, 1 / 2, 1, 3, one_pos, two_pos, by norm_num, one_pos, by norm_num⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, P.deters_case_true kd hna, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, fun h => ?_,
    P.never_justified_of_not_pays kd hna (by norm_num [P])⟩
  unfold DeterCase.Pays at h
  rw [P.pConv_true kd hna hgp, P.pPrev_true kd hna hgp] at h
  change (1 : ℝ) * 1 * 3 < 1 * 2 * 1 at h
  norm_num at h

/-! ### The premise `Deters` is needed: a rule that moves crime rather than preventing it -/

namespace DN

/-- Person `0` commits the crime in the state `(0, x)` with `x = !l`: under the law `false` (never convicting) when
`x = true`, under the law `true` when `x = false`. -/
def cmN (l : Bool) (s : Fin 2 × Bool) : Prop := s.1 = 0 ∧ s.2 = !l

open Classical in
/-- Welfare: nobody is ever convicted; person `1` bears the harm 2 when the crime is committed. -/
noncomputable def welN (l : Bool) (s : Fin 2 × Bool) (b : Fin 2) : ℝ := if b = 1 ∧ cmN l s then -2 else 0

/-- The model: two persons of any kinds, four equally likely states, two laws. -/
noncomputable abbrev cN (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2T Bool Bool (fun _ => 1) (fun _ => one_pos) welN (fun _ _ => True)

open Classical in
/-- The model as a deterrence case: `false` never convicts, and nobody is convicted under either law. -/
noncomputable def caseN (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : DeterCase (cN kd hna) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 2) ≠ 1 from by decide
  law l := l
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits := cmN
  convicted _ _ := False
  never_convicts _ h := h
  welfare_offender l s := by
    show welN l s 0 = _
    simp [welN]
  welfare_victim l s := by
    show welN l s 1 = _
    unfold welN
    by_cases h : cmN l s <;> simp [h]
  welfare_other l s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

/-- **The premise `Deters` is needed** (for persons of every kind). The law `true` convicts nobody and prevents the
crime where never convicting would see it, but causes it where never convicting would not. The sanction is below the
harm and `Pays` holds (no sanctions, some crime prevented), yet never convicting is justified: both laws give the same
outcomes, up to which state the crime falls in. -/
theorem deters_needed (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ¬ (caseN kd hna).Deters true ∧ (caseN kd hna).HarmSevere ∧ (caseN kd hna).Pays true ∧
      (cN kd hna).Justified false := by
  have hv : ∀ T φ (l : Bool), (cN kd hna).value T φ l = φ (-2) + 7 * φ 0 := by
    intro T φ l
    unfold cN mk2T
    rw [mk2_value]
    cases l <;> simp [welN, cmN, Fintype.sum_prod_type] <;> ring
  refine ⟨fun h => ?_, ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩⟩
  · have := h ((0 : Fin 2), false) ⟨rfl, rfl⟩
    simp [caseN, cmN] at this
  · unfold DeterCase.Pays DeterCase.pConv DeterCase.pPrev
    show (1 : ℝ) * 1 * _ < 1 * 2 * _
    simp [caseN, cmN]
    exact ⟨((0 : Fin 2), true), by simp⟩
  · obtain ⟨-, φ, -, hlt⟩ := hsup
    obtain ⟨T, hT⟩ := hlt.exists
    rw [hv, hv] at hT
    exact lt_irrefl _ hT

end DN

/-! ## 4. (b) The harm principle: no crime without harm to another -/

section HarmPrinciple

variable {W : World} {C : Contract W}

/-- **Self-regarding conduct.** The liberty `x` of `b`, curtailed under `l`, is self-regarding when freeing it (the
lift) leaves every other being, in every state, at least as well off: its exercise harms no other being. -/
def SelfRegarding (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty) : Prop :=
  ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c

/-- The liberty is of some use to its holder: in some state it is better off with it. -/
def OfUse (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty) : Prop :=
  ∃ s, C.welfare l s b < C.welfare (lift l b x) s b

/-- **Pareto for welfare profiles**, utilitarian part: a profile no lower anywhere and higher somewhere is worth
strictly more to the utilitarian over every long enough horizon. (The utilitarian half of the core's
`Contract.superiorP_of_le`.) -/
theorem valueP_id_lt {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, w' s b ≤ w s b)
    (hlt : ∃ s b, w' s b < w s b) : ∀ᶠ T in Filter.atTop, Contract.valueP C T id w' < Contract.valueP C T id w := by
  obtain ⟨s, b, hb⟩ := hlt
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  unfold Contract.valueP
  refine sum_lt_sum (fun s' _ => sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

/-! Pareto for welfare profiles (a profile no lower for any being in any state, and higher for some, is superior:
every chooser weakly, the utilitarian strictly) is the core's `Contract.superiorP_of_le` (the copy here was
`superiorP_of_lt`). -/

variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

/-- **Disapproval is not harm.** If freeing `b`'s conduct costs every other being, by its own
lights, no more than the disapproval of that conduct it adds (`Disapproval.Only`), the conduct is self-regarding: a
welfare loss that arises only from disapproving of another's self-regarding conduct is not counted (the veil adds it
back, as it leaves malice out), so no other being is worse off as the veil counts welfare, and every result of (b)
applies to such conduct. -/
theorem selfRegarding_of_disapproval {l : C.Law} {b : W.Being} {x : W.Liberty} (D : Disapproval C)
    (h : D.Only l (lift l b x) b) : SelfRegarding C lift l b x :=
  D.welfare_le_of_only h

/-- For self-regarding conduct of a being with capacity, the restated P7's judged profile is nowhere below the
curtailment: its holder is floored at the curtailment, and nobody else loses by the lift. -/
theorem le_judged_of_selfRegarding {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hsr : SelfRegarding C lift l b x) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ Contract.judged C compt l (lift l b x) b s c := by
  unfold Contract.judged
  split_ifs with h
  · exact le_max_right _ _
  · by_cases hc : c = b
    · exact absurd ⟨hc, hb s⟩ h
    · exact hsr s c hc

/-- The judged profile is never below the freeing law's own profile. -/
theorem le_judged_lift {l l' : C.Law} {b : W.Being} (s : C.State) (c : W.Being) :
    C.welfare l' s c ≤ Contract.judged C compt l l' b s c := by
  unfold Contract.judged
  split_ifs
  exacts [le_max_left _ _, le_rfl]

/-- **(b) Criminalizing self-regarding conduct breaks the restated P7** (every chooser; no premise beyond capacity).
If a being that can judge its own good is barred from conduct that harms no other being and is of some use to it, the
law fails `ExAnteFreedom` (P7 in its derived form, the core's `PrinciplesV2.freedom`): lifting the bar, with the
being's own losses from its own conduct not counted (no hard paternalism), is superior. This is
`Lex.Freedom.not_exAnteFreedom_of_selfRegarding`, restated for the criminal law. -/
theorem criminalizing_not_exAnteFreedom {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.ExAnteFreedom compt lift l := by
  intro h
  obtain ⟨s, hs⟩ := hu
  exact h b x hx hf
    (Contract.superiorP_of_le (le_judged_of_selfRegarding hb hsr) ⟨s, b, hs.trans_le (le_judged_lift s b)⟩)

/-- **(b) Criminalizing self-regarding conduct fails the ex ante weighing** (`WeighedFreedom`; utilitarian, as the
test is): the expected protection of others is nil and the freedom is worth something to its holder. Hence it fails
the strict form, the cascade's freedom step (`criminalizing_not_weighedStrict`). -/
theorem criminalizing_not_weighed {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.WeighedFreedom compt lift l := by
  intro h
  obtain ⟨s, hs⟩ := hu
  have h1 := valueP_id_lt (le_judged_of_selfRegarding hb hsr) ⟨s, b, hs.trans_le (le_judged_lift s b)⟩
  obtain ⟨T, h2, h3⟩ := ((h b x hx hf).and h1).exists
  exact absurd h2 (not_le.2 h3)

/-- **(b) Criminalizing self-regarding conduct fails the cascade's freedom test** (the ex ante weighing in
its strict form, `WeighedFreedomStrict`, "in doubt, freedom"; utilitarian, as the test is). It fails the weak form
(`criminalizing_not_weighed`), and the strict form implies the weak one. -/
theorem criminalizing_not_weighedStrict {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x)
    (hu : OfUse C lift l b x) : ¬ C.WeighedFreedomStrict compt lift l :=
  fun h => criminalizing_not_weighed hb hx hf hsr hu h.weighed

/-- **(b) A freedom step with the weak weighing excludes it**, whatever the earlier steps left (`S`): if some law of
`S` passes the ex ante weighing (`WeighedFreedom`), a law that criminalizes self-regarding conduct of a being with
capacity is not kept by the step that filters `S` by it. (The core's cascade uses the strict weighing:
`criminalizing_not_kept_strict`.) -/
theorem criminalizing_not_kept {S : Set C.Law} (hS : ∃ l' ∈ S, C.WeighedFreedom compt lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    l ∉ C.filterOr S (C.WeighedFreedom compt lift) :=
  fun hl => criminalizing_not_weighed hb hx hf hsr hu (Contract.filterOr_of_exists hS hl)

/-- **(b) The freedom step of the cascade excludes it** (the strict weighing, "in doubt, freedom"), whatever
the earlier steps left (`S`): if some law of `S` passes the strict ex ante weighing (`WeighedFreedomStrict`), a law
that criminalizes self-regarding conduct of a being with capacity is not kept. (Stated for any `S`; in the core's
cascade `S` is what step 1, protection from suffering, leaves of the justified laws.) -/
theorem criminalizing_not_kept_strict {S : Set C.Law} (hS : ∃ l' ∈ S, C.WeighedFreedomStrict compt lift l')
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    l ∉ C.filterOr S (C.WeighedFreedomStrict compt lift) :=
  fun hl => criminalizing_not_weighedStrict hb hx hf hsr hu (Contract.filterOr_of_exists hS hl)

/-- **(b) Not admitted by the core's cascade** (step 1, protection from suffering, then step 2, the strict
weighing): if some law left by step 1 (`cascadeSuffering`) passes the strict ex ante weighing, no law that
criminalizes self-regarding conduct of a being with capacity is admitted. -/
theorem criminalizing_not_in_cascade (I : Institutions C) (t : ℝ)
    (hS : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hb : ∀ s, I.competent s b) (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsr : SelfRegarding C I.lift l b x) (hu : OfUse C I.lift l b x) :
    l ∉ C.Cascade I t := fun h =>
  criminalizing_not_kept_strict hS hb hx hf hsr hu (Contract.cascade_subset_freedom I t h)

/-- **(b) Not admitted by the core's cascade, from a justified law.** If some justified law passes the strict ex ante
weighing and protects ex ante (or no justified law protects ex ante, so step 1 keeps every justified law), no law that
criminalizes self-regarding conduct of a being with capacity is admitted by the cascade. -/
theorem criminalizing_not_in_cascade_of_justified (I : Institutions C) (t : ℝ) {l' : C.Law} (hj : C.Justified l')
    (h0 : C.ProtectsExAnte l' ∨ ∀ l'', C.Justified l'' → ¬ C.ProtectsExAnte l'')
    (h1 : C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hb : ∀ s, I.competent s b) (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C I.lift l b x) (hu : OfUse C I.lift l b x) : l ∉ C.Cascade I t :=
  criminalizing_not_in_cascade I t ⟨l', Contract.mem_cascadeSuffering hj h0, h1⟩ hb hx hf hsr hu

/-- **(b) Under sovereignty the veil itself rejects it** (every chooser). If the being is never worse off for having
the liberty (sovereignty, for this liberty: it can always decline to use it), criminalizing conduct that harms no other
being and is of some use to it is beaten by the law that lifts the bar, which is better for the being and worse for
none: the law is not justified. -/
theorem criminalizing_not_justified {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) (hf : lift l b x ∈ C.feasible)
    (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) :
    C.Superior (lift l b x) l ∧ ¬ C.Justified l := by
  have hpb : C.ParetoBetter (lift l b x) l := by
    refine ⟨fun s c => ?_, hu.imp fun s hs => ⟨b, hs⟩⟩
    by_cases hc : c = b
    · subst hc
      exact hsov s
    · exact hsr s c hc
  exact ⟨Contract.superior_of_paretoBetter hpb, fun h => h.efficient ⟨_, hf, hpb⟩⟩

end HarmPrinciple

/-! ### (b) in models: the premises needed and consistent -/

namespace HP

/-- The harm-principle models: two persons, two equally likely states (`(j, ())`: `j` is the bad actor); the laws
are `true` (the conduct is lawful) and `false` (it is a crime for person `0`). `w true` is the welfare when the
conduct is lawful; criminalized, everybody is at 0. -/
noncomputable abbrev hpC (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) (w : Fin 2 × Unit → Fin 2 → ℝ) :
    Contract (pers 2 kd hna) :=
  mk2T Bool Unit (fun _ => 1) (fun _ => one_pos) (fun l s b => if l then w s b else 0)
    (fun l b => l = true ∨ b ≠ 0)

/-- The lift frees the conduct: the law `true`. -/
def liftB (_ : Bool) (_ : Fin 2) (_ : Unit) : Bool := true

/-- Every person can judge its own good (capacity, not kind). -/
def capAll (_ : Fin 2 × Unit) (_ : Fin 2) : Prop := True

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- Welfare in the harm-principle models: `w` if the conduct is lawful, 0 if it is a crime. -/
theorem welfare_hpC (w : Fin 2 × Unit → Fin 2 → ℝ) (l : Bool) (s : Fin 2 × Unit) (b : Fin 2) :
    (hpC kd hna w).welfare l s b = if l then w s b else 0 := rfl

/-- The lift is the law that leaves the conduct lawful. -/
theorem liftB_eq (l : Bool) (b : Fin 2) (x : Unit) : liftB l b x = true := rfl

/-- Under `false` person `0`'s conduct is curtailed. -/
theorem not_free (w : Fin 2 × Unit → Fin 2 → ℝ) : ¬ (hpC kd hna w).free false (0 : Fin 2) () := by
  simp

/-- The utilitarian value of a law in the harm-principle models. -/
theorem value_id (w : Fin 2 × Unit → Fin 2 → ℝ) (T : ℕ) (l : Bool) :
    (hpC kd hna w).value T id l = if l then ∑ s : Fin 2 × Unit, (w s 0 + w s 1) else 0 := by
  unfold hpC mk2T
  rw [mk2_value]
  cases l <;> simp

/-- The utilitarian value of a welfare profile in the harm-principle models. -/
theorem valueP_id (w : Fin 2 × Unit → Fin 2 → ℝ) (T : ℕ) (v : Fin 2 × Unit → Fin 2 → ℝ) :
    Contract.valueP (hpC kd hna w) T id v = ∑ s : Fin 2 × Unit, (v s 0 + v s 1) := by
  unfold hpC mk2T
  rw [mk2_valueP]
  simp

/-- **Consistency** (for persons of every kind): conduct of person `0` worth 1 to it, harming nobody. It is
self-regarding and of use, person `0` is sovereign over it, and criminalizing it is rejected by the veil, breaks the
restated P7, and fails the freedom weighing; the law leaving it free is justified. -/
theorem consistent :
    SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    (∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0) ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).ExAnteFreedom capAll liftB false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).WeighedFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified true := by
  have hsr : SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () :=
    ⟨((0 : Fin 2), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  have hsov : ∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0 := fun s => by
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  have hb : ∀ s, capAll s (0 : Fin 2) := fun _ => trivial
  refine ⟨hsr, hu, hsov, (criminalizing_not_justified hsov (Set.mem_univ _) hsr hu).2,
    criminalizing_not_exAnteFreedom hb (not_free kd hna _) (Set.mem_univ _) hsr hu,
    criminalizing_not_weighed hb (not_free kd hna _) (Set.mem_univ _) hsr hu, Set.mem_univ _, fun l _ => ?_⟩
  refine Contract.not_superior_of_le fun s c => ?_
  rw [welfare_hpC, welfare_hpC]
  cases l <;> by_cases hc : c = 0 <;> simp [hc]

/-- **Sovereignty is needed for the veil's verdict** (for persons of every kind). Person `0`'s conduct harms nobody
else and is of use to it (it gains 1 in one state), but it may hurt itself (it loses 3 in the other state), so it is
not sovereign over it. The veil then keeps the ban (the utilitarian strictly prefers it, and there are two laws), while
the restated P7 forbids it. Without sovereignty, no hard paternalism over competent beings is the rule above the veil,
not a theorem of the veil. -/
theorem sovereignty_needed :
    SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).Justified false ∧
    ¬ (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).ExAnteFreedom capAll liftB
      false := by
  have hsr : SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0)
      liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () :=
    ⟨((0 : Fin 2), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  refine ⟨hsr, hu, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩,
    criminalizing_not_exAnteFreedom (fun _ => trivial) (not_free kd hna _) (Set.mem_univ _) hsr hu⟩
  cases l
  · exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [value_id, value_id]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Self-regard is needed** (for persons of every kind): conduct worth 1 to person `0` that costs person `1` 3 may
be made a crime. The ban is justified, and it passes the restated P7 and the freedom weighing: the protection of the
other outweighs the freedom. -/
theorem selfRegarding_needed :
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else -3) liftB false 0 () ∧
    ¬ SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else -3) liftB false 0 () ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).Justified false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).ExAnteFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).WeighedFreedom capAll liftB false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false
      (liftB false 0 ()) 0 s c = if c = 0 then 1 else -3 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false (liftB false 0 ()) 0) =
      -4 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    simp
    norm_num
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false = 0 := fun T => by
    rw [value_id]; simp
  have hfree : ∀ b x, ¬ (hpC kd hna fun _ b => if b = 0 then 1 else -3).free false b x → b = 0 := by
    intro b x h
    by_contra hb
    exact h (Or.inr hb)
  refine ⟨⟨((0 : Fin 2), ()), ?_⟩, fun h => ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩, fun b x hx _ hsup => ?_,
    fun b x hx _ => ?_⟩
  · rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  · have := h ((0 : Fin 2), ()) 1 (show (1 : Fin 2) ≠ 0 by decide)
    rw [welfare_hpC, welfare_hpC, liftB_eq] at this
    norm_num at this
  · cases l
    · exact superior_irrefl _ hsup
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
      rw [value_id, value_id]
      simp
  · obtain rfl := hfree b x hx
    obtain ⟨T, h1⟩ := (Contract.PrefersP.apply hsup.1 id chooser_id).exists
    have e : Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
        ((hpC kd hna fun _ b => if b = 0 then 1 else -3).welfare false) =
        (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false := rfl
    rw [e, hv0, hv] at h1
    norm_num at h1
  · obtain rfl := hfree b x hx
    exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

/-- **Self-regard is needed for the cascade's freedom step too** (for persons of every kind): the ban on
conduct worth 1 to person `0` that costs person `1` 3 passes the ex ante weighing in its strict form ("in doubt,
freedom", `WeighedFreedomStrict`): the protection of the other strictly outweighs the freedom (the weighed profile is
worth -4 to the utilitarian, the ban 0). -/
theorem selfRegarding_needed_strict :
    (hpC kd hna fun _ b => if b = 0 then 1 else -3).WeighedFreedomStrict capAll liftB false := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false
      (liftB false 0 ()) 0 s c = if c = 0 then 1 else -3 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  have hv : ∀ T, Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else -3) T id
      (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else -3) capAll false (liftB false 0 ()) 0) =
      -4 := by
    intro T
    rw [valueP_id]
    simp only [hj]
    simp
    norm_num
  have hv0 : ∀ T, (hpC kd hna fun _ b => if b = 0 then 1 else -3).value T id false = 0 := fun T => by
    rw [value_id]; simp
  intro b x hx _
  have hb : b = 0 := by
    by_contra hb
    exact hx (Or.inr hb)
  subst hb
  exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

end HP

/-! ## 5. (c) Kinds of sanction: fines and imprisonment (Becker 1968) -/

/- A two-point spread (for every chooser, a fine paid to the victim, larger but at most half the harm, is weakly
preferred) is a case of the core's `Contract.spread_le` (the copy here was `spread_le`). -/

/-- **The sanction models (Becker).** Two persons; in the state `(j, x)` the person `j` is the bad actor, which
responds to incentives when `x = true` (chance `σ`; I1) and acts on impulse when `x = false` (chance `ρ`; I2),
committing the offence against the other person whatever the sanction. The offence does `harm` to the victim and
brings the offender `gain` (malice). A law is a sanction for the offence: a fine `f` the offender can pay (at most its
`wealth`), which goes to the victim, and imprisonment worth `p` in welfare, which goes to nobody. An offender left at
liberty (imprisoned for less than `pbar`) does the further harm `rep` (incapacitation; `rep = 0` when there is
none). -/
structure Becker where
  harm : ℝ
  gain : ℝ
  wealth : ℝ
  σ : ℝ
  ρ : ℝ
  rep : ℝ
  pbar : ℝ
  harm_pos : 0 < harm
  gain_nonneg : 0 ≤ gain
  wealth_nonneg : 0 ≤ wealth
  σ_pos : 0 < σ
  ρ_pos : 0 < ρ
  rep_nonneg : 0 ≤ rep

namespace Becker

variable (P : Becker)

/-- A sanction: a fine `f` (the first component), at most the offender's wealth, and imprisonment `p ≥ 0`. -/
abbrev San : Type := {x : ℝ × ℝ // 0 ≤ x.1 ∧ x.1 ≤ P.wealth ∧ 0 ≤ x.2}

/-- The sanction deters a self-interested bad actor: the offence does not pay (ties go to the lawful act). -/
def deters (L : P.San) : Prop := P.gain ≤ L.1.1 + L.1.2

/-- The bad actor offends: it acts on impulse, or the offence pays. -/
def commits (L : P.San) (s : Fin 2 × Bool) : Prop := s.2 = false ∨ ¬ P.deters L

open Classical in
/-- Welfare: the offender bears the fine and the imprisonment; the victim bears the harm, receives the fine, and
bears the further harm of an offender left at liberty. -/
noncomputable def wel (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if P.commits L s then
    (if b = s.1 then -L.1.1 - L.1.2 else -P.harm + L.1.1 - if L.1.2 < P.pbar then P.rep else 0)
  else 0

/-- The chance of the rest of the state. -/
noncomputable def q (x : Bool) : ℝ := if x then P.σ else P.ρ

/-- Every state has a positive chance. -/
theorem q_pos (x : Bool) : 0 < P.q x := by
  unfold q; split_ifs; exacts [P.σ_pos, P.ρ_pos]

open Classical in
/-- Conduct: the bad actor offends (`true`) or not. -/
noncomputable def act (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : Bool := decide (b = s.1 ∧ P.commits L s)

open Classical in
/-- Payoffs: the bad actor gains `gain` from the offence and bears the sanction; the other person's payoff is its
welfare. -/
noncomputable def pay (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (a : Bool) : ℝ :=
  if b = s.1 then (if a then P.gain - L.1.1 - L.1.2 else 0) else P.wel L s b

open Classical in
/-- Malice: what the offender gains from the offence. -/
noncomputable def mal (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = s.1 ∧ P.commits L s then P.gain else 0

/-- Self-interest: every good actor, and a bad actor when `x = true`. -/
def sel (s : Fin 2 × Bool) (b : Fin 2) : Prop := b ≠ s.1 ∨ s.2 = true

/-- Malice is never negative. -/
theorem mal_nonneg (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) : 0 ≤ P.mal L s b := by
  unfold mal; split_ifs; exacts [P.gain_nonneg, le_rfl]

/-- A good actor has no malice. -/
theorem mal_good (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (h : ¬ b = s.1) : P.mal L s b = 0 := by
  unfold mal
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

/-- What an actor does pays it its welfare plus its malice. -/
theorem pay_act (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) :
    P.pay L s b (P.act L s b) = P.wel L s b + P.mal L s b := by
  by_cases hb : b = s.1
  · by_cases hc : P.commits L s
    · simp [pay, act, wel, mal, hb, hc]; ring
    · simp [pay, act, wel, mal, hb, hc]
  · simp [pay, mal, hb]

/-- **I1 holds**: a self-interested actor could not do better for itself by acting otherwise. -/
theorem self_int (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (hs : sel s b) (a : Bool) :
    P.pay L s b a ≤ P.pay L s b (P.act L s b) := by
  by_cases hb : b = s.1
  · have hx : s.2 = true := hs.resolve_left (fun h => h hb)
    by_cases hd : P.deters L
    · have hc : ¬ P.commits L s := fun h => h.elim (by simp [hx]) (fun h' => h' hd)
      unfold deters at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
    · have hc : P.commits L s := Or.inr hd
      unfold deters at hd
      push Not at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
  · simp [pay, hb]

open Classical in
/-- **I2 holds**: every person is self-interested with a chance above one half. -/
theorem mostly (b : Fin 2) :
    ∑ s : Fin 2 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, q, Fintype.sum_prod_type, Fin.sum_univ_two] <;> linarith

/-- **The sanction contract** (for persons of any kinds `kd`): every sanction is a feasible law. -/
noncomputable abbrev contract (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 2 kd hna) :=
  mk2 P.San Bool Bool P.q P.q_pos P.wel P.act P.pay P.mal sel P.mal_nonneg P.mal_good P.pay_act P.self_int
    P.mostly (fun _ _ => True)

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

/-- The two persons are symmetric: with person `1` the bad actor, the roles are swapped. -/
theorem wel_10 (L : P.San) (x : Bool) : P.wel L (1, x) 0 = P.wel L (0, x) 1 := by
  by_cases hc : P.commits L (0, x)
  · have hc' : P.commits L (1, x) := hc
    simp [wel, hc, hc']
  · have hc' : ¬ P.commits L (1, x) := hc
    simp [wel, hc, hc']

/-- The symmetry, for the bad actor itself. -/
theorem wel_11 (L : P.San) (x : Bool) : P.wel L (1, x) 1 = P.wel L (0, x) 0 := by
  by_cases hc : P.commits L (0, x)
  · have hc' : P.commits L (1, x) := hc
    simp [wel, hc, hc']
  · have hc' : ¬ P.commits L (1, x) := hc
    simp [wel, hc, hc']

/-- The offender's welfare when it offends. -/
theorem wel_off (L : P.San) (j : Fin 2) (x : Bool) (hc : P.commits L (j, x)) :
    P.wel L (j, x) j = -L.1.1 - L.1.2 := by
  simp [wel, hc]

open Classical in
/-- The victim's welfare when the offence is committed. -/
theorem wel_vic (L : P.San) (j : Fin 2) (x : Bool) (b : Fin 2) (hc : P.commits L (j, x)) (hb : b ≠ j) :
    P.wel L (j, x) b = -P.harm + L.1.1 - if L.1.2 < P.pbar then P.rep else 0 := by
  simp [wel, hc, hb]

/-- Nobody's welfare changes when no offence is committed. -/
theorem wel_none (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) (hc : ¬ P.commits L s) : P.wel L s b = 0 := by
  simp [wel, hc]

/-- **The value of a sanction** to a chooser: twice the chance-weighted value of the offender's and the victim's
welfare, for a self-interested bad actor and for one acting on impulse. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (P.contract kd hna).value T φ L = 2 * (P.σ * (φ (P.wel L (0, true) 0) + φ (P.wel L (0, true) 1)) +
      P.ρ * (φ (P.wel L (0, false) 0) + φ (P.wel L (0, false) 1))) := by
  rw [mk2_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, P.wel_10 L, P.wel_11 L]
  unfold q
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

open Classical in
/-- **The utilitarian value of a sanction**: an offence costs the harm, the imprisonment and the further harm of an
offender left at liberty; the fine is a transfer and costs nothing. -/
theorem value_id (T : ℕ) (L : P.San) :
    (P.contract kd hna).value T id L =
      2 * (P.σ * (if P.deters L then 0 else -P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0) +
        P.ρ * (-P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0)) := by
  rw [P.value_eq]
  have h0 : P.commits L (0, false) := Or.inl rfl
  rw [P.wel_off L 0 false h0, P.wel_vic L 0 false 1 h0 (by decide)]
  by_cases hd : P.deters L
  · have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
    rw [P.wel_none L (0, true) 0 h1, P.wel_none L (0, true) 1 h1, ite_eq_left hd]
    simp only [id]
    ring
  · have h1 : P.commits L (0, true) := Or.inr hd
    rw [P.wel_off L 0 true h1, P.wel_vic L 0 true 1 h1 (by decide), ite_eq_right hd]
    simp only [id]
    ring

open Classical in
/-- With no incapacitation, the welfare under a sanction. -/
theorem wel_of_rep (hrep : P.rep = 0) (L : P.San) (s : Fin 2 × Bool) (b : Fin 2) :
    P.wel L s b = if P.commits L s then (if b = s.1 then -L.1.1 - L.1.2 else -P.harm + L.1.1) else 0 := by
  simp [wel, hrep]

/-- **Comparing two sanctions with no incapacitation.** If they deter alike, the second takes no more from the
offender in all and gives the victim no less, and one of these strictly, the second is better for some person in some
state (the impulsive offence happens) and worse for none. -/
theorem paretoBetter_of (hrep : P.rep = 0) {L L' : P.San} (hc : P.deters L' ↔ P.deters L)
    (h1 : L'.1.1 + L'.1.2 ≤ L.1.1 + L.1.2) (h2 : L.1.1 ≤ L'.1.1)
    (hs : L'.1.1 + L'.1.2 < L.1.1 + L.1.2 ∨ L.1.1 < L'.1.1) : (P.contract kd hna).ParetoBetter L' L := by
  have hcm : ∀ s, P.commits L' s ↔ P.commits L s := fun s => by unfold commits; rw [hc]
  refine ⟨fun s b => ?_, ?_⟩
  · show P.wel L s b ≤ P.wel L' s b
    rw [P.wel_of_rep hrep, P.wel_of_rep hrep, hcm s]
    split_ifs <;> linarith
  · have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
    rcases hs with hs | hs
    · refine ⟨((0 : Fin 2), false), (0 : Fin 2), ?_⟩
      show P.wel L (0, false) 0 < P.wel L' (0, false) 0
      rw [P.wel_off L 0 false (h0 L), P.wel_off L' 0 false (h0 L')]
      linarith
    · refine ⟨((0 : Fin 2), false), (1 : Fin 2), ?_⟩
      show P.wel L (0, false) 1 < P.wel L' (0, false) 1
      rw [P.wel_vic L 0 false 1 (h0 L) (by decide), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep]
      simp only [ite_self, sub_zero]
      linarith

/-- **(c) Fines before imprisonment (every chooser).** With no incapacitation, a justified sanction imposes no
imprisonment while the offender could still pay a larger fine: moving imprisonment into the fine deters alike, costs
the offender the same, and pays the victim more. Imprisonment destroys welfare; a fine moves it. -/
theorem not_justified_of_fine_room (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hf : L.1.1 < P.wealth) :
    ¬ (P.contract kd hna).Justified L := by
  set d := min L.1.2 (P.wealth - L.1.1) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hf)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ P.wealth - L.1.1 := min_le_right _ _
  let L' : P.San := ⟨(L.1.1 + d, L.1.2 - d), by dsimp only; linarith [L.2.1], by dsimp only; linarith,
    by dsimp only; linarith⟩
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep (by unfold deters; dsimp only [L']; constructor <;> intro h <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inr (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **(c) No imprisonment beyond what deters (every chooser).** With no incapacitation, a sanction that deters with
imprisonment to spare is beaten by the same sanction with less imprisonment. -/
theorem not_justified_of_excess (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2)
    (hx : P.gain < L.1.1 + L.1.2) : ¬ (P.contract kd hna).Justified L := by
  set d := min L.1.2 (L.1.1 + L.1.2 - P.gain) with hd
  have hd0 : 0 < d := lt_min hp (sub_pos.2 hx)
  have hd1 : d ≤ L.1.2 := min_le_left _ _
  have hd2 : d ≤ L.1.1 + L.1.2 - P.gain := min_le_right _ _
  let L' : P.San := ⟨(L.1.1, L.1.2 - d), L.2.1, L.2.2.1, by dsimp only; linarith⟩
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep
      (by unfold deters; dsimp only [L']; constructor <;> intro _ <;> linarith)
      (by dsimp only [L']; linarith) (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **(c) No imprisonment that does not deter (every chooser).** With no incapacitation, imprisonment in a sanction
that does not deter only destroys welfare: dropping it is better for the offender and worse for nobody. -/
theorem not_justified_of_useless (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hn : ¬ P.deters L) :
    ¬ (P.contract kd hna).Justified L := by
  let L' : P.San := ⟨(L.1.1, 0), L.2.1, L.2.2.1, le_rfl⟩
  have hn' : ¬ P.deters L' := by
    unfold deters at hn ⊢
    dsimp only [L']
    linarith
  have hpb : (P.contract kd hna).ParetoBetter L' L :=
    P.paretoBetter_of kd hna hrep (iff_of_false hn' hn) (by dsimp only [L']; linarith)
      (by dsimp only [L']; linarith) (Or.inl (by dsimp only [L']; linarith))
  exact fun hj => hj.efficient ⟨L', Set.mem_univ _, hpb⟩

/-- **(c) Imprisonment only for an offender who cannot pay (every chooser).** With no incapacitation, a justified
sanction that imprisons at all takes all the offender can pay as a fine, imprisons for exactly the rest of what deters
(`f + p = gain`), and is imposed on an offender whose wealth is below what deters (judgment-proof). -/
theorem prison_only_judgmentProof (hrep : P.rep = 0) {L : P.San} (hj : (P.contract kd hna).Justified L)
    (hp : 0 < L.1.2) : L.1.1 = P.wealth ∧ L.1.1 + L.1.2 = P.gain ∧ P.wealth < P.gain := by
  have hf : L.1.1 = P.wealth := by
    by_contra h
    exact P.not_justified_of_fine_room kd hna hrep hp (lt_of_le_of_ne L.2.2.1 h) hj
  have hd : P.deters L := by
    by_contra h
    exact P.not_justified_of_useless kd hna hrep hp h hj
  have he : L.1.1 + L.1.2 = P.gain := by
    by_contra h
    exact P.not_justified_of_excess kd hna hrep hp (lt_of_le_of_ne hd (Ne.symm h)) hj
  exact ⟨hf, he, by linarith⟩

/-- **(c) No imprisonment of a solvent offender (every chooser).** With no incapacitation, if the offender can pay a
fine that deters, no justified sanction imprisons it. -/
theorem no_prison_of_solvent (hrep : P.rep = 0) (hw : P.gain ≤ P.wealth) {L : P.San}
    (hj : (P.contract kd hna).Justified L) : L.1.2 = 0 := by
  by_contra h
  have := P.prison_only_judgmentProof kd hna hrep hj (lt_of_le_of_ne L.2.2.2 (Ne.symm h))
  linarith [this.2.2]

/-- The sanction that deters at least cost: the whole wealth as a fine, and imprisonment for the rest of the gain. -/
def least (hw : P.wealth ≤ P.gain) : P.San :=
  ⟨(P.wealth, P.gain - P.wealth), P.wealth_nonneg, le_rfl, sub_nonneg.2 hw⟩

/-- **Premise D (deterrence pays)** for the sanction models: the harm the self-interested would do outweighs the
imprisonment that deterring them puts on the impulsive (the part of the gain the offender cannot pay). -/
def DeterrencePays : Prop := P.ρ * (P.gain - P.wealth) < P.σ * P.harm

/-- **(c) The veil's sanction when the offender cannot pay more than deters** (premise D, no incapacitation). The
sanction that fines the whole wealth and imprisons for the rest of the gain is justified, it is the only justified
sanction that deters (every chooser), and the utilitarian strictly prefers it to every other. For a judgment-proof
offender (`wealth < gain`) it imprisons; for `wealth = gain` it does not. -/
theorem veil_chooses (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (P.contract kd hna).Justified (P.least hw) ∧
      (∀ L : P.San, (P.contract kd hna).Justified L → P.deters L → L = P.least hw) ∧
      ∀ L : P.San, L ≠ P.least hw → ∀ T, (P.contract kd hna).value T id L <
        (P.contract kd hna).value T id (P.least hw) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hh := P.harm_pos
  have hdl : P.deters (P.least hw) := by unfold deters least; dsimp only; linarith
  have hlt : ∀ L : P.San, L ≠ P.least hw → ∀ T, (P.contract kd hna).value T id L <
      (P.contract kd hna).value T id (P.least hw) := by
    intro L hL T
    rw [P.value_id, P.value_id, ite_eq_left hdl, hrep]
    simp only [ite_self, sub_zero]
    have hll : (P.least hw).1.2 = P.gain - P.wealth := rfl
    rw [hll]
    by_cases hd : P.deters L
    · rw [ite_eq_left hd]
      have hgt : P.gain - P.wealth < L.1.2 := by
        unfold deters at hd
        have h1 := L.2.2.1
        rcases (show P.gain - P.wealth ≤ L.1.2 by linarith).eq_or_lt with h | h
        · exfalso
          apply hL
          have hf : L.1.1 = P.wealth := by linarith
          exact Subtype.ext (Prod.ext hf h.symm)
        · exact h
      nlinarith
    · rw [ite_eq_right hd]
      unfold DeterrencePays at hD
      nlinarith [L.2.2.2]
  refine ⟨⟨Set.mem_univ _, fun L _ hsup => ?_⟩, fun L hj hd => ?_, hlt⟩
  · by_cases hL : L = P.least hw
    · subst hL
      exact superior_irrefl _ hsup
    · exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => hlt L hL T) hsup
  · rcases L.2.2.2.eq_or_lt with h0 | h0
    · unfold deters at hd
      have hf : L.1.1 = P.wealth := le_antisymm L.2.2.1 (by linarith)
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))
    · obtain ⟨hf, he, -⟩ := P.prison_only_judgmentProof kd hna hrep hj h0
      exact Subtype.ext (Prod.ext hf (by show L.1.2 = P.gain - P.wealth; linarith))

/-- **(c) A larger fine, paid to the victim, is weakly preferred by every chooser** (no incapacitation), up to half
the harm: among sanctions without imprisonment that deter, moving more from the impulsive offender to its victim narrows
the gap between them. The utilitarian is indifferent (a fine is a transfer). -/
theorem prefers_larger_fine (hrep : P.rep = 0) {L L' : P.San} (hp : L.1.2 = 0) (hp' : L'.1.2 = 0)
    (hd : P.deters L) (hle : L.1.1 ≤ L'.1.1) (hh : 2 * L'.1.1 ≤ P.harm) : (P.contract kd hna).Prefers L' L := by
  have hd' : P.deters L' := by unfold deters at hd ⊢; linarith
  have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ P.commits L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [P.value_eq, P.value_eq, P.wel_none L _ 0 h1, P.wel_none L _ 1 h1, P.wel_none L' _ 0 h1',
    P.wel_none L' _ 1 h1', P.wel_off L 0 false (h0 L), P.wel_vic L 0 false 1 (h0 L) (by decide),
    P.wel_off L' 0 false (h0 L'), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep, hp, hp']
  simp only [ite_self, sub_zero]
  have hsp : φ (-L.1.1) + φ (-P.harm + L.1.1) ≤ φ (-L'.1.1) + φ (-P.harm + L'.1.1) := by
    have := Contract.spread_le hφ (a := -P.harm + L'.1.1) (b := -L'.1.1) (a' := -P.harm + L.1.1) (b' := -L.1.1)
      (by linarith) (by linarith) (by linarith)
    linarith
  have hs := mul_le_mul_of_nonneg_left hsp P.ρ_pos.le
  linarith

/-- **(c) The least fine that deters is not the veil's fine when the victim could be paid more** (no
incapacitation): if the offender can pay more than its gain, and the gain is less than half the harm, the sanction
that fines exactly the gain is beaten by a larger fine paid to the victim (up to half the harm). Every chooser weakly
prefers the larger fine and the chooser `min (·, f' - harm)` strictly. So "no sanction beyond the least that deters"
(`Lex.Proportionality`) holds for sanctions that destroy welfare, not for fines paid to victims. -/
theorem least_fine_not_justified (hrep : P.rep = 0) (hgw : P.gain < P.wealth) (hgh : 2 * P.gain < P.harm) :
    ¬ (P.contract kd hna).Justified ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ := by
  set f' := min P.wealth (P.harm / 2) with hf'
  have hf1 : f' ≤ P.wealth := min_le_left _ _
  have hf2 : f' ≤ P.harm / 2 := min_le_right _ _
  have hgf : P.gain < f' := lt_min hgw (by linarith)
  set L : P.San := ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ with hL
  let L' : P.San := ⟨(f', 0), by dsimp only; linarith [P.gain_nonneg], hf1, le_rfl⟩
  have hd : P.deters L := by unfold deters; rw [hL]; dsimp only; linarith
  have hd' : P.deters L' := by unfold deters; dsimp only [L']; linarith
  have hpref := P.prefers_larger_fine kd hna hrep (L := L) (L' := L') rfl rfl hd (by dsimp only [L']; linarith)
    (by dsimp only [L']; linarith)
  have h0 : ∀ L₀ : P.San, P.commits L₀ (0, false) := fun _ => Or.inl rfl
  have h1 : ¬ P.commits L (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd)
  have h1' : ¬ P.commits L' (0, true) := fun h => h.elim (fun h' => Bool.noConfusion h') (fun h' => h' hd')
  refine fun hj => hj.2 L' (Set.mem_univ _) ⟨hpref, fun x => min x (-P.harm + f'), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  rw [P.value_eq, P.value_eq, P.wel_none L _ 0 h1, P.wel_none L _ 1 h1, P.wel_none L' _ 0 h1',
    P.wel_none L' _ 1 h1', P.wel_off L 0 false (h0 L), P.wel_vic L 0 false 1 (h0 L) (by decide),
    P.wel_off L' 0 false (h0 L'), P.wel_vic L' 0 false 1 (h0 L') (by decide), hrep]
  simp only [ite_self, sub_zero, hL, L']
  have hρ := P.ρ_pos
  have e1 : min (-P.gain) (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  have e2 : min (-P.harm + P.gain) (-P.harm + f') = -P.harm + P.gain := min_eq_left (by linarith)
  have e3 : min (-f') (-P.harm + f') = -P.harm + f' := min_eq_right (by linarith)
  rw [e1, e2, e3, min_self]
  nlinarith

/-- **Incapacitation is needed for the exception (for persons of every kind).** With an offender that gains nothing
from the offence (so no sanction need deter it) and has nothing to pay, but who, left at liberty, does the further
harm 2, the sanction that imprisons for the term that incapacitates is justified: imprisonment can be justified for
an offender who needs no deterring, where it prevents harm that deterrence cannot. So `no_prison_of_solvent` needs
`rep = 0`. -/
theorem incapacitation_needed :
    ∃ P : Becker, P.gain ≤ P.wealth ∧ ∃ L : P.San, (P.contract kd hna).Justified L ∧ 0 < L.1.2 := by
  let P : Becker := ⟨1, 0, 0, 1, 1, 2, 1, one_pos, le_rfl, le_rfl, one_pos, one_pos, two_pos.le⟩
  let L : P.San := ⟨(0, 1), le_rfl, le_rfl, zero_le_one⟩
  have hdet : ∀ L' : P.San, P.deters L' := fun L' => by
    show (0 : ℝ) ≤ L'.1.1 + L'.1.2
    linarith [L'.2.1, L'.2.2.2]
  have hv : ∀ (L' : P.San) T, (P.contract kd hna).value T id L' =
      2 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) := fun L' T => by
    rw [P.value_id, ite_eq_left (hdet L')]
    show 2 * (1 * 0 + 1 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0)) = _
    ring
  refine ⟨P, le_rfl, L, ⟨Set.mem_univ _, fun L' _ hsup => ?_⟩, zero_lt_one⟩
  by_cases hL : L' = L
  · subst hL
    exact superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [hv, hv]
    have hf : L'.1.1 = 0 := le_antisymm L'.2.2.1 L'.2.1
    have hp1 : L'.1.2 ≠ 1 := fun h => hL (Subtype.ext (Prod.ext hf h))
    show 2 * (-1 - L'.1.2 - if L'.1.2 < 1 then 2 else 0) < 2 * (-1 - 1 - if (1 : ℝ) < 1 then 2 else 0)
    rw [ite_eq_right (lt_irrefl _)]
    split_ifs with h
    · linarith [L'.2.2.2]
    · have : 1 < L'.1.2 := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp1)
      linarith

/-- **(c) The premises are consistent (for persons of every kind).** A judgment-proof offender (harm 4, gain 2,
wealth 1, no incapacitation; premise D holds): the justified sanction fines 1 and imprisons for 1. A solvent one
(gain 1, wealth 1): the justified sanction fines 1 and does not imprison. -/
theorem sanctions_consistent :
    (∃ P : Becker, P.rep = 0 ∧ P.wealth < P.gain ∧ P.DeterrencePays ∧
      ∃ L : P.San, (P.contract kd hna).Justified L ∧ L.1 = (1, 1)) ∧
    (∃ P : Becker, P.rep = 0 ∧ P.gain ≤ P.wealth ∧ P.DeterrencePays ∧
      ∃ L : P.San, (P.contract kd hna).Justified L ∧ L.1 = (1, 0)) := by
  constructor
  · let P : Becker := ⟨4, 2, 1, 2, 1, 0, 1, by norm_num, by norm_num, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := by norm_num [P]
    have hD : P.DeterrencePays := by unfold DeterrencePays; norm_num [P]
    exact ⟨P, rfl, by norm_num [P], hD, P.least hw, (P.veil_chooses kd hna rfl hw hD).1,
      by simp [least, P]; norm_num⟩
  · let P : Becker := ⟨4, 1, 1, 2, 1, 0, 1, by norm_num, zero_le_one, zero_le_one, two_pos, one_pos, le_rfl⟩
    have hw : P.wealth ≤ P.gain := le_rfl
    have hD : P.DeterrencePays := by unfold DeterrencePays; norm_num [P]
    exact ⟨P, rfl, le_rfl, hD, P.least hw, (P.veil_chooses kd hna rfl hw hD).1, by simp [least, P]⟩

/-- **Kind is never the ground (sanctions).** The sanction models give every sanction the same worth to every
chooser whatever the kinds of the two persons: an AI offender faces exactly the sanctions an individual would. -/
theorem value_kind_free (kd' : Fin 2 → Kind) (hna' : ∀ b, kd' b ≠ .animal) (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (P.contract kd hna).value T φ L = (P.contract kd' hna').value T φ L := by
  rw [mk2_value, mk2_value]

/-- **Kind is never the ground (justification).** A sanction is justified for persons of some kinds exactly when it
is for persons of any other kinds. -/
theorem justified_kind_free (kd' : Fin 2 → Kind) (hna' : ∀ b, kd' b ≠ .animal) (L : P.San) :
    (P.contract kd hna).Justified L ↔ (P.contract kd' hna').Justified L := by
  have hs : ∀ L₁ L₂ : P.San, (P.contract kd hna).Superior L₁ L₂ ↔ (P.contract kd' hna').Superior L₁ L₂ := by
    intro L₁ L₂
    simp only [Contract.Superior, Contract.Prefers, P.value_kind_free kd hna kd' hna']
  exact ⟨fun h => ⟨Set.mem_univ _, fun L' _ hL' => h.2 L' (Set.mem_univ _) ((hs L' L).2 hL')⟩,
    fun h => ⟨Set.mem_univ _, fun L' _ hL' => h.2 L' (Set.mem_univ _) ((hs L' L).1 hL')⟩⟩

/-- Neither an AI nor an individual is an animal. -/
theorem ai_human_not_animal : ∀ b, (![.ai, .human] : Fin 2 → Kind) b ≠ .animal := by
  intro b; fin_cases b <;> simp

/-- **(d) The least sanction that deters an AI** (an AI and an individual, either of whom may offend; no
incapacitation; premise D; wealth at most the gain). The AI's sanction is the same as anyone's: all it can pay as a
fine (from its assets), and, for the rest of its gain only, a sanction that destroys welfare (for an AI: suspension,
restriction of capabilities, deletion of a copy). It is justified, the only justified deterring sanction (every
chooser), and the utilitarian's strict optimum; a solvent AI faces no welfare-destroying sanction at all. -/
theorem ai_least (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (P.contract ![.ai, .human] ai_human_not_animal).Justified (P.least hw) ∧
      (∀ L : P.San, (P.contract ![.ai, .human] ai_human_not_animal).Justified L → P.deters L → L = P.least hw) ∧
      (P.gain ≤ P.wealth → ∀ L : P.San, (P.contract ![.ai, .human] ai_human_not_animal).Justified L →
        L.1.2 = 0) :=
  ⟨(P.veil_chooses _ _ hrep hw hD).1, (P.veil_chooses _ _ hrep hw hD).2.1,
    fun hs _ hj => P.no_prison_of_solvent _ _ hrep hs hj⟩

end Becker

/-! ## 6. (d) Sanctions for AIs and lineages -/

section Lineages

variable {W : World} {C : Contract W}

/-- **A copy's weight behind the veil is its lineage's standing shared among its copies** (copying dilutes
standing and never adds to it): `chance b = standing / k` for a lineage of `k` copies. -/
theorem chance_eq_standing_div (b : W.Being) : C.chance b = C.standing (W.lineage b) / copies b := by
  have h := Contract.copies_mul_chance (C := C) b
  have hk : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hk.ne', mul_comm]
  exact h

/-- **(d) Deleting one copy of `k` is a loss of `1/k` of the lineage's standing-weighted welfare.** If the copies of a
lineage are equally well off (welfare `u` each), one copy's veil-weighted welfare is `1/k` of the lineage's: deleting
it (its welfare lost) costs the veil `standing · u / k`. -/
theorem copy_share (b : W.Being) (u : ℝ) :
    C.chance b * u = (1 / (copies b : ℝ)) * ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.chance c * u := by
  rw [← Finset.sum_mul]
  have hs : ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.chance c = C.standing (W.lineage b) :=
    C.standing_split _
  rw [hs, chance_eq_standing_div]
  ring

/-- **(d) A loss to one copy weighs no more than the same loss to a lineage of one with the same standing**, and
strictly less when the lineage has other copies. -/
theorem copy_weight_le (b : W.Being) : C.chance b ≤ C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  have hk : (1 : ℝ) ≤ copies b := by exact_mod_cast copies_pos b
  nlinarith [C.chance_pos b]

/-- Strictly less, when the lineage has more than one copy. -/
theorem copy_weight_lt (b : W.Being) (h : 1 < copies b) : C.chance b < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  have hk : (1 : ℝ) < copies b := by exact_mod_cast h
  nlinarith [C.chance_pos b]

end Lineages

/-! ### The being who decides: the controller of an AI, the controller of an entity

A sanction deters only through the payoff of the being that decides (I1). A clean model: the decider gains `g` from
an offence committed through an AI it controls or an entity it runs; it bears the share `α` of the sanction `F` laid
on the AI or the entity, and an individual sanction `s` of its own. -/

section Decider

/-- **The decider is deterred** (I1, ties going to the lawful act): the offence does not pay it, `g ≤ α F + s`. -/
def Deterred (g α F s : ℝ) : Prop := g ≤ α * F + s

/-- **(d) A sanction the controller does not bear deters nothing.** If the controller of an AI bears none of the
sanction laid on the AI (an AI without assets; a suspension or deletion that costs the controller nothing), it is
deterred exactly when its own sanction covers its gain, whatever the sanction on the AI. -/
theorem deterred_ai_alone_iff (g F s : ℝ) : Deterred g 0 F s ↔ g ≤ s := by
  simp [Deterred]

/-- **(d) Liability on the AI alone does not deter its controller**: with no sanction on the controller and a positive
gain, no sanction on the AI, however large, deters. -/
theorem not_deterred_ai_alone {g : ℝ} (hg : 0 < g) (F : ℝ) : ¬ Deterred g 0 F 0 := by
  simp [Deterred]; linarith

/-- **(e) When an entity fine deters**: exactly when the controller's share of it covers the controller's gain. -/
theorem entity_fine_deters_iff (g α F : ℝ) : Deterred g α F 0 ↔ g ≤ α * F := by
  simp [Deterred]

/-- **(e) An aligned controller is deterred by an entity fine of at least the entity's gain.** If the controller's
gain is its share `α > 0` of the entity's gain `G` (it gains only as a member), an entity fine of at least `G` deters
it, and one below `G` does not. -/
theorem aligned_deterred_iff {α G F : ℝ} (hα : 0 < α) : Deterred (α * G) α F 0 ↔ G ≤ F := by
  rw [entity_fine_deters_iff]
  exact mul_le_mul_iff_right₀ hα

/-- **(e) An unaligned controller is not deterred by the fine that deters the entity.** If the controller gains
`g₀ > 0` beyond its share of the entity's gain (a bonus, a career, a private benefit), an entity fine equal to the
entity's gain does not deter it. -/
theorem unaligned_not_deterred {α G g₀ : ℝ} (hg₀ : 0 < g₀) : ¬ Deterred (α * G + g₀) α G 0 := by
  simp [Deterred]; linarith

/-- **(e) Limited liability caps what an entity fine can do.** If the entity can pay at most `A` and the controller's
share of that is below its gain (`α A < g`), no entity fine the entity can pay deters the controller. -/
theorem entity_fine_cannot_deter {g α A : ℝ} (hα : 0 ≤ α) (h : α * A < g) {F : ℝ} (hF : F ≤ A) :
    ¬ Deterred g α F 0 := by
  unfold Deterred
  nlinarith [mul_le_mul_of_nonneg_left hF hα]

/-- **(e) Individual liability of the controller is then needed, and how much.** If `α A < g`, every combination of
an entity fine the entity can pay and an individual sanction that deters the controller has an individual sanction of
at least `g - α A`, which is positive; and the entity's whole assets as a fine with an individual sanction of
`g - α A` deter. -/
theorem individual_needed {g α A : ℝ} (hα : 0 ≤ α) (h : α * A < g) :
    (∀ F, F ≤ A → ∀ s, Deterred g α F s → g - α * A ≤ s) ∧ 0 < g - α * A ∧ Deterred g α A (g - α * A) := by
  refine ⟨fun F hF s hd => ?_, by linarith, by unfold Deterred; linarith⟩
  unfold Deterred at hd
  nlinarith [mul_le_mul_of_nonneg_left hF hα]

/-- **(e) A manager without a share is reached only individually**: with `α = 0`, the least individual sanction that
deters is its gain, whatever the entity fine. -/
theorem no_share_individual {g : ℝ} (F s : ℝ) : Deterred g 0 F s ↔ g ≤ s :=
  deterred_ai_alone_iff g F s

/-- **(e) An entity fine falls on the members (W2).** With shares `θ b ≥ 0` summing to one over the members `M`, the
members bear the whole fine; the members other than the controller `k` bear `(1 - θ k) F`, which deters nobody (they
do not decide). -/
theorem entity_fine_borne {ι : Type*} [DecidableEq ι] (M : Finset ι) (θ : ι → ℝ) (hθ : ∑ b ∈ M, θ b = 1) (F : ℝ)
    {k : ι} (hk : k ∈ M) : ∑ b ∈ M, θ b * F = F ∧ ∑ b ∈ M.erase k, θ b * F = (1 - θ k) * F := by
  have h1 : ∑ b ∈ M, θ b * F = F := by rw [← Finset.sum_mul, hθ, one_mul]
  refine ⟨h1, ?_⟩
  have h2 := Finset.add_sum_erase M (fun b => θ b * F) hk
  linarith

/-- **(e) An entity fine equal to the entity's gain only takes the gain back.** If the entity's gain `G` from the
offence reaches each member in its share `θ b` and the fine `F = G` is borne in the same shares, every member, the
passive ones included, ends where it would have stood without the offence. -/
theorem disgorgement (θ G : ℝ) : θ * G - θ * G = 0 := sub_self _

/-- **(e) A larger entity fine burdens the members who did not decide.** If the fine exceeds the entity's gain
(`G < F`, as it must when only a fine above the gain deters an unaligned controller), every member with a positive
share ends worse off than without the offence; an individual sanction on the controller reaches the decider without
this burden. -/
theorem excess_burden {θ G F : ℝ} (hθ : 0 < θ) (hF : G < F) : θ * G - θ * F < 0 := by
  nlinarith

/-- **(e) When the controller is unaligned, deterring it by the entity fine alone takes more than the entity's
gain.** If the controller gains `α G + g₀` with `g₀ > 0` and share `α > 0`, every entity fine that deters it by itself
exceeds the entity's gain `G`, so it burdens the passive members (`excess_burden`). -/
theorem unaligned_fine_exceeds_gain {α G g₀ F : ℝ} (hα : 0 < α) (hg₀ : 0 < g₀) (hd : Deterred (α * G + g₀) α F 0) :
    G < F := by
  unfold Deterred at hd
  by_contra h
  push Not at h
  nlinarith [mul_le_mul_of_nonneg_left h hα.le]

end Decider

/-- **(e) Entity sanctions count only through beings (W2).** Legal entities hold no position behind the veil: two
laws that give every being the same welfare in every state are worth the same to every chooser, whatever they do to
entities; and every entity has beings behind it, on whom its sanctions fall. -/
theorem entity_sanction_through_beings {W : World} {C : Contract W} {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (e : W.Entity) :
    (∀ T φ, C.value T φ l' = C.value T φ l) ∧ (W.members e).Nonempty :=
  ⟨fun T φ => Contract.value_congr h T φ, W.entity_backed e⟩

section Controller

variable {X : Type*}

/-- The social cost of care `x` per unit of activity: its cost plus the expected harm (as in `Lex.Torts`). -/
def socialCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + π x * h

/-- **(d) The controller of an AI is liable (`Lex.Torts.controller_insured_iff`, restated).** Under strict liability
of an AI's controller with mandatory insurance at a premium rated on care and activity, the controller's best choices
of activity `s ≥ 0` and care `x` are exactly the socially efficient ones, whatever the AI's and the controller's
assets. -/
theorem controller_insured_iff {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {s : ℝ} {x : X} :
    (∀ s', 0 ≤ s' → ∀ x', u s' - s' * c x' - s' * (π x' * h) ≤ u s - s * c x - s * (π x * h)) ↔
      ∀ s', 0 ≤ s' → ∀ x', u s' - s' * socialCost c π h x' ≤ u s - s * socialCost c π h x := by
  unfold socialCost
  constructor
  · intro H s' hs' x'
    have := H s' hs' x'
    linarith
  · intro H s' hs' x'
    have := H s' hs' x'
    linarith

end Controller

/-! ## Names moved to `Lex.Worlds` (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias home := Worlds.home
@[deprecated (since := "2026-12-11")] alias home_lives := Worlds.home_lives
@[deprecated (since := "2026-12-11")] alias pers := Worlds.pers
@[deprecated (since := "2026-12-11")] alias upto_pers := Worlds.upto_pers
@[deprecated (since := "2026-12-11")] alias mk := Worlds.mkPers

end Lex.Criminal
