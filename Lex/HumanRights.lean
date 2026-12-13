/-
Lex.HumanRights: the constitution's rights for every being in every polity; review above the polity; exhaustion of
local remedies as subsidiarity; derogation in emergencies, never from the rights ranked above the contract; individual
complaint; refugees (non-refoulement a fortiori from the migration weighing, exclusion by conduct only, burden sharing
by tradable quotas with transfers, displacement by climate).

Moved (the old names remain as deprecated aliases at the end of this file): `BadTogether` (holders
bad together) and the derogation tools of §4 (`Derogation`, `honestE`, `abuseMass` and their lemmas) with the order of
decision with further rules (`OrderR` and its lemmas) into the core, namespace `Lex.Contract`; the `within_*` lemmas
(reviews by holders bad together) into Lex.Checks; the four-individual model builder (`Models.mk`, `mk_pBad`,
`mk_badMinority`, `mk_upto`, `mk_expWelfare`) into Lex.Worlds as `Worlds.Four`; `Models.sum_erase_univ` into the core
as `Lex.sum_erase_univ`. The names below are read with those homes.

Articles 008.30 and 008.34. Imports Lex.Defences (it brings Lex.PersonalRights, with Lex.Lineages,
Lex.Corporations, Lex.CriminalProcedure, Lex.Courts and the core), Lex.International and Lex.Checks. Lex.Accountability (emergency powers), Lex.Subsidiarity, Lex.Suffering, Lex.Elections and Lex.Policing are
cited, not imported: nothing of theirs is needed in the proofs. "Every chooser" means every increasing concave
valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says so. "Clean" means a statement about
real numbers (expected losses), with no veil.

WHAT IS DERIVED (general axiom system unless a clean model or a model is named)
1. One catalogue in every polity (§1, 008.34(a)). By G2 every government is bad with the same chance, so a review of
   the government's acts is worth its cost in one polity exactly when it is in another with the same harm and cost
   (`worth_same_everywhere`, `review_everywhere`): no ground protects the beings of one polity less. Standing is no
   provision of any law (V), so no law, an emergency law included, withdraws recognition as a person
   (`standing_everywhere`). The polity has no weight of its own (`International.value_by_polity`,
   `International.justified_iff_of_welfare`, cited).
2. Review above the polity (§2, 008.34(b)). A review by an office whose holder turns bad whenever the government's does
   (`BadTogether`: a court the government appoints, pays and can remove; premise L of Lex.Corporations gives it for
   copies, `badTogether_of_lineage`) prevents nothing (`within_gain_zero`): every chooser weakly prefers no such
   review (`within_prefers_none`), it is never superior (`within_not_superior`), and with any cost it is rejected
   (`within_rejected`). A review by an independent holder prevents `(p - q) H̄`, `q` the chance both are bad
   (`gain_eq_corr`), so a less correlated reviewer prevents more (`less_correlated_prevents_more`), and with
   independent holders, a progressive cost and `c̄ < p (1 - p) H̄` it is superior (`above_superior`). From the veil
   under Lex.Checks' premise with common control, every polity's government is checked by an office outside its
   control (`justified_review_outside`, from `Checks.justified_checkedC`).
3. Exhaustion of local remedies as subsidiarity (§3, 008.34(c); clean). Local court first (cost `cL`, fails with chance
   `qL`), then the court above (cost `cS`, residual harm `pS H`), against direct application:
   exhaustion costs no more iff `cL ≤ (1 - qL)(pS H + cS)` (`exhaust_le_direct_iff`, strict form
   `exhaust_lt_direct_iff`); it never protects less (`exhaust_residual_le`); an ineffective local remedy (`qL = 1`,
   common control) only adds its cost (`exhaust_ineffective`; the veil form is `within_rejected`); the court above is
   worth adding after the local one iff `cS < (1 - pS) H` (`supra_stage_worth_iff`); under G (`qL = pS = p`) the
   condition reads `cL ≤ (1 - p)(p H + cS)` (`exhaust_under_G`).
4. Derogation (§4, 008.34(d)). `Derogation`: an emergency power lets the office held by `o` do an act once an emergency
   (`E`) is declared by the office held by `d`; a good holder uses it only in a real emergency (`honest s`), a bad one
   whenever it is declared (`abuse`). Utilitarian, exactly: the rule wins iff `honestE < abuseMass · A`
   (`Derogation.netGain_eq`, `Derogation.util_iff`); every chooser where the losses are deep
   (`Derogation.rule_superior`). Declared by the user itself or by an office under its control (`BadTogether o d`), a
   derogation is PersonalRights' exception confined to emergencies (`Derogation.toException`): its abuse is the full
   `pBad o · A` (`abuseMass_of_together`) and its honest use no more (`honestE_le`), so the rule beats it wherever it
   beats the standing exception (`Derogation.rule_superior_of_standard`) and above the bound
   (`Derogation.rule_superior_above_bound`). An independent declarer cuts the abused weight to the user's bad states
   in real emergencies plus those it shares with the declarer (`abuseMass_le_union`, about `p ε + p²`); where the honest
   use exceeds that, the rule is not superior (`Derogation.not_rejected`). The rights ranked above the contract admit no
   derogation at all:
   `OrderR` (the order of decision with further rules beside the paternalism rules) admits only laws that meet them
   (`orderR_no_derogation`, `orderR_justifiedWithin`, `orderR_nonempty`, `orderR_univ`).
5. Individual complaint (§5, 008.34(e)). With the same cost, review on the complaint of the being acted on is better
   for some and worse for none than review only on a government's complaint, which by I is lodged only when it pays the
   government (`Complaint.prefers`, `Complaint.superior`, `Complaint.stateOnly_not_justified`).
6. Refugees (§6, 008.30). Premise `Refuge`: the mover is never worse off admitted, admission spares it at least the
   harm `H` it escapes, and the others' expected loss at their standing is at most `H` at its standing. Then return
   fails the cascade's strict freedom step (`return_fails_freedom_step`, utilitarian as the step is) and is dropped by
   the cascade (`return_not_in_cascade`): non-refoulement a fortiori from I-4. With transfers among those affected
   (burden sharing), every chooser rejects return where the escaped harm exceeds the receivers' costs
   (`return_rejected_with_sharing`). Persecution is suffering: where admission spares it and gives no being as much
   expected suffering, return fails step 1 and the cascade drops it (`return_fails_step0`,
   `return_not_in_cascade_step0`). Exclusion by status (origin, kind, group) is rejected under premise K
   (`exclusion_by_status_rejected`); a mover is bad with a resident's chance (`International.mover_risk_same`). The
   weighing sees only the harm, never its cause: a being displaced by climate with the same harm has the same claim
   (`same_harm_same_claim`). Burden sharing (clean): with quadratic hosting costs, the allocation at equal marginal
   cost (what a market in quotas reaches) costs less than any other allocation of the same total by exactly
   `Σ κ_i (q_i - q*_i)² / 2` (`hostCost_gap`, `hostCost_le`, `hostCost_lt`, `market_clears`); with transfers, fixed
   quotas costing more are rejected by every chooser (`quotas_not_justified`).

PREMISES, EACH CONSISTENT AND NEEDED (§7: models over four individuals, one bad actor per state, so G3 holds in each,
`mk_badMinority`)
- `Refuge`: consistent (`refuge_premise`, `refuge_model`: return fails the freedom step, is not justified, admission
  is); needed (`danger_model`: where the mover's admission costs the others more than the harm it escapes, no `H`
  meets the premise, return passes the strict freedom step and is justified: exclusion by conduct).
- `Derogation` with a self-declared emergency: consistent (`derog_self_model`: the rule is superior); the declaring
  office's dependence is needed for "never derogate" (`derog_indep_model`: with an independent declarer the derogation
  is justified).
- `BadTogether`: consistent (`BadTogether.refl`; `badTogether_of_lineage`); needed: with independent holders the
  review prevents `p (1 - p) H̄` (`gain_eq_corr`; Lex.Checks' `TwoOffices` models).
- `Complaint`: consistent with a strict gain (`complaint_model`).
- The clean models: `exhaust_example`, `quota_example`.

NOT DERIVABLE, AND THE RANK
- "Never derogate" from the prohibitions the code derives but does not rank (forced labour, killing or damaging a
  substrate in bad hands, alteration of a mind, forfeiture by status): derived where the declaring office is the user
  or under its control, and above the bound; with an independent declarer below the bound the veil admits a
  derogation (`Derogation.not_rejected`, `derog_indep_model`). Not ranked (no rule is added above the contract); stated as derived.
- Return of an excluded (dangerous) being to torture: not decided by the rule against torture, which bans torture by
  officials, not exposure to it; decided by step 1 and the freedom weighing (`return_fails_step0`).
- How a refugee's own choice of destination enters the quota market (Moraga–Rapoport's matching) is not derived.
- Whether the review above the polity is a court of the level above or of a neighbouring polity: the veil gives "an
  office outside the government's control"; "above" follows from recusal (Lex.Courts `recusal_superior`: a
  neighbour's court has a stake in cases between the polities) and subsidiarity (the smallest level that reaches the
  beings of both). Stated in words, not proved here.

CHOICES MADE
1. Absolute (non-derogable) rights: the ranked rules (the paternalism rules, the rule against torture, the rule
   against killing an innocent to save others) admit no derogation (`OrderR`); the derived prohibitions admit none
   where derived; the remaining case is stated as derived.
2. Exhaustion is required only of effective remedies (a local court not under the government's control).
3. Non-refoulement covers every harm of the size escaped, whatever its cause (climate included).
4. Tradable quotas with transfers are the DEFAULT for burden sharing.
-/
import Lex.Defences
import Lex.International
import Lex.Checks

open Finset Filter

namespace Lex.HumanRights

open Contract

/-! ## 1. One catalogue in every polity (008.34(a)) -/

section Universal

variable {W : World} {C : Contract W}

/-- **The same review is worth the same in every polity (G2).** Two reviews of two polities' governments, each by an
independent holder (offices filled by separate channels), with costs that do not depend on the state: if the expected
cost per unit of chance and the harm a bad government would do, weighted by the chance of being each being it acts on,
are the same, then one review is worth its cost exactly when the other is. By G2 every government is bad with the same
chance, so the catalogue of protected rights is the same in every polity: no polity's beings are protected less. -/
theorem worth_same_everywhere {holder : C.Office → W.Being} {lA lA' lB lB' : C.Law}
    (RA : Checks.Remedy C holder lA lA') (RB : Checks.Remedy C holder lB lB')
    (haA : W.actor (holder RA.acting)) (hcA : W.actor (holder RA.checking))
    (haB : W.actor (holder RB.acting)) (hcB : W.actor (holder RB.checking))
    (hiA : Checks.Independent C (holder RA.acting) (holder RA.checking))
    (hiB : Checks.Independent C (holder RB.acting) (holder RB.checking))
    (κA κB : W.Being → ℝ) (hκA : ∀ s b, RA.cost s b = κA b) (hκB : ∀ s b, RB.cost s b = κB b)
    (hcost : ∑ b ∈ RA.affected, C.chance b * κA b = ∑ b ∈ RB.affected, C.chance b * κB b)
    (hharm : RA.harmMass = RB.harmMass) : RA.Worth ↔ RB.Worth := by
  rw [RA.worth_iff_indep haA hcA hiA κA hκA, RB.worth_iff_indep haB hcB hiB κB hκB, hcost, hharm,
    Checks.badChance_eq haA haB]

/-- **A review justified for one polity's beings is superior for another's alike (every chooser).** Under the
hypotheses of `worth_same_everywhere`, if the review of polity A's government is worth its cost, the review of polity
B's, with a progressive cost, is superior: every chooser weakly prefers it and the utilitarian strictly. -/
theorem review_everywhere {holder : C.Office → W.Being} {lA lA' lB lB' : C.Law}
    (RA : Checks.Remedy C holder lA lA') (RB : Checks.Remedy C holder lB lB')
    (haA : W.actor (holder RA.acting)) (hcA : W.actor (holder RA.checking))
    (haB : W.actor (holder RB.acting)) (hcB : W.actor (holder RB.checking))
    (hiA : Checks.Independent C (holder RA.acting) (holder RA.checking))
    (hiB : Checks.Independent C (holder RB.acting) (holder RB.checking))
    (κA κB : W.Being → ℝ) (hκA : ∀ s b, RA.cost s b = κA b) (hκB : ∀ s b, RB.cost s b = κB b)
    (hcost : ∑ b ∈ RA.affected, C.chance b * κA b = ∑ b ∈ RB.affected, C.chance b * κB b)
    (hharm : RA.harmMass = RB.harmMass) (hwA : RA.Worth) (hpB : RB.Progressive) : C.Superior lB' lB :=
  RB.superior hpB ((worth_same_everywhere RA RB haA hcA haB hcB hiA hiB κA κB hκA hκB hcost hharm).1 hwA)

/-- **Recognition as a person everywhere, under every law.** A being's weight behind the veil is its chance, which is
positive and is no provision of any law: every law, an emergency law included, is valued with every being counted at
that weight. No law can withdraw a being's standing, so recognition as a person admits no derogation. -/
theorem standing_everywhere (l : C.Law) (b : W.Being) (T : ℕ) (φ : ℝ → ℝ) :
    0 < C.chance b ∧ C.value T φ l = ∑ c ∈ W.upto T, C.chance c * Contract.expect C φ l c :=
  ⟨C.chance_pos b, Contract.value_eq T φ l⟩

end Universal

/-! ## 2. Review above the polity (008.34(b)) -/

section Review

variable {W : World} {C : Contract W}

/-- **Copies are bad together** (Lex.Corporations' premise L): a court staffed by a copy of the government's lineage
turns bad with the government. -/
theorem badTogether_of_lineage (hL : Corporations.LineageControl C) {a d : W.Being}
    (h : W.lineage a = W.lineage d) : BadTogether C a d :=
  fun s hs => (hL.together s a d h).1 hs

variable {holder : C.Office → W.Being} {l l' : C.Law}

/-- **What a review prevents, by correlation.** Its expected gain is the chance that the government is bad less the
chance that both it and the reviewer are bad, times the harm weighted by the chance of being each being acted on. -/
theorem gain_eq_corr (R : Checks.Remedy C holder l l') :
    R.gain = (Checks.mass C (C.bad · (holder R.acting)) -
      Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.harmMass := by
  rw [R.gain_eq, R.mass_stops]

/-- **A less correlated reviewer prevents more.** Two reviews of the same government with the same harm: the one whose
reviewer is less often bad together with the government prevents at least as much. A court above the polity (filled by
a separate channel) is less correlated with the government than a court it controls. -/
theorem less_correlated_prevents_more {l₁ l₁' l₂ l₂' : C.Law} (R₁ : Checks.Remedy C holder l₁ l₁')
    (R₂ : Checks.Remedy C holder l₂ l₂') (hact : holder R₁.acting = holder R₂.acting)
    (hH : R₁.harmMass = R₂.harmMass) (hH0 : 0 ≤ R₂.harmMass)
    (hq : Checks.mass C (fun s => C.bad s (holder R₂.acting) ∧ C.bad s (holder R₂.checking)) ≤
      Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₁.checking))) :
    R₁.gain ≤ R₂.gain := by
  rw [gain_eq_corr R₁, gain_eq_corr R₂, hH, hact]
  rw [hact] at hq
  exact mul_le_mul_of_nonneg_right (by linarith) hH0

/-- **Review above the polity is superior where worth its cost (every chooser).** A review of a government's acts by an
independent holder, with a progressive cost that does not depend on the state, is superior to none when its expected
cost is below `p (1 - p) H̄` (Lex.Checks' exact condition). -/
theorem above_superior (R : Checks.Remedy C holder l l') (hp : R.Progressive)
    (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b)
    (hlt : ∑ b ∈ R.affected, C.chance b * κ b <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass) :
    C.Superior l' l :=
  R.superior hp ((R.worth_iff_indep ha hc hind κ hκ).2 hlt)

/-- The offices of the polity whose government holds `og`: those whose holders are under common control with the
government's holder (its courts and officials, appointed and paid by it). -/
def OfPolity (K : Control C) (holder : C.Office → W.Being) (og o : C.Office) : Prop :=
  K.Same (holder o) (holder og)

/-- **Under P3 with common control, every government is checked from outside its polity.** -/
theorem review_outside {K : Control C} (h : C.CheckedC holder K l) (og : C.Office) :
    ∃ o', ¬ OfPolity K holder og o' ∧ C.checks l o' og :=
  h.1 og

/-- **Review outside the polity, derived from the veil (every chooser).** Under Lex.Checks' premise read with common
control (wherever no check by a holder under different control exists, a feasible law adds one, worth its cost and
progressive), every justified law lets every polity's government be stopped by an office outside its control. -/
theorem justified_review_outside {K : Control C} (hl : C.Justified l) (P : Checks.CheckPremiseC C holder K)
    (og : C.Office) : ∃ o', ¬ OfPolity K holder og o' ∧ C.checks l o' og :=
  review_outside (Checks.justified_checkedC hl P) og

end Review

/-! ## 3. Exhaustion of local remedies as subsidiarity (008.34(c); clean) -/

section Exhaustion

/-- **Direct application** to the court above, per violation: the residual harm `pS H` (the court above is bad with
chance `pS`) and its cost `cS`. -/
def directLoss (pS H cS : ℝ) : ℝ := pS * H + cS

/-- **Exhaustion first**: the local court (cost `cL`) fails with chance `qL`; then the court above, as in
`directLoss`. -/
def exhaustLoss (qL pS H cL cS : ℝ) : ℝ := cL + qL * (pS * H + cS)

/-- **The local court alone**: residual harm `qL H` and its cost `cL`. -/
def localLoss (qL H cL : ℝ) : ℝ := qL * H + cL

/-- **Exhaustion costs no more than direct application exactly when the local remedy's cost is at most what it saves**:
the share `1 - qL` of cases it settles, each sparing the harm left by the court above and the court's cost. -/
theorem exhaust_le_direct_iff (qL pS H cL cS : ℝ) :
    exhaustLoss qL pS H cL cS ≤ directLoss pS H cS ↔ cL ≤ (1 - qL) * (pS * H + cS) := by
  have e : exhaustLoss qL pS H cL cS - directLoss pS H cS = cL - (1 - qL) * (pS * H + cS) := by
    unfold exhaustLoss directLoss; ring
  constructor <;> intro h <;> linarith

/-- The strict form: exhaustion is strictly better exactly when the local remedy costs strictly less than it saves. -/
theorem exhaust_lt_direct_iff (qL pS H cL cS : ℝ) :
    exhaustLoss qL pS H cL cS < directLoss pS H cS ↔ cL < (1 - qL) * (pS * H + cS) := by
  have e : exhaustLoss qL pS H cL cS - directLoss pS H cS = cL - (1 - qL) * (pS * H + cS) := by
    unfold exhaustLoss directLoss; ring
  constructor <;> intro h <;> linarith

/-- **Exhaustion never protects less.** The harm it leaves, `qL pS H`, is at most what direct application leaves. -/
theorem exhaust_residual_le {qL pS H : ℝ} (_hq0 : 0 ≤ qL) (hq1 : qL ≤ 1) (hpH : 0 ≤ pS * H) :
    qL * (pS * H) ≤ pS * H := by
  nlinarith

/-- **An ineffective local remedy only adds its cost.** Where the local court fails whenever the government is bad
(`qL = 1`: a court under the government's control, `BadTogether`), requiring it first is strictly worse than going
straight to the court above. The veil's form is `within_rejected`. -/
theorem exhaust_ineffective {pS H cL cS : ℝ} (hcL : 0 < cL) :
    directLoss pS H cS < exhaustLoss 1 pS H cL cS := by
  unfold directLoss exhaustLoss; linarith

/-- **The court above is worth adding after the local one** exactly when its cost is below the harm it corrects
(`(1 - pS) H`), wherever the local court sometimes fails (`0 < qL`). -/
theorem supra_stage_worth_iff {qL pS H cL cS : ℝ} (hq : 0 < qL) :
    exhaustLoss qL pS H cL cS < localLoss qL H cL ↔ cS < (1 - pS) * H := by
  have e : localLoss qL H cL - exhaustLoss qL pS H cL cS = qL * ((1 - pS) * H - cS) := by
    unfold localLoss exhaustLoss; ring
  constructor
  · intro h
    have : 0 < qL * ((1 - pS) * H - cS) := by linarith
    have := (pos_iff_pos_of_mul_pos this).1 hq
    linarith
  · intro h
    have : 0 < qL * ((1 - pS) * H - cS) := mul_pos hq (by linarith)
    linarith

/-- **Exhaustion under G.** With an independent local court and the court above each bad with the chance `p` of every
actor (G2), exhaustion costs no more than direct application exactly when `cL ≤ (1 - p)(p H + cS)`. -/
theorem exhaust_under_G (p H cL cS : ℝ) :
    exhaustLoss p p H cL cS ≤ directLoss p H cS ↔ cL ≤ (1 - p) * (p * H + cS) :=
  exhaust_le_direct_iff p p H cL cS

end Exhaustion

/-! ## 4. Derogation in emergencies (008.34(d))

Moved to the core, with the old names as deprecated aliases at the end of this file:
`Contract.Derogation` (an emergency derogation under G, beside `Contract.Exception`), `Contract.honestE`,
`Contract.abuseMass`, `Derogation.netGain_eq`, `util_iff`, `rule_superior`, `not_rejected`, `toException`,
`rule_superior_of_standard`, `rule_superior_above_bound`, `Contract.abuseMass_of_together`, `abuseMass_le`,
`abuseMass_le_union`, `honestE_le`; and the order of decision with further ranked rules, `Contract.OrderR`, with
`orderR_univ`, `orderR_nonempty`, `orderR_justifiedWithin`, `orderR_no_derogation`. -/

/-! ## 5. Individual complaint (008.34(e)) -/

section Complaint

variable {W : World} {C : Contract W}

open Classical in
/-- **Review on individual complaint against review on a government's complaint only.** `l0` has no review above the
polity. Under `lI` the being acted on can bring the act before the review, and it does whenever the review would stop
the act (its own interest, I; the cost paid from general revenue). Under `lS` only a polity's government can, and by I
it does so only when that pays the government (`lodgedS`). The review stops the act in the states `stops` (its holder
is good, the acting one bad); both laws cost the same (`cost`). -/
structure Complaint (C : Contract W) (lI lS l0 : C.Law) where
  stops : C.State → Prop
  lodgedS : C.State → Prop
  harm : W.Being → ℝ
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  welfare_I : ∀ s b, C.welfare lI s b = C.welfare l0 s b + (if stops s then harm b else 0) - cost s b
  welfare_S : ∀ s b, C.welfare lS s b = C.welfare l0 s b + (if stops s ∧ lodgedS s then harm b else 0) - cost s b

namespace Complaint

variable {lI lS l0 : C.Law}

/-- Under individual complaint every being is at least as well off, in every state. -/
theorem welfare_le (K : Complaint C lI lS l0) (s : C.State) (b : W.Being) : C.welfare lS s b ≤ C.welfare lI s b := by
  rw [K.welfare_I, K.welfare_S]
  by_cases h1 : K.stops s
  · by_cases h2 : K.lodgedS s
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
      linarith [K.harm_nonneg b]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

/-- **Every chooser weakly prefers individual complaint.** -/
theorem prefers (K : Complaint C lI lS l0) : C.Prefers lI lS := prefers_of_le K.welfare_le

/-- **Individual complaint is superior (every chooser weakly, the utilitarian strictly)** wherever, in some state, the
review would stop an act harming some being that no government brings. -/
theorem superior (K : Complaint C lI lS l0) (h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) :
    C.Superior lI lS := by
  refine superior_of_paretoBetter ⟨K.welfare_le, ?_⟩
  obtain ⟨s, b, h1, h2, h3⟩ := h
  refine ⟨s, b, ?_⟩
  rw [K.welfare_I, K.welfare_S, ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
  linarith

/-- **Review on a government's complaint only is not justified** where individual complaint is feasible and the
review would stop some harmful act no government brings. -/
theorem stateOnly_not_justified (K : Complaint C lI lS l0) (hI : lI ∈ C.feasible)
    (h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) :
    ¬ C.Justified lS :=
  not_justified_of_superior hI (K.superior h)

end Complaint

end Complaint

/-! ## 6. Refugees (008.30) -/

section Refugees

variable {W : World} {C : Contract W}

open Classical in
/-- **Premise: refuge.** `l` keeps (or returns) the mover `b` where it faces a harm; `l'` admits it. The mover is
never worse off admitted (it can always leave: sovereignty), admission spares it in expectation at least the harm `H`
it escapes, and, over every long enough horizon, the others' expected loss from its admission, each at its standing,
is at most `H` at the mover's standing: the mover's own conduct does not make its admission dangerous. The cause of
the harm (persecution, war, climate) does not enter. -/
structure Refuge (C : Contract W) (l l' : C.Law) (b : W.Being) (H : ℝ) : Prop where
  sov : ∀ s, C.welfare l s b ≤ C.welfare l' s b
  escapes : H ≤ C.expWelfare l' b - C.expWelfare l b
  bounded : ∀ᶠ T in atTop,
    ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) ≤ C.chance b * H

/-- **Non-refoulement, a fortiori from the migration weighing** (utilitarian, as the cascade's freedom step is). Under
premise refuge, the law that returns the mover fails the strict freedom step: the protection it gives the others
never strictly exceeds the mover's gain, which includes the harm it escapes. -/
theorem return_fails_freedom_step (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} {H : ℝ}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible) (hR : Refuge C l (L.lift l b x) b H) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, h1, h2, h3⟩ := ((h b x hx hf).and ((eventually_ge_atTop (W.gen b)).and hR.bounded)).exists
  have key := (International.migration_passes_strict_iff L.competent hR.sov h2).1 h1
  have := mul_le_mul_of_nonneg_left hR.escapes (C.chance_pos b).le
  linarith

/-- **The cascade drops the return** whenever some law left by step 1 passes the strict freedom step. -/
theorem return_not_in_cascade (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} {H : ℝ} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hR : Refuge C l (I.lift l b x) b H) : l ∉ Cascade C I t :=
  fun hl => return_fails_freedom_step I.toLiberties hx hf hR (cascade_freedom hex hl)

open Classical in
/-- **With burden sharing, every chooser rejects the return.** Let the transfers premise hold for the admitting law
among a group `G` that contains the mover (premise R: its gains can be shared out by budget-balanced transfers). If in
every state admission gains the mover at least `H s` and costs the rest of `G` at most `H s` in all, strictly less in
some state, and leaves everyone outside `G` no worse off, the returning law is not justified. -/
theorem return_rejected_with_sharing {G : Finset W.Being} {l l' : C.Law} {b : W.Being} {H : C.State → ℝ}
    (hR : Redistributable C G l') (hb : b ∈ G) (hout : ∀ s c, c ∉ G → C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ s, H s ≤ C.welfare l' s b - C.welfare l s b)
    (hloss : ∀ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s)
    (hstrict : ∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) : ¬ C.Justified l := by
  have hdiff : ∀ s, total C G l' s - total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := by
    intro s
    unfold Contract.total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb,
      Finset.sum_sub_distrib]
    ring
  refine not_justified_of_redistribution hR hout (fun s => ?_) ?_
  · have := hdiff s
    linarith [hgain s, hloss s]
  · obtain ⟨s, hs⟩ := hstrict
    refine ⟨s, ?_⟩
    have := hdiff s
    linarith [hgain s]

/-- **Persecution is suffering: step 1 against the return.** If admission spares the mover some suffering in some
state, the mover does not consent to its return, it expects more under admission, and under admission no being's
expected suffering reaches the mover's under return, the returning law fails protection from suffering ex ante. -/
theorem return_fails_step0 {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ ProtectsExAnte C l :=
  Contract.not_protectsExAnte_of hl' hless hnc hexp hno

/-- **Step 1 binds first**: where some justified law protects from suffering ex ante, the cascade drops a return that
does not, before the freedom weighing, and whatever the mover's standing (standing does not discount suffering). -/
theorem return_not_in_cascade_step0 (I : Institutions C) (t : ℝ) (h : ∃ l', C.Justified l' ∧ ProtectsExAnte C l')
    {l : C.Law} (hl : ¬ ProtectsExAnte C l) : l ∉ Cascade C I t :=
  Contract.not_mem_cascade_of_not_protects I t h hl

/-- **Exclusion by conduct only (every chooser).** Excluding a being as such (by origin, kind or group: "a danger")
is rejected where a rule against its conduct, proved in court, protects the others as well (premise K of
Lex.PersonalRights): by G2 the being is good in some state, where exclusion harms it and protects no one. The
exclusion clauses of refugee law are rules of conduct (serious crimes proved). -/
theorem exclusion_by_status_rejected {lF lK : C.Law} {b : W.Being} (h : PersonalRights.ConductSuffices C lF lK b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lF :=
  PersonalRights.forfeiture_rejected h hK

open Classical in
/-- **The weighing sees the harm, never its cause.** Two movers with the same chance behind the veil, the same expected
gain from moving and the same expected losses to the others: a restriction passes the strict freedom step for one
exactly when it does for the other. A being displaced by climate has the claim of a being persecuted with the same
harm. -/
theorem same_harm_same_claim (compt : C.State → W.Being → Prop) {l l₁ l₂ : C.Law} {b₁ b₂ : W.Being} {T : ℕ}
    (h₁ : ∀ s, C.welfare l s b₁ ≤ C.welfare l₁ s b₁) (h₂ : ∀ s, C.welfare l s b₂ ≤ C.welfare l₂ s b₂)
    (hT₁ : W.gen b₁ ≤ T) (hT₂ : W.gen b₂ ≤ T) (hch : C.chance b₁ = C.chance b₂)
    (hg : C.expWelfare l₁ b₁ - C.expWelfare l b₁ = C.expWelfare l₂ b₂ - C.expWelfare l b₂)
    (hp : ∑ c ∈ (W.upto T).erase b₁, C.chance c * (C.expWelfare l c - C.expWelfare l₁ c) =
      ∑ c ∈ (W.upto T).erase b₂, C.chance c * (C.expWelfare l c - C.expWelfare l₂ c)) :
    valueP C T id (judged C compt l l₁ b₁) < C.value T id l ↔
      valueP C T id (judged C compt l l₂ b₂) < C.value T id l := by
  rw [International.migration_passes_strict_iff compt h₁ hT₁, International.migration_passes_strict_iff compt h₂ hT₂,
    hch, hg, hp]

end Refugees

/-! ### Burden sharing: tradable quotas with transfers (clean, then the veil) -/

section Quotas

/-- The total cost of hosting the allocation `q` among the polities `P`, each with a quadratic cost `κ i q i² / 2`. -/
noncomputable def hostCost {ι : Type*} (P : Finset ι) (κ q : ι → ℝ) : ℝ := ∑ i ∈ P, κ i * q i ^ 2 / 2

/-- **The cost gap of an allocation** (exact). If `q*` equalizes the marginal costs (`κ i q* i = m` for every polity, as
trade in quotas at the price `m` does) and `q` hosts the same total, then `q` costs more than `q*` by exactly
`Σ κ i (q i - q* i)² / 2`. -/
theorem hostCost_gap {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hq : ∀ i ∈ P, κ i * q' i = m)
    (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) :
    hostCost P κ q - hostCost P κ q' = ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 := by
  have h1 : ∑ i ∈ P, κ i * q' i * (q i - q' i) = 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hq i hi], ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self,
      mul_zero]
  unfold hostCost
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i ∈ P, κ i * q i ^ 2 / 2 - κ i * q' i ^ 2 / 2 =
      κ i * (q i - q' i) ^ 2 / 2 + κ i * q' i * (q i - q' i) := fun i _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, h1, add_zero]

/-- **The market allocation costs least.** With nonnegative cost slopes, no allocation of the same total costs less
than the one that equalizes marginal costs. -/
theorem hostCost_le {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hκ : ∀ i ∈ P, 0 ≤ κ i)
    (hq : ∀ i ∈ P, κ i * q' i = m) (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) :
    hostCost P κ q' ≤ hostCost P κ q := by
  have := hostCost_gap P κ q q' m hq hsum
  have h0 : 0 ≤ ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 :=
    Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (hκ i hi) (sq_nonneg _)) zero_le_two
  linarith

/-- **Strictly, unless it is the market allocation.** With positive cost slopes, an allocation of the same total that
differs for some polity costs strictly more. -/
theorem hostCost_lt {ι : Type*} (P : Finset ι) (κ q q' : ι → ℝ) (m : ℝ) (hκ : ∀ i ∈ P, 0 < κ i)
    (hq : ∀ i ∈ P, κ i * q' i = m) (hsum : ∑ i ∈ P, q i = ∑ i ∈ P, q' i) (hne : ∃ i ∈ P, q i ≠ q' i) :
    hostCost P κ q' < hostCost P κ q := by
  have := hostCost_gap P κ q q' m hq hsum
  obtain ⟨j, hj, hqj⟩ := hne
  have hpos : 0 < ∑ i ∈ P, κ i * (q i - q' i) ^ 2 / 2 :=
    Finset.sum_pos' (fun i hi => div_nonneg (mul_nonneg (hκ i hi).le (sq_nonneg _)) zero_le_two)
      ⟨j, hj, div_pos (mul_pos (hκ j hj) (by positivity)) zero_lt_two⟩
  linarith

/-- The price at which a market in quotas for the total `Q` clears: `Q / Σ (1 / κ j)`. -/
noncomputable def quotaPrice {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (Q : ℝ) : ℝ := Q / ∑ j ∈ P, 1 / κ j

/-- The allocation the market reaches: each polity hosts until its marginal cost is the price, `m / κ i`. -/
noncomputable def quotaAlloc {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (Q : ℝ) (i : ι) : ℝ :=
  quotaPrice P κ Q * (1 / κ i)

/-- **The market in quotas clears.** With positive cost slopes, the market allocation equalizes marginal costs at the
price and hosts exactly the total `Q`. -/
theorem market_clears {ι : Type*} (P : Finset ι) (κ : ι → ℝ) (hκ : ∀ i ∈ P, 0 < κ i) (hP : P.Nonempty) (Q : ℝ) :
    (∀ i ∈ P, κ i * quotaAlloc P κ Q i = quotaPrice P κ Q) ∧ ∑ i ∈ P, quotaAlloc P κ Q i = Q := by
  have hS : 0 < ∑ j ∈ P, 1 / κ j := Finset.sum_pos (fun j hj => one_div_pos.2 (hκ j hj)) hP
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold quotaAlloc
    rw [mul_comm, mul_assoc, one_div_mul_cancel (hκ i hi).ne', mul_one]
  · unfold quotaAlloc quotaPrice
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ Q hS.ne'

variable {W : World} {C : Contract W}

/-- **Fixed quotas that cost more are rejected by every chooser.** Let the transfers premise hold for the law that
allocates hosting by a market in quotas among the members `G` of the polities. If the members' total welfare is a
common part less the hosting cost, and the market allocation costs strictly less than the fixed quotas, while those
outside `G` are no worse off, the law of fixed quotas is not justified. -/
theorem quotas_not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ0 : C.State → ℝ}
    {cFixed cMarket : ℝ} (hR : Redistributable C G l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ0 s - cFixed) (hl' : ∀ s, total C G l' s = κ0 s - cMarket)
    (hlt : cMarket < cFixed) : ¬ C.Justified l :=
  not_justified_of_surplus (κ := κ0) (x := -cFixed) (y := -cMarket) hR hout (fun s => by rw [hl]; ring)
    (fun s => by rw [hl']; ring) (by linarith)

end Quotas

/-! ## 7. Models: four individuals, one bad actor per state (G3) -/

namespace Models

open Worlds
open Worlds.Four (mk mk_pBad mk_badMinority mk_upto mk_expWelfare)

variable {w : Bool → Fin 4 → Fin 4 → ℝ} {fr : Bool → Fin 4 → Unit → Prop}

/-- The liberties of the refugee models: being 0 may move only under `true`; the lift of any curtailment is `true`;
every being can judge its own good. -/
def frMove (l : Bool) (b : Fin 4) (_ : Unit) : Prop := l = true ∨ b ≠ 0

/-- The liberties' lift in the refugee models. -/
def libMove (w : Bool → Fin 4 → Fin 4 → ℝ) : Liberties (mk w frMove) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True

/-! ### Refuge -/

/-- **Refuge.** Being 0 faces persecution if returned (`false`: welfare −4); admitted (`true`) it has 1. Its admission
costs each of the receiving members 1 and 2 one unit (from 1 to 0); being 3 is unaffected. -/
def wRef (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ :=
  if l then (if b = 0 then 1 else 0) else (if b = 0 then -4 else if b = 3 then 0 else 1)

/-- **Premise refuge is consistent.** With the escaped harm `H = 20` (5 in each of the four states): the mover gains 20
in expectation, and the others lose 8 in all. -/
theorem refuge_premise : Refuge (mk wRef frMove) false true 0 20 where
  sov s := by show wRef false s 0 ≤ wRef true s 0; norm_num [wRef]
  escapes := by
    rw [mk_expWelfare (fun _ _ _ => rfl), mk_expWelfare (fun _ _ _ => rfl)]
    norm_num [wRef]
  bounded := Filter.Eventually.of_forall fun T => by
    rw [mk_upto, sum_erase_univ _ 0]
    simp only [mk_expWelfare (w := wRef) (fr := frMove) (fun _ _ _ => rfl)]
    norm_num [Fin.sum_univ_four, wRef]

/-- **Non-refoulement in the model.** The return fails the strict freedom step, is not justified (admission is
superior: every chooser weakly, the utilitarian strictly, by deep losses), admission is justified, and G3 holds. -/
theorem refuge_model :
    ¬ WeighedFreedomStrict (mk wRef frMove) (libMove wRef).competent (libMove wRef).lift false ∧
      (mk wRef frMove).Superior true false ∧ ¬ (mk wRef frMove).Justified false ∧
      (mk wRef frMove).Justified true ∧ BadMinority (mk wRef frMove) := by
  have hsup : (mk wRef frMove).Superior true false := by
    refine Contract.superior_of_banded (lo := 0) (hi := 1) ?_ (by norm_num) ?_
    · intro s b
      show (wRef false s b < wRef true s b → wRef false s b ≤ 0 ∧ wRef true s b ≤ 1) ∧
        (wRef true s b < wRef false s b → 0 ≤ wRef true s b ∧ 1 ≤ wRef false s b)
      fin_cases b <;> norm_num [wRef]
    · refine Filter.Eventually.of_forall fun T => ?_
      unfold Contract.netGain
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * (wRef false s b - wRef true s b) < 0
      norm_num [Fin.sum_univ_four, wRef]
  refine ⟨return_fails_freedom_step (libMove wRef) (b := 0) (x := ()) (by simp [frMove]) (Set.mem_univ _)
      refuge_premise, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
      mk_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hsup
  · exact superior_irrefl _

/-- **Danger.** Admitting being 0 gains it 2 (from −1 to 1) but costs the receiving members 1 and 2 three each (from 1
to −2): its own conduct makes its admission dangerous. -/
def wDanger (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ :=
  if l then (if b = 0 then 1 else if b = 3 then 0 else -2) else (if b = 0 then -1 else if b = 3 then 0 else 1)

/-- **Premise refuge is needed.** Where admission costs the others more than the mover gains, no harm `H` meets the
premise; the restriction passes the strict freedom step (the protection strictly exceeds the gain) and is justified.
Exclusion for the being's own dangerous conduct is then what the weighing gives. G3 holds. -/
theorem danger_model :
    (¬ ∃ H, Refuge (mk wDanger frMove) false true 0 H) ∧
      WeighedFreedomStrict (mk wDanger frMove) (libMove wDanger).competent (libMove wDanger).lift false ∧
      (mk wDanger frMove).Justified false ∧ BadMinority (mk wDanger frMove) := by
  have hexp := mk_expWelfare (w := wDanger) (fr := frMove) (fun _ _ _ => rfl)
  refine ⟨?_, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · rintro ⟨H, hR⟩
    have h1 := hR.escapes
    obtain ⟨T, hT⟩ := hR.bounded.exists
    rw [hexp, hexp] at h1
    rw [mk_upto, sum_erase_univ _ 0] at hT
    simp only [hexp] at hT
    norm_num [Fin.sum_univ_four, wDanger] at h1 hT
    linarith
  · intro b x hx _
    have hb : b = 0 := by
      by_contra h
      exact hx (Or.inr h)
    subst hb
    have hsov : ∀ s, (mk wDanger frMove).welfare false s 0 ≤ (mk wDanger frMove).welfare true s 0 := fun s => by
      show wDanger false s 0 ≤ wDanger true s 0
      norm_num [wDanger]
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show (libMove wDanger).lift false 0 x = true from rfl,
      International.judged_eq_of_le (libMove wDanger).competent hsov]
    show (mk wDanger frMove).value T id true < (mk wDanger frMove).value T id false
    unfold Contract.value
    rw [mk_upto]
    show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDanger true s b) <
      ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDanger false s b)
    norm_num [Fin.sum_univ_four, wDanger]
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := -1) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (-1 : ℝ) ≤ wDanger false s b
        fin_cases b <;> norm_num [wDanger]
      · show wDanger true 0 1 < -1
        norm_num [wDanger]

/-! ### Derogation -/

/-- **An emergency.** State 2 (being 2 is bad: an attack) is the real emergency: under the rule (`false`) beings 1 and 3
lose 3 each. Under the derogation (`true`) the official 0, when good, uses the power in the emergency: beings 1 and 3
are saved, and the power's target, being 2, loses 3. If `self` (the official declares its own emergency), then in state
0 (the official is bad) it declares one and abuses the power: being 3 loses 4. With an independent declarer (being 1),
a bad official gets no declaration in state 0, and a bad declarer (state 1) declares, but the good official does not
use the power outside a real emergency. -/
def wDer (self : Bool) (l : Bool) (s b : Fin 4) : ℝ :=
  if l then
    (if s = 2 then (if b = 2 then -3 else 0) else if s = 0 ∧ self = true ∧ b = 3 then -4 else 0)
  else (if s = 2 ∧ (b = 1 ∨ b = 3) then -3 else 0)

/-- The emergency's honest use: 3 in state 2 (6 saved, 3 lost). -/
def honDer (s : Fin 4) : ℝ := if s = 2 then 3 else 0

/-- The models' liberties: nothing is curtailed. -/
def frAll (_ : Bool) (_ : Fin 4) (_ : Unit) : Prop := True

/-- **A self-declared derogation.** The premise `Derogation` holds (user and declarer both being 0, abuse 4), and the
rule is superior for every chooser (deep losses: the move is banded at −3 and 0): the derogation is not justified. -/
theorem derog_self_model :
    Derogation (mk (wDer true) frAll) true false 0 0 (· = 2) univ 4 honDer ∧
      (mk (wDer true) frAll).Superior false true ∧ ¬ (mk (wDer true) frAll).Justified true ∧
      BadMinority (mk (wDer true) frAll) := by
  have hsup : (mk (wDer true) frAll).Superior false true := by
    refine Contract.superior_of_banded (lo := -3) (hi := 0) ?_ (by norm_num) ?_
    · intro s b
      show (wDer true true s b < wDer true false s b → wDer true true s b ≤ -3 ∧ wDer true false s b ≤ 0) ∧
        (wDer true false s b < wDer true true s b → -3 ≤ wDer true false s b ∧ 0 ≤ wDer true true s b)
      fin_cases s <;> fin_cases b <;> norm_num [wDer]
    · refine Filter.Eventually.of_forall fun T => ?_
      unfold Contract.netGain
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * (wDer true true s b - wDer true false s b) < 0
      norm_num [Fin.sum_univ_four, wDer]
  refine ⟨⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, mk_badMinority⟩
  · have hs0 : s = 0 := hs.symm
    subst hs0
    simp only [Fin.sum_univ_four]
    simp +decide [wDer, oneBad]
  · have hs0 : s ≠ 0 := fun h => hs h.symm
    fin_cases s
    · exact absurd rfl hs0
    all_goals (simp only [Fin.sum_univ_four]; simp +decide [wDer, honDer])

/-- **With an independent declarer the derogation stands.** The premise `Derogation` holds (user 0, declarer 1), no
abuse occurs (the official and the declarer are never bad together: one bad actor per state), and the derogation is
justified: the utilitarian strictly prefers it, so the rule is not superior. "Never derogate" from a prohibition the
code derives but does not rank is therefore not derivable for every world: it rests on the declaring office's
dependence on the user, or on the bound. G3 holds. -/
theorem derog_indep_model :
    Derogation (mk (wDer false) frAll) true false 0 1 (· = 2) univ 4 honDer ∧
      (mk (wDer false) frAll).Justified true ∧ BadMinority (mk (wDer false) frAll) := by
  refine ⟨⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · have hs0 : s = 0 := hs.symm
    subst hs0
    simp only [Fin.sum_univ_four]
    simp +decide [wDer, oneBad]
  · have hs0 : s ≠ 0 := fun h => hs h.symm
    fin_cases s
    · exact absurd rfl hs0
    all_goals (simp only [Fin.sum_univ_four]; simp +decide [wDer, honDer])
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      unfold Contract.value
      rw [mk_upto]
      show ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDer false false s b) <
        ∑ s : Fin 4, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wDer false true s b)
      norm_num [Fin.sum_univ_four, wDer]
    · exact superior_irrefl _

/-! ### Individual complaint -/

/-- **Complaint.** Being 3 is acted on by a bad office in every state (welfare −1) unless the review above the polity
stops it. Under individual complaint (`true`) the review, whose holder 0 is good except in state 0, stops it in states
1, 2, 3; under complaint by governments only (`false`) no government brings it. -/
def wCompl (l : Bool) (s b : Fin 4) : ℝ := if b = 3 ∧ (l = false ∨ s = 0) then -1 else 0

/-- **Premise `Complaint` is consistent with a strict gain**, and individual complaint is superior. -/
theorem complaint_model :
    ∃ K : Complaint (mk wCompl frAll) true false false,
      (∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b) ∧ (mk wCompl frAll).Superior true false := by
  let K : Complaint (mk wCompl frAll) true false false :=
    { stops := fun s => s ≠ 0
      lodgedS := fun _ => False
      harm := fun b => if b = 3 then 1 else 0
      cost := fun _ _ => 0
      harm_nonneg := fun b => by by_cases h : b = 3 <;> simp [h]
      welfare_I := fun s b => by
        fin_cases s <;> fin_cases b <;> simp +decide [wCompl]
      welfare_S := fun s b => by
        simp }
  have h : ∃ s b, K.stops s ∧ ¬ K.lodgedS s ∧ 0 < K.harm b :=
    ⟨1, 3, show (1 : Fin 4) ≠ 0 by decide, fun h => h, show (0 : ℝ) < if (3 : Fin 4) = 3 then 1 else 0 by norm_num⟩
  exact ⟨K, h, K.superior h⟩

/-! ### Clean models -/

/-- **Exhaustion in numbers.** With the local court and the court above each bad with chance 1/4, harm 8, a local
remedy costing 1 and the court above 2: direct application loses 4 per violation, exhaustion 2. With a local court
under the government's control (`qL = 1`) exhaustion loses 5. -/
theorem exhaust_example :
    directLoss (1 / 4) 8 2 = 4 ∧ exhaustLoss (1 / 4) (1 / 4) 8 1 2 = 2 ∧ exhaustLoss 1 (1 / 4) 8 1 2 = 5 := by
  unfold directLoss exhaustLoss
  norm_num

/-- **Quotas in numbers.** Two polities with cost slopes 1 and 2 host 3: equal fixed quotas (3/2 each) cost 27/8; the
market allocation (2 and 1, marginal cost 2 in both) costs 3. -/
theorem quota_example :
    hostCost univ ![(1 : ℝ), 2] ![3 / 2, 3 / 2] = 27 / 8 ∧ hostCost univ ![(1 : ℝ), 2] ![2, 1] = 3 := by
  unfold hostCost
  simp [Fin.sum_univ_two]
  norm_num

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias sum_erase_univ := Lex.sum_erase_univ
@[deprecated (since := "2026-12-11")] alias mk := Lex.Worlds.Four.mk
@[deprecated (since := "2026-12-11")] alias mk_pBad := Lex.Worlds.Four.mk_pBad
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Lex.Worlds.Four.mk_badMinority
@[deprecated (since := "2026-12-11")] alias mk_upto := Lex.Worlds.Four.mk_upto
@[deprecated (since := "2026-12-11")] alias mk_expWelfare := Lex.Worlds.Four.mk_expWelfare

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias BadTogether := Lex.Contract.BadTogether
@[deprecated (since := "2026-12-11")] alias BadTogether.refl := Lex.Contract.BadTogether.refl
@[deprecated (since := "2026-12-11")] alias within_prevented_zero := Lex.Checks.within_prevented_zero
@[deprecated (since := "2026-12-11")] alias within_gain_zero := Lex.Checks.within_gain_zero
@[deprecated (since := "2026-12-11")] alias within_welfare_le := Lex.Checks.within_welfare_le
@[deprecated (since := "2026-12-11")] alias within_prefers_none := Lex.Checks.within_prefers_none
@[deprecated (since := "2026-12-11")] alias within_not_superior := Lex.Checks.within_not_superior
@[deprecated (since := "2026-12-11")] alias within_rejected := Lex.Checks.within_rejected
@[deprecated (since := "2026-12-11")] alias Derogation := Lex.Contract.Derogation
@[deprecated (since := "2026-12-11")] alias honestE := Lex.Contract.honestE
@[deprecated (since := "2026-12-11")] alias abuseMass := Lex.Contract.abuseMass
@[deprecated (since := "2026-12-11")] alias Derogation.netGain_eq := Lex.Contract.Derogation.netGain_eq
@[deprecated (since := "2026-12-11")] alias Derogation.util_iff := Lex.Contract.Derogation.util_iff
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior := Lex.Contract.Derogation.rule_superior
@[deprecated (since := "2026-12-11")] alias abuseMass_of_together := Lex.Contract.abuseMass_of_together
@[deprecated (since := "2026-12-11")] alias abuseMass_le := Lex.Contract.abuseMass_le
@[deprecated (since := "2026-12-11")] alias abuseMass_le_union := Lex.Contract.abuseMass_le_union
@[deprecated (since := "2026-12-11")] alias Derogation.not_rejected := Lex.Contract.Derogation.not_rejected
@[deprecated (since := "2026-12-11")] alias honestE_le := Lex.Contract.honestE_le
@[deprecated (since := "2026-12-11")] alias Derogation.toException := Lex.Contract.Derogation.toException
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior_of_standard := Lex.Contract.Derogation.rule_superior_of_standard
@[deprecated (since := "2026-12-11")] alias Derogation.rule_superior_above_bound := Lex.Contract.Derogation.rule_superior_above_bound
@[deprecated (since := "2026-12-11")] alias OrderR := Lex.Contract.OrderR
@[deprecated (since := "2026-12-11")] alias orderR_univ := Lex.Contract.orderR_univ
@[deprecated (since := "2026-12-11")] alias orderR_nonempty := Lex.Contract.orderR_nonempty
@[deprecated (since := "2026-12-11")] alias orderR_justifiedWithin := Lex.Contract.orderR_justifiedWithin
@[deprecated (since := "2026-12-11")] alias orderR_no_derogation := Lex.Contract.orderR_no_derogation

end Lex.HumanRights
