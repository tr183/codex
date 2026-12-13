/-
Lex.Evidence: the law of evidence, derived from the veil. Imports Lex.Criminal (with
Lex.DueProcess and Lex.Worlds), Lex.Speech (with Lex.Freedom) and Lex.Courts (with Lex.Majority).

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers, or only in a first-order model on real numbers, it says so. Every model is a contract over three
individuals with one bad actor per state, so bad actors are a minority (G3; `Models.mk3_badMinority`).

WHAT IS DERIVED

(1) The civil standard of proof (003.35). Premise `CivilTrial`: the court finds for the claimant on the evidence
in a rule `r`; a wrong dismissal costs the claimant `lossC`, a wrong finding costs the defendant `lossD`; what the
favoured side gains from a wrong decision is a windfall and is not counted (as adopted; core `Windfalls`).
- Every chooser: each chooser's best rule is a posterior threshold at `c₁ / (c₁ + c₂)` in its own costs
  (`CivilTrial.best`, `strictly_worse`, `threshold_justified`).
- **Symmetric stakes** (`CivilTrial.Symmetric`: equal chances, positions and losses): every chooser's threshold is
  one half (`Symmetric.tOf_eq`); the preponderance rule is best for every chooser (`prep_best`) and beats every rule
  that departs from it on informative evidence (`prep_superior`); and **a rule is justified if and only if it is the
  preponderance rule** up to ties (`justified_iff_prep`). Unlike the criminal standard, the veil fixes the number.
- **Asymmetric stakes**: the utilitarian threshold is `k / (k + 1)` when a wrong finding costs `k` times a wrong
  dismissal (`tOf_id_ratio`; 3/4 at `k = 3`, `clear_and_convincing`). Under `DefSevere` (the wrong finding is the
  more severe loss) every chooser's threshold is at least that (`defSevere_raises`) and a justified law never finds for
  the claimant below it (`floor`, `floor_post`): clear and convincing evidence. Under `ClaimSevere`, a ceiling
  (`ceiling`).
- **Kaplow's deterrence-based standard** (first order, on real numbers, Lex.Criminal's method): with deterrence `δ`
  and chilling `χ` the threshold is `tK` (`netK_pos_iff`, `thrK_best`); with symmetric ex post stakes it is one half
  exactly when deterrence and chilling balance (`tK_eq_half_iff`, `tK_lt_half_iff`); where only ex ante effects count
  it is a likelihood-ratio threshold `χ / δ`, free of the base rate (`kaplow_lr`, `lr_prior_free`).

(2) The burden of proof and presumptions (003.36). Premise `Burden` (Hay and Spier 1997: decisive evidence, costly
to produce, produced by the party in the right; parties alike). Every chooser weakly, the utilitarian strictly: the
burden goes on the party whose claim is less likely a priori (`Burden.superior`, `superior_onDefendant`,
`Burden.justified`); a presumption is that default. **Derived from G3**: where the claim is that the other party is a
bad actor, the burden lies on the one who makes it (`Burden.on_accusation`): the accusation's burden, and the burden
of proving fraud or bad faith. **Kind-blind** (from G2): convicting on the prior alone gains the same whoever is
accused (`presumption_kind_blind`, `sum_pI`).

(3) Relevance, exclusion, hearsay (003.37). Relevance is a likelihood ratio other than one (`Relevant`,
`post_eq_prior_iff`); irrelevant evidence never changes a verdict (`irrelevant_net`, `irrelevant_sign`). Every chooser
(Blackwell for the court): excluding a distinction (deciding on a coarsening `coarse g r'`) never helps a Bayesian
fact-finder (`exclusion_weak`; `exclusion_is_garbling` from Lex.Speech's `blackwell`), strictly hurts where the
distinction matters (`exclusion_strict`), and under `Severe` forces acquittal on incriminating evidence pooled with
exculpatory evidence (`coarse_acquits_of_severe`). Exclusion helps **only** a fact-finder that is not Bayesian
(`exclusion_helps_only_nonBayes`), and does help one misled by prejudice (`prejudice_exclusion_helps`, FRE 403).
Hearsay is an experiment the court cannot calibrate: where its possible calibrations disagree, every use of it is
strictly worse than the best under one of them (`hearsay_uncalibrated`); where they agree it can be used
(`hearsay_robust`).

(4) Rules that change only verdicts (the engine `Verdicts`, in `Lex.DueProcess`, every chooser): a
chooser's gain is `χA·lossA·dConv + χV·lossV·dHarm` (`DueProcess.Verdicts.delta_eq`). Fewer convictions and fewer
unpunished offences: superior
with no premise (`superior_of_both`). Otherwise every chooser follows the utilitarian under `Severe` where the new law
adds unpunished offences (`bound_severe`, `superior_of_severe`, `prefers_iff_of_severe`) and under `VictimSevere`
where it removes them (`bound_victimSevere`, `superior_of_victimSevere`); a utilitarian or any chooser strictly
preferring the old law blocks the new (`not_superior_of_U`, `not_superior_of_D`). Applications:
- **Right to silence** (003.28; Seidmann and Stein 2000): the equilibrium (`seidmann_stein`, `seidmann_stein_strict`:
  without the right the guilty pool with the innocent, with it the exposable guilty fall silent, and innocent
  speakers' conviction chance falls; `postS_mono`, `convSet_mono`); the veil (`silence_superior`: under `Severe`, the
  right is superior where the credibility gained by innocent statements outweighs the evidence lost;
  `silence_not_superior` otherwise).
- **Exclusionary rule** (003.40): under premise I, exclusion deters the officer that searches for convictions
  (`exclusion_deters_zealous`) but not one whose gain is malice (`exclusion_fails_malicious`; under G every officer is
  bad in some state); personal liability deters both (`liability_deters`) but only if the officer bears it
  (`office_liability_fails`; `officer_no_search` is I1). Where liability deters as well, it beats exclusion for every
  chooser under `VictimSevere` (`liability_beats_exclusion`). Coerced evidence, as likely from the innocent as from
  the guilty, is irrelevant, so its exclusion costs no verdict (`coerced_worthless`).
- **Privileges** (003.39; Kaplow and Shavell 1989): a privilege whose advice prevents more unpunished offences than
  the lost evidence adds is superior, with no premise (`privilege_superior`).

(5) Character and prior conduct (003.38; Sanchirico 2001). A record raises the conviction chance of the guilty and
the innocent alike (`record_raises_both`); the deterrence margin is greatest when conviction follows exactly the
incriminating evidence (`margin_le_incriminating`); where the record pushes conviction onto evidence that does not
incriminate, deterrence does not rise (`record_lowers_margin`, `record_margin_change`). The test on guilt is a
first-order weighing (`exclude_record_iff`); at sentencing a higher sanction for the convicted never lowers the
expected-sanction margin (`sentencing_margin`).

(6) Experts and machine evidence (003.41): a report's weight is fixed by its error rates (`reportPost`,
`report_relevant_iff`, `report_incriminating_iff`), the same for every kind of source (`report_kind_blind`), and a
report without a disclosed error rate can support any posterior (`uncalibrated_any_posterior`).

(7) Witness duties (003.42): the duty to testify, the witness compensated from general revenue, is a court reform
(`witness_duty_iff`, Lex.Courts' `Reform.prefers_iff`), and compensating the witness is superior (`witness_compensated`,
`Courts.Transfer.superior`). Perjury as an offence is Lex.SpecialPart's.

PREMISES INTRODUCED, NEEDED AND CONSISTENT (models in `Models`, three individuals, G3)
- `CivilTrial.Symmetric`: consistent (`symmetric_consistent`: exactly one justified rule, the preponderance rule);
  needed (`symmetric_needed`: asymmetric stakes, a justified rule dismisses at posterior 2/3).
- `CivilTrial.DefSevere`: consistent with bite (`clear_convincing_consistent`: threshold 3/4, every justified rule finds
  for the claimant only at posterior 9/10); needed (`defSevere_needed`: a justified rule finds for the claimant at
  posterior 1/10 below `t* = 1/4`).
- `Burden` with a less likely claim: consistent (`burden_consistent`); needed (`burden_needed`); with G3,
  `accusation_consistent`.
- `DueProcess.Verdicts.Severe` (for every chooser to follow the utilitarian): needed (`severe_needed`: the utilitarian
  prefers the right, the chooser `min (·) (-1)` does not, the right is not superior); consistent (`silence_consistent`).
- The right to silence's weighing: consistent (`silence_consistent`), needed (`silence_weighing_needed`); the
  equilibrium's premises consistent with bite (`seidmann_stein_consistent`).
- Liability that deters as well, with `VictimSevere`: consistent (`exclusion_model`); `VictimSevere` needed
  (`victimSevere_needed`).
- A privilege preventing more than it loses: consistent (`privilege_consistent`); needed (`privilege_needed`).
- Kaplow, Sanchirico, the officer's incentives and the expert reports are first-order models or hypotheses on real
  numbers, stated inline.

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULES
- The number of the civil threshold under asymmetric stakes (choosers differ; the veil fixes a floor at `t*` under
  `DefSevere`). Below the veil: the utilitarian's `t* = k / (k + 1)`, as for criminal thresholds (DueProcess).
- The burden when the claim is exactly as likely as not: a tie. Below the veil: the claimant bears it (the status quo
  stands on an exact tie, Article A11).
- Whether to admit the record, a privilege that adds unpunished offences, or the right to silence where `Severe`
  fails: weighings, not every-chooser theorems. Below the veil: the utilitarian's weighing (every chooser follows it
  under `Severe` or `VictimSevere`, `DueProcess.Verdicts.prefers_iff_of_severe`).
- Which experts' error rates are known, which hearsay is calibratable, which harms count as "prejudice": findings of
  fact for courts, within the rules derived.

CHOICES MADE: preponderance for symmetric civil disputes;
`t*` as the default floor for listed classes of asymmetric stakes; the burden on the a priori less likely claim and
on every accusation of badness; exclusion only for prejudice, uncalibrated hearsay and incentives; personal liability
first, exclusion where liability cannot deter, coerced evidence always excluded; a right to silence with no adverse
inference; prior convictions excluded on guilt and admitted at sentencing; privileges kept by the Kaplow-Shavell
test; expert and machine evidence only with a disclosed error rate; witnesses compensated from general revenue.
-/
import Lex.Criminal
import Lex.Speech
import Lex.Courts

open Finset

namespace Lex.Evidence

open Contract (superior_irrefl superior_asymm)
open DueProcess (Verdicts)

variable {W : World} {C : Contract W}

/-! ## 1. The civil standard of proof -/

open Classical in
/-- **A civil trial** (premise; the civil counterpart of `DueProcess.Trial`). The court sees evidence `ev s` from a
finite set; in each state the claim is `valid` or not (whether the claimant is entitled to what it claims; this is
not badness, and needs no premise G). The laws compared differ only in the rule of decision: `law r` finds for the
claimant exactly on the evidence in `r`. A right decision leaves each party where the law entitles it to be (`wC`,
`wD`). A wrong dismissal of a valid claim costs the claimant `lossC`; a wrong finding on an invalid claim costs the
defendant `lossD`. What the side a wrong decision favours gains is a windfall from a court's error and is not
counted (as adopted: the core's `Windfalls`; any nonnegative gain added to the welfare here
is such a windfall, `Windfalls.ofGain`). No other being is affected by the rule. -/
structure CivilTrial (C : Contract W) (E : Type) [DecidableEq E] where
  /-- What the court sees in each state. -/
  ev : C.State → E
  /-- Whether the claim is valid in the state. -/
  valid : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  claimant_ne_defendant : claimant ≠ defendant
  /-- The legal order that finds for the claimant exactly on the evidence in `r`, all else equal. -/
  law : Finset E → C.Law
  law_feasible : ∀ r, law r ∈ C.feasible
  wC : ℝ
  lossC : ℝ
  wD : ℝ
  lossD : ℝ
  lossC_pos : 0 < lossC
  lossD_pos : 0 < lossD
  welfare_claimant : ∀ r s, C.welfare (law r) s claimant = wC - if valid s ∧ ev s ∉ r then lossC else 0
  welfare_defendant : ∀ r s, C.welfare (law r) s defendant = wD - if ¬ valid s ∧ ev s ∈ r then lossD else 0
  welfare_other : ∀ r s b, b ≠ claimant → b ≠ defendant → C.welfare (law r) s b = C.welfare (law ∅) s b

namespace CivilTrial

variable {E : Type} [DecidableEq E] (T : CivilTrial C E)

open Classical in
/-- The chance that the claim is valid and the court sees `e`. -/
noncomputable def pV (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ T.valid s then C.prob s else 0

open Classical in
/-- The chance that the claim is not valid and the court sees `e`. -/
noncomputable def pN (e : E) : ℝ :=
  ∑ s ∈ C.states, if T.ev s = e ∧ ¬ T.valid s then C.prob s else 0

/-- The chance of a valid claim with given evidence is never negative. -/
theorem pV_nonneg (e : E) : 0 ≤ T.pV e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- The chance of an invalid claim with given evidence is never negative. -/
theorem pN_nonneg (e : E) : 0 ≤ T.pN e :=
  sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

/-- For the chooser `φ`, the cost of a wrong finding for the claimant: the defendant's loss of value, weighted by
the chance of being the defendant. -/
noncomputable def cost₁ (φ : ℝ → ℝ) : ℝ := C.chance T.defendant * (φ T.wD - φ (T.wD - T.lossD))

/-- For the chooser `φ`, the cost of a wrong dismissal: the claimant's loss of value, weighted by the chance of
being the claimant. Unlike the criminal `cost₂`, nothing is subtracted: a liable defendant's payment is what the law
entitles the claimant to, and what a wrongly dismissed defendant keeps is a windfall. -/
noncomputable def cost₂ (φ : ℝ → ℝ) : ℝ := C.chance T.claimant * (φ T.wC - φ (T.wC - T.lossC))

/-- For `φ`, the net gain of finding for the claimant on the evidence `e`. -/
noncomputable def net (φ : ℝ → ℝ) (e : E) : ℝ := T.cost₂ φ * T.pV e - T.cost₁ φ * T.pN e

/-- For `φ`, what the rule `r` gains over dismissing always. -/
noncomputable def gain (φ : ℝ → ℝ) (r : Finset E) : ℝ := ∑ e ∈ r, T.net φ e

/-- The threshold rule of `φ`: find for the claimant exactly where that gains. -/
noncomputable def thr [Fintype E] (φ : ℝ → ℝ) : Finset E := univ.filter fun e => 0 < T.net φ e

/-- The posterior chance that the claim is valid, given the evidence `e`. -/
noncomputable def post (e : E) : ℝ := T.pV e / (T.pV e + T.pN e)

/-- The threshold of `φ`: `c₁ / (c₁ + c₂)` in its own costs. -/
noncomputable def tOf (φ : ℝ → ℝ) : ℝ := T.cost₁ φ / (T.cost₁ φ + T.cost₂ φ)

/-- **What a rule is worth.** Over any horizon that includes both parties, the value of the law with the rule `r`,
to any chooser `φ`, is the value of dismissing always plus the gain of `r`. -/
theorem value_eq (φ : ℝ → ℝ) {n : ℕ} (hC : W.gen T.claimant ≤ n) (hD : W.gen T.defendant ≤ n)
    (r : Finset E) : C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r := by
  classical
  have hCm : T.claimant ∈ W.upto n := W.mem_upto.2 hC
  have hDm : T.defendant ∈ W.upto n := W.mem_upto.2 hD
  set X : C.State → ℝ := fun s =>
    if T.valid s then T.cost₂ φ * C.prob s else -(T.cost₁ φ * C.prob s) with hX
  have key : ∀ s, (∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law r) s b)) -
      ∑ b ∈ W.upto n, C.prob s * C.chance b * φ (C.welfare (T.law ∅) s b) =
      if T.ev s ∈ r then X s else 0 := by
    intro s
    rw [← sum_sub_distrib, sum_eq_add_of_mem T.claimant T.defendant hCm hDm T.claimant_ne_defendant]
    · simp only [T.welfare_claimant, T.welfare_defendant]
      by_cases he : T.ev s ∈ r <;> by_cases hv : T.valid s <;>
        simp [he, hv, hX, cost₁, cost₂] <;> ring
    · intro b _ hb
      simp only [T.welfare_other r s b hb.1 hb.2, sub_self]
  have hnet : ∀ e, T.net φ e = ∑ s ∈ C.states, if T.ev s = e then X s else 0 := by
    intro e
    simp only [net, pV, pN, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h1 : T.ev s = e <;> by_cases h2 : T.valid s <;> simp [h1, h2, hX]
  have hgain : T.gain φ r = ∑ s ∈ C.states, if T.ev s ∈ r then X s else 0 := by
    simp only [gain, hnet]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_ite_eq r (T.ev s) fun _ => X s
  have hdiff : C.value n φ (T.law r) - C.value n φ (T.law ∅) = T.gain φ r := by
    rw [hgain]
    unfold Contract.value
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => key s
  linarith

/-- Over every long enough horizon, the value of every rule is the value of dismissing always plus its gain. -/
theorem eventually_value_eq (φ : ℝ → ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ r, C.value n φ (T.law r) = C.value n φ (T.law ∅) + T.gain φ r :=
  Filter.eventually_atTop.2 ⟨max (W.gen T.claimant) (W.gen T.defendant), fun _ hn r =>
    T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r⟩

/-- The chooser `φ` weakly prefers the rule `r` to `r'` over every long enough horizon exactly when `r` gains at
least as much. -/
theorem eventually_le_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') ≤ C.value n φ (T.law r)) ↔
      T.gain φ r' ≤ T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

/-- The strict version. -/
theorem eventually_lt_iff (φ : ℝ → ℝ) (r r' : Finset E) :
    (∀ᶠ n in Filter.atTop, C.value n φ (T.law r') < C.value n φ (T.law r)) ↔ T.gain φ r' < T.gain φ r := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := (h.and (T.eventually_value_eq φ)).exists
    rw [h2 r, h2 r'] at h1
    linarith
  · intro h
    filter_upwards [T.eventually_value_eq φ] with n hn
    rw [hn r, hn r']
    linarith

/-- **Superiority between civil rules is a comparison of gains**: every chooser's gain at least as large, some
chooser's strictly larger. -/
theorem superior_iff (r r' : Finset E) :
    C.Superior (T.law r) (T.law r') ↔
      (∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r) ∧ ∃ φ, Chooser φ ∧ T.gain φ r' < T.gain φ r := by
  -- The horizon past both parties does not depend on the chooser, so the uniform preference is the gains' order.
  have hpref : C.Prefers (T.law r) (T.law r') ↔ ∀ φ, Chooser φ → T.gain φ r' ≤ T.gain φ r := by
    constructor
    · intro h φ hφ
      exact (T.eventually_le_iff φ r r').1 (h.apply φ hφ)
    · intro h
      refine Filter.eventually_atTop.2 ⟨max (W.gen T.claimant) (W.gen T.defendant), fun n hn φ hφ => ?_⟩
      rw [T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r,
        T.value_eq φ (le_of_max_le_left hn) (le_of_max_le_right hn) r']
      linarith [h φ hφ]
  rw [Contract.Superior, hpref]
  simp only [T.eventually_lt_iff]

/-- **For every chooser, its threshold rule is the best civil rule** (every chooser; indeed every valuation). -/
theorem best [Fintype E] (φ : ℝ → ℝ) (r : Finset E) : T.gain φ r ≤ T.gain φ (T.thr φ) :=
  DueProcess.sum_le_sum_pos _ r

/-- **Every other rule is strictly worse for the chooser** whose threshold rule it misses somewhere. -/
theorem strictly_worse [Fintype E] (φ : ℝ → ℝ) (r : Finset E)
    (h : (∃ e ∈ r, T.net φ e < 0) ∨ ∃ e, e ∉ r ∧ 0 < T.net φ e) : T.gain φ r < T.gain φ (T.thr φ) :=
  DueProcess.sum_lt_sum_pos _ r h

/-- **Each chooser's threshold rule is justified** (every chooser), when the contract chooses among the civil rules
and no evidence sits exactly on that chooser's threshold. -/
theorem threshold_justified [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hties : ∀ e, T.net φ e ≠ 0) : C.Justified (T.law (T.thr φ)) := by
  refine ⟨T.law_feasible _, fun l hl hsup => ?_⟩
  obtain ⟨r', rfl⟩ := hall l hl
  by_cases hr : r' = T.thr φ
  · subst hr
    exact superior_irrefl _ hsup
  · have hle := ((T.superior_iff _ _).1 hsup).1 φ hφ
    have hlt : T.gain φ r' < T.gain φ (T.thr φ) := by
      apply T.strictly_worse
      obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ r' ↔ e ∈ T.thr φ) := by
        by_contra hc
        exact hr (Finset.ext fun e => not_not.1 fun h => hc ⟨e, h⟩)
      by_cases her : e ∈ r'
      · left
        refine ⟨e, her, ?_⟩
        have hn : e ∉ T.thr φ := fun h => he ⟨fun _ => h, fun _ => her⟩
        have hnp : ¬ 0 < T.net φ e := fun h => hn (mem_filter.2 ⟨mem_univ e, h⟩)
        exact lt_of_le_of_ne (not_lt.1 hnp) (hties e)
      · right
        refine ⟨e, her, ?_⟩
        have hm : e ∈ T.thr φ := by
          by_contra h
          exact he ⟨fun h' => absurd h' her, fun h' => absurd h' h⟩
        exact (mem_filter.1 hm).2
    linarith

/-- For every chooser, a wrong finding is a loss of value to the defendant, never a gain. -/
theorem lossD_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wD - φ (T.wD - T.lossD) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.lossD_pos]))

/-- For every chooser, a wrong dismissal is a loss of value to the claimant, never a gain. -/
theorem lossC_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ φ T.wC - φ (T.wC - T.lossC) :=
  sub_nonneg.2 (hφ.1 (by linarith [T.lossC_pos]))

/-- Every chooser's cost of a wrong finding is nonnegative. -/
theorem cost₁_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ T.cost₁ φ :=
  mul_nonneg (C.chance_pos _).le (T.lossD_nonneg hφ)

/-- Every chooser's cost of a wrong dismissal is nonnegative. -/
theorem cost₂_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ T.cost₂ φ :=
  mul_nonneg (C.chance_pos _).le (T.lossC_nonneg hφ)

/-- For the utilitarian, a wrong finding costs the defendant's loss, weighted by its chance. -/
theorem cost₁_id : T.cost₁ id = C.chance T.defendant * T.lossD := by
  simp only [cost₁, id]
  ring

/-- For the utilitarian, a wrong dismissal costs the claimant's loss, weighted by its chance. -/
theorem cost₂_id : T.cost₂ id = C.chance T.claimant * T.lossC := by
  simp only [cost₂, id]
  ring

/-- The utilitarian's cost of a wrong finding is positive. -/
theorem cost₁_id_pos : 0 < T.cost₁ id := by
  rw [cost₁_id]
  exact mul_pos (C.chance_pos _) T.lossD_pos

/-- The utilitarian's cost of a wrong dismissal is positive. -/
theorem cost₂_id_pos : 0 < T.cost₂ id := by
  rw [cost₂_id]
  exact mul_pos (C.chance_pos _) T.lossC_pos

/-! ### Symmetric stakes: the preponderance of the evidence, for every chooser -/

/-- **Symmetric stakes** (a premise): the two parties have the same chance behind the veil, start from the same
position, and lose the same from a wrong decision against them. This is the ordinary civil dispute: a contract or a
debt, where neither error is the more severe loss. -/
structure Symmetric (T : CivilTrial C E) : Prop where
  chance_eq : C.chance T.claimant = C.chance T.defendant
  w_eq : T.wC = T.wD
  loss_eq : T.lossC = T.lossD

/-- With symmetric stakes the two errors cost every chooser the same. -/
theorem Symmetric.cost_eq {T : CivilTrial C E} (h : T.Symmetric) (φ : ℝ → ℝ) : T.cost₂ φ = T.cost₁ φ := by
  simp only [cost₁, cost₂, h.chance_eq, h.w_eq, h.loss_eq]

/-- With symmetric stakes, every chooser's net gain from finding for the claimant is its cost of an error times the
difference between the chance of a valid and of an invalid claim with that evidence. -/
theorem Symmetric.net_eq {T : CivilTrial C E} (h : T.Symmetric) (φ : ℝ → ℝ) (e : E) :
    T.net φ e = T.cost₁ φ * (T.pV e - T.pN e) := by
  rw [net, h.cost_eq]
  ring

/-- **The preponderance rule**: find for the claimant exactly on the evidence that makes a valid claim more likely
than an invalid one. -/
noncomputable def prep [Fintype E] : Finset E := univ.filter fun e => T.pN e < T.pV e

/-- Membership in the preponderance rule. -/
theorem mem_prep [Fintype E] {e : E} : e ∈ T.prep ↔ T.pN e < T.pV e := by
  simp [prep]

/-- **The preponderance rule is the posterior threshold 1/2.** On possible evidence, `pV > pN` exactly when the
posterior chance that the claim is valid exceeds one half. -/
theorem mem_prep_iff_post [Fintype E] {e : E} (hp : 0 < T.pV e + T.pN e) : e ∈ T.prep ↔ 1 / 2 < T.post e := by
  rw [mem_prep, post, lt_div_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- With symmetric stakes, every chooser's threshold is one half. -/
theorem Symmetric.tOf_eq {T : CivilTrial C E} (h : T.Symmetric) {φ : ℝ → ℝ} (h₁ : 0 < T.cost₁ φ) :
    T.tOf φ = 1 / 2 := by
  rw [tOf, h.cost_eq φ, div_eq_iff (by linarith)]
  ring

/-- **The preponderance rule is best for every chooser** (symmetric stakes): no civil rule gains more for any
chooser. -/
theorem prep_best [Fintype E] (hS : T.Symmetric) {φ : ℝ → ℝ} (hφ : Chooser φ) (r : Finset E) :
    T.gain φ r ≤ T.gain φ T.prep := by
  refine (DueProcess.optimal_iff (T.net φ) T.prep).2 ⟨fun e he => ?_, fun e he => ?_⟩ r
  · rw [hS.net_eq] at he
    rw [mem_prep]
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] :
      T.pV e - T.pN e ≤ 0)
    linarith
  · rw [hS.net_eq] at he
    rw [mem_prep]
    intro h
    have := mul_nonneg (T.cost₁_nonneg hφ) (by linarith : 0 ≤ T.pV e - T.pN e)
    linarith

/-- With symmetric stakes the preponderance rule is the utilitarian's threshold rule. -/
theorem prep_eq_thr_id [Fintype E] (hS : T.Symmetric) : T.prep = T.thr id := by
  ext e
  simp only [prep, thr, mem_filter, mem_univ, true_and, hS.net_eq]
  constructor
  · intro h
    exact mul_pos T.cost₁_id_pos (by linarith)
  · intro h
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos T.cost₁_id_pos.le (by linarith [not_lt.1 h'] :
      T.pV e - T.pN e ≤ 0)
    linarith

/-- **A rule that departs from the preponderance rule on informative evidence is beaten** (every chooser weakly,
the utilitarian strictly): with symmetric stakes, a rule that finds for the claimant where an invalid claim is more
likely, or dismisses where a valid claim is more likely, is inferior to the preponderance rule. -/
theorem prep_superior [Fintype E] (hS : T.Symmetric) {r : Finset E} {e : E} (he : T.pV e ≠ T.pN e)
    (hd : ¬ (e ∈ r ↔ e ∈ T.prep)) : C.Superior (T.law T.prep) (T.law r) := by
  refine (T.superior_iff _ _).2 ⟨fun φ hφ => T.prep_best hS hφ r, id, chooser_id, ?_⟩
  rw [T.prep_eq_thr_id hS]
  apply T.strictly_worse
  by_cases her : e ∈ r
  · left
    refine ⟨e, her, ?_⟩
    have hn : e ∉ T.prep := fun h => hd ⟨fun _ => h, fun _ => her⟩
    rw [mem_prep] at hn
    have hlt : T.pV e < T.pN e := lt_of_le_of_ne (not_lt.1 hn) he
    rw [hS.net_eq]
    exact mul_neg_of_pos_of_neg T.cost₁_id_pos (by linarith)
  · right
    refine ⟨e, her, ?_⟩
    have hm : e ∈ T.prep := by
      by_contra h
      exact hd ⟨fun h' => absurd h' her, fun h' => absurd h' h⟩
    rw [mem_prep] at hm
    rw [hS.net_eq]
    exact mul_pos T.cost₁_id_pos (by linarith)

/-- **The civil standard of proof is the preponderance of the evidence, and the veil fixes it** (every chooser;
derived). With symmetric stakes, and the contract choosing among the civil rules, a rule is justified if and only if
it agrees with the preponderance rule on every piece of evidence that tells a valid claim from an invalid one more
or less likely (where `pV = pN` the evidence is a tie, and either verdict is justified). Unlike the criminal
standard (`DueProcess.T3_justified_iff`), the number is fixed: posterior one half. -/
theorem justified_iff_prep [Fintype E] (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) (hS : T.Symmetric)
    (r : Finset E) : C.Justified (T.law r) ↔ ∀ e, T.pV e ≠ T.pN e → (e ∈ r ↔ e ∈ T.prep) := by
  constructor
  · intro hj e he
    by_contra hd
    exact hj.2 _ (T.law_feasible _) (T.prep_superior hS he hd)
  · intro hagree
    refine ⟨T.law_feasible r, fun l hl hsup => ?_⟩
    obtain ⟨r', rfl⟩ := hall l hl
    obtain ⟨-, φ, hφ, hlt⟩ := (T.superior_iff _ _).1 hsup
    have hopt : T.gain φ r' ≤ T.gain φ r := by
      refine (DueProcess.optimal_iff (T.net φ) r).2 ⟨fun e he => ?_, fun e he => ?_⟩ r'
      · rw [hS.net_eq] at he
        have hpos : T.pN e < T.pV e := by
          by_contra h
          have := mul_nonpos_of_nonneg_of_nonpos (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] :
            T.pV e - T.pN e ≤ 0)
          linarith
        exact (hagree e hpos.ne').2 (T.mem_prep.2 hpos)
      · rw [hS.net_eq] at he
        have hneg : T.pV e < T.pN e := by
          by_contra h
          have := mul_nonneg (T.cost₁_nonneg hφ) (by linarith [not_lt.1 h] : 0 ≤ T.pV e - T.pN e)
          linarith
        intro her
        have := T.mem_prep.1 ((hagree e hneg.ne).1 her)
        linarith
    linarith

/-! ### Asymmetric stakes: clear and convincing evidence -/

/-- **The utilitarian civil threshold** is the weighted loss of a wrong finding over the sum of the weighted losses
of both errors. -/
theorem tOf_id_eq : T.tOf id = C.chance T.defendant * T.lossD /
    (C.chance T.defendant * T.lossD + C.chance T.claimant * T.lossC) := by
  rw [tOf, cost₁_id, cost₂_id]

/-- **Asymmetric stakes raise the utilitarian threshold to `k / (k + 1)`**: when a wrong finding costs the defendant
`k` times what a wrong dismissal costs the claimant (a finding of fraud, the loss of custody or of liberty), and the
two have the same chance behind the veil. -/
theorem tOf_id_ratio (hχ : C.chance T.claimant = C.chance T.defendant) {k : ℝ} (hk : T.lossD = k * T.lossC) :
    T.tOf id = k / (k + 1) := by
  have hL := T.lossC_pos
  have hk0 : 0 < k := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hL.le
    linarith [T.lossD_pos]
  have hc := C.chance_pos T.defendant
  rw [tOf_id_eq, hk, hχ, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **Clear and convincing evidence**: where a wrong finding costs three times what a wrong dismissal costs, the
utilitarian threshold is a posterior of 3/4. -/
theorem clear_and_convincing (hχ : C.chance T.claimant = C.chance T.defendant) (hk : T.lossD = 3 * T.lossC) :
    T.tOf id = 3 / 4 := by
  rw [T.tOf_id_ratio hχ hk]
  norm_num

/-- **A wrong finding is the more severe loss** (a premise for asymmetric stakes): the defendant starts no better off
than the claimant, and a wrong finding leaves it no better off than a wrong dismissal leaves the claimant. -/
structure DefSevere (T : CivilTrial C E) : Prop where
  start : T.wD ≤ T.wC
  finish : T.wD - T.lossD ≤ T.wC - T.lossC

/-- **A wrong dismissal is the more severe loss** (the opposite premise). -/
structure ClaimSevere (T : CivilTrial C E) : Prop where
  start : T.wC ≤ T.wD
  finish : T.wC - T.lossC ≤ T.wD - T.lossD

/-- The identity behind the comparisons: a chooser's net gain against the utilitarian's, scaled. -/
theorem net_compare (φ : ℝ → ℝ) (e : E) :
    T.lossD * T.net φ e - (φ T.wD - φ (T.wD - T.lossD)) * T.net id e =
      C.chance T.claimant * T.pV e *
        (T.lossD * (φ T.wC - φ (T.wC - T.lossC)) - T.lossC * (φ T.wD - φ (T.wD - T.lossD))) := by
  simp only [net, cost₁, cost₂, id]
  ring

/-- Where a wrong finding is the more severe loss, every chooser's net gain from finding for the claimant is, scaled,
at most the utilitarian's. -/
theorem defSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.DefSevere) (e : E) :
    T.lossD * T.net φ e ≤ (φ T.wD - φ (T.wD - T.lossD)) * T.net id e := by
  have hch := DueProcess.chord_le hφ T.lossD_pos T.lossC_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.claimant * T.pV e := mul_nonneg (C.chance_pos _).le (T.pV_nonneg e)
  have := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith : T.lossD * (φ T.wC - φ (T.wC - T.lossC)) -
    T.lossC * (φ T.wD - φ (T.wD - T.lossD)) ≤ 0)
  linarith [T.net_compare φ e]

/-- Where a wrong dismissal is the more severe loss, every chooser's net gain is, scaled, at least the
utilitarian's. -/
theorem claimSevere_net {φ : ℝ → ℝ} (hφ : Chooser φ) (hS : T.ClaimSevere) (e : E) :
    (φ T.wD - φ (T.wD - T.lossD)) * T.net id e ≤ T.lossD * T.net φ e := by
  have hch := DueProcess.chord_le hφ T.lossC_pos T.lossD_pos hS.finish hS.start
  have h0 : 0 ≤ C.chance T.claimant * T.pV e := mul_nonneg (C.chance_pos _).le (T.pV_nonneg e)
  have := mul_nonneg h0 (by linarith : 0 ≤ T.lossD * (φ T.wC - φ (T.wC - T.lossC)) -
    T.lossC * (φ T.wD - φ (T.wD - T.lossD)))
  linarith [T.net_compare φ e]

/-- **Risk aversion raises the civil standard where a wrong finding is the more severe loss** (every chooser with
a positive cost of wrong dismissal): every chooser's threshold is at least the utilitarian `t*`. -/
theorem defSevere_raises (hS : T.DefSevere) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    T.tOf id ≤ T.tOf φ := by
  have hch := DueProcess.chord_le hφ T.lossD_pos T.lossC_pos hS.finish hS.start
  have hA : 0 ≤ T.cost₁ φ := T.cost₁_nonneg hφ
  have hcd := C.chance_pos T.defendant
  have hcc := C.chance_pos T.claimant
  have hlc := T.lossC_pos
  have hld := T.lossD_pos
  have hden : 0 < C.chance T.defendant * T.lossD + C.chance T.claimant * T.lossC := by positivity
  rw [tOf, tOf, cost₁_id, cost₂_id, div_le_div_iff₀ hden (by linarith)]
  simp only [cost₁, cost₂] at h₂ hA ⊢
  have hχ : 0 ≤ C.chance T.defendant * C.chance T.claimant :=
    mul_nonneg (C.chance_pos _).le (C.chance_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hch hχ]

/-- **The civil standard has a floor at `t*` where a wrong finding is the more severe loss** (every chooser;
derived from the veil). A justified law finds for the claimant on no evidence on which that loses for the
utilitarian. -/
theorem floor (hS : T.DefSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) :
    0 ≤ T.net id e := by
  by_contra hneg
  have hneg' : T.net id e < 0 := not_le.1 hneg
  have hsplit : ∀ φ, T.gain φ r = T.gain φ (r.erase e) + T.net φ e := fun φ =>
    (sum_erase_add r _ he).symm
  refine hj.2 (T.law (r.erase e)) (T.law_feasible _)
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.defSevere_net hφ hS e
    have h2 := mul_nonpos_of_nonneg_of_nonpos (T.lossD_nonneg hφ) hneg'.le
    have h3 : T.net φ e ≤ 0 := by
      by_contra hc
      have := mul_pos T.lossD_pos (not_le.1 hc)
      linarith
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-- **The floor in posterior form** (every chooser): where a wrong finding is the more severe loss, a justified law
finds for the claimant only on evidence whose posterior chance of a valid claim is at least `t*`: clear and
convincing evidence, at `k / (k + 1)` when a wrong finding costs `k` times a wrong dismissal. -/
theorem floor_post (hS : T.DefSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r)
    (hp : 0 < T.pV e + T.pN e) : T.tOf id ≤ T.post e := by
  by_contra hlt
  exact absurd (T.floor hS hj he)
    (not_le.2 ((DueProcess.post_iff_neg T.cost₁_id_pos T.cost₂_id_pos hp).2 (not_le.1 hlt)))

/-- **And a ceiling where a wrong dismissal is the more severe loss** (every chooser): a justified law finds for the
claimant on all evidence on which that gains for the utilitarian. -/
theorem ceiling (hS : T.ClaimSevere) {r : Finset E} (hj : C.Justified (T.law r)) {e : E}
    (hpos : 0 < T.net id e) : e ∈ r := by
  by_contra he
  have hsplit : ∀ φ, T.gain φ (insert e r) = T.gain φ r + T.net φ e := fun φ => by
    unfold gain
    rw [sum_insert he, add_comm]
  refine hj.2 (T.law (insert e r)) (T.law_feasible _)
    ((T.superior_iff _ _).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
  · have h1 := T.claimSevere_net hφ hS e
    have h2 := mul_nonneg (T.lossD_nonneg hφ) hpos.le
    have h3 : 0 ≤ T.net φ e := by
      by_contra hc
      have := mul_neg_of_pos_of_neg T.lossD_pos (not_le.1 hc)
      linarith
    rw [hsplit φ]
    linarith
  · rw [hsplit id]
    linarith

/-! ### Deterrence and chilling: Kaplow's standard (first-order model)

Lex.Criminal's first-order method (`Criminal.tD`), applied to civil liability (Kaplow 2012). Liability also acts
before any dispute: the chance of liability for harmful conduct deters it, and the chance of liability for lawful
conduct chills it. A rule's ex ante effect is `δ · P(liable | valid) - χ · P(liable | invalid)`, where `δ ≥ 0` is
what one unit of the first is worth to the chooser (harm deterred) and `χ ≥ 0` what one unit of the second costs it
(lawful activity chilled). The mix of cases is held fixed at the margin: a first-order model, stated on real numbers,
not a theorem of the veil. -/

/-- **Kaplow's threshold**: `(c₁ + χ / PN) / (c₁ + χ / PN + (c₂ + δ / PV))`. With `δ = χ = 0` it is the ex post
threshold `c₁ / (c₁ + c₂)`. -/
noncomputable def tK (c₁ c₂ δ χ PV PN : ℝ) : ℝ := (c₁ + χ / PN) / (c₁ + χ / PN + (c₂ + δ / PV))

/-- Without deterrence or chilling, Kaplow's threshold is the ex post threshold. -/
theorem tK_zero (c₁ c₂ PV PN : ℝ) : tK c₁ c₂ 0 0 PV PN = c₁ / (c₁ + c₂) := by
  simp [tK]

/-- **Not one half in general** (Kaplow): with symmetric ex post stakes (both errors cost `c`), the deterrence-based
threshold is below one half exactly when deterrence per unit of liability on valid claims exceeds chilling per unit
of liability on invalid ones (`χ / PN < δ / PV`). -/
theorem tK_lt_half_iff {c δ χ PV PN : ℝ} (h1 : 0 < c + χ / PN) (h2 : 0 < c + δ / PV) :
    tK c c δ χ PV PN < 1 / 2 ↔ χ / PN < δ / PV := by
  unfold tK
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **And one half exactly when deterrence and chilling balance.** -/
theorem tK_eq_half_iff {c δ χ PV PN : ℝ} (h1 : 0 < c + χ / PN) (h2 : 0 < c + δ / PV) :
    tK c c δ χ PV PN = 1 / 2 ↔ χ / PN = δ / PV := by
  unfold tK
  rw [div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Kaplow's likelihood-ratio form.** Where only the ex ante effects count, liability on the evidence `e` gains
exactly when its likelihood ratio `P(e | valid) / P(e | invalid)` exceeds `χ / δ`: the threshold is on the
likelihood ratio, and the prior chance that claims are valid does not enter. -/
theorem kaplow_lr {δ χ x y : ℝ} (hδ : 0 < δ) (hy : 0 < y) :
    0 < δ * x - χ * y ↔ χ / δ < x / y := by
  rw [div_lt_div_iff₀ hδ hy]
  constructor <;> intro h <;> linarith

/-- **The base rate does not enter**: scaling the chance of valid claims (and with it each `pV e`) by any `ρ > 0`
leaves `P(e | valid) = pV e / PV`, and so Kaplow's verdict, unchanged. -/
theorem lr_prior_free {ρ x X : ℝ} (hρ : 0 < ρ) : ρ * x / (ρ * X) = x / X :=
  mul_div_mul_left x X hρ.ne'

variable [Fintype E]

/-- The total chance of a valid claim. -/
noncomputable def PV : ℝ := ∑ e, T.pV e

/-- The total chance of an invalid claim. -/
noncomputable def PN : ℝ := ∑ e, T.pN e

/-- **The net gain of liability on `e` with deterrence and chilling**, for the chooser `φ` (first order). -/
noncomputable def netK (φ : ℝ → ℝ) (δ χ : ℝ) (e : E) : ℝ :=
  T.net φ e + δ * (T.pV e / T.PV) - χ * (T.pN e / T.PN)

/-- With deterrence and chilling the two errors' costs both rise: `c₂' = c₂ + δ / PV`, `c₁' = c₁ + χ / PN`. -/
theorem netK_eq (φ : ℝ → ℝ) (δ χ : ℝ) (e : E) :
    T.netK φ δ χ e = (T.cost₂ φ + δ / T.PV) * T.pV e - (T.cost₁ φ + χ / T.PN) * T.pN e := by
  simp only [netK, net]
  ring

/-- **The best civil rule with deterrence and chilling** (every chooser; first order): find for the claimant exactly
where `netK` is positive. -/
theorem thrK_best (φ : ℝ → ℝ) (δ χ : ℝ) (r : Finset E) :
    ∑ e ∈ r, T.netK φ δ χ e ≤ ∑ e ∈ univ.filter (fun e => 0 < T.netK φ δ χ e), T.netK φ δ χ e :=
  DueProcess.sum_le_sum_pos _ r

/-- **It is a posterior threshold at Kaplow's `tK`** (every chooser with positive raised costs). -/
theorem netK_pos_iff {φ : ℝ → ℝ} {δ χ : ℝ} (h₁ : 0 < T.cost₁ φ + χ / T.PN) (h₂ : 0 < T.cost₂ φ + δ / T.PV)
    {e : E} (hp : 0 < T.pV e + T.pN e) :
    0 < T.netK φ δ χ e ↔ tK (T.cost₁ φ) (T.cost₂ φ) δ χ T.PV T.PN < T.post e := by
  rw [netK_eq]
  exact DueProcess.post_iff h₁ h₂ hp

end CivilTrial

/-! ## 2. The burden of proof and presumptions -/

open Classical in
/-- **Who bears the burden of proof** (premise; Hay and Spier 1997). Evidence that settles the dispute exists for
the party in the right, costs `k > 0` to produce and less than the stake, so under premise I the party with the
burden produces it exactly when it is in the right, and the court decides rightly either way. `onClaimant` puts the
burden on the claimant (the claimant pays `k` when its claim is valid), `onDefendant` on the defendant (it pays `k`
when the claim is invalid). The parties are alike: the same chance behind the veil and the same position `w` (what
the law entitles each to). No other being is affected. -/
structure Burden (C : Contract W) where
  claim : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  ne : claimant ≠ defendant
  onClaimant : C.Law
  onDefendant : C.Law
  feasC : onClaimant ∈ C.feasible
  feasD : onDefendant ∈ C.feasible
  w : ℝ
  k : ℝ
  k_pos : 0 < k
  chance_eq : C.chance claimant = C.chance defendant
  welC_cl : ∀ s, C.welfare onClaimant s claimant = w - if claim s then k else 0
  welC_df : ∀ s, C.welfare onClaimant s defendant = w
  welD_cl : ∀ s, C.welfare onDefendant s claimant = w
  welD_df : ∀ s, C.welfare onDefendant s defendant = w - if claim s then 0 else k
  other : ∀ s b, b ≠ claimant → b ≠ defendant → C.welfare onClaimant s b = C.welfare onDefendant s b

namespace Burden

open Classical

variable (B : Burden C)

open Classical in
/-- The prior chance that the claim is valid. -/
noncomputable def PV : ℝ := ∑ s ∈ C.states, if B.claim s then C.prob s else 0

open Classical in
/-- The prior chance that the claim is invalid. -/
noncomputable def PN : ℝ := ∑ s ∈ C.states, if B.claim s then 0 else C.prob s

/-- Outside the two parties the allocations of the burden change nothing. -/
theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({B.claimant, B.defendant} : Finset W.Being)) :
    C.welfare B.onClaimant s b = C.welfare B.onDefendant s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact B.other s b hb.1 hb.2

/-- **What the allocation of the burden is worth.** For every chooser, the gain from putting the burden on the
claimant rather than on the defendant is the cost of producing evidence (valued at the parties' position) times the
difference between the prior chances of an invalid and a valid claim. -/
theorem delta_eq (φ : ℝ → ℝ) : C.delta {B.claimant, B.defendant} φ B.onClaimant B.onDefendant =
    C.chance B.claimant * (φ B.w - φ (B.w - B.k)) * (B.PN - B.PV) := by
  classical
  unfold Contract.delta PN PV
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair B.ne, B.welC_cl, B.welC_df, B.welD_cl, B.welD_df, ← B.chance_eq]
  by_cases h : B.claim s <;> simp [h] <;> ring

/-- **The burden goes on the party whose claim is less likely a priori** (Hay and Spier 1997; every chooser weakly,
the utilitarian strictly). Evidence is then produced only in the rarer case, at the same accuracy, so the expected cost
of proof is least. A presumption is this default: the court presumes the a priori likelier state until it is
proved otherwise. -/
theorem superior (hlt : B.PV < B.PN) : C.Superior B.onClaimant B.onDefendant :=
  Contract.superior_of_delta _ (fun _ _ hb => B.outside hb)
    (fun φ hφ => by
      rw [delta_eq]
      exact mul_nonneg (mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (hφ.1 (by linarith [B.k_pos]))))
        (by linarith))
    (by
      rw [delta_eq]
      have : (id B.w - id (B.w - B.k)) = B.k := by simp
      rw [this]
      exact mul_pos (mul_pos (C.chance_pos _) B.k_pos) (by linarith))

/-- **The mirror case**: where the claim is more likely valid than not, the burden goes on the defendant. -/
theorem superior_onDefendant (hlt : B.PN < B.PV) : C.Superior B.onDefendant B.onClaimant :=
  Contract.superior_of_delta _ (fun _ _ hb => (B.outside hb).symm)
    (fun φ hφ => by
      rw [Contract.delta_swap, delta_eq]
      have := mul_nonneg (mul_nonneg (C.chance_pos B.claimant).le
        (sub_nonneg.2 (hφ.1 (by linarith [B.k_pos] : B.w - B.k ≤ B.w)))) (by linarith : 0 ≤ B.PV - B.PN)
      linarith)
    (by
      rw [Contract.delta_swap, delta_eq]
      have : (id B.w - id (B.w - B.k)) = B.k := by simp
      rw [this]
      have := mul_pos (mul_pos (C.chance_pos B.claimant) B.k_pos) (by linarith : 0 < B.PV - B.PN)
      linarith)

/-- **The allocation the veil chooses** (every chooser): when the contract chooses between the two allocations and
the claim is less likely than not, the burden on the claimant is justified and the burden on the defendant is not. -/
theorem justified (hfeas : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) (hlt : B.PV < B.PN) :
    C.Justified B.onClaimant ∧ ¬ C.Justified B.onDefendant := by
  refine ⟨⟨B.feasC, fun l hl hs => ?_⟩, fun hj => hj.2 _ B.feasC (B.superior hlt)⟩
  rcases hfeas l hl with rfl | rfl
  · exact superior_irrefl _ hs
  · exact superior_asymm (B.superior hlt) hs

open Classical in
/-- The prior chance of a valid claim, when the claim is that the defendant is a bad actor, is the defendant's
chance of being bad. -/
theorem PV_eq_pBad (hc : ∀ s, B.claim s ↔ C.bad s B.defendant) : B.PV = Contract.pBad C B.defendant := by
  unfold PV Contract.pBad
  rw [sum_filter]
  exact sum_congr rfl fun s _ => by simp only [hc s]

open Classical in
/-- The two prior chances add up to the total weight of the states. -/
theorem PV_add_PN : B.PV + B.PN = ∑ s ∈ C.states, C.prob s := by
  unfold PV PN
  rw [← sum_add_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

/-- **The burden of proof lies on the accusation** (every chooser weakly, the utilitarian strictly; derived from
G3). Where the claim is that the defendant (an actor) is a bad actor, bad actors are a minority (`BadMinority`), so
the claim is less likely than not a priori, and the burden goes on the one who makes it. In criminal cases this is
the accusation's burden (`DueProcess.Trial.acquits_without_evidence`, Courts K36(1)); in civil cases, the burden of
proving fraud or bad faith. -/
theorem on_accusation (hB : BadMinority C) (hc : ∀ s, B.claim s ↔ C.bad s B.defendant)
    (hact : W.actor B.defendant) : C.Superior B.onClaimant B.onDefendant := by
  apply B.superior
  have h1 := hB.lt_half B.defendant hact
  have h2 := B.PV_add_PN
  rw [B.PV_eq_pBad hc] at h2 ⊢
  linarith

end Burden

section Presumption

variable {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']

open Classical in
/-- **Presumptions are kind-blind** (every chooser; derived from G2). Whoever is accused, of whatever kind,
substrate, place, generation or lineage, the prior chances of guilt and of innocence are the same; so for any two
accusations with the same stakes, convicting on the prior alone gains or loses the same for every chooser. A
presumption of guilt, fault or bad faith keyed to the kind of a being has no ground in the base rate
(`DueProcess.Trial.prior_eq`, `EqualRights.bad_given_eq`). -/
theorem presumption_kind_blind (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') {φ : ℝ → ℝ}
    (h₁ : T.cost₁ φ = T'.cost₁ φ) (h₂ : T.cost₂ φ = T'.cost₂ φ) :
    T.cost₂ φ * ∑ e, T.pG e - T.cost₁ φ * ∑ e, T.pI e =
      T'.cost₂ φ * ∑ e, T'.pG e - T'.cost₁ φ * ∑ e, T'.pI e := by
  have hG := T.prior_eq T'
  have hb := C.bad_chance_eq _ _ T.accused_actor T'.accused_actor
  have hI : ∑ e, T.pI e = ∑ e, T'.pI e := by
    rw [DueProcess.Trial.sum_pI, DueProcess.Trial.sum_pI]
    have e1 := sum_filter_add_sum_filter_not C.states (fun s => C.bad s T.accused) C.prob
    have e2 := sum_filter_add_sum_filter_not C.states (fun s => C.bad s T'.accused) C.prob
    linarith
  rw [hG, hI, h₁, h₂]

end Presumption

/-! ## 3. Relevance, exclusion, hearsay

Stated on `DueProcess.Trial` (the criminal trial); the same arithmetic holds for `CivilTrial`, whose rules are
compared by the same sums. -/

section Relevance

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

/-- **Relevance** (FRE 401; Lempert 1977): evidence is relevant when its likelihood ratio is not one, i.e. it is not
exactly as likely under guilt as under innocence (cross-multiplied with the prior chances). -/
def Relevant (e : E) : Prop := T.pG e * Criminal.PI T ≠ T.pI e * Criminal.PG T

/-- **Relevant evidence is evidence that moves the posterior** away from the prior chance of guilt. -/
theorem post_eq_prior_iff {e : E} (hp : 0 < T.pG e + T.pI e) (hP : 0 < Criminal.PG T + Criminal.PI T) :
    T.post e = Criminal.PG T / (Criminal.PG T + Criminal.PI T) ↔ ¬ Relevant T e := by
  unfold Relevant
  rw [DueProcess.Trial.post, div_eq_div_iff hp.ne' hP.ne', not_not]
  constructor <;> intro h <;> linear_combination h

/-- On irrelevant evidence, convicting gains for any valuation exactly what convicting on the prior alone gains,
rescaled. -/
theorem irrelevant_net (φ : ℝ → ℝ) {e : E} (h : ¬ Relevant T e) :
    (Criminal.PG T + Criminal.PI T) * T.net φ e =
      (T.pG e + T.pI e) * (T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T) := by
  unfold Relevant at h
  rw [not_not] at h
  simp only [DueProcess.Trial.net]
  linear_combination (T.cost₂ φ + T.cost₁ φ) * h

/-- **Irrelevant evidence never changes a verdict** (every valuation): on possible irrelevant evidence, convicting
gains exactly when convicting on the prior alone gains. -/
theorem irrelevant_sign (φ : ℝ → ℝ) {e : E} (h : ¬ Relevant T e) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T := by
  have key := irrelevant_net T φ h
  constructor
  · intro hn
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 h')
    have := mul_pos hP hn
    linarith
  · intro hn
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.1 h')
    have := mul_pos hp hn
    linarith

variable {E' : Type} [DecidableEq E']

/-- **The rule that decides only on what `g` keeps of the evidence**: excluding a kind of evidence is deciding on a
coarsening `g` of what the court sees (convict on `e` exactly when `g e ∈ r'`). -/
def coarse (g : E → E') (r' : Finset E') : Finset E := univ.filter fun e => g e ∈ r'

/-- **Exclusion never helps a Bayesian fact-finder** (every chooser; Blackwell's theorem for the court). For every
chooser `φ`, every rule that ignores what `g` forgets is worth no more to `φ`, over every long enough horizon, than
`φ`'s own threshold rule on the full evidence. -/
theorem exclusion_weak (φ : ℝ → ℝ) (g : E → E') (r' : Finset E') :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (coarse g r')) ≤ C.value n φ (T.law (T.thr φ)) :=
  T.best φ _

/-- **And it strictly hurts where the excluded distinction matters** (every chooser): if `g` pools evidence on which
convicting gains for `φ` with evidence on which it loses, every rule that ignores the distinction is strictly worse
for `φ` than its threshold rule. -/
theorem exclusion_strict (φ : ℝ → ℝ) {g : E → E'} {e₁ e₂ : E} (hg : g e₁ = g e₂) (h₁ : 0 < T.net φ e₁)
    (h₂ : T.net φ e₂ < 0) (r' : Finset E') :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law (coarse g r')) < C.value n φ (T.law (T.thr φ)) := by
  apply T.strictly_worse
  by_cases h : g e₂ ∈ r'
  · exact Or.inl ⟨e₂, mem_filter.2 ⟨mem_univ _, h⟩, h₂⟩
  · refine Or.inr ⟨e₁, fun hm => h ?_, h₁⟩
    rw [← hg]
    exact (mem_filter.1 hm).2

/-- **Under `Severe`, excluding the distinction costs the conviction** (every chooser; from the floor
`DueProcess.Trial.floor`). If a justified law cannot tell `e₁` from `e₂`, and convicting on `e₂` loses for the
utilitarian, it acquits on `e₁` too, however incriminating `e₁` is. -/
theorem coarse_acquits_of_severe (hS : T.Severe) {g : E → E'} {r' : Finset E'}
    (hj : C.Justified (T.law (coarse g r'))) {e₁ e₂ : E} (hg : g e₁ = g e₂) (h₂ : T.net id e₂ < 0) :
    e₁ ∉ coarse g r' := by
  intro h1
  have h2 : e₂ ∈ coarse g r' := mem_filter.2 ⟨mem_univ _, hg ▸ (mem_filter.1 h1).2⟩
  have := T.floor hS hj h2
  linarith

/-- **Exclusion helps only a fact-finder that is not Bayesian** (every chooser). If some rule that ignores a
distinction is strictly better for `φ` than the rule `rF` the fact-finder applies to the full evidence, then `rF` is
not `φ`'s threshold rule: it convicts on evidence where convicting loses for `φ`, or acquits where it gains. -/
theorem exclusion_helps_only_nonBayes (φ : ℝ → ℝ) {rF : Finset E} {g : E → E'} {r' : Finset E'}
    (h : ∀ᶠ n in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (coarse g r'))) :
    (∃ e, 0 < T.net φ e ∧ e ∉ rF) ∨ ∃ e, T.net φ e < 0 ∧ e ∈ rF := by
  by_contra hc
  have hopt := (T.best_iff φ rF).2
    ⟨fun e he => by_contra fun h' => hc (Or.inl ⟨e, he, h'⟩), fun e he h' => hc (Or.inr ⟨e, he, h'⟩)⟩
  obtain ⟨n, h1, h2⟩ := ((hopt (coarse g r')).and h).exists
  linarith

omit [Fintype E] in
/-- **Prejudice: exclusion helps where admission misleads** (FRE 403; every chooser). If a fact-finder, given the
full evidence, convicts on a nonempty set `D` of evidence on which convicting loses for `φ` (it overweights that
evidence), then a rule without those convictions is strictly better for `φ`. -/
theorem prejudice_exclusion_helps (φ : ℝ → ℝ) {rF D : Finset E} (hD : D ⊆ rF) (hne : D.Nonempty)
    (hneg : ∀ e ∈ D, T.net φ e < 0) :
    ∀ᶠ n in Filter.atTop, C.value n φ (T.law rF) < C.value n φ (T.law (rF \ D)) := by
  rw [T.eventually_lt_iff]
  have hs := sum_sdiff hD (f := T.net φ)
  have hD0 : ∑ e ∈ D, T.net φ e < ∑ e ∈ D, (0 : ℝ) := sum_lt_sum_of_nonempty hne hneg
  rw [sum_const_zero] at hD0
  unfold DueProcess.Trial.gain
  linarith

/-- **Exclusion is a garbling** (Lex.Speech's Blackwell theorem, for any decision problem of a fact-finder):
deciding on `g` of the signal is acting on the garbling of the experiment by the deterministic matrix of `g`, which is
never worth more. -/
theorem exclusion_is_garbling {Θ X Y A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    [DecidableEq Y] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (g : X → Y) :
    Speech.value π u (Speech.garble P (Speech.det g)) ≤ Speech.value π u P :=
  Speech.blackwell (Speech.stochastic_det g)

/-- **Hearsay: an experiment the court cannot calibrate** (every chooser). Suppose a statement's reliability is
unknown: under one possible calibration (`T₁`) convicting on the evidence `e` gains for `φ`, under another (`T₂`) it
loses. Then every rule is strictly worse for `φ` than the best rule under at least one of the calibrations: no use of
the statement is safe. Where the calibrations agree in sign the statement can be used (`hearsay_robust`). -/
theorem hearsay_uncalibrated {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}
    (T₁ : DueProcess.Trial C₁ E) (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) {e : E}
    (h₁ : 0 < T₁.net φ e) (h₂ : T₂.net φ e < 0) (r : Finset E) :
    T₁.gain φ r < T₁.gain φ (T₁.thr φ) ∨ T₂.gain φ r < T₂.gain φ (T₂.thr φ) := by
  by_cases he : e ∈ r
  · exact Or.inr (DueProcess.sum_lt_sum_pos _ r (Or.inl ⟨e, he, h₂⟩))
  · exact Or.inl (DueProcess.sum_lt_sum_pos _ r (Or.inr ⟨e, he, h₁⟩))

/-- **Hearsay whose calibrations agree** (every chooser): if the threshold rules under the possible calibrations
coincide, that rule is best under each of them, so the statement can be admitted. -/
theorem hearsay_robust {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}
    (T₁ : DueProcess.Trial C₁ E) (T₂ : DueProcess.Trial C₂ E) (φ : ℝ → ℝ) (h : T₁.thr φ = T₂.thr φ)
    (r : Finset E) : T₁.gain φ r ≤ T₁.gain φ (T₁.thr φ) ∧ T₂.gain φ r ≤ T₂.gain φ (T₁.thr φ) :=
  ⟨DueProcess.sum_le_sum_pos _ r, h ▸ DueProcess.sum_le_sum_pos _ r⟩

end Relevance

/-! ## 4. Rules that change only verdicts: silence, exclusion, privileges

The engine (`Verdicts`: two laws that differ only in offences and verdicts; every chooser's change in value is
`χA · lossA φ · dConv + χV · lossV φ · dHarm`, `DueProcess.Verdicts.delta_eq`) moved to `Lex.DueProcess`, so that every procedural rule that changes only verdicts can use it:
`DueProcess.Verdicts` with all its lemmas (`superior_of_both`, `bound_severe`, `superior_of_severe`,
`prefers_iff_of_severe`, `dConv_eq`, `dHarm_eq`, `U_eq`, `silence_superior`, `liability_beats_exclusion`,
`privilege_superior`, ...). The old names remain as deprecated aliases at the end of this file. -/

/-! ### Seidmann and Stein: the equilibrium

Suspects are innocent (mass `i`), guilty with a lie that is never exposed (mass `g₀`), or guilty with a lie exposed
with chance `x < 1` (mass `g₁`). Innocent suspects tell the truth; an unexposed lie looks the same. Besides the
statement the court sees other evidence `e`, with chance `pG e` under guilt and `pI e` under innocence, and convicts a
speaker when the posterior chance of guilt exceeds `t`. Without the right (`N`) silence is conclusive, so every
guilty suspect whose lie may survive lies; with it (`R`) silence costs only the conviction chance `c₀` on the other
evidence, so the exposable guilty fall silent when `c₀` is below what lying costs them. -/

section SeidmannStein

variable {E : Type} [Fintype E] (pG pI : E → ℝ)

/-- The posterior chance of guilt of a speaker given the other evidence `e`, when guilty speakers have mass `a` and
innocent ones mass `i`. -/
noncomputable def postS (a i : ℝ) (e : E) : ℝ := a * pG e / (a * pG e + i * pI e)

omit [Fintype E] in
/-- **More guilty liars, less credible statements**: the posterior on every piece of evidence rises with the mass of
guilty speakers. -/
theorem postS_mono {a a' i : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hi : 0 < i) {e : E} (hG : 0 ≤ pG e)
    (hI : 0 < pI e) : postS pG pI a i e ≤ postS pG pI a' i e := by
  have ha' : 0 ≤ a' := ha.trans haa
  have h1 : 0 < a * pG e + i * pI e := by positivity
  have h2 : 0 < a' * pG e + i * pI e := by positivity
  unfold postS
  rw [div_le_div_iff₀ h1 h2]
  have e1 : a' * pG e * (a * pG e + i * pI e) - a * pG e * (a' * pG e + i * pI e) =
      (a' - a) * pG e * (i * pI e) := by ring
  have : 0 ≤ (a' - a) * pG e * (i * pI e) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 haa) hG) (mul_nonneg hi.le hI.le)
  linarith

/-- The evidence on which a speaker is convicted. -/
noncomputable def convSet (a i t : ℝ) : Finset E := univ.filter fun e => t < postS pG pI a i e

/-- **The conviction sets nest**: with more guilty liars, a speaker is convicted on more evidence. -/
theorem convSet_mono {a a' i t : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hi : 0 < i) (hG : ∀ e, 0 ≤ pG e)
    (hI : ∀ e, 0 < pI e) : convSet pG pI a i t ⊆ convSet pG pI a' i t := fun e he =>
  mem_filter.2 ⟨mem_univ e, (mem_filter.1 he).2.trans_le (postS_mono pG pI ha haa hi (hG e) (hI e))⟩

/-- **Seidmann and Stein: the right to silence helps the innocent.** Without the right, silence is conclusive: a
guilty suspect whose lie is exposed with chance `x < 1`, and whose unexposed statement is convicted with chance
`qN < 1`, strictly prefers lying (it is convicted with chance `x + (1 - x) qN < 1`). With the right, silence costs
only `c₀`; where `c₀ < x + (1 - x) qR` the exposable guilty fall silent. Guilty speakers then have mass `g₀` with the
right and `g₀ + (1 - x) g₁` without, so an innocent speaker's conviction chance with the right is at most its chance
without it. -/
theorem seidmann_stein {g₀ g₁ i x t qN qR c₀ : ℝ} (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hi : 0 < i)
    (hx : x < 1) (hqN : qN < 1) (hR : c₀ < x + (1 - x) * qR) (hG : ∀ e, 0 ≤ pG e) (hI : ∀ e, 0 < pI e) :
    x + (1 - x) * qN < 1 ∧ c₀ < x + (1 - x) * qR ∧
      ∑ e ∈ convSet pG pI g₀ i t, pI e ≤ ∑ e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e := by
  refine ⟨by nlinarith, hR, ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (convSet_mono pG pI hg₀ (by nlinarith) hi hG hI) fun e _ _ => (hI e).le

/-- **Strictly**, where some evidence convicts a speaker without the right and not with it. -/
theorem seidmann_stein_strict {g₀ g₁ i x t : ℝ} (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hi : 0 < i) (hx : x < 1)
    (hG : ∀ e, 0 ≤ pG e) (hI : ∀ e, 0 < pI e) {e : E} (hN : e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t)
    (hR : e ∉ convSet pG pI g₀ i t) :
    ∑ e ∈ convSet pG pI g₀ i t, pI e < ∑ e ∈ convSet pG pI (g₀ + (1 - x) * g₁) i t, pI e :=
  sum_lt_sum_of_subset (convSet_mono pG pI hg₀ (by nlinarith) hi hG hI) hN hR (hI e)
    fun j _ _ => (hI j).le

end SeidmannStein

/-! ### The officer's incentives (premise I, with G) -/

section Officer

/-- An officer's payoff from an unlawful search: what a conviction is worth to it (`v`), times the chance the search
brings one (`c`), plus its malice (`m`, the gain a bad officer takes from harming the searched; zero for a good one),
less the personal liability it bears (`f`) and the effort (`κ`). -/
def searchPay (v c m f κ : ℝ) : ℝ := v * c + m - f - κ

/-- **Exclusion deters the zealous officer** (premise I): an officer that searches unlawfully only for convictions
(`m = 0`) and bears no liability gains nothing from it once the evidence is excluded (`c = 0`), so it does not
search, though it would where the evidence counts (`v c > κ`). -/
theorem exclusion_deters_zealous {v c κ : ℝ} (hκ : 0 < κ) (hv : κ < v * c) :
    searchPay v 0 0 0 κ < 0 ∧ 0 < searchPay v c 0 0 κ := by
  unfold searchPay
  constructor <;> linarith

/-- **Exclusion does not deter the bad officer** (premise G): an officer whose gain is malice (`m > κ`) searches
whatever happens to the evidence. Under G every officer is bad in some state (`Contract.exists_bad`), so exclusion
alone leaves unlawful searches with the chance of a bad officer. -/
theorem exclusion_fails_malicious {v m κ : ℝ} (hm : κ < m) : 0 < searchPay v 0 m 0 κ := by
  unfold searchPay
  linarith

/-- **Personal liability deters both** (premise I): a liability `f` greater than the officer's whole gain
(`v c + m - κ`) makes the search pay less than not searching. -/
theorem liability_deters {v c m f κ : ℝ} (hf : v * c + m - κ < f) : searchPay v c m f κ < 0 := by
  unfold searchPay
  linarith

/-- **Liability the officer does not bear deters nothing** (the office's indifference): if the office pays and does
not pass the cost on (`f = 0` for the officer), the officer's payoff is as with no liability. -/
theorem office_liability_fails (v c m κ : ℝ) : searchPay v c m 0 κ = v * c + m - κ := by
  unfold searchPay
  ring

/-- **I1 at work for officers** (the core's `Contract.act_ne_of_lt`): a self-interested officer does not take an
action that pays it less than another it could take. Where the search pays less than not searching, it does not
search. -/
theorem officer_no_search {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {search stay : C.Action} (hlt : C.payoffIf l s o search < C.payoffIf l s o stay) : C.act l s o ≠ search :=
  Contract.act_ne_of_lt ho hs hlt

end Officer

/-! ### Coerced evidence -/

section Coerced

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

/-- **Coerced evidence is worthless** (every valuation). A confession obtained by coercion is made whether the
accused is guilty or not, so it is irrelevant (its likelihood ratio is one); then convicting on it gains exactly what
convicting on the prior alone gains, and excluding it costs no verdict (`irrelevant_sign`). Excluding it always is
therefore free, and it removes the officer's reason to coerce. -/
theorem coerced_worthless (φ : ℝ → ℝ) {e : E} (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T)
    (hp : 0 < T.pG e + T.pI e) (hP : 0 < Criminal.PG T + Criminal.PI T) :
    0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T :=
  irrelevant_sign T φ (not_not.2 hcoerce) hp hP

end Coerced

/-! ## 5. Character and prior conduct (Sanchirico 2001) -/

section PriorConduct

variable {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial C E)

/-- **The rule that convicts on a likelihood ratio above `κ`**: on `e` exactly when `P(e | guilty) > κ P(e | innocent)`.
Every posterior threshold is of this form for some `κ`, and a record that raises the prior chance of guilt lowers the
`κ` the same posterior threshold needs. -/
noncomputable def lrRule (κ : ℝ) : Finset E :=
  univ.filter fun e => κ * (T.pI e / Criminal.PI T) < T.pG e / Criminal.PG T

/-- A lower likelihood-ratio cutoff convicts on more evidence. -/
theorem lrRule_anti {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) : lrRule T κ₀ ⊆ lrRule T κ₁ := by
  intro e he
  have hPI : 0 ≤ Criminal.PI T := sum_nonneg fun e _ => T.pI_nonneg e
  have hq : 0 ≤ T.pI e / Criminal.PI T := div_nonneg (T.pI_nonneg e) hPI
  exact mem_filter.2 ⟨mem_univ e, lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hq) (mem_filter.1 he).2⟩

/-- **The deterrence margin is greatest when conviction follows exactly the incriminating evidence** (likelihood
ratio above one): no rule has a larger `P(convict | guilty) - P(convict | innocent)`. -/
theorem margin_le_incriminating (r : Finset E) : Criminal.margin T r ≤ Criminal.margin T (lrRule T 1) := by
  refine (DueProcess.optimal_iff (fun e => T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) (lrRule T 1)).2
    ⟨fun e he => mem_filter.2 ⟨mem_univ e, by linarith⟩, fun e he hm => ?_⟩ r
  have := (mem_filter.1 hm).2
  linarith

/-- **A record raises the conviction chance of the guilty and of the innocent alike** (Sanchirico): lowering the
cutoff from `κ₀` to `κ₁` raises both `P(convict | guilty)` and `P(convict | innocent)`. -/
theorem record_raises_both {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) :
    ∑ e ∈ lrRule T κ₀, T.pG e ≤ ∑ e ∈ lrRule T κ₁, T.pG e ∧
      ∑ e ∈ lrRule T κ₀, T.pI e ≤ ∑ e ∈ lrRule T κ₁, T.pI e :=
  ⟨sum_le_sum_of_subset_of_nonneg (lrRule_anti T h) fun e _ _ => T.pG_nonneg e,
    sum_le_sum_of_subset_of_nonneg (lrRule_anti T h) fun e _ _ => T.pI_nonneg e⟩

/-- **What the record does to deterrence** is the margin of the evidence it adds to the conviction set. -/
theorem record_margin_change {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) :
    Criminal.margin T (lrRule T κ₁) = Criminal.margin T (lrRule T κ₀) +
      ∑ e ∈ lrRule T κ₁ \ lrRule T κ₀, (T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) := by
  unfold Criminal.margin
  rw [add_comm, sum_sdiff (lrRule_anti T h)]

/-- **Where it convicts on evidence that does not incriminate, the record lowers deterrence** (Sanchirico 2001). If
the standard without the record already convicts down to a likelihood ratio `κ₀ ≤ 1`, a record that lowers the cutoff
adds only evidence no more likely under guilt than under innocence, and the deterrence margin does not rise. -/
theorem record_lowers_margin {κ₁ κ₀ : ℝ} (h : κ₁ ≤ κ₀) (h1 : κ₀ ≤ 1) :
    Criminal.margin T (lrRule T κ₁) ≤ Criminal.margin T (lrRule T κ₀) := by
  rw [record_margin_change T h]
  have hPI : 0 ≤ Criminal.PI T := sum_nonneg fun e _ => T.pI_nonneg e
  have : ∑ e ∈ lrRule T κ₁ \ lrRule T κ₀, (T.pG e / Criminal.PG T - T.pI e / Criminal.PI T) ≤ 0 := by
    refine sum_nonpos fun e he => ?_
    have hn : ¬ κ₀ * (T.pI e / Criminal.PI T) < T.pG e / Criminal.PG T := fun h' =>
      (mem_sdiff.1 he).2 (mem_filter.2 ⟨mem_univ e, h'⟩)
    have hq : 0 ≤ T.pI e / Criminal.PI T := div_nonneg (T.pI_nonneg e) hPI
    have : κ₀ * (T.pI e / Criminal.PI T) ≤ T.pI e / Criminal.PI T := by nlinarith
    linarith [not_lt.1 hn]
  linarith

/-- **The test for prior conduct on the question of guilt** (first order, every chooser with deterrence weight `δ`;
Lex.Criminal's `gain_add_margin`). Admitting the record (rule `r₁`) rather than excluding it (rule `r₀`) is worse
exactly when the deterrence it loses outweighs the accuracy it gains. -/
theorem exclude_record_iff (φ : ℝ → ℝ) (δ : ℝ) (r₀ r₁ : Finset E) :
    T.gain φ r₁ + δ * Criminal.margin T r₁ < T.gain φ r₀ + δ * Criminal.margin T r₀ ↔
      T.gain φ r₁ - T.gain φ r₀ < δ * (Criminal.margin T r₀ - Criminal.margin T r₁) := by
  constructor <;> intro h <;> linarith

/-- **At sentencing, the record raises deterrence** (first order). Once guilt is found, a sanction `S` imposed on
conviction gives the offender an expected-sanction margin of `S` times the rule's margin; a higher sanction for
repeat offenders (`S ≤ S'`) never lowers it where the rule convicts on incriminating evidence (margin `≥ 0`). -/
theorem sentencing_margin (r : Finset E) {S S' : ℝ} (hS : S ≤ S') (hm : 0 ≤ Criminal.margin T r) :
    S * Criminal.margin T r ≤ S' * Criminal.margin T r :=
  mul_le_mul_of_nonneg_right hS hm

end PriorConduct

/-! ## 6. Experts and machine evidence -/

section Experts

/-- The posterior chance of guilt after a report "guilty" from a source with false-positive rate `α` and
false-negative rate `β`, from prior chances `PG`, `PI`. -/
noncomputable def reportPost (PG PI α β : ℝ) : ℝ := PG * (1 - β) / (PG * (1 - β) + PI * α)

/-- **A report is relevant exactly when its true-positive rate differs from its false-positive rate.** -/
theorem report_relevant_iff {PG PI α β : ℝ} (hG : 0 < PG) (hI : 0 < PI) :
    PG * (1 - β) * PI ≠ PI * α * PG ↔ 1 - β ≠ α := by
  constructor
  · intro h h'
    exact h (by rw [h']; ring)
  · intro h h'
    exact h (by
      have : (1 - β) * (PG * PI) = α * (PG * PI) := by linarith
      exact mul_right_cancel₀ (mul_pos hG hI).ne' this)

/-- **A report incriminates exactly when it is more often right than wrong in that direction** (`α < 1 - β`). -/
theorem report_incriminating_iff {PG PI α β : ℝ} (hG : 0 < PG) (hI : 0 < PI) :
    PI * α * PG < PG * (1 - β) * PI ↔ α < 1 - β := by
  have hp := mul_pos hG hI
  constructor
  · intro h
    by_contra h'
    have := mul_le_mul_of_nonneg_left (not_lt.1 h') hp.le
    linarith
  · intro h
    have := mul_lt_mul_of_pos_left h hp
    linarith

/-- **An uncalibrated report can support any conclusion** (Daubert's logic as a calibration requirement): for every
target posterior `π` strictly between 0 and 1 there are error rates strictly between 0 and 1 under which the report
"guilty" yields exactly `π`. A report without a disclosed error rate has no determinate weight. -/
theorem uncalibrated_any_posterior {PG PI π : ℝ} (hG : 0 < PG) (hI : 0 < PI) (h0 : 0 < π) (h1 : π < 1) :
    ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ reportPost PG PI α β = π := by
  set ρ := π * PI / ((1 - π) * PG) with hρ
  have h1π : 0 < 1 - π := by linarith
  have hρpos : 0 < ρ := by positivity
  have key : ∀ c d : ℝ, 0 < c → 0 < d → c = ρ * d → PG * c / (PG * c + PI * d) = π := by
    intro c d hc hd hcd
    have hden : 0 < PG * c + PI * d := by positivity
    rw [div_eq_iff hden.ne', hcd, hρ]
    field_simp
    ring
  rcases le_or_gt ρ 1 with hle | hlt
  · refine ⟨1 / 2, 1 - ρ / 2, by norm_num, by norm_num, by linarith, by linarith, ?_⟩
    unfold reportPost
    exact key (1 - (1 - ρ / 2)) (1 / 2) (by linarith) (by norm_num) (by ring)
  · refine ⟨1 / (2 * ρ), 1 / 2, by positivity, ?_, by norm_num, by norm_num, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · unfold reportPost
      exact key (1 - 1 / 2) (1 / (2 * ρ)) (by norm_num) (by positivity) (by field_simp; ring)

/-- **Kind-blind weight** (C-8; every source): the code gives a report weight only through its error rates, so the
reports of an individual, an AI, a merged being or a machine with the same rates weigh the same. -/
theorem report_kind_blind (rate : W.Being → ℝ × ℝ) (PG PI : ℝ) {x y : W.Being} (h : rate x = rate y) :
    reportPost PG PI (rate x).1 (rate x).2 = reportPost PG PI (rate y).1 (rate y).2 := by
  rw [h]

end Experts

/-! ## 7. Witness duties -/

section Witness

/-- **The duty to testify, with the witness compensated from general revenue, is a court reform** (every chooser;
`Courts.Reform.prefers_iff`). Compelled testimony lowers the chance of wrong decisions; its cost is paid by
progressive payers. Every chooser weakly prefers the duty if and only if the harm of wrong decisions it prevents is at
least its cost: compelled testimony is justified where the evidence's value exceeds the witness's burden. -/
theorem witness_duty_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) :
    C.Prefers l' l ↔ R.burden ≤ R.gain :=
  R.prefers_iff hp hl

/-- **The witness is compensated** (every chooser weakly, the chooser `min (·) t` strictly;
`Courts.Transfer.superior`): moving the witness's cost to progressive payers, with a levy no greater than the relief,
is superior to leaving it on the witness. -/
theorem witness_compensated {l l' : C.Law} (R : Courts.Transfer C l l') (hp : R.Progressive)
    (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

end Witness

/-! ## 8. Models

Every model is a contract over three individuals (`Worlds.humans 3`): states `(k, x)` say which individual `k` is the
bad actor and what else holds (`x`), with chance `q x`; so every actor is bad with chance one third, and bad actors are
a minority (G3, `mk3_badMinority`), as the premises require. Every axiom of `Lex.Axioms` holds (`Worlds.build`). -/

namespace Models

open Worlds

/-! ### Civil models -/

/-- The civil world: the claimant (0) loses `LC` from a wrong dismissal, the defendant (1) loses `LD` from a wrong
finding; `x = (valid, evidence)`. -/
noncomputable def civσ (LC LD : ℝ) (r : Finset Bool) (s : Fin 3 × (Bool × Bool)) (k : Fin 3) : ℝ :=
  if k = 0 then (if s.2.1 = true ∧ s.2.2 ∉ r then LC else 0)
  else if k = 1 then (if s.2.1 = false ∧ s.2.2 ∈ r then LD else 0) else 0

/-- The civil world's losses are never negative. -/
theorem civσ_nonneg {LC LD : ℝ} (hC : 0 ≤ LC) (hD : 0 ≤ LD) (r : Finset Bool) (s : Fin 3 × (Bool × Bool))
    (k : Fin 3) : 0 ≤ civσ LC LD r s k := by
  unfold civσ
  split_ifs <;> linarith

/-- The chance of `(valid, evidence)`: `a` when the evidence points the right way, `b` when not. -/
noncomputable def civq (a b : ℝ) (x : Bool × Bool) : ℝ := if x.1 = x.2 then a else b

/-- Every state of the civil world has a positive chance. -/
theorem civq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Bool × Bool) : 0 < civq a b x := by
  unfold civq
  split_ifs <;> assumption

/-- **The civil trial models.** Every rule `r : Finset Bool` is a feasible law; the court sees whether the evidence
favours the claimant (`true`). -/
noncomputable def civT (a b LC LD : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < LC) (hD : 0 < LD) :
    CivilTrial (Humans3.mk3 (Finset Bool) (Bool × Bool) (civq a b) (civq_pos ha hb) (civσ LC LD)
      (civσ_nonneg hC.le hD.le)) Bool where
  ev s := s.2.2
  valid s := s.2.1 = true
  claimant := 0
  defendant := 1
  claimant_ne_defendant := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wC := 0
  lossC := LC
  wD := 0
  lossD := LD
  lossC_pos := hC
  lossD_pos := hD
  welfare_claimant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσ LC LD r (k, v, e) 0 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσ, h]
  welfare_defendant r s := by
    obtain ⟨k, v, e⟩ := s
    show -civσ LC LD r (k, v, e) 1 = _
    cases v <;> by_cases h : e ∈ r <;> simp [civσ, h]
  welfare_other r s b h0 h1 := by
    show -civσ LC LD r s b = -civσ LC LD ∅ s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [civσ]

section Civ

variable {a b LC LD : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < LC) (hD : 0 < LD)

/-- In the civil models, a valid claim with favourable evidence has chance `3a` (three ways for who is bad). -/
theorem civT_pV_true : (civT a b LC LD ha hb hC hD).pV true = 3 * a := by
  simp [CivilTrial.pV, civT, civq, Fintype.sum_prod_type]

/-- In the civil models, a valid claim with unfavourable evidence has chance `3b`. -/
theorem civT_pV_false : (civT a b LC LD ha hb hC hD).pV false = 3 * b := by
  simp [CivilTrial.pV, civT, civq, Fintype.sum_prod_type]

/-- In the civil models, an invalid claim with favourable evidence has chance `3b`. -/
theorem civT_pN_true : (civT a b LC LD ha hb hC hD).pN true = 3 * b := by
  simp [CivilTrial.pN, civT, civq, Fintype.sum_prod_type]

/-- In the civil models, an invalid claim with unfavourable evidence has chance `3a`. -/
theorem civT_pN_false : (civT a b LC LD ha hb hC hD).pN false = 3 * a := by
  simp [CivilTrial.pN, civT, civq, Fintype.sum_prod_type]

/-- In the civil models, a chooser's cost of a wrong finding is the defendant's loss of value. -/
theorem civT_cost₁ (φ : ℝ → ℝ) : (civT a b LC LD ha hb hC hD).cost₁ φ = φ 0 - φ (0 - LD) := by
  simp [CivilTrial.cost₁, civT]

/-- In the civil models, a chooser's cost of a wrong dismissal is the claimant's loss of value. -/
theorem civT_cost₂ (φ : ℝ → ℝ) : (civT a b LC LD ha hb hC hD).cost₂ φ = φ 0 - φ (0 - LC) := by
  simp [CivilTrial.cost₂, civT]

/-- In the civil models, a chooser's net gain from finding for the claimant on the evidence `e`. -/
theorem civT_net (φ : ℝ → ℝ) (e : Bool) : (civT a b LC LD ha hb hC hD).net φ e =
    (φ 0 - φ (0 - LC)) * (if e then 3 * a else 3 * b) - (φ 0 - φ (0 - LD)) * (if e then 3 * b else 3 * a) := by
  cases e <;> simp only [CivilTrial.net, civT_cost₁, civT_cost₂, civT_pV_true, civT_pV_false, civT_pN_true,
    civT_pN_false] <;> simp

/-- In the civil models, the favourable evidence makes a valid claim `a / (a + b)` likely. -/
theorem civT_post_true : (civT a b LC LD ha hb hC hD).post true = a / (a + b) := by
  rw [CivilTrial.post, civT_pV_true, civT_pN_true, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- In the civil models, the unfavourable evidence makes a valid claim `b / (a + b)` likely. -/
theorem civT_post_false : (civT a b LC LD ha hb hC hD).post false = b / (a + b) := by
  rw [CivilTrial.post, civT_pV_false, civT_pN_false, div_eq_div_iff (by positivity) (by positivity)]
  ring

end Civ

/-- **Symmetric stakes are consistent, and bite** (model: evidence right with chance 2/3, both losses 1). Bad actors
are a minority, the stakes are symmetric, and the justified civil rules are exactly one: find for the claimant on the
favourable evidence (posterior 2/3), dismiss on the other (posterior 1/3). -/
theorem symmetric_consistent :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool), BadMinority C ∧ T.Symmetric ∧
      T.post true = 2 / 3 ∧ T.post false = 1 / 3 ∧ ∀ r, C.Justified (T.law r) ↔ r = {true} := by
  refine ⟨_, civT 2 1 1 1 two_pos one_pos one_pos one_pos, Humans3.mk3_badMinority, ⟨rfl, rfl, rfl⟩, ?_, ?_, fun r => ?_⟩
  · rw [civT_post_true]; norm_num
  · rw [civT_post_false]; norm_num
  · rw [CivilTrial.justified_iff_prep _ (fun l _ => ⟨l, rfl⟩) ⟨rfl, rfl, rfl⟩]
    have hprep : (civT 2 1 1 1 two_pos one_pos one_pos one_pos).prep = {true} := by
      ext e
      cases e <;> simp [CivilTrial.mem_prep, civT_pV_true, civT_pV_false, civT_pN_true, civT_pN_false]
    rw [hprep]
    constructor
    · intro h
      have h1 := h true (by rw [civT_pV_true, civT_pN_true]; norm_num)
      have h0 := h false (by rw [civT_pV_false, civT_pN_false]; norm_num)
      ext e
      cases e
      · simpa using h0
      · simpa using h1
    · rintro rfl e _
      exact Iff.rfl

/-- **Symmetric stakes are needed for the preponderance standard** (model: evidence right with chance 2/3; a wrong
finding costs 3, a wrong dismissal 1). Every axiom holds and bad actors are a minority, but the stakes are not
symmetric; the utilitarian's rule, which is justified, dismisses even on the favourable evidence, whose posterior
(2/3) exceeds one half. -/
theorem symmetric_needed :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool) (r : Finset Bool), BadMinority C ∧ ¬ T.Symmetric ∧
      T.DefSevere ∧ C.Justified (T.law r) ∧ ∃ e, 1 / 2 < T.post e ∧ e ∉ r := by
  set T := civT 2 1 1 3 two_pos one_pos one_pos (by norm_num : (0 : ℝ) < 3)
  have hthr : T.thr id = ∅ := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
    rw [civT_net]
    cases e <;> norm_num
  refine ⟨_, T, ∅, Humans3.mk3_badMinority, fun h => by have := h.loss_eq; norm_num [T, civT] at this,
    ⟨by simp [T, civT], by norm_num [T, civT]⟩, ?_, true, ?_, notMem_empty _⟩
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      rw [civT_net]; cases e <;> norm_num
  · rw [civT_post_true]; norm_num

/-- **Clear and convincing evidence, in a model** (evidence right with chance 9/10; a wrong finding costs 3, a wrong
dismissal 1). A wrong finding is the more severe loss, the utilitarian threshold is 3/4, and every justified rule
finds for the claimant only on the favourable evidence (posterior 9/10); the utilitarian's rule, which does, is
justified. -/
theorem clear_convincing_consistent :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool), BadMinority C ∧ T.DefSevere ∧ T.tOf id = 3 / 4 ∧
      T.post true = 9 / 10 ∧ C.Justified (T.law {true}) ∧ ∀ r, C.Justified (T.law r) → r ⊆ {true} := by
  set T := civT 9 1 1 3 (by norm_num : (0 : ℝ) < 9) one_pos one_pos (by norm_num : (0 : ℝ) < 3)
  have hS : T.DefSevere := ⟨by simp [T, civT], by norm_num [T, civT]⟩
  have hthr : T.thr id = {true} := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, mem_singleton]
    rw [civT_net]
    cases e <;> norm_num
  refine ⟨_, T, Humans3.mk3_badMinority, hS, ?_, ?_, ?_, fun r hj e he => ?_⟩
  · exact T.clear_and_convincing rfl (by simp [T, civT])
  · rw [civT_post_true]; norm_num
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      rw [civT_net]; cases e <;> norm_num
  · have := T.floor hS hj he
    rw [civT_net] at this
    cases e
    · norm_num at this
    · exact mem_singleton_self _

/-- **`DefSevere` is needed for the floor** (evidence right with chance 9/10; a wrong dismissal costs 3, a wrong
finding 1, so the wrong dismissal is the more severe loss). The utilitarian threshold is 1/4, yet the rule that always
finds for the claimant, the threshold rule of the chooser `min (·) (-1)` (who weighs only the claimant's loss), is
justified, and it finds for the claimant on evidence whose posterior is 1/10. -/
theorem defSevere_needed :
    ∃ (C : Contract (humans 3)) (T : CivilTrial C Bool) (r : Finset Bool), BadMinority C ∧ ¬ T.DefSevere ∧
      C.Justified (T.law r) ∧ T.tOf id = 1 / 4 ∧ ∃ e ∈ r, T.post e < T.tOf id := by
  set T := civT 9 1 3 1 (by norm_num : (0 : ℝ) < 9) one_pos (by norm_num : (0 : ℝ) < 3) one_pos
  have ht : T.tOf id = 1 / 4 := by
    rw [CivilTrial.tOf, civT_cost₁, civT_cost₂]; norm_num
  have hthr : T.thr (fun x => min x (-1)) = univ := by
    ext e
    simp only [CivilTrial.thr, mem_filter, mem_univ, true_and, iff_true]
    rw [civT_net]
    cases e <;> norm_num [min_def]
  refine ⟨_, T, univ, Humans3.mk3_badMinority, fun h => by have := h.finish; norm_num [T, civT] at this, ?_, ht,
    false, mem_univ _, ?_⟩
  · rw [← hthr]
    exact T.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-1)) fun e => by
      rw [civT_net]; cases e <;> norm_num [min_def]
  · rw [civT_post_false, ht]; norm_num

/-! ### Burden models -/

/-- The burden world: the claimant (0) pays `K` to prove a valid claim when the burden is its own (`l = true`), the
defendant (1) pays `K` to disprove an invalid one when the burden is its own (`l = false`). `cl s`: the claim is
valid. -/
noncomputable def burσ {X : Type} (K : ℝ) (cl : Fin 3 × X → Bool) (l : Bool) (s : Fin 3 × X) (k : Fin 3) : ℝ :=
  if k = 0 then (if l = true ∧ cl s = true then K else 0)
  else if k = 1 then (if l = false ∧ cl s = false then K else 0) else 0

/-- The burden world's costs of proof are never negative. -/
theorem burσ_nonneg {X : Type} {K : ℝ} (hK : 0 ≤ K) (cl : Fin 3 × X → Bool) (l : Bool) (s : Fin 3 × X)
    (k : Fin 3) : 0 ≤ burσ K cl l s k := by
  unfold burσ
  split_ifs <;> linarith

/-- **The burden models**, the burden on the claimant being the law `true`. -/
noncomputable def burB {X : Type} [Fintype X] [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (K : ℝ) (hK : 0 < K)
    (cl : Fin 3 × X → Bool) : Burden (Humans3.mk3 Bool X q hq (burσ K cl) (burσ_nonneg hK.le cl)) where
  claim s := cl s = true
  claimant := 0
  defendant := 1
  ne := by decide
  onClaimant := true
  onDefendant := false
  feasC := Set.mem_univ _
  feasD := Set.mem_univ _
  w := 0
  k := K
  k_pos := hK
  chance_eq := rfl
  welC_cl s := by
    show -burσ K cl true s 0 = _
    cases h : cl s <;> simp [burσ, h]
  welC_df s := by
    show -burσ K cl true s 1 = _
    simp [burσ]
  welD_cl s := by
    show -burσ K cl false s 0 = _
    simp [burσ]
  welD_df s := by
    show -burσ K cl false s 1 = _
    cases h : cl s <;> simp [burσ, h]
  other s b h0 h1 := by
    show -burσ K cl true s b = -burσ K cl false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [burσ]

/-- The chance of a valid claim, `a`, or of an invalid one, `b`. -/
noncomputable def burq (a b : ℝ) (x : Bool) : ℝ := if x then a else b

/-- Every state of the burden world has a positive chance. -/
theorem burq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Bool) : 0 < burq a b x := by
  unfold burq
  split_ifs <;> assumption

section Bur

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

/-- In the burden models, the prior chance of a valid claim is `3a`. -/
theorem burB_PV : (burB (burq a b) (burq_pos ha hb) 1 one_pos (fun s => s.2)).PV = 3 * a := by
  simp [Burden.PV, burB, burq, Fintype.sum_prod_type]

/-- In the burden models, the prior chance of an invalid claim is `3b`. -/
theorem burB_PN : (burB (burq a b) (burq_pos ha hb) 1 one_pos (fun s => s.2)).PN = 3 * b := by
  simp [Burden.PN, burB, burq, Fintype.sum_prod_type]

end Bur

/-- **The burden premise is consistent** (a valid claim with chance 1/3): bad actors are a minority, and the burden
on the claimant is justified, the burden on the defendant not. -/
theorem burden_consistent :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ B.PV < B.PN ∧
      (∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) ∧
      C.Justified B.onClaimant ∧ ¬ C.Justified B.onDefendant := by
  set B := burB (burq 1 2) (burq_pos one_pos two_pos) 1 one_pos (fun s => s.2)
  have hlt : B.PV < B.PN := by
    rw [burB_PV one_pos two_pos, burB_PN one_pos two_pos]; norm_num
  have hfeas : ∀ l ∈ (Humans3.mk3 Bool Bool (burq 1 2) (burq_pos one_pos two_pos) (burσ 1 fun s => s.2)
      (burσ_nonneg one_pos.le fun s => s.2)).feasible, l = B.onClaimant ∨ l = B.onDefendant := by
    intro l _
    cases l
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨_, B, Humans3.mk3_badMinority, hlt, hfeas, B.justified hfeas hlt⟩

/-- **The burden premise is needed** (a valid claim with chance 2/3): then the burden on the defendant is superior,
and the burden on the claimant is not justified. -/
theorem burden_needed :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ ¬ B.PV < B.PN ∧ ¬ C.Justified B.onClaimant := by
  set B := burB (burq 2 1) (burq_pos two_pos one_pos) 1 one_pos (fun s => s.2)
  have hlt : B.PN < B.PV := by
    rw [burB_PV two_pos one_pos, burB_PN two_pos one_pos]; norm_num
  exact ⟨_, B, Humans3.mk3_badMinority, fun h => absurd (h.trans hlt) (lt_irrefl _),
    fun hj => hj.2 _ B.feasD (B.superior_onDefendant hlt)⟩

/-- **The burden on the accusation, in a model**: the claim is that the defendant (individual 1) is the bad actor;
under G3 the burden on the claimant is superior. -/
theorem accusation_consistent :
    ∃ (C : Contract (humans 3)) (B : Burden C), BadMinority C ∧ (∀ s, B.claim s ↔ C.bad s B.defendant) ∧
      C.Superior B.onClaimant B.onDefendant := by
  set B := burB (fun _ : Bool => (1 : ℝ)) (fun _ => one_pos) 1 one_pos (fun s => decide (s.1 = 1))
  have hc : ∀ s, B.claim s ↔ (Humans3.mk3 Bool Bool (fun _ => 1) (fun _ => one_pos) (burσ 1 fun s => decide (s.1 = 1))
      (burσ_nonneg one_pos.le fun s => decide (s.1 = 1))).bad s B.defendant := by
    intro s
    show decide (s.1 = 1) = true ↔ (1 : Fin 3) = s.1
    simp [eq_comm]
  exact ⟨_, B, Humans3.mk3_badMinority, hc, B.on_accusation Humans3.mk3_badMinority hc trivial⟩

/-! ### Verdict models -/

/-- The verdict world: the accused (0) at `wA` loses `pen` when convicted; the victim (1) at `wV` loses `harm` when an
offence goes unpunished. `cv l s`: convicted under `l`; `offf l s`: the offence is committed under `l`. -/
noncomputable def vσ (wA pen wV harm : ℝ) (cv offf : Bool → Fin 3 × Bool → Bool) (l : Bool) (s : Fin 3 × Bool)
    (k : Fin 3) : ℝ :=
  if k = 0 then -wA + (if cv l s = true then pen else 0)
  else if k = 1 then -wV + (if offf l s = true ∧ cv l s = false then harm else 0) else 0

/-- The verdict world's losses are never negative when the starting points are at most zero. -/
theorem vσ_nonneg {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 ≤ pen) (hV : wV ≤ 0) (hh : 0 ≤ harm)
    (cv offf : Bool → Fin 3 × Bool → Bool) (l : Bool) (s : Fin 3 × Bool) (k : Fin 3) :
    0 ≤ vσ wA pen wV harm cv offf l s k := by
  unfold vσ
  split_ifs <;> linarith

/-- **The verdict models**: the old law is `false`, the new `true`; every state has weight 1. -/
noncomputable def vV {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)
    (cv offf : Bool → Fin 3 × Bool → Bool) :
    Verdicts (Humans3.mk3 Bool Bool (fun _ => 1) (fun _ => one_pos) (vσ wA pen wV harm cv offf)
      (vσ_nonneg hA hp.le hV hh.le cv offf)) false true where
  accused := 0
  victim := 1
  ne := by decide
  off s := offf false s = true
  off' s := offf true s = true
  conv s := cv false s = true
  conv' s := cv true s = true
  wA := wA
  pen := pen
  wV := wV
  harm := harm
  pen_pos := hp
  harm_pos := hh
  acc s := by
    show -vσ wA pen wV harm cv offf false s 0 = _
    cases h : cv false s <;> simp [vσ, h, neg_add_eq_sub]
  acc' s := by
    show -vσ wA pen wV harm cv offf true s 0 = _
    cases h : cv true s <;> simp [vσ, h, neg_add_eq_sub]
  vic s := by
    show -vσ wA pen wV harm cv offf false s 1 = _
    cases h : cv false s <;> cases h' : offf false s <;> simp [vσ, h, h', neg_add_eq_sub]
  vic' s := by
    show -vσ wA pen wV harm cv offf true s 1 = _
    cases h : cv true s <;> cases h' : offf true s <;> simp [vσ, h, h', neg_add_eq_sub]
  other s b h0 h1 := by
    show -vσ wA pen wV harm cv offf true s b = -vσ wA pen wV harm cv offf false s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [vσ]

/-- The badness of the accused (individual 0). -/
def badA (_ : Bool) (s : Fin 3 × Bool) : Bool := decide (s.1 = 0)

/-- Without the right to silence (`false`): the guilty always convicted, an innocent speaker convicted when its
statement is not believed (`s.2`). With it (`true`): the guilty convicted only on the other evidence (`s.2`), the
innocent never. -/
def silenceCv (l : Bool) (s : Fin 3 × Bool) : Bool :=
  if l then decide (s.1 = 0) && s.2 else decide (s.1 = 0) || s.2

section VModels

variable {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)

/-- In the silence world, the offence is the accused's badness under both laws. -/
theorem silence_offBad : (vV hA hp hV hh silenceCv badA).OffBad := by
  constructor <;> intro s <;> show decide (s.1 = 0) = true ↔ (0 : Fin 3) = s.1 <;> simp [eq_comm]

/-- In the silence world, the right lowers the chance of convicting the guilty by 1 (a guilty suspect whose other
evidence is weak goes free). -/
theorem silence_dG : (vV hA hp hV hh silenceCv badA).dG = 1 := by
  simp only [DueProcess.Verdicts.dG, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [silenceCv]

/-- In the silence world, the right lowers the chance of convicting the innocent by 2 (innocent statements are
believed). -/
theorem silence_dI : (vV hA hp hV hh silenceCv badA).dI = 2 := by
  simp only [DueProcess.Verdicts.dI, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [silenceCv]

end VModels

/-- **The right to silence is consistent with all its premises, and wins** (wrongful conviction from -2 to -3, the
victim's harm from 0 to -2): bad actors are a minority, offences are badness, a wrongful conviction is the more severe
loss, the right lowers wrongful convictions (`dI = 2`) and loses evidence (`dG = 1`), and the law with the right is
superior to the law without it. -/
theorem silence_consistent :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ V.Severe ∧
      V.dI = 2 ∧ V.dG = 1 ∧ C.Superior l' l := by
  have hA : (-2 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  set V := vV hA one_pos hV two_pos silenceCv badA
  have hS : V.Severe := ⟨by norm_num [V, vV], by norm_num [V, vV]⟩
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, silence_offBad hA one_pos hV two_pos, hS,
    silence_dI hA one_pos hV two_pos, silence_dG hA one_pos hV two_pos, ?_⟩
  apply V.silence_superior (silence_offBad hA one_pos hV two_pos) hS
    (by rw [silence_dG]; norm_num)
  rw [silence_dG, silence_dI]
  simp [V, vV]

/-- **The weighing is needed** (wrongful conviction from -5 to -6, the victim's harm from 0 to -4): every other
premise holds, but the evidence lost outweighs the credibility gained, and the law without the right is justified
when the contract chooses between the two. -/
theorem silence_weighing_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ V.Severe ∧
      0 < V.dI ∧ 0 < V.dG ∧ (∀ l'' ∈ C.feasible, l'' = l ∨ l'' = l') ∧ C.Justified l := by
  have hA : (-5 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  have h4 : (0 : ℝ) < 4 := by norm_num
  set V := vV hA one_pos hV h4 silenceCv badA
  have hS : V.Severe := ⟨by norm_num [V, vV], by norm_num [V, vV]⟩
  have hns := V.silence_not_superior (silence_offBad hA one_pos hV h4) (by
    rw [silence_dG, silence_dI]
    simp [V, vV]
    norm_num)
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, silence_offBad hA one_pos hV h4, hS,
    by rw [silence_dI]; norm_num, by rw [silence_dG]; norm_num,
    fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl], Set.mem_univ _, fun l _ hl => ?_⟩
  cases l
  · exact superior_irrefl _ hl
  · exact hns hl

/-- **`Severe` is needed for every chooser to follow the utilitarian** (the right-to-silence world, with a wrongful
conviction from 0 to -1 and the victim's harm from 0 to -2, so the unpunished offence is the more severe loss). The
utilitarian strictly prefers the right (`U = 1`), the right adds unpunished offences (`dHarm = -1`), but the chooser
`min (·) (-1)`, who weighs only the victim's loss, strictly prefers the law without it: the right is not superior. -/
theorem severe_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧ ¬ V.Severe ∧
      V.dHarm ≤ 0 ∧ 0 < V.U ∧ ¬ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  set V := vV hA one_pos hA two_pos silenceCv badA
  have hO := silence_offBad hA one_pos hA two_pos
  have hH : V.dHarm = -1 := by rw [V.dHarm_eq hO, silence_dG]
  have hC : V.dConv = 3 := by rw [V.dConv_eq, silence_dG, silence_dI]; norm_num
  refine ⟨_, false, true, V, Humans3.mk3_badMinority, hO, fun h => by have := h.finish; norm_num [V, vV] at this,
    by rw [hH]; norm_num, ?_, fun hs => V.not_superior_of_D (chooser_min (-1)) ?_ hs⟩
  · rw [DueProcess.Verdicts.U, hC, hH]
    simp [V, vV]
    norm_num
  · rw [DueProcess.Verdicts.D, hC, hH]
    simp [V, vV, DueProcess.Verdicts.lossA, DueProcess.Verdicts.lossV]

/-- Under the exclusionary rule (`false`) the guilty are convicted only when other evidence suffices (`s.2`); under
admission with personal liability (`true`) always. The innocent never. -/
def exclCv (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) else decide (s.1 = 0) && s.2

/-- With a privilege (`true`) candid advice prevents the violations of the ignorant (`s.2` with a good client), but
the privileged evidence is lost: a bad client is convicted only when other evidence suffices. -/
def privOff (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) else decide (s.1 = 0) || s.2

/-- Convictions with and without a privilege. -/
def privCv (l : Bool) (s : Fin 3 × Bool) : Bool := if l then decide (s.1 = 0) && s.2 else decide (s.1 = 0)

section VModels2

variable {wA pen wV harm : ℝ} (hA : wA ≤ 0) (hp : 0 < pen) (hV : wV ≤ 0) (hh : 0 < harm)

/-- In the exclusion world, the offence is the accused's badness under both laws. -/
theorem excl_offBad : (vV hA hp hV hh exclCv badA).OffBad := by
  constructor <;> intro s <;> show decide (s.1 = 0) = true ↔ (0 : Fin 3) = s.1 <;> simp [eq_comm]

/-- In the exclusion world, the innocent are convicted under neither law. -/
theorem excl_dI : (vV hA hp hV hh exclCv badA).dI = 0 := by
  simp only [DueProcess.Verdicts.dI, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [exclCv]

/-- In the exclusion world, admission with liability convicts the guilty once more (in weight) than exclusion. -/
theorem excl_dG : (vV hA hp hV hh exclCv badA).dG = -1 := by
  simp only [DueProcess.Verdicts.dG, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [exclCv]

/-- In the privilege worlds, the privilege lowers the chance of a conviction by 1. -/
theorem priv_dConv (offf : Bool → Fin 3 × Bool → Bool) : (vV hA hp hV hh privCv offf).dConv = 1 := by
  simp only [DueProcess.Verdicts.dConv, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv]

/-- In the first privilege world, the privilege lowers the chance of an unpunished offence by 1: the advice prevents
two violations, the lost evidence lets one go unpunished. -/
theorem priv_dHarm : (vV hA hp hV hh privCv privOff).dHarm = 1 := by
  simp only [DueProcess.Verdicts.dHarm, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv, privOff]

/-- In the second privilege world, the advice prevents nothing and the lost evidence lets one offence go unpunished. -/
theorem privBad_dHarm : (vV hA hp hV hh privCv badA).dHarm = -1 := by
  simp only [DueProcess.Verdicts.dHarm, vV, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  norm_num [privCv, badA]

end VModels2

/-- **Liability beats exclusion, in a model** (a conviction from 0 to -1, the victim's harm from 0 to -2): bad actors
are a minority, offences are badness, the unpunished offence is the more severe loss, admission with liability
convicts the guilty more (`dG = -1`) and the innocent no more (`dI = 0`), and it is superior to exclusion. -/
theorem exclusion_model :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧
      V.VictimSevere ∧ V.dI = 0 ∧ V.dG = -1 ∧ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hS : (vV hA one_pos hA two_pos exclCv badA).VictimSevere := ⟨by norm_num [vV], by norm_num [vV]⟩
  refine ⟨_, false, true, vV hA one_pos hA two_pos exclCv badA, Humans3.mk3_badMinority,
    excl_offBad hA one_pos hA two_pos, hS, excl_dI hA one_pos hA two_pos, excl_dG hA one_pos hA two_pos, ?_⟩
  exact DueProcess.Verdicts.liability_beats_exclusion _ (excl_offBad hA one_pos hA two_pos) hS
    (excl_dI hA one_pos hA two_pos) (by rw [excl_dG]; norm_num) (by simp [vV])

/-- **`VictimSevere` is needed for liability to beat exclusion for every chooser** (a conviction from -5 to -6, the
victim's harm from 0 to -2, so the wrongful conviction is the more severe loss). The utilitarian prefers admission
with liability (`U = 1`), but the chooser `min (·) (-5)`, who weighs only the accused's loss, strictly prefers
exclusion: liability is not superior. -/
theorem victimSevere_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.OffBad ∧
      ¬ V.VictimSevere ∧ V.dI = 0 ∧ V.dG = -1 ∧ 0 < V.U ∧ ¬ C.Superior l' l := by
  have hA : (-5 : ℝ) ≤ 0 := by norm_num
  have hV : (0 : ℝ) ≤ 0 := le_rfl
  have hO := excl_offBad hA one_pos hV two_pos
  have hI := excl_dI hA one_pos hV two_pos
  have hG := excl_dG hA one_pos hV two_pos
  have hC : (vV hA one_pos hV two_pos exclCv badA).dConv = -1 := by
    rw [DueProcess.Verdicts.dConv_eq, hI, hG]; norm_num
  have hH : (vV hA one_pos hV two_pos exclCv badA).dHarm = 1 := by
    rw [DueProcess.Verdicts.dHarm_eq _ hO, hG]; norm_num
  have hU : 0 < (vV hA one_pos hV two_pos exclCv badA).U := by
    rw [DueProcess.Verdicts.U, hC, hH]; norm_num [vV]
  have hns := (vV hA one_pos hV two_pos exclCv badA).not_superior_of_D (chooser_min (-5)) (by
    rw [DueProcess.Verdicts.D, hC, hH]; norm_num [vV, DueProcess.Verdicts.lossA, DueProcess.Verdicts.lossV, min_def])
  exact ⟨_, _, _, _, Humans3.mk3_badMinority, hO, fun h => by have := h.start; norm_num [vV] at this, hI, hG, hU, hns⟩

/-- **A privilege that prevents more unpunished violations than it loses, in a model**: every chooser prefers it,
with no premise on who is worse off. -/
theorem privilege_consistent :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.dConv = 1 ∧
      V.dHarm = 1 ∧ 0 < V.U ∧ C.Superior l' l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hC := priv_dConv hA one_pos hA one_pos privOff
  have hH := priv_dHarm hA one_pos hA one_pos
  have hU : 0 < (vV hA one_pos hA one_pos privCv privOff).U := by
    rw [DueProcess.Verdicts.U, hC, hH]
    norm_num [vV]
  have h1 : 0 ≤ (vV hA one_pos hA one_pos privCv privOff).dConv := by rw [hC]; norm_num
  have h2 : 0 ≤ (vV hA one_pos hA one_pos privCv privOff).dHarm := by rw [hH]; norm_num
  exact ⟨_, _, _, _, Humans3.mk3_badMinority, hC, hH, hU, DueProcess.Verdicts.privilege_superior _ h1 h2 hU⟩

/-- **The condition is needed** (a privilege that prevents no violation, the victim's harm 2 against a sanction 1):
the privilege only loses evidence (`dHarm = -1`), the utilitarian strictly prefers the law without it, and that law is
justified when the contract chooses between the two. -/
theorem privilege_needed :
    ∃ (C : Contract (humans 3)) (l l' : C.Law) (V : Verdicts C l l'), BadMinority C ∧ V.dConv = 1 ∧
      V.dHarm = -1 ∧ (∀ l'' ∈ C.feasible, l'' = l ∨ l'' = l') ∧ C.Justified l := by
  have hA : (0 : ℝ) ≤ 0 := le_rfl
  have hC := priv_dConv hA one_pos hA two_pos badA
  have hH := privBad_dHarm hA one_pos hA two_pos
  have hns := (vV hA one_pos hA two_pos privCv badA).not_superior_of_U (by
    rw [DueProcess.Verdicts.U, hC, hH]
    simp [vV])
  refine ⟨_, false, true, _, Humans3.mk3_badMinority, hC, hH,
    fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl], Set.mem_univ _, fun l _ hl => ?_⟩
  cases l
  · exact superior_irrefl _ hl
  · exact hns hl

/-! ### Seidmann and Stein: an instance -/

/-- The other evidence's chances under guilt in the instance. -/
noncomputable def ssG : Fin 3 → ℝ := ![3, 2, 1]

/-- The other evidence's chances under innocence in the instance. -/
noncomputable def ssI : Fin 3 → ℝ := ![1, 2, 3]

/-- **Seidmann and Stein's premises are consistent, with bite.** Innocent and never-exposed guilty speakers have mass
1 each, exposable guilty suspects mass 2, a lie is exposed with chance 1/2, the court convicts a speaker above a
posterior of 11/20, and silence under the right costs 1/2. Without the right the exposable guilty lie (a conviction
chance of 11/12 against certain conviction when silent); with it they fall silent (1/2 against 3/4 when lying); the
court convicts a speaker on the evidence `{0}` with the right and `{0, 1}` without it, so an innocent speaker's
conviction chance falls strictly (from 3/6 to 1/6). -/
theorem seidmann_stein_consistent :
    convSet ssG ssI 1 1 (11 / 20) = {0} ∧ convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20) = {0, 1} ∧
      (1 / 2 : ℝ) + (1 - 1 / 2) * (5 / 6) < 1 ∧ (1 / 2 : ℝ) < 1 / 2 + (1 - 1 / 2) * (1 / 2) ∧
      ∑ e ∈ convSet ssG ssI 1 1 (11 / 20), ssI e <
        ∑ e ∈ convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20), ssI e := by
  have h1 : convSet ssG ssI 1 1 (11 / 20) = {0} := by
    ext e
    fin_cases e <;> norm_num [convSet, postS, ssG, ssI]
  have h2 : convSet ssG ssI (1 + (1 - 1 / 2) * 2) 1 (11 / 20) = {0, 1} := by
    ext e
    fin_cases e <;> norm_num [convSet, postS, ssG, ssI]
  refine ⟨h1, h2, by norm_num, by norm_num, ?_⟩
  rw [h1, h2]
  norm_num [ssI]

/-! The builder moved to `Lex.Worlds` (deprecated aliases). -/

@[deprecated (since := "2026-12-11")] alias fin3_succ_ne := Worlds.fin3_succ_ne
@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.Humans3.mk3
@[deprecated (since := "2026-12-11")] alias mk3_badMinority := Worlds.Humans3.mk3_badMinority

end Models

/-! ## Names moved to `Lex.DueProcess` (deprecated aliases, so that citations resolve) -/

@[deprecated (since := "2026-12-11")] alias sum_pI := DueProcess.Trial.sum_pI
@[deprecated (since := "2026-12-11")] alias Verdicts := DueProcess.Verdicts
@[deprecated (since := "2026-12-11")] alias Verdicts.dConv := DueProcess.Verdicts.dConv
@[deprecated (since := "2026-12-11")] alias Verdicts.dHarm := DueProcess.Verdicts.dHarm
@[deprecated (since := "2026-12-11")] alias Verdicts.lossA := DueProcess.Verdicts.lossA
@[deprecated (since := "2026-12-11")] alias Verdicts.lossV := DueProcess.Verdicts.lossV
@[deprecated (since := "2026-12-11")] alias Verdicts.D := DueProcess.Verdicts.D
@[deprecated (since := "2026-12-11")] alias Verdicts.U := DueProcess.Verdicts.U
@[deprecated (since := "2026-12-11")] alias Verdicts.D_id := DueProcess.Verdicts.D_id
@[deprecated (since := "2026-12-11")] alias Verdicts.outside := DueProcess.Verdicts.outside
@[deprecated (since := "2026-12-11")] alias Verdicts.delta_eq := DueProcess.Verdicts.delta_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.lossA_nonneg := DueProcess.Verdicts.lossA_nonneg
@[deprecated (since := "2026-12-11")] alias Verdicts.lossV_nonneg := DueProcess.Verdicts.lossV_nonneg
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_D := DueProcess.Verdicts.superior_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.prefers_of_D := DueProcess.Verdicts.prefers_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.not_superior_of_D := DueProcess.Verdicts.not_superior_of_D
@[deprecated (since := "2026-12-11")] alias Verdicts.not_superior_of_U := DueProcess.Verdicts.not_superior_of_U
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_both := DueProcess.Verdicts.superior_of_both
@[deprecated (since := "2026-12-11")] alias Verdicts.Severe := DueProcess.Verdicts.Severe
@[deprecated (since := "2026-12-11")] alias Verdicts.VictimSevere := DueProcess.Verdicts.VictimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_identity := DueProcess.Verdicts.bound_identity
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_severe := DueProcess.Verdicts.bound_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.bound_victimSevere := DueProcess.Verdicts.bound_victimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.D_nonneg_of_bound := DueProcess.Verdicts.D_nonneg_of_bound
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_severe := DueProcess.Verdicts.superior_of_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.superior_of_victimSevere := DueProcess.Verdicts.superior_of_victimSevere
@[deprecated (since := "2026-12-11")] alias Verdicts.prefers_iff_of_severe := DueProcess.Verdicts.prefers_iff_of_severe
@[deprecated (since := "2026-12-11")] alias Verdicts.dG := DueProcess.Verdicts.dG
@[deprecated (since := "2026-12-11")] alias Verdicts.dI := DueProcess.Verdicts.dI
@[deprecated (since := "2026-12-11")] alias Verdicts.OffBad := DueProcess.Verdicts.OffBad
@[deprecated (since := "2026-12-11")] alias Verdicts.dConv_eq := DueProcess.Verdicts.dConv_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.dHarm_eq := DueProcess.Verdicts.dHarm_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.U_eq := DueProcess.Verdicts.U_eq
@[deprecated (since := "2026-12-11")] alias Verdicts.silence_superior := DueProcess.Verdicts.silence_superior
@[deprecated (since := "2026-12-11")] alias Verdicts.silence_not_superior := DueProcess.Verdicts.silence_not_superior
@[deprecated (since := "2026-12-11")] alias Verdicts.liability_beats_exclusion := DueProcess.Verdicts.liability_beats_exclusion
@[deprecated (since := "2026-12-11")] alias Verdicts.privilege_superior := DueProcess.Verdicts.privilege_superior

end Lex.Evidence
