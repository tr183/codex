/-
Lex.CriminalProcedure: criminal procedure, derived from the veil. Imports Lex.CriminalGeneral (with
Lex.Criminal, Lex.DueProcess, Lex.Proportionality, Lex.Worlds) and Lex.Courts (with Lex.Majority). Lex.Evidence is not
imported; nothing of it is needed.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer
choosers it says so. "Clean" means hypotheses on real numbers with no veil (premise I where conduct enters). Every
model is a `Contract` over three persons of any kinds but animals with one bad actor per state (G3), built with
`Lex.Worlds.mk3` (formerly Lex.CriminalGeneral's `mk3`).

Closes: 003.16, 003.17, 003.25, 003.27, 003.29, 003.30, 003.31, 003.34, 003.54 (criminal), 005.29; the procedural
part of 002.25.

WHAT IS DERIVED
1. Double jeopardy (003.17).
   - Clean: an innocent accused tried `n` times is convicted with chance `cum e n = 1 − (1 − e)ⁿ` (`cum_succ`), which
     rises strictly (`cum_strictMono`), exceeds one trial's error from two trials on (`lt_cum`) and tends to one
     (`cum_tendsto`, `cum_eventually_gt`): retrial until conviction defeats every bound on wrongful conviction. A
     prosecutor that gains from one retrial gains from every retrial (`retry_more_iff`): under G a bad prosecutor
     retries the innocent it targets until they are convicted. Civil res judicata by the same computation
     (`relitigate_more_iff`).
   - Clean: each acquittal weakens a later conviction (`lrRec_strictAnti`, `postRec_lt_succ`), and after enough
     acquittals a conviction falls below every standard of proof (`lrRec_tendsto`, `postRec_eventually_lt`).
   - Veil, every chooser, under Lex.DueProcess's `Severe`: a law convicting on a record whose posterior is below `t*` is
     not justified (`conviction_below_not_justified`, `retry_not_justified`). Model DJ (G3): one trial justified, retry
     until conviction not (`doubleJeopardy_consistent`); with a grave harm one retrial may be justified, a second not
     (`retrial_bar_needs_margin`).
2. Reopening (003.16). Clean, utilitarian: reopening against the acquitted pays exactly above
   `(c₁ + h)/(c₁ + c₂)` (`reopen_iff`), strictly above `t*` (`tStar_lt_reopenThr`), lower for graver offences
   (`reopenThr_anti_harm`), never where a second trial costs as much as a wrongful acquittal (`reopen_never`); a
   conviction is set aside below `t*` (`setAside_iff`); hence the asymmetry (`reopen_asymmetric`). Veil, every chooser
   under `Severe`: a conviction kept on a record below `t*` is not justified (`keep_conviction_not_justified`).
3. Prosecution (003.25). Clean: the loss of discretion with the victim's motion and reasoned dismissals
   (`lossChecked`; `checked_lt_unchecked_iff`, `checked_lt_mandatory_iff`, `lossChecked_anti_k`, `lossChecked_anti_m`);
   a check by a second holder under G (`second_holder_lowers`); private prosecution (`private_prosecution_lowers`);
   I1: a dependent prosecutor does not prosecute (`dependent_prosecutor`). Veil, every chooser, as a court reform
   (`compel_superior`, Lex.Courts' engine); model PR (G3): `compel_consistent`, `compel_worth_needed`.
4. Pre-trial detention and bail (003.27). Clean: detain exactly above `D/(D + H)` with credit for time served
   (`detain_iff`, `credit_le`, `detain_needs_risk`, `detThr_le_tStar_iff`); Landes: the least deterring bond
   (`bail_deters_iff`, `least_bond`); a uniform bond detains the poor (`uniform_detains_poor`); a bond weighs more on
   the poor for every chooser (`bond_weighs_more`, `deters_poorer`); habeas (`habeas_lowers`, `prompt_review`). Veil,
   every chooser: `detention_not_justified`, `uniform_bond_not_justified` (the ledger), `habeas_superior`,
   `compensation_superior` (Lex.Courts' reform and transfer theorems).
5. Plea bargaining (003.29). Clean (Grossman and Katz): screening (`screens_iff`, `screen_exists`,
   `capped_discount_screens`); the innocent plead once the discount exceeds `1 − e` (`innocent_pleads_iff`,
   `trial_penalty_induces`, `cap_keeps_innocent`); pooling pleas prove nothing (`pooling_post`, `screening_post`);
   pleas insure (`plea_insures`, every chooser); risk-averse innocents plead sooner (`risk_averse_pleads`), maximin ones
   at any discount (`maximin_pleads`); the factual-basis check (`basis_check_lowers`). Veil, every chooser under
   `Severe`: a conviction on a pooling plea is not justified (`pooling_plea_not_justified`).
6. Speedy trial (003.30). Clean: evidence decays (`errDelay_strictMono`, `errDelay_tendsto`); delay's cost to the
   innocent rises strictly (`delay_cost_strictMono`); a limit with dismissal binds a prosecutor exactly when the case is
   worth more than the delay saves it (`limit_met_iff`).
7. Victims (003.31). The victim made whole by offender and fund (`victim_whole`, `fund_share`); adhesion, every
   chooser (`separate_trial_not_justified`); participation as a check (section 3).
8. Juvenile and incapable accused (003.34). Every chooser: no punishment that deters nothing
   (`punish_incapable_not_justified`); the guardian takes part (`guardian_investigates`); clean: capacity, not age,
   where assessment pays (`capacity_test_iff`, `exempt_undeterred`).
9. Limitation (003.54, 005.29). Clean: the period rises with the harm (`openPays_mono_harm`), exists for every harm
   when actors discount (`limitation_exists`), is defeated by hiding or holding power when it runs from the act
   (`escapes_of_lt`, `power_undeterred`) and kept when it runs from discovery or the end of power
   (`discovery_clock`); late proceedings that also protect pay at every age (`open_of_protection`). Every chooser:
   late prosecution that deters nothing is not justified (`no_limitation_not_justified`).

PREMISES, NEEDED AND CONSISTENT
- Lex.DueProcess's `Severe` (sections 1, 2, 5): consistent with G3 in model DJ (`doubleJeopardy_consistent`); needed:
  `DueProcess.severe_needed` and its three-actor form in Lex.ThreeActors. The margin (the record's posterior below
  `t*`) is needed: `retrial_bar_needs_margin`.
- Same conduct (the ledger results of sections 4, 7, 8, 9): consistent with G3 (`leastMeasure_consistent`); needed
  (`sameConduct_needed`: bail that does not deter, detention justified).
- Lex.Courts' progressive funding and "worth its cost" (sections 3, 4): consistent with G3 (`compel_consistent`);
  worth its cost needed (`compel_worth_needed`; also `Courts.worth_needed`, `Courts.progressive_needed`).

NOT DERIVABLE, AND THE SUGGESTED RANK
- The numbers: `t*`, the reopening margin `h`, the detention threshold, the plea cap `1 − ē`, the time limits, the
  limitation periods. Only their forms are derived. BELOW the veil: DEFAULTs for the legislature within the forms.
- Whether the bar on retrial already binds at the first retrial: it does where the record after an acquittal falls
  below `t*` (accurate trials), not for every harm (`retrial_bar_needs_margin`). Stated as the rule (choice 1 below).
- A plea cap safe for every chooser: none (maximin innocents plead at any discount, `maximin_pleads`); the safeguard
  for them is the factual-basis check at `t*` (choice 5 below).

CHOICES MADE
1. One trial with appeals by either side; no retrial after an acquittal; a new trial only by reopening on new
   evidence. 2. Reopening against the acquitted only on new evidence above `(c₁ + h)/(c₁ + c₂)`. 3. Discretionary
   prosecution with reasons, the victim's motion to compel and subsidiary private prosecution; prosecutors an
   independent office (Const. Art. 100). 4. Detention only above the posterior threshold, after bail scaled to means and
   other lighter measures fail; review by a judge within a day; credit and compensation. 5. Pleas accepted only where the
   evidence the court examined meets `t*`; the discount capped at `1 − ē`; pleas open to reopening. 6. Time limits as
   DEFAULTs; release first, dismissal for unjustified delay. 7. Capacity, not age, the test; age a rebuttable DEFAULT
   proxy. 8. Limitation: a period for every class, rising with the harm (no class imprescriptible: `limitation_exists`),
   running only while prosecution is possible (from discovery, from the end of office, while the offender is within
   reach); measures of protection against a being that remains dangerous are not barred.
-/
import Lex.CriminalGeneral
import Lex.Courts

open Finset Filter Topology

namespace Lex.CriminalProcedure

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter)
open DueProcess (Trial)

variable {W : World} {C : Contract W}

/-! ## 1. Finality and double jeopardy (003.17) -/

section Compounding

/-- **The chance that an innocent accused is convicted at least once in `n` trials**, each convicting it with chance
`e` independently: `1 − (1 − e)ⁿ`. -/
noncomputable def cum (e : ℝ) (n : ℕ) : ℝ := 1 - (1 - e) ^ n

variable {e : ℝ}

/-- No trial, no conviction. -/
theorem cum_zero (e : ℝ) : cum e 0 = 0 := by simp [cum]

/-- One trial convicts an innocent accused with the chance of error of that trial. -/
theorem cum_one (e : ℝ) : cum e 1 = e := by simp [cum]

/-- **Each further trial adds `e (1 − e)ⁿ`**: the chance that the first `n` trials acquitted and the next convicts. -/
theorem cum_succ (e : ℝ) (n : ℕ) : cum e (n + 1) = cum e n + e * (1 - e) ^ n := by
  simp only [cum, pow_succ]
  ring

/-- Each further trial strictly raises the chance of a wrongful conviction, when trials err with a chance strictly
between 0 and 1. -/
theorem cum_lt_succ (h0 : 0 < e) (h1 : e < 1) (n : ℕ) : cum e n < cum e (n + 1) := by
  rw [cum_succ]
  have := pow_pos (sub_pos.2 h1) n
  nlinarith

/-- **The chance of a wrongful conviction rises strictly with the number of trials.** -/
theorem cum_strictMono (h0 : 0 < e) (h1 : e < 1) : StrictMono (cum e) :=
  strictMono_nat_of_lt_succ (cum_lt_succ h0 h1)

/-- **Two trials or more exceed the error the standard of proof allows**: with `n ≥ 2` trials an innocent accused is
convicted with a chance strictly above the chance `e` of one trial, which is what the threshold `t*` was derived to
allow. -/
theorem lt_cum (h0 : 0 < e) (h1 : e < 1) {n : ℕ} (hn : 2 ≤ n) : e < cum e n := by
  calc e = cum e 1 := (cum_one e).symm
    _ < cum e n := cum_strictMono h0 h1 (show 1 < n by omega)

/-- The chance of a wrongful conviction stays below one for any finite number of trials. -/
theorem cum_lt_one (h1 : e < 1) (n : ℕ) : cum e n < 1 := by
  have := pow_pos (sub_pos.2 h1) n
  simp only [cum]
  linarith

/-- **Retrial until conviction convicts every innocent accused in the end**: the chance of a wrongful conviction tends
to one as the number of trials grows. -/
theorem cum_tendsto (h0 : 0 < e) (h1 : e ≤ 1) : Tendsto (cum e) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 - e) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  show Tendsto (fun n : ℕ => 1 - (1 - e) ^ n) atTop (𝓝 1)
  simpa using this

/-- **No bound on error survives retrial until conviction**: whatever chance of wrongful conviction `α < 1` a
standard of proof allows, enough retrials exceed it. -/
theorem cum_eventually_gt (h0 : 0 < e) (h1 : e ≤ 1) {α : ℝ} (hα : α < 1) : ∀ᶠ n in atTop, α < cum e n :=
  (cum_tendsto h0 h1).eventually (lt_mem_nhds hα)

end Compounding

section Prosecutor

/-- **What retrying is worth to a prosecutor** who gains `B` from a conviction and pays `c` for each trial it brings,
retrying an accused convicted with chance `e` per trial up to `n` times: the gain times the chance of a conviction,
less the cost of the trials actually held (trial `k + 1` is held only if the first `k` acquitted). -/
noncomputable def retryValue (e B c : ℝ) (n : ℕ) : ℝ :=
  B * cum e n - c * ∑ k ∈ Finset.range n, (1 - e) ^ k

variable {e B c : ℝ}

/-- The next retrial adds `(1 − e)ⁿ (e B − c)` to the prosecutor's value: what it gains does not depend on how many
trials have acquitted before. -/
theorem retryValue_succ (n : ℕ) :
    retryValue e B c (n + 1) - retryValue e B c n = (1 - e) ^ n * (e * B - c) := by
  simp only [retryValue, cum_succ, Finset.sum_range_succ]
  ring

/-- **A prosecutor that gains from one retrial gains from every retrial** (the trials being alike): one more trial
raises its value exactly when `c < e B`, whatever the number of acquittals so far. So a prosecutor that wants an
accused convicted (under G, a bad prosecutor that wants an innocent one convicted) retries until it convicts. -/
theorem retry_more_iff (h1 : e < 1) (n : ℕ) :
    retryValue e B c n < retryValue e B c (n + 1) ↔ c < e * B := by
  rw [← sub_pos, retryValue_succ, mul_pos_iff_of_pos_left (pow_pos (sub_pos.2 h1) n), sub_pos]

/-- **Res judicata by the same computation.** A claimant with a groundless claim worth `B` if it wins, who pays `c`
per suit and wins each suit by the court's error `e`, gains from suing once more after every loss exactly when it
gains from the first suit: without finality, a groundless claim pays whenever `c < e B`, and it is pursued until it
wins. -/
theorem relitigate_more_iff (h1 : e < 1) (n : ℕ) :
    retryValue e B c n < retryValue e B c (n + 1) ↔ retryValue e B c 0 < retryValue e B c 1 := by
  rw [retry_more_iff h1, retry_more_iff h1]

end Prosecutor

section Records

/-- The likelihood ratio of a conviction after `k` acquittals, trials being independent and alike: a trial convicts
the guilty with chance `g` and the innocent with chance `e`, so the record "acquitted `k` times, then convicted" is
`(g / e) ((1 − g) / (1 − e))ᵏ` times as likely under guilt as under innocence. -/
noncomputable def lrRec (g e : ℝ) (k : ℕ) : ℝ := g / e * ((1 - g) / (1 - e)) ^ k

/-- The posterior chance of guilt from the prior `π` and the likelihood ratio `lr` of the evidence. -/
noncomputable def postOf (π lr : ℝ) : ℝ := π * lr / (π * lr + (1 - π))

variable {g e π : ℝ}

/-- A conviction at the first trial carries the likelihood ratio `g / e`. -/
theorem lrRec_zero (g e : ℝ) : lrRec g e 0 = g / e := by simp [lrRec]

/-- **Each further acquittal weakens a later conviction**: when the trials tell guilt apart (`e < g < 1`), the
likelihood ratio of a conviction falls strictly with every acquittal before it. -/
theorem lrRec_strictAnti (he : 0 < e) (hg : e < g) (hg1 : g < 1) : StrictAnti (lrRec g e) := by
  have he1 : 0 < 1 - e := by linarith
  have hr0 : 0 < (1 - g) / (1 - e) := div_pos (by linarith) he1
  have hr1 : (1 - g) / (1 - e) < 1 := (div_lt_one he1).2 (by linarith)
  have hge : 0 < g / e := div_pos (by linarith) he
  refine strictAnti_nat_of_succ_lt fun k => ?_
  simp only [lrRec, pow_succ]
  have hp := pow_pos hr0 k
  have := mul_lt_mul_of_pos_left hr1 (mul_pos hge hp)
  nlinarith

/-- **Acquittals add up to proof of innocence**: the likelihood ratio of a conviction after `k` acquittals tends to
zero. -/
theorem lrRec_tendsto (hg : e < g) (hg1 : g ≤ 1) : Tendsto (lrRec g e) atTop (𝓝 0) := by
  have he1 : 0 < 1 - e := by linarith
  have hr0 : 0 ≤ (1 - g) / (1 - e) := div_nonneg (by linarith) he1.le
  have hr1 : (1 - g) / (1 - e) < 1 := (div_lt_one he1).2 (by linarith)
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (g / e)
  show Tendsto (fun k : ℕ => g / e * ((1 - g) / (1 - e)) ^ k) atTop (𝓝 0)
  simpa using this

/-- The posterior rises strictly with the likelihood ratio, for a prior strictly between 0 and 1. -/
theorem postOf_strictMono (hπ0 : 0 < π) (hπ1 : π < 1) : StrictMonoOn (postOf π) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [postOf]
  have h1 : 0 < π * x + (1 - π) := by nlinarith
  have h2 : 0 < π * y + (1 - π) := by nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos hπ0 (sub_pos.2 hπ1)]

/-- With no evidence for guilt (`lr → 0`) the posterior tends to zero. -/
theorem postOf_tendsto_zero (hπ1 : π < 1) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => postOf π (f k)) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => π * f k) atTop (𝓝 0) := by simpa using hf.const_mul π
  have hd : Tendsto (fun k => π * f k + (1 - π)) atTop (𝓝 (1 - π)) := by
    simpa using hn.add_const (1 - π)
  have := hn.div hd (by linarith)
  rw [zero_div] at this
  exact this

/-- **A conviction after enough acquittals falls below every standard of proof**: for every threshold `t > 0`, the
posterior chance of guilt given a conviction preceded by `k` acquittals is below `t` for all large `k`. -/
theorem postRec_eventually_lt (hg : e < g) (hg1 : g ≤ 1) (hπ1 : π < 1) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, postOf π (lrRec g e k) < t :=
  (postOf_tendsto_zero hπ1 (lrRec_tendsto hg hg1)).eventually (gt_mem_nhds ht)

/-- **Each acquittal lowers the weight of a later conviction**: the posterior chance of guilt given a conviction after
`k + 1` acquittals is strictly below that after `k`. -/
theorem postRec_lt_succ (he : 0 < e) (hg : e < g) (hg1 : g < 1) (hπ0 : 0 < π) (hπ1 : π < 1) (k : ℕ) :
    postOf π (lrRec g e (k + 1)) < postOf π (lrRec g e k) := by
  have hr : ∀ j, 0 ≤ lrRec g e j := fun j =>
    mul_nonneg (div_nonneg (by linarith) he.le) (pow_nonneg (div_nonneg (by linarith) (by linarith)) j)
  exact postOf_strictMono hπ0 hπ1 (hr _) (hr _) (lrRec_strictAnti he hg hg1 (Nat.lt_succ_self k))

end Records

/-! ### The veil: a conviction on evidence below `t*` is rejected -/

section Veil

variable {E : Type} [DecidableEq E] (T : Trial C E)

/-! A conviction on evidence whose posterior is below `t*` is not justified (every chooser, under `Severe`): this is
the floor of the standard of proof (`DueProcess.Trial.floor_post`) read for procedure. It bars retrial until conviction
(a record of acquittals followed by a conviction, `postRec_eventually_lt`), a conviction kept after new evidence
lowered its posterior (reopening in favour of the convicted), and a conviction on a plea that carries no information
(`pooling_post`). The lemma, `conviction_below_not_justified` here, moved to Lex.DueProcess
(`DueProcess.Trial.not_justified_of_post_lt`); the old name remains as a deprecated alias at the end of this file. -/

/-- **Retrial until conviction is rejected** (every chooser, under `Severe`): a law under which the record "acquitted,
then convicted at a retrial" convicts is not justified whenever that record's posterior chance of guilt is below
`t*`. -/
theorem retry_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {retried : E}
    (he : retried ∈ r) (hp : 0 < T.pG retried + T.pI retried) (hlt : T.post retried < T.tOf id) :
    ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp hlt

end Veil

/-! ### Model DJ: one trial, or retry until conviction (three persons, G3) -/

section ModelDJ

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- The record a guilty accused leaves, from nine equally likely courses: convicted at the first trial (six in nine,
`g = 2/3`), acquitted then convicted at a retrial (two in nine), acquitted twice (one in nine). -/
def recG (x : Fin 9) : Fin 3 := if x.val < 6 then 0 else if x.val < 8 then 1 else 2

/-- The record an innocent accused leaves: convicted at the first trial (three in nine, `e = 1/3`), acquitted then
convicted (two in nine), acquitted twice (four in nine). -/
def recI (x : Fin 9) : Fin 3 := if x.val < 3 then 0 else if x.val < 5 then 1 else 2

/-- In the state `(j, x)` the court sees the record of course `x`: a guilty one if the accused (person 0) is the bad
actor `j`, an innocent one otherwise. -/
def djEv (s : Fin 3 × Fin 9) : Fin 3 := if s.1 = 0 then recG s.2 else recI s.2

/-- Welfare in model DJ: the accused (person 0), at `wA`, bears the sanction `pen` when the law convicts on the
record; the victim (person 1), at 0, suffers `harm` when the accused is guilty and not convicted; person 2 is
untouched. -/
noncomputable def djW (pen harm wA : ℝ) (r : Finset (Fin 3)) (s : Fin 3 × Fin 9) (b : Fin 3) : ℝ :=
  if b = 0 then wA - (if djEv s ∈ r then pen else 0)
  else if b = 1 then -(if s.1 = 0 ∧ djEv s ∉ r then harm else 0) else 0

/-- **Model DJ.** Three persons of any kinds but animals (`Worlds.pers 3`), states `(j, x)` of weight 1 with person
`j` the bad actor (so G3 holds), and as laws the rules of decision on the record: `{0}` convicts only at the first
trial (one trial: a verdict after an acquittal never convicts); `{0, 1}` convicts at a first retrial too (retry until
conviction, up to two trials); `{0, 1, 2}` convicts whatever the record. -/
noncomputable abbrev djC (pen harm wA : ℝ) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) (Fin 9) (Finset (Fin 3)) Unit (djW pen harm wA)
    (fun _ _ _ => ()) (fun _ _ => True)

/-- The trial of model DJ: the accused is person 0, the victim person 1, the court sees the record. -/
noncomputable def djT (pen harm wA : ℝ) (hp : 0 < pen) (hh : 0 < harm) :
    Trial (djC (kd := kd) (hna := hna) pen harm wA) (Fin 3) where
  ev := djEv
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := wA
  pen := pen
  wV := 0
  harm := harm
  pen_pos := hp
  harm_pos := hh
  welfare_accused r s := by
    show djW pen harm wA r s 0 = _
    simp [djW]
  welfare_victim r s := by
    show djW pen harm wA r s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : djEv s ∈ r <;>
      simp [djW, h1, h2, Worlds.badJ, eq_comm]
  welfare_other r s b h0 h1 := by
    show djW pen harm wA r s b = djW pen harm wA ∅ s b
    fin_cases b <;> simp_all [djW]

variable {pen harm wA : ℝ} {hp : 0 < pen} {hh : 0 < harm}

/-- G3 holds in model DJ: bad actors are a minority. -/
theorem dj_badMinority : BadMinority (djC (kd := kd) (hna := hna) pen harm wA) :=
  Worlds.mk3_badMinority _ _ _

/-- In model DJ the chance of guilt with each record: 6, 2 and 1 (in states of weight 1). -/
theorem djT_pG (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).pG e =
    if e = 0 then 6 else if e = 1 then 2 else 1 := by
  fin_cases e <;>
    simp [Trial.pG, djT, Fintype.sum_prod_type, Fin.sum_univ_succ, djEv, recG, recI, Worlds.badJ] <;>
    norm_cast

/-- In model DJ the chance of innocence with each record: 6, 4 and 8 (two persons may be the bad actor). -/
theorem djT_pI (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).pI e =
    if e = 0 then 6 else if e = 1 then 4 else 8 := by
  fin_cases e <;>
    simp [Trial.pI, djT, Fintype.sum_prod_type, Fin.sum_univ_succ, djEv, recG, recI, Worlds.badJ] <;>
    norm_cast

/-- In model DJ the utilitarian cost of a wrongful conviction is the sanction. -/
theorem djT_cost₁ : (djT (kd := kd) (hna := hna) pen harm wA hp hh).cost₁ id = pen := by
  simp [Trial.cost₁, djT]

/-- In model DJ the utilitarian cost of a wrongful acquittal is the harm less the sanction. -/
theorem djT_cost₂ : (djT (kd := kd) (hna := hna) pen harm wA hp hh).cost₂ id = harm - pen := by
  simp [Trial.cost₂, Trial.cost₁, djT]

/-- In model DJ the utilitarian gain of convicting on a record. -/
theorem djT_net (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).net id e =
    (harm - pen) * (if e = 0 then 6 else if e = 1 then 2 else 1) -
      pen * (if e = 0 then 6 else if e = 1 then 4 else 8) := by
  rw [Trial.net, djT_cost₁, djT_cost₂, djT_pG, djT_pI]

/-- **The record after an acquittal is weaker evidence.** In model DJ the posterior chance of guilt is 1/2 after a
conviction at the first trial, 1/3 after an acquittal and a conviction, 1/9 after two acquittals. -/
theorem djT_post : (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 0 = 1 / 2 ∧
    (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 1 = 1 / 3 ∧
    (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 2 = 1 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Trial.post, djT_pG, djT_pI] <;> norm_num

/-- Model DJ1: sanction 2, harm 5, the accused starting at −3. A wrongful conviction is the more severe loss
(`Severe`) and `t* = 2/5`. -/
noncomputable abbrev dj1 := djT (kd := kd) (hna := hna) 2 5 (-3) (by norm_num) (by norm_num)

/-- In model DJ1 `Severe` holds. -/
theorem dj1_severe : (dj1 (kd := kd) (hna := hna)).Severe := ⟨by norm_num [djT], by norm_num [djT]⟩

/-- In model DJ1 the utilitarian threshold is `t* = 2/5`, between the posteriors after a first-trial conviction (1/2)
and after a conviction at a retrial (1/3). -/
theorem dj1_tOf : (dj1 (kd := kd) (hna := hna)).tOf id = 2 / 5 := by
  rw [Trial.tOf, djT_cost₁, djT_cost₂]
  norm_num

/-- In model DJ1 the utilitarian's rule convicts only at the first trial. -/
theorem dj1_thr : (dj1 (kd := kd) (hna := hna)).thr id = {0} := by
  ext e
  fin_cases e <;> simp [Trial.thr, djT_net] <;> norm_num

/-- **One trial is justified in model DJ1** (every chooser's verdict: no law is superior to it). -/
theorem dj1_one_trial_justified : (djC (kd := kd) (hna := hna) 2 5 (-3)).Justified ({0} : Finset (Fin 3)) := by
  have h := (dj1 (kd := kd) (hna := hna)).threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id
    (fun e => by fin_cases e <;> rw [djT_net] <;> norm_num)
  rw [dj1_thr] at h
  exact h

/-- **Retry until conviction is not justified in model DJ1** (every chooser): the record "acquitted, then convicted"
has posterior 1/3, below `t* = 2/5` (`retry_not_justified`). -/
theorem dj1_retry_not_justified :
    ¬ (djC (kd := kd) (hna := hna) 2 5 (-3)).Justified ({0, 1} : Finset (Fin 3)) := by
  refine retry_not_justified (dj1 (kd := kd) (hna := hna)) dj1_severe ?_ (retried := 1) (by simp) ?_ ?_
  · rw [djT_cost₂]; norm_num
  · rw [djT_pG, djT_pI]; norm_num
  · rw [dj1_tOf, djT_post.2.1]; norm_num

/-- **The double-jeopardy bar is consistent, with G3 and `Severe`** (model DJ1). Whatever the kinds of the three
persons: bad actors are a minority, a wrongful conviction is the more severe loss, one trial is justified and retry
until conviction is not. -/
theorem doubleJeopardy_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (T : Trial C (Fin 3)), BadMinority C ∧ T.Severe ∧
      C.Justified (T.law {0}) ∧ ¬ C.Justified (T.law {0, 1}) ∧ T.post 1 < T.post 0 :=
  ⟨_, dj1, dj_badMinority, dj1_severe, dj1_one_trial_justified, dj1_retry_not_justified,
    by rw [djT_post.1, djT_post.2.1]; norm_num⟩

/-- Model DJ2: sanction 2, harm 10, the accused starting at −8 (`Severe` again); `t* = 1/5`. -/
noncomputable abbrev dj2 := djT (kd := kd) (hna := hna) 2 10 (-8) (by norm_num) (by norm_num)

/-- In model DJ2 `Severe` holds. -/
theorem dj2_severe : (dj2 (kd := kd) (hna := hna)).Severe := ⟨by norm_num [djT], by norm_num [djT]⟩

/-- In model DJ2 the utilitarian's rule convicts at the first trial and at a first retrial. -/
theorem dj2_thr : (dj2 (kd := kd) (hna := hna)).thr id = {0, 1} := by
  ext e
  fin_cases e <;> simp [Trial.thr, djT_net] <;> norm_num

/-- **The bar on a first retrial needs its margin** (model DJ2). Where the harm is grave against the sanction, the
posterior after an acquittal and a conviction (1/3) stays above `t* = 1/5`, and one retrial is justified; a second
retrial (posterior 1/9) is not. So the derived bar is on retrials whose record falls below `t*`, which every retrial
does after enough acquittals (`postRec_eventually_lt`); that it already binds at the first retrial is not a theorem
for all harms (choice 1 of the module header states it as the rule). -/
theorem retrial_bar_needs_margin :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (T : Trial C (Fin 3)), BadMinority C ∧ T.Severe ∧
      C.Justified (T.law {0, 1}) ∧ ¬ C.Justified (T.law {0, 1, 2}) := by
  refine ⟨_, dj2 (kd := kd) (hna := hna), dj_badMinority, dj2_severe, ?_, fun hj => ?_⟩
  · have h := (dj2 (kd := kd) (hna := hna)).threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id
      (fun e => by fin_cases e <;> rw [djT_net] <;> norm_num)
    rw [dj2_thr] at h
    exact h
  · have := (dj2 (kd := kd) (hna := hna)).floor dj2_severe hj (e := 2) (by simp)
    rw [djT_net] at this
    norm_num at this

end ModelDJ

/-! ## 2. Reopening of final judgments (003.16) -/

section Reopening

/-- **What reopening an acquittal is worth to the utilitarian.** New evidence puts the acquitted accused's posterior
chance of guilt at `p`. Reopening convicts it then; a wrongful conviction costs `c₁`, a wrongful acquittal left
standing costs `c₂`, and the new trial costs the accused `h` (the harassment of being tried again), guilty or not. -/
noncomputable def reopenGain (p c₁ c₂ h : ℝ) : ℝ := p * c₂ - (1 - p) * c₁ - h

/-- **The threshold for reopening against the acquitted**: `(c₁ + h) / (c₁ + c₂)`. -/
noncomputable def reopenThr (c₁ c₂ h : ℝ) : ℝ := (c₁ + h) / (c₁ + c₂)

variable {p c₁ c₂ h : ℝ}

/-- **Reopening against the acquitted pays exactly above its threshold**: the new evidence must put the posterior
chance of guilt above `(c₁ + h) / (c₁ + c₂)`. -/
theorem reopen_iff (hc : 0 < c₁ + c₂) : 0 < reopenGain p c₁ c₂ h ↔ reopenThr c₁ c₂ h < p := by
  rw [reopenThr, div_lt_iff₀ hc, reopenGain]
  constructor <;> intro hh <;> linarith

/-- Without the cost of a second trial the threshold is the standard of proof `t* = c₁ / (c₁ + c₂)`. -/
theorem reopenThr_zero (c₁ c₂ : ℝ) : reopenThr c₁ c₂ 0 = c₁ / (c₁ + c₂) := by simp [reopenThr]

/-- **Reopening against the acquitted needs more than the standard of proof**: with a positive cost of a second
trial, its threshold is strictly above `t*`. The margin is what offsets the harassment of the innocent. -/
theorem tStar_lt_reopenThr (hc : 0 < c₁ + c₂) (hh : 0 < h) : c₁ / (c₁ + c₂) < reopenThr c₁ c₂ h := by
  rw [reopenThr]
  exact div_lt_div_of_pos_right (by linarith) hc

/-- **The graver the offence, the lower the bar to reopening**: the threshold falls strictly as the cost of a wrongful
acquittal rises. -/
theorem reopenThr_anti_harm {c₂' : ℝ} (hc : 0 < c₁ + c₂) (hpos : 0 < c₁ + h) (hlt : c₂ < c₂') :
    reopenThr c₁ c₂' h < reopenThr c₁ c₂ h := by
  rw [reopenThr, reopenThr]
  exact div_lt_div_of_pos_left hpos hc (by linarith)

/-- **No reopening of minor cases**: where a second trial costs the accused at least what a wrongful acquittal
costs, no evidence justifies reopening against the acquitted. -/
theorem reopen_never (hc₁ : 0 ≤ c₁) (hp1 : p ≤ 1) (hhc : c₂ ≤ h) (hc₂ : 0 ≤ c₂) :
    reopenGain p c₁ c₂ h ≤ 0 := by
  unfold reopenGain
  nlinarith

/-- **Setting a conviction aside on new evidence** (in favour of the convicted, on its own motion; it bears the
cost of the new hearing by its choice): the utilitarian gains from setting it aside exactly when the new posterior is
below `t* = c₁ / (c₁ + c₂)`: the standard of proof applied again. -/
theorem setAside_iff (hc : 0 < c₁ + c₂) : 0 < (1 - p) * c₁ - p * c₂ ↔ p < c₁ / (c₁ + c₂) := by
  rw [lt_div_iff₀ hc]
  constructor <;> intro hh <;> linarith

/-- **Reopening is asymmetric.** A conviction is set aside whenever the posterior falls below `t*`; an acquittal is
reopened only above a threshold strictly higher than `t*`. -/
theorem reopen_asymmetric (hc : 0 < c₁ + c₂) (hh : 0 < h) :
    (0 < (1 - p) * c₁ - p * c₂ ↔ p < c₁ / (c₁ + c₂)) ∧
      (0 < reopenGain p c₁ c₂ h ↔ reopenThr c₁ c₂ h < p) ∧ c₁ / (c₁ + c₂) < reopenThr c₁ c₂ h :=
  ⟨setAside_iff hc, reopen_iff hc, tStar_lt_reopenThr hc hh⟩

end Reopening

section ReopenVeil

variable {E : Type} [DecidableEq E] (T : Trial C E)

/-- **A conviction must be set aside when new evidence lowers its posterior below `t*`** (every chooser, under
`Severe`). Read the evidence `e` as the whole record, old and new: a law that keeps convicting on a record whose
posterior is below `t*` is not justified. -/
theorem keep_conviction_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {record : E}
    (he : record ∈ r) (hp : 0 < T.pG record + T.pI record) (hlt : T.post record < T.tOf id) :
    ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp hlt

end ReopenVeil

/-! ## 3. Prosecution: discretion, its checks, private prosecution, independence (003.25) -/

section Prosecution

/-- **The expected loss of discretion with checks.** A prosecutor declines wrongly (a bad prosecutor selling
immunity, under G) with chance `p`, losing what the case was worth, `D`. The victim moves a court to compel
prosecution with chance `m`; the court, reviewing the reasons for the dismissal, compels with chance `k`. Review costs
`κ`. -/
noncomputable def lossChecked (p m k D κ : ℝ) : ℝ := p * (1 - m * k) * D + κ

variable {p m k D κ S : ℝ}

/-- **The victim's motion to compel beats unchecked discretion exactly when it is worth its cost**: when the cost of
review is below the loss it prevents, `p m k D`. -/
theorem checked_lt_unchecked_iff : lossChecked p m k D κ < p * D ↔ κ < p * m * k * D := by
  unfold lossChecked
  constructor <;> intro hh <;> nlinarith

/-- **Discretion with checks beats mandatory prosecution exactly when** its expected loss is below the waste `S` of
prosecuting every case, including those whose prosecution costs more than it is worth. -/
theorem checked_lt_mandatory_iff : lossChecked p m k D κ < S ↔ p * (1 - m * k) * D + κ < S := Iff.rfl

/-- **Reasons for dismissals help**: the expected loss falls as the court's chance of catching a wrong dismissal
rises (reasons are what the court reviews). -/
theorem lossChecked_anti_k (hp : 0 ≤ p) (hm : 0 ≤ m) (hD : 0 ≤ D) {k' : ℝ} (hk : k ≤ k') :
    lossChecked p m k' D κ ≤ lossChecked p m k D κ := by
  unfold lossChecked
  have : 0 ≤ p * m * D * (k' - k) := mul_nonneg (mul_nonneg (mul_nonneg hp hm) hD) (by linarith)
  nlinarith

/-- **The victim's participation helps**: the expected loss falls as the victim's chance of moving rises. -/
theorem lossChecked_anti_m (hp : 0 ≤ p) (hk : 0 ≤ k) (hD : 0 ≤ D) {m' : ℝ} (hm : m ≤ m') :
    lossChecked p m' k D κ ≤ lossChecked p m k D κ := by
  unfold lossChecked
  have : 0 ≤ p * k * D * (m' - m) := mul_nonneg (mul_nonneg (mul_nonneg hp hk) hD) (by linarith)
  nlinarith

/-- **A check by a second holder (under G).** If the reviewing judge is itself bad with chance `p` (and then never
compels) and otherwise compels with chance `k`, a dismissal sold by a bad prosecutor stands with chance
`p (p + (1 − p)(1 − k))`, strictly below `p` whenever the judge may be good (`p < 1`) and then catches something
(`0 < k`). -/
theorem second_holder_lowers (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k) :
    p * (p + (1 - p) * (1 - k)) < p := by
  have : p + (1 - p) * (1 - k) < 1 := by nlinarith
  nlinarith

/-- **Private prosecution as a check**: where the public prosecutor wrongly declines (chance `p`) and the victim may
then prosecute itself, succeeding with chance `q`, a case is lost with chance `p (1 − q)`, below `p` when `q > 0`. -/
theorem private_prosecution_lowers {q : ℝ} (hp : 0 < p) (hq : 0 < q) : p * (1 - q) < p := by nlinarith

/-- **A prosecutor dependent on an accused does not prosecute it** (premise I, for every kind of actor; the core's
`Contract.act_ne_of_lt`). Where dropping the case pays a self-interested prosecutor more than prosecuting it (because
the accused is a member of the executive on which its career depends), it does not prosecute: hence prosecutors'
independence from the executive. -/
theorem dependent_prosecutor {l : C.Law} {s : C.State} {pr : W.Being} (hb : W.actor pr) (hs : C.selfish s pr)
    {prosecute drop : C.Action} (hlt : C.payoffIf l s pr prosecute < C.payoffIf l s pr drop) :
    C.act l s pr ≠ prosecute :=
  Contract.act_ne_of_lt hb hs hlt

/-- **The victim's motion to compel prosecution is superior where it is worth its cost** (every chooser weakly, the
utilitarian strictly; Lex.Courts' reform engine). Read the motion as a court reform (`Courts.Reform`): the parties are
the victims, a wrong decision is a case dropped that should be prosecuted, the motion lowers its chance, and its cost
falls on payers who stay at or above the victims (progressive funding). -/
theorem compel_superior {lD lM : C.Law} (R : Courts.Reform C lD lM) (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden < R.gain) : C.Superior lM lD :=
  R.superior hp hl h

end Prosecution

/-! ## 4. Pre-trial detention, bail and habeas corpus (003.27) -/

section Detention

/-- **What detention before trial is worth to the utilitarian.** The accused is, with posterior chance `π`, a danger
(it would flee, destroy evidence or offend again), and detaining it then prevents the harm `H`; detention costs the
accused `D`. Detention of an accused later convicted is credited against its sentence, so it costs only an accused
that is innocent, with chance `1 − π`. -/
noncomputable def detainGain (π H D : ℝ) : ℝ := π * H - (1 - π) * D

variable {π H D : ℝ}

/-- **Detain exactly above the threshold `D / (D + H)`**: detention pays only where the expected harm it prevents
exceeds its expected cost to an innocent accused. -/
theorem detain_iff (hDH : 0 < D + H) : 0 < detainGain π H D ↔ D / (D + H) < π := by
  rw [div_lt_iff₀ hDH, detainGain]
  constructor <;> intro hh <;> linarith

/-- **No risk, no detention**: where the accused poses no danger that detention would prevent, detention never pays
(the presumption of innocence applied to detention). -/
theorem detain_needs_risk (hH : H = 0) (hD : 0 ≤ D) (hπ : π ≤ 1) : detainGain π H D ≤ 0 := by
  rw [detainGain, hH]
  nlinarith

/-- **Credit for time served lowers the cost of detention to its true cost**: without the credit, detention costs
every accused `D` and is worth `π H − D`, never more than with it. -/
theorem credit_le (hπ : 0 ≤ π) (hD : 0 ≤ D) : π * H - D ≤ detainGain π H D := by
  unfold detainGain
  nlinarith

/-- **Detention before conviction on less than proof** is possible only where the harm it prevents is large against
its cost: the detention threshold is at most the standard of proof `c₁ / (c₁ + c₂)` exactly when `D c₂ ≤ H c₁`. -/
theorem detThr_le_tStar_iff {c₁ c₂ : ℝ} (hDH : 0 < D + H) (hc : 0 < c₁ + c₂) :
    D / (D + H) ≤ c₁ / (c₁ + c₂) ↔ D * c₂ ≤ H * c₁ := by
  rw [div_le_div_iff₀ hDH hc]
  constructor <;> intro hh <;> nlinarith

/-- **Flight** (Landes 1973): an accused released on a bond `B` flees when what flight gains it, `F`, exceeds the bond
it forfeits. -/
def Flees (F B : ℝ) : Prop := B < F

/-- A bond deters flight exactly when it is at least what flight gains. -/
theorem bail_deters_iff {F B : ℝ} : ¬ Flees F B ↔ F ≤ B := not_lt

/-- **The least bond that deters is the gain from flight**, and it costs the accused least: the return `i` forgone on
any deterring bond is at least `i F`. -/
theorem least_bond {F B i : ℝ} (hi : 0 ≤ i) (hB : ¬ Flees F B) : i * F ≤ i * B :=
  mul_le_mul_of_nonneg_left (bail_deters_iff.1 hB) hi

/-- **An accused who cannot post the bond is detained.** -/
def Detained (A B : ℝ) : Prop := A < B

/-- **A uniform bond detains the poor and releases the rich.** With a bond `B₀` above the poorer accused's means and
within the richer's, the poorer is detained and the richer released, although a bond of `F` (the gain from flight),
which both can post, deters both. -/
theorem uniform_detains_poor {A₁ A₂ B₀ F : ℝ} (hpoor : A₁ < B₀) (hrich : B₀ ≤ A₂) (hF : F ≤ A₁) :
    Detained A₁ B₀ ∧ ¬ Detained A₂ B₀ ∧ ¬ Detained A₁ F ∧ ¬ Detained A₂ F ∧ ¬ Flees F F :=
  ⟨hpoor, not_lt.2 hrich, not_lt.2 hF, not_lt.2 (by linarith), lt_irrefl F⟩

/-- **A bond weighs more on the poor** (every chooser as the accused's own valuation: increasing and concave). The
loss of value from forfeiting `B` is at least as large at lower means. -/
theorem bond_weighs_more {φ : ℝ → ℝ} (hφ : Chooser φ) {A₁ A₂ B : ℝ} (hA : A₁ ≤ A₂) (hB : 0 ≤ B) :
    φ A₂ - φ (A₂ - B) ≤ φ A₁ - φ (A₁ - B) :=
  Contract.chooser_incr hφ (by linarith) (by linarith) (by ring)

/-- **Bail scaled to means**: a bond that deters a richer accused (forfeiting it costs at least the value `f` of
flight) deters a poorer one too, for every increasing concave valuation. So the least deterring bond is no larger for
the poorer: a bond set by means, not a uniform bond. -/
theorem deters_poorer {φ : ℝ → ℝ} (hφ : Chooser φ) {A₁ A₂ B f : ℝ} (hA : A₁ ≤ A₂) (hB : 0 ≤ B)
    (hrich : f ≤ φ A₂ - φ (A₂ - B)) : f ≤ φ A₁ - φ (A₁ - B) :=
  hrich.trans (bond_weighs_more hφ hA hB)

/-- **Habeas corpus**: a wrongful detention (chance `p`) stands only if the independent judge who reviews it does not
release (chance `1 − r`): `p (1 − r) < p` when review catches anything. -/
theorem habeas_lowers {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : p * (1 - r) < p := by nlinarith

/-- The expected days of a wrongful detention until trial at day `T`, reviewed at day `τ`, when review releases with
chance `r`. -/
noncomputable def wrongDays (τ T r : ℝ) : ℝ := τ + (1 - r) * (T - τ)

/-- **Prompt review**: the earlier the review, the fewer the days of wrongful detention. -/
theorem prompt_review {τ₁ τ₂ T r : ℝ} (hr : 0 < r) (hτ : τ₁ < τ₂) : wrongDays τ₁ T r < wrongDays τ₂ T r := by
  unfold wrongDays
  nlinarith

end Detention

section DetentionVeil

open Contract (Ledger)

/-- **Bail before detention** (every chooser; the ledger of Lex.CriminalGeneral). Where a bond deters flight as well as
detention prevents it, so that the two laws induce the same conduct, and bail burdens no being more than detention and
some less (the forgone return on a bond against the loss of liberty), detention is not justified. This is the least
restrictive measure that deters flight (Landes 1973; Proportionality's necessity). -/
theorem detention_not_justified (L : Ledger C) {lBail lDet : C.Law} (hl : lBail ∈ C.feasible)
    (hact : C.act lBail = C.act lDet) (hb : ∀ s b, L.burden lBail s b ≤ L.burden lDet s b)
    (hr : ∀ s b, L.receipt lDet s b ≤ L.receipt lBail s b)
    (hlt : ∃ s b, L.burden lBail s b < L.burden lDet s b) : ¬ C.Justified lDet :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

/-- **Bail scaled to means before a uniform bond** (every chooser). Where a bond set by means deters as a uniform
bond does (the same conduct) and spares the poorer accused the detention a uniform bond imposes on them, the uniform
bond is not justified. -/
theorem uniform_bond_not_justified (L : Ledger C) {lScaled lUniform : C.Law} (hl : lScaled ∈ C.feasible)
    (hact : C.act lScaled = C.act lUniform) (hb : ∀ s b, L.burden lScaled s b ≤ L.burden lUniform s b)
    (hr : ∀ s b, L.receipt lUniform s b ≤ L.receipt lScaled s b)
    (hlt : ∃ s b, L.burden lScaled s b < L.burden lUniform s b) : ¬ C.Justified lUniform :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

/-- **Habeas corpus and compensation, as court reforms** (every chooser; Lex.Courts' engine). Review of every
detention by an independent judge lowers the chance of a wrongful detention; paid from general revenue (progressive)
and worth its cost, the law with it is superior. -/
theorem habeas_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden < R.gain) : C.Superior l' l :=
  R.superior hp hl h

/-- **Compensation for detention of the acquitted** (every chooser; Lex.Courts' transfer theorem). Moving the cost of
a detention later found unwarranted from the acquitted to progressive payers is superior whenever the levy is at
most the relief. -/
theorem compensation_superior {l l' : C.Law} (R : Courts.Transfer C l l') (hp : R.Progressive)
    (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

end DetentionVeil

/-! ## 5. Plea bargaining (003.29) -/

section Plea

/-- **A risk-neutral accused pleads** when the plea's sentence `P` is below the expected trial sentence: conviction at
trial with chance `q`, sentence `S`. -/
def Pleads (P q S : ℝ) : Prop := P < q * S

variable {P g e S δ π : ℝ}

/-- **Pleas screen** (Grossman and Katz 1983): the guilty (convicted at trial with chance `g`) plead and the innocent
(chance `e`) go to trial exactly when the plea's sentence lies in `[e S, g S)`. -/
theorem screens_iff : (Pleads P g S ∧ ¬ Pleads P e S) ↔ e * S ≤ P ∧ P < g * S :=
  ⟨fun h => ⟨not_lt.1 h.2, h.1⟩, fun h => ⟨h.2, not_lt.2 h.1⟩⟩

/-- **A screening plea exists** whenever trials tell guilt apart (`e < g`) and the sentence is positive: offer `e S`. -/
theorem screen_exists (he : e < g) (hS : 0 < S) : ∃ P, Pleads P g S ∧ ¬ Pleads P e S :=
  ⟨e * S, screens_iff.2 ⟨le_rfl, mul_lt_mul_of_pos_right he hS⟩⟩

/-- **The innocent plead once the discount exceeds `1 − e`**: with the plea's sentence `(1 − δ) S`, a risk-neutral
innocent accused pleads exactly when the discount `δ` exceeds one less its chance of conviction at trial. -/
theorem innocent_pleads_iff (hS : 0 < S) : Pleads ((1 - δ) * S) e S ↔ 1 - e < δ := by
  unfold Pleads
  constructor
  · intro hh
    by_contra hc
    push Not at hc
    nlinarith
  · intro hh
    nlinarith

/-- **A trial penalty large enough makes the innocent plead**: for any plea sentence `P`, a trial sentence above
`P / e` makes a risk-neutral innocent accused (convicted at trial with chance `e > 0`) plead. -/
theorem trial_penalty_induces (he : 0 < e) (hS : P / e < S) : Pleads P e S := by
  unfold Pleads
  rw [div_lt_iff₀ he] at hS
  linarith

/-- **The cap on the discount keeps the innocent at trial**: with the discount at most `1 − e`, no risk-neutral
innocent accused pleads. -/
theorem cap_keeps_innocent (hS : 0 < S) (hcap : δ ≤ 1 - e) : ¬ Pleads ((1 - δ) * S) e S :=
  fun hh => absurd ((innocent_pleads_iff hS).1 hh) (not_lt.2 hcap)

/-- **Within the cap, a discount that brings the guilty to plead screens**: with `1 − g < δ ≤ 1 − e` (trials telling
guilt apart, `e < g`), the guilty plead and the innocent go to trial. -/
theorem capped_discount_screens (hS : 0 < S) (hlo : 1 - g < δ) (hcap : δ ≤ 1 - e) :
    Pleads ((1 - δ) * S) g S ∧ ¬ Pleads ((1 - δ) * S) e S :=
  ⟨(innocent_pleads_iff hS).2 hlo, cap_keeps_innocent hS hcap⟩

/-- **Pooling pleas prove nothing**: if guilty and innocent accused both plead, the posterior chance of guilt given a
plea is the prior. -/
theorem pooling_post : postOf π 1 = π := by simp [postOf]

/-- **Screening pleas prove guilt**: if only the guilty plead (the innocent never), a plea leaves no doubt: the
posterior is 1 (for a positive prior). -/
theorem screening_post (hπ : 0 < π) : π * 1 / (π * 1 + (1 - π) * 0) = 1 := by
  rw [mul_zero, add_zero, div_self (by positivity)]

/-- **Pleas insure** (every chooser): an accused that is risk averse (an increasing concave valuation) prefers a sure
sentence equal to the expected trial sentence `q S` to the gamble of trial. -/
theorem plea_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {w q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS : 0 < S) :
    q * φ (w - S) + (1 - q) * φ w ≤ φ (w - q * S) := by
  have h := Contract.chord hφ.2 (u := w - S) (t := w - q * S) (v := w) (by nlinarith) (by nlinarith)
  have e1 : w - (w - q * S) = q * S := by ring
  have e2 : w - q * S - (w - S) = (1 - q) * S := by ring
  have e3 : w - (w - S) = S := by ring
  rw [e1, e2, e3] at h
  have h' : S * (q * φ (w - S) + (1 - q) * φ w) ≤ S * φ (w - q * S) := by nlinarith
  exact le_of_mul_le_mul_left h' hS

/-- **Risk aversion makes the innocent plead sooner** (every chooser as the accused's valuation): if a risk-neutral
innocent would plead, a risk-averse one prefers the plea too. So the cap `1 − e` protects risk-neutral innocents only;
risk-averse innocents need a smaller discount. -/
theorem risk_averse_pleads {φ : ℝ → ℝ} (hφ : Chooser φ) {w : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hS : 0 < S)
    (h : Pleads P e S) : e * φ (w - S) + (1 - e) * φ w ≤ φ (w - P) :=
  (plea_insures hφ he0 he1 hS).trans (hφ.1 (by unfold Pleads at h; linarith))

/-- **Any discount makes a maximin innocent plead**: an accused that ranks trial by its worst outcome (conviction)
prefers any plea sentence below the trial sentence. So no positive discount is safe for maximin choosers; the cap is
a utilitarian bound. -/
theorem maximin_pleads {w : ℝ} (hP : P < S) (hS : 0 ≤ S) : min (w - S) w < w - P := by
  rw [min_eq_left (by linarith)]
  linarith

/-- **A court's check of the factual basis**: an innocent plea (chance `p`) is convicted only if the court's check of
the factual basis misses it (chance `1 − r`). -/
theorem basis_check_lowers {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : p * (1 - r) < p := by nlinarith

end Plea

section PleaVeil

variable {E : Type} [DecidableEq E] (T : Trial C E)

/-- **A conviction on a pooling plea is rejected** (every chooser, under `Severe`). Where the plea is offered at a
discount so large that the innocent plead as the guilty do, a plea carries no information: its posterior is at most the
prior (`pooling_post`). Where the prior is below `t*` (as under G3 whenever a wrongful acquittal costs no more than a
wrongful conviction: `DueProcess.Trial.prior_below_of_badMinority`), a law that convicts on such a plea is not
justified. -/
theorem pooling_plea_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {plea : E}
    (he : plea ∈ r) (hp : 0 < T.pG plea + T.pI plea) {prior : ℝ} (hpool : T.post plea ≤ prior)
    (hprior : prior < T.tOf id) : ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp (hpool.trans_lt hprior)

end PleaVeil

/-! ## 6. Speedy trial (003.30) -/

section Speedy

/-- **Evidence decays with delay.** Each period of delay loses decisive evidence with chance `lam`; after `τ` periods
the verdict errs with chance `e₀ + (1/2 − e₀)(1 − (1 − lam)^τ)`, rising from `e₀` toward a coin's `1/2`. -/
noncomputable def errDelay (e₀ lam : ℝ) (τ : ℕ) : ℝ := e₀ + (1 / 2 - e₀) * (1 - (1 - lam) ^ τ)

variable {e₀ lam : ℝ}

/-- No delay, no decay. -/
theorem errDelay_zero (e₀ lam : ℝ) : errDelay e₀ lam 0 = e₀ := by simp [errDelay]

/-- **Delay lowers accuracy**: the chance of a wrong verdict rises strictly with every period of delay, while
evidence can decay and the verdict was better than a coin. -/
theorem errDelay_strictMono (he : e₀ < 1 / 2) (hl0 : 0 < lam) (hl1 : lam < 1) : StrictMono (errDelay e₀ lam) := by
  refine strictMono_nat_of_lt_succ fun τ => ?_
  simp only [errDelay, pow_succ]
  have hp := pow_pos (sub_pos.2 hl1) τ
  have : (1 - lam) ^ τ * (1 - lam) < (1 - lam) ^ τ := by nlinarith
  nlinarith

/-- **Long delay makes the verdict a coin toss**: the chance of a wrong verdict tends to `1/2`. -/
theorem errDelay_tendsto (hl0 : 0 < lam) (hl1 : lam ≤ 1) : Tendsto (errDelay e₀ lam) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun τ : ℕ => (1 - lam) ^ τ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (1 / 2 - e₀) |>.const_add e₀
  show Tendsto (fun τ : ℕ => e₀ + (1 / 2 - e₀) * (1 - (1 - lam) ^ τ)) atTop (𝓝 (1 / 2))
  convert this using 2
  ring

/-- **What delay costs an innocent accused**: its cost of waiting (detention, uncertainty) `d` per period, and the
stake `σ` times the chance of a wrong verdict. It rises strictly with delay. -/
theorem delay_cost_strictMono {d σ : ℝ} (hd : 0 ≤ d) (hσ : 0 < σ) (he : e₀ < 1 / 2) (hl0 : 0 < lam)
    (hl1 : lam < 1) : StrictMono fun τ : ℕ => d * τ + σ * errDelay e₀ lam τ := by
  intro a b hab
  have h1 : d * (a : ℝ) ≤ d * b := mul_le_mul_of_nonneg_left (by exact_mod_cast hab.le) hd
  have h2 := mul_lt_mul_of_pos_left (errDelay_strictMono he hl0 hl1 hab) hσ
  simp only
  linarith

/-- **A time limit with dismissal binds a self-interested prosecutor** exactly when what it saves by delaying past the
limit is at most the value of the case it would lose: the least restrictive incentive, since it costs nothing where it
is met. -/
theorem limit_met_iff {saving V : ℝ} : ¬ (V < saving) ↔ saving ≤ V := not_lt

end Speedy

/-! ## 7. Victims in procedure (003.31) -/

section Victims

/-- **The victim is made whole**: the offender pays the victim up to half the harm, as far as its means `A` go (the
code's choice; Criminal R4), and the public fund pays the rest of the loss. -/
theorem victim_whole (A H : ℝ) : min A (H / 2) + (H - min A (H / 2)) = H := by ring

/-- **The fund pays at least half the harm and at most the whole**, whatever the offender's means. -/
theorem fund_share {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    H / 2 ≤ H - min A (H / 2) ∧ H - min A (H / 2) ≤ H :=
  ⟨by linarith [min_le_right A (H / 2)], by linarith [le_min hA (by linarith : (0 : ℝ) ≤ H / 2)]⟩

open Contract (Ledger) in
/-- **Adhesion: the victim's claim decided in the criminal trial** (every chooser). Deciding restitution in the
criminal trial changes no conduct and spares the parties the burden of a second trial; where it burdens no being more
and some less, a law requiring a separate civil trial is not justified. -/
theorem separate_trial_not_justified (L : Ledger C) {lAdh lSep : C.Law} (hl : lAdh ∈ C.feasible)
    (hact : C.act lAdh = C.act lSep) (hb : ∀ s b, L.burden lAdh s b ≤ L.burden lSep s b)
    (hr : ∀ s b, L.receipt lSep s b ≤ L.receipt lAdh s b)
    (hlt : ∃ s b, L.burden lAdh s b < L.burden lSep s b) : ¬ C.Justified lSep :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Victims

/-! ## 8. Juvenile and incapable accused (003.34) -/

section Incapable

/-- **An exempted capable being is not deterred**: a being exempted by an age proxy although capable faces no
sanction, so it offends whenever it gains anything; a sanction `S` with detection chance `q` would deter every gain
below `q S`. -/
theorem exempt_undeterred {g q S : ℝ} (hg : 0 < g) (hdet : g < q * S) : g - 0 > 0 ∧ g - q * S < 0 :=
  ⟨by linarith, by linarith⟩

/-- **Capacity, not age, is the test where assessment pays**: assessing capacity case by case at cost `k` beats the
age proxy exactly when the fall in the rate of misclassification, `εA − εC`, times what is at stake in a
misclassification exceeds `k`. Otherwise age is the DEFAULT proxy. -/
theorem capacity_test_iff {k εA εC σ : ℝ} : k + εC * σ < εA * σ ↔ k < (εA - εC) * σ := by
  constructor <;> intro hh <;> linarith

/-- **The guardian takes part** (Lex.Courts' revealed preference, `Courts.stake_investigates_more`). A guardian whose
stake in the outcome `S` is the ward's finds at least as much of what helps the ward as a court with the smaller stake
`κ` would: so the procedure for an incapable accused hears its guardian. -/
theorem guardian_investigates {X : Type*} (a cost : X → ℝ) {S κ : ℝ} {xG xJ : X}
    (hG : ∀ x, S * a x - cost x ≤ S * a xG - cost xG) (hJ : ∀ x, κ * a x - cost x ≤ κ * a xJ - cost xJ)
    (hκ : κ < S) : a xJ ≤ a xG :=
  Courts.stake_investigates_more a cost hG hJ hκ

open Contract (Ledger) in
/-- **No punishment of a being that cannot be deterred** (every chooser). Where a sanction on an incapable being
changes no conduct (it cannot respond to it, and the capable do not respond to sanctions on the incapable), the law
that imposes only the protective measure (guardianship, or incapacitation where it protects) burdens no being more
and that being less, and the law that punishes is not justified. -/
theorem punish_incapable_not_justified (L : Ledger C) {lGuard lPunish : C.Law} (hl : lGuard ∈ C.feasible)
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) : ¬ C.Justified lPunish :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Incapable

/-! ## 9. Limitation of prosecution (003.54 criminal; 005.29) -/

section Limitation

/-- **Keeping prosecution open at age `τ` pays** when the deterrence it adds, the harm `H` deterred per unit `D`
discounted by the actor at `β` per period, exceeds the cost `Er` of the errors of a trial at that age, `Er · err τ`. -/
def OpenPays (Er D H β : ℝ) (err : ℕ → ℝ) (τ : ℕ) : Prop := Er * err τ < D * H * β ^ τ

variable {Er D H β : ℝ} {err : ℕ → ℝ}

/-- **The period rises with the harm**: if prosecution at age `τ` pays for a harm `H`, it pays for every graver
harm. -/
theorem openPays_mono_harm (hD : 0 ≤ D) (hβ : 0 ≤ β) {τ : ℕ} {H' : ℝ} (hH : H ≤ H') (h : OpenPays Er D H β err τ) :
    OpenPays Er D H' β err τ := by
  unfold OpenPays at *
  have : D * H * β ^ τ ≤ D * H' * β ^ τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hD) (pow_nonneg hβ τ)
  linarith

/-- **A limitation period exists for every harm**: where trials err at least `e₀ > 0` at every age and actors discount
the future (`β < 1`), prosecution stops paying after some age. -/
theorem limitation_exists (hβ0 : 0 ≤ β) (hβ1 : β < 1) {e₀ : ℝ} (hErr : ∀ τ, e₀ ≤ err τ) (hEr : 0 ≤ Er)
    (h0 : 0 < Er * e₀) : ∀ᶠ τ in atTop, ¬ OpenPays Er D H β err τ := by
  have ht : Tendsto (fun τ : ℕ => D * H * β ^ τ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul (D * H)
  refine (ht.eventually (gt_mem_nhds h0)).mono fun τ hτ hp => ?_
  unfold OpenPays at hp
  have := mul_le_mul_of_nonneg_left (hErr τ) hEr
  linarith

/-- **Where late proceedings also protect, no bar follows**: if proceedings at every age bring a lasting protective
value `Pr` (a being that stays dangerous is incapacitated) above the cost of their errors, they pay at every age,
whatever the discounting. So the limitation period bars late punishment that only deters, not measures of protection
against a being that remains a danger. -/
theorem open_of_protection {Pr : ℝ} (hPr : ∀ τ, Er * err τ < Pr) (hDH : 0 ≤ D * H) (hβ : 0 ≤ β) (τ : ℕ) :
    Er * err τ < Pr + D * H * β ^ τ := by
  have := mul_nonneg hDH (pow_nonneg hβ τ)
  linarith [hPr τ]

/-- The sanction an offender can expect when prosecution is possible only at age `δ` (when the harm is discovered,
or when the offender leaves power) and the limitation period is `Lim`: the sanction `S` if `δ ≤ Lim`, else nothing. -/
noncomputable def sanctionAt (Lim δ : ℕ) (S : ℝ) : ℝ := if δ ≤ Lim then S else 0

/-- **Hiding the harm, or holding power, defeats a limitation period that runs from the act**: an offender who can
put off prosecution beyond the period expects no sanction. -/
theorem escapes_of_lt {Lim δ : ℕ} (S : ℝ) (h : Lim < δ) : sanctionAt Lim δ S = 0 := by
  simp [sanctionAt, not_le.2 h]

/-- **So it is not deterred**: an offender who can put off prosecution beyond the period offends for any gain. -/
theorem power_undeterred {Lim δ : ℕ} {S g : ℝ} (h : Lim < δ) (hg : 0 < g) : sanctionAt Lim δ S < g := by
  rw [escapes_of_lt S h]
  exact hg

/-- **A period that runs from discovery (or from the end of power) keeps the sanction**: prosecution `δ` periods
after the act is open when the period runs from `δ`. -/
theorem discovery_clock (Lim δ : ℕ) (S : ℝ) : sanctionAt (δ + Lim) δ S = S := by
  simp [sanctionAt]

open Contract (Ledger) in
/-- **Late prosecution that deters nothing is not justified** (every chooser). Where the actors do not respond to a
sanction at that distance (the same conduct with or without it) and the late sanction is a burden only (the victim's
claim and the fund are unaffected), the law with the limitation period is superior and the law without it is not
justified. -/
theorem no_limitation_not_justified (L : Ledger C) {lLim lOpen : C.Law} (hl : lLim ∈ C.feasible)
    (hact : C.act lLim = C.act lOpen) (hb : ∀ s b, L.burden lLim s b ≤ L.burden lOpen s b)
    (hr : ∀ s b, L.receipt lOpen s b ≤ L.receipt lLim s b)
    (hlt : ∃ s b, L.burden lLim s b < L.burden lOpen s b) : ¬ C.Justified lOpen :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Limitation

/-! ## M. Models: three persons, one bad actor per state (G3)

Built with `Lex.Worlds.mk3` (formerly Lex.CriminalGeneral's `mk3`; three persons of any kinds but animals, states
`(j, x)` of weight 1 with person `j` the bad actor): every axiom of `Lex.Axioms` holds and bad actors are a minority (`Worlds.mk3_badMinority`).
Model DJ is above (section 1). -/

/-! ### Model PR: the victim's motion to compel prosecution -/

section ModelPR

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

/-- Welfare in model PR. Person 0 may offend (in the states where it is the bad actor) against person 1; person 2 is a
taxpayer. The state's second part `(d, c)` says whether the prosecutor drops the case (`d`, its error or its capture)
and whether a court would compel prosecution on the victim's motion (`c`). Under unchecked discretion (`false`) a
dropped case leaves the victim with the loss 4; under the motion (`true`) the court compels in the states `c`, the
offender is then sanctioned (1), and the taxpayer pays `κ` in every state for the review. -/
noncomputable def prW (κ : ℝ) (l : Bool) (s : Fin 3 × (Bool × Bool)) (b : Fin 3) : ℝ :=
  if b = 0 then 1 - (if s.1 = 0 ∧ (s.2.1 = false ∨ (l = true ∧ s.2.2 = true)) then 1 else 0)
  else if b = 1 then -(if s.1 = 0 ∧ s.2.1 = true ∧ ¬ (l = true ∧ s.2.2 = true) then 4 else 0)
  else 1 - (if l = true then κ else 0)

/-- **Model PR**: unchecked discretion (`false`) against discretion with the victim's motion to compel (`true`). -/
noncomputable abbrev prC (κ : ℝ) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) (Bool × Bool) Bool Unit (prW κ) (fun _ _ _ => ()) (fun _ _ => True)

open Classical in
/-- The motion as a court reform (`Courts.Reform`): the victim is the party, a wrong decision is a dropped case that
stands, the offender (by its sanction when compelled) and the taxpayer (by `κ`) pay. -/
noncomputable def prR (κ : ℝ) (hκ : 0 ≤ κ) : Courts.Reform (prC (kd := kd) (hna := hna) κ) false true where
  parties := {1}
  payers := {0, 2}
  disjoint := show Disjoint ({1} : Finset (Fin 3)) {0, 2} by decide
  t := 0
  w _ := 0
  L _ := 4
  w_le _ _ := le_rfl
  L_nonneg _ _ := by norm_num
  wrong s _ := s.1 = 0 ∧ s.2.1 = true
  wrong' s _ := s.1 = 0 ∧ s.2.1 = true ∧ s.2.2 = false
  party_l s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show prW κ false s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> simp [prW, h1, h2]
  party_l' s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show prW κ true s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> by_cases h3 : s.2.2 = true <;> simp [prW, h1, h2, h3]
  cost s j := if j = 0 then (if s.1 = 0 ∧ s.2.1 = true ∧ s.2.2 = true then 1 else 0) else κ
  cost_nonneg s j := by split_ifs <;> norm_num [hκ]
  payer_l' s j hj := by
    show prW κ true s j = prW κ false s j - _
    rcases Finset.mem_insert.1 hj with rfl | hj
    · by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> by_cases h3 : s.2.2 = true <;>
        simp [prW, h1, h2, h3]
    · rw [Finset.mem_singleton] at hj
      subst hj
      simp [prW]
  other s b h1 h2 := by
    exfalso
    fin_cases b <;> simp_all

variable {κ : ℝ} {hκ : 0 ≤ κ}

/-- In model PR the motion prevents an expected loss of 4: the dropped case stands in one state instead of two. -/
theorem prR_gain : (prR (kd := kd) (hna := hna) κ hκ).gain = 4 := by
  simp [Courts.Reform.gain, prR, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [Finset.card_filter]

/-- In model PR the motion costs 1 (the offender's sanction when compelled) plus `12 κ` (the taxpayer, twelve
states). -/
theorem prR_burden : (prR (kd := kd) (hna := hna) κ hκ).burden = 1 + 12 * κ := by
  simp [Courts.Reform.burden, prR]
  have : (Finset.univ.filter fun x : Fin 3 × (Bool × Bool) => x.1 = 0 ∧ x.2.1 = true ∧ x.2.2 = true).card = 1 := by
    decide
  rw [this]

/-- In model PR the review is progressively funded when it costs the taxpayer at most 1: the payers stay at or above
the victim. -/
theorem prR_progressive (hκ1 : κ ≤ 1) : (prR (kd := kd) (hna := hna) κ hκ).Progressive := by
  intro s j hj
  show (0 : ℝ) ≤ prW κ true s j
  rcases Finset.mem_insert.1 hj with rfl | hj
  · simp only [prW]
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton] at hj
    subst hj
    simp [prW]
    linarith

/-- In model PR the motion lowers the victim's chance of a dropped case standing. -/
theorem prR_lowers : (prR (kd := kd) (hna := hna) κ hκ).Lowers := by
  intro b hb
  change b ∈ ({1} : Finset (Fin 3)) at hb
  rw [Finset.mem_singleton] at hb
  subst hb
  simp [prR, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [Finset.card_filter]

/-- In model PR the contract chooses between the two laws. -/
theorem prC_feasible : (prC (kd := kd) (hna := hna) κ).feasible = {false, true} := by
  ext l
  cases l <;> simp

/-- **The victim's motion to compel is consistent, with G3** (model PR, `κ = 1/8`). Whatever the kinds of the three
persons: bad actors are a minority, the motion is a progressively funded reform that lowers errors, and the motion is
justified while unchecked discretion is not (every chooser; `Courts.Reform.justified_new`). -/
theorem compel_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (l l' : C.Law) (R : Courts.Reform C l l'), BadMinority C ∧
      R.Progressive ∧ R.Lowers ∧ C.Justified l' ∧ ¬ C.Justified l := by
  have hκ : (0 : ℝ) ≤ 1 / 8 := by norm_num
  refine ⟨prC (kd := kd) (hna := hna) (1 / 8), false, true, prR (kd := kd) (hna := hna) (1 / 8) hκ, Worlds.mk3_badMinority _ _ _,
    prR_progressive (by norm_num), prR_lowers, ?_⟩
  exact (prR (kd := kd) (hna := hna) (1 / 8) hκ).justified_new prC_feasible (prR_progressive (by norm_num))
    prR_lowers (by rw [prR_burden, prR_gain]; norm_num) (by rw [prR_gain]; norm_num)

/-- **The motion must be worth its cost** (model PR, `κ = 1/2`): every other premise holds (G3, progressive funding,
lower errors), but the review costs `1 + 6 = 7` against a gain of 4, and unchecked discretion is justified
(`Courts.Reform.justified_old`). -/
theorem compel_worth_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (l l' : C.Law) (R : Courts.Reform C l l'), BadMinority C ∧
      R.Progressive ∧ R.Lowers ∧ R.gain < R.burden ∧ C.Justified l := by
  have hκ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt : (prR (kd := kd) (hna := hna) (1 / 2) hκ).gain < (prR (kd := kd) (hna := hna) (1 / 2) hκ).burden := by
    rw [prR_burden, prR_gain]; norm_num
  exact ⟨prC (kd := kd) (hna := hna) (1 / 2), false, true, prR (kd := kd) (hna := hna) (1 / 2) hκ, Worlds.mk3_badMinority _ _ _,
    prR_progressive (by norm_num), prR_lowers, hlt, (prR (kd := kd) (hna := hna) (1 / 2) hκ).justified_old prC_feasible hlt⟩

end ModelPR

/-! ### Model MM: the least restrictive measure (bail, guardianship, adhesion, limitation) -/

section ModelMM

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

open Contract (Ledger)

/-- Welfare in model MM1: person 0 (the accused) bears 2 under the heavier measure (`false`: detention) and `1/2`
under the lighter (`true`: bail, the forgone return on the bond); nobody else is touched and nobody's conduct changes.
-/
noncomputable def mm1W (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -(1 / 2) else -2) else 0

/-- Model MM1: the lighter measure deters as well as the heavier (no conduct changes). -/
noncomputable abbrev mm1C : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Bool mm1W (fun _ _ _ => false) (fun _ _ => True)

/-- The ledger of model MM1: the measures are burdens on the accused, nothing else. -/
noncomputable def mm1L : Ledger (mm1C (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden l s b := -(mm1W l s b)
  receipt _ _ _ := 0
  welfare_eq l s b := by
    show mm1W l s b = 0 - -mm1W l s b + 0
    ring

/-- **The least-restrictive-measure results are consistent, with G3** (model MM1). Whatever the kinds of the three
persons: bad actors are a minority, the lighter measure (bail) induces the same conduct as the heavier (detention),
and the heavier is not justified while the lighter is (every chooser). The same model instantiates
`uniform_bond_not_justified`, `punish_incapable_not_justified`, `separate_trial_not_justified` and
`no_limitation_not_justified`: each is the same theorem with its own reading. -/
theorem leastMeasure_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lH lL : C.Law), BadMinority C ∧
      C.act lL = C.act lH ∧ (∀ s b, L.burden lL s b ≤ L.burden lH s b) ∧ C.Justified lL ∧ ¬ C.Justified lH := by
  have hb : ∀ s b, (mm1L (kd := kd) (hna := hna)).burden true s b ≤ (mm1L (kd := kd) (hna := hna)).burden false s b := by
    intro s b
    show -(mm1W true s b) ≤ -(mm1W false s b)
    fin_cases b <;> norm_num [mm1W]
  have hlt : ∃ s b, (mm1L (kd := kd) (hna := hna)).burden true s b <
      (mm1L (kd := kd) (hna := hna)).burden false s b :=
    ⟨((0 : Fin 3), ()), 0, by show -(mm1W true _ 0) < -(mm1W false _ 0); norm_num [mm1W]⟩
  have hsup := (mm1L (kd := kd) (hna := hna)).superior_of_same_conduct (l := true) (l' := false) rfl hb
    (fun _ _ => le_rfl) (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)
  refine ⟨mm1C, mm1L, false, true, Worlds.mk3_badMinority _ _ _, rfl, hb, ?_,
    detention_not_justified mm1L (lBail := true) (lDet := false) (Set.mem_univ _) rfl hb (fun _ _ => le_rfl) hlt⟩
  exact (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)

/-- Welfare in model MM2: as MM1, but under the lighter measure the accused flees when it is the bad actor, and the
victim (person 1) then loses 6. -/
noncomputable def mm2W (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -(1 / 2) else -2)
  else if b = 1 then (if l = true ∧ s.1 = 0 then -6 else 0) else 0

/-- Conduct in model MM2: under bail the bad accused flees. -/
def mm2Act (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : Bool := l && decide (b = 0) && decide (s.1 = 0)

/-- Model MM2: the lighter measure does not deter. -/
noncomputable abbrev mm2C : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Bool mm2W mm2Act (fun _ _ => True)

/-- **The same-conduct premise is needed** (model MM2). In a world with G3 where bail burdens the accused strictly less
than detention in every state, but does not deter flight (the conduct differs), detention is justified: the veil
does not prefer the lighter measure when it does not do the heavier one's work. -/
theorem sameConduct_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lB : C.Law), BadMinority C ∧ C.act lB ≠ C.act lD ∧
      (∀ s, C.welfare lD s 0 < C.welfare lB s 0) ∧ C.Justified lD := by
  refine ⟨mm2C, false, true, Worlds.mk3_badMinority _ _ _, fun h => ?_, fun s => ?_, ?_⟩
  · have := congrFun (congrFun h ((0 : Fin 3), ())) 0
    simp [mm2Act] at this
  · show mm2W false s 0 < mm2W true s 0
    norm_num [mm2W]
  · refine (Worlds.mk3_justified_iff _ _ _ false).2
      (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [mm2W, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num

end ModelMM

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias conviction_below_not_justified := DueProcess.Trial.not_justified_of_post_lt

end Lex.CriminalProcedure
