/-
Lex.Defence: armed forces under civilian control, deployment by concurrence, national consent and the pooled force,
conscription as a tax in kind, conscientious objection, strikes in the armed forces, and resistance as a last resort.
Moved to the core: the premise `Draft`
and its theorems `Draft.expect_le`, `Draft.prefers`, `Draft.superior`, now `International.SureLoss` (fields unchanged)
and `International.SureLoss.*` in `Lex.International`, which also proves `International.Security.toSureLoss`
(collective security is a sure loss of this kind); deprecated aliases keep the old names. Articles 002.14 (part (b):
forced labour by the polity), 002.58, 002.75.

Imports `Lex.Peace` (`ivalue`, `concur2`, `pool_needs`, `volunteers_less_credible`,
`pooled_more_credible`; it brings `Lex.Majority` (`maj3`), `Lex.Treaties`, `Lex.Defences`, `Lex.International`
(`Security`, `SureLoss`, `attackGain`, `undeterred`), `Lex.Worlds` (`Tab3.mk3`), the premises `Contract.Harms` and
`Contract.PairShift`, and `Lex.Concentration`) and `Lex.Organs`
(`incompatible`, `concurrence_incompatible`; it brings `Lex.Checks`). Jus in bello and superior orders are Lex.WarLaw's.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (commanders, officials, legislators, governments
and resisters each bad with the same chance, not identifiable ex ante); G3 in every model (three actors, one bad per
state: `Worlds.Tab3.badMinority_mk3`); I (self-interest). "Every chooser" means every increasing concave valuation
(Rawls and Harsanyi at once); where a result holds for fewer, it says which. "Clean" means hypotheses on real numbers.

**What is derived.**

§1 (002.58(a)) **Civilian control: a check without force.** `civilian_check_superior` (`Checks.Remedy` with the
command as the acting office and a civilian office as the checking one): the check is superior where worth its cost.
`military_self_check_void` (`Checks.Remedy.same_holder_not_superior`): a check by the command itself, or by an office
under its control, prevents nothing. `civilian_incompatible` (`Organs.justified_incompatible`): in a justified law the
office that checks the command has a holder neither identical with nor under common control with the commander.
`armed_checker_not_justified` (premise `Contract.Harms`): a checking office that itself holds force can, where its
holder is bad, seize what it was meant to check; the law giving the check to an office without force is superior.
Dispersal of force: `coup_needs` (`Peace.pool_needs`): under the cap `κ` on force a coup needing force `F` needs at
least `F / κ` holders; `coup_chance_le`, `coup_chance_lt`: if each is bad with chance `p` independently, all `m` of a
minimal set are bad with chance `p ^ m`, below `p` for `m ≥ 2`. `internal_use_not_justified` (`Harms`): the armed forces
used at home where the police suffice are rejected (a bad commander turns them on the beings they protect).

§2 (002.58(a), C-26) **Deployment by concurrence.** Clean, extending Lex.Peace's licence: a deploying executive is
bad with chance `p` (pretext harm `H`), and when good brings the expected net gain `aR`. Alone: `Peace.ivalue p aR H`.
With prior concurrence of an independently chosen legislature: `prior p aR H D = Peace.concur2 p aR H - D`, `D` the
cost of waiting. With ex post concurrence (the executive acts, the legislature ends the deployment after a fraction `θ`
of its course unless it approves): `expost p θ aR H`. `expost_sub_solo`: `expost - ivalue = p(1 - p)(1 - θ)(H - aR)`;
`prior_sub_expost`: `prior - expost = p(1 - p)θ(H - aR) - D`. Hence `expost_beats_solo_iff` (concurrence pays exactly
where the pretext harm exceeds the expected gain of a good deployment, `aR < H`), `prior_beats_expost_iff` (prior
consent beats ex post exactly when `D < p(1 - p)θ(H - aR)`), `immediate_defence_expost` (against an attack under way,
where waiting costs at least `p(1 - p)θH`, ex post consent is at least as good as prior). In the veil:
`deployment_concurrence` (`Checks.justified_checkedC`): a justified law makes every coercive act, deployment included,
need two offices whose holders are under different control; `deployment_two_offices` (`Organs.concurrence_incompatible`).

§3 (008.41 continued; Peace §10 item 4) **National consent and the pooled force.** `national_vetoes_coalition`: if each
contributing polity's legislature may withhold its contingent from each deployment (independently, chance `π i` of
consent), the pooled force acts at most as often as the least willing contributor: national vetoes turn the pool back
into a coalition of volunteers (`Peace.volunteers_less_credible`); `national_vetoes_undeter`: one reluctant legislature
undoes deterrence (`International.undeterred`); `accession_more_credible`: consent given once, at accession, keeps the
pool's credibility `1 - maj3 p`. Under the cap no contingent suffices alone (`Peace.single_cannot`), so the vetoes bind.
The civilian control of the pooled command is §1 read at the planetary level: the body decides, the command executes,
and the body holds no force.

§4 (002.14(b), 002.58(b)) **Conscription as a tax in kind (Oi 1967).** `oi_total`: the beings who volunteer at a wage
(those whose cost of serving is at most the wage) serve at a total real cost no higher than any draft of the same size.
`oi_each`: with the force paid from a tax spread over all and drafting chance `π`, each being's loss under the paid
force, `π w - max (w - c) 0`, is at most its expected loss under the draft, `π c`. In the veil, premise `Draft`, now `International.SureLoss`
(under the draft a being loses `V b` or nothing; under the paid force a sure `c b ≤ V b`, no more than its expected
loss): `International.SureLoss.expect_le`, `.prefers` (every chooser), `.superior` (every chooser weakly, the
utilitarian strictly), `draft_not_justified`. Where a draft is needed (no paid force of the strength required is feasible): `buyout_gains`,
`buyout_not_justified` (a buy-out that funds a substitute is a gain to both; the draft without it is rejected);
`lottery_beats_discretion` (`Harms`: selection by an official's discretion, which a bad official turns on its enemies,
is rejected against a fair draw). `forceStrike_not_justified` (`Contract.PairShift`, as Lex.Policing's police strikes):
where no minimum service keeps others as well off, a strike right in the armed forces is rejected against a ban
with pay set by an independent award at what the strike would win.

§5 (002.15(c), 002.58(c)) **Conscientious objection with alternative service.** Clean: a being with moral cost `m` of
bearing arms, besides the cost `c` of service, gains by claiming exemption with alternative service of burden `a`
exactly when `a < c + m` (`sincere_claims_iff`); with `c ≤ a` only a being with `m > 0` gains (`only_sincere_claim`,
`insincere_no_gain`): alternative service at least as burdensome as service, in all but conscience, screens the claims.
In the veil (`Contract.PairShift`, objector and substitute of equal standing): `objection_superior`.

§6 (002.75) **Resistance as a last resort.** Clean: `rvalue μ R q ρ P = μR - (1 - μ) q ρ P`, `μ` the chance the order is
captured (every office held by beings abolishing it), `R` what resistance then saves, `q` the chance an invoker is bad,
`P` its pretext harm, `ρ` the share of pretexts left undeterred by later review. `lastResort_ge_broad`: confining the
right (review, `ρ ≤ 1`) never lowers its worth; `resistance_pays_iff`; `reviewed_pays`: with pretexts deterred by later
review (`ρ = 0`) the right pays wherever capture is possible; `no_capture_no_gain`. In the veil, premise `LastResort`
(in a captured state resistance is defence against the usurpers, a pair shift; outside capture the right changes
nothing, because the courts work and review deters pretexts): `LastResort.toPairShift`, `resistance_superior`
(every chooser weakly, the utilitarian strictly). `broad_right_not_justified` (`Harms`): a right to resist whatever a
being deems unjust is rejected against the right confined to the attempt to abolish the order.

**Premises**, each consistent in a model where every axiom of `Lex.Axioms` and G3 hold (`Worlds.Tab3.mk3`): `Draft`,
now `International.SureLoss` (`Models.draft_model`); `LastResort` and the `Harms` reading of the broad right (`Models.resistance_model`); the `Harms`
reading of the armed checker (`Models.armed_model`; the same reading serves internal use and discretionary selection);
the `PairShift` reading of objection (`Models.objection_model`); `Checks.CheckPremiseC` (Lex.Checks' models). Needed:
later review (`Models.review_needed`: unreviewed, the right is not derived and the law without it is justified); a check
by a different holder (`military_self_check_void`); concurrence only where `aR < H` (`expost_beats_solo_iff`); the
paid force's feasibility and fairness (`SureLoss`'s `cost_le`, `fair`: without them the core's `not_superior_of_le`).

**Not derivable, and the rank proposed (all below the veil; no rule added above it).**
1. Whether `aR < H` for a given class of deployments is an empirical premise. DEFAULT: assumed for every deployment
   other than defence against an attack under way (force is a cautious-cap domain: harm of misuse irreversible,
   Lex.Catastrophe).
2. Where no paid force of the needed strength is feasible, the draft follows; which draw is a tie under the veil (every
   permutation of who serves is worth the same to every chooser) and is settled by step 3 of the cascade (equal
   rights: a fair draw).
3. Resistance where review will never come (the usurpers win for good): the clean model's `ρ` is then not small, and
   the choosers split (`Models.review_needed`). DEFAULT: the right as confined (GG 20(4)'s form).

**Rules above the veil.** None added. Three intuitive absolutes are decided against, as derived: a duty to
serve in arms (rejected wherever a paid force is feasible), an absolute right of resistance (confined to the last
resort against abolition of the order), and an absolute national consent to each deployment of the pooled force
(rejected: consent at accession). The rules against torture and against killing an innocent to save others bind the armed
forces and every resister.

**Choices made.** DF1 civilian control; DF2
deployment by concurrence; DF3 national consent at accession for the pooled force; DF4 a paid force, draft only by fair
draw with buy-out; DF5 conscientious objection with alternative service; DF6 no strike in the armed forces, independent
award; DF7 resistance as a last resort.
-/
import Lex.Peace
import Lex.Organs

open Finset Filter

namespace Lex.Defence

variable {W : World} {C : Contract W}

/-! ## 1. (002.58(a)) Civilian control: a check without force -/

section Civilian

/-- **A civilian check on the command is superior where worth its cost** (every chooser weakly, the utilitarian
strictly; `Checks.Remedy.superior`). Read `Checks.Remedy` with the armed forces' command as the acting office and a
civilian office (a minister answerable to the legislature, the legislature itself) as the checking one: where the
harm it stops when the commander is bad and the civilian is good outweighs its cost, and the cost is progressive, the
law with the check is superior. -/
theorem civilian_check_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

/-- **The military checking itself checks nothing** (`Checks.Remedy.same_holder_not_superior`): where the checking
office is held by the commander (or, read with common control, by a being it controls), it is bad exactly when the
commander is and stops nothing, so the "check" is never superior to none. Civilian control needs a different holder. -/
theorem military_self_check_void {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  R.same_holder_not_superior h

/-- **The civilian who checks the command is not under the commander's control** (every chooser, under
`Checks.CheckPremiseC`; `Organs.justified_incompatible`): in a justified law, if the only office that can stop the
command `oM` is `oC`, their holders are neither the same being nor under common control. -/
theorem civilian_incompatible {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (hj : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {oM oC : C.Office} (honly : ∀ o', C.checks l o' oM → o' = oC) :
    ¬ K.Same (holder oC) (holder oM) ∧ holder oC ≠ holder oM :=
  Organs.justified_incompatible hj P honly

/-- **The check is held by an office without force** (every chooser weakly, the utilitarian strictly). Read premise H
(`Contract.Harms C k t lA lU`): `k`, an actor, holds the checking office; under `lA` that office also commands force,
so where `k` is bad it seizes what it was meant to check and harms `t`; under `lU` the check is held without force and
stops the same acts. Nobody is better off under `lA`. Then the unarmed check is superior and `lA` is not justified. -/
theorem armed_checker_not_justified {k t : W.Being} {lA lU : C.Law} (h : Contract.Harms C k t lA lU)
    (hk : W.actor k) (hU : lU ∈ C.feasible) : C.Superior lU lA ∧ ¬ C.Justified lA :=
  ⟨h.superior hk, h.not_justified hk hU⟩

/-- **A coup needs many commanders** (`Peace.pool_needs`): under the cap `κ` on force, holders who together command the
force `F` a coup needs are at least `F / κ` in number. -/
theorem coup_needs {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (S : Finset (W.Being ⊕ W.Entity)) {F : ℝ} (hF : F ≤ ∑ x ∈ S, C.power l s .force x) :
    F ≤ S.card * κ .force :=
  Peace.pool_needs h s S hF

/-- **Dispersal of force lowers the chance of a coup** (clean): if a coup needs all `m ≥ 1` commanders of a minimal set,
each bad with chance `p ∈ [0, 1]` independently, it happens with chance `p ^ m ≤ p`. -/
theorem coup_chance_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} (hm : m ≠ 0) : p ^ m ≤ p :=
  pow_le_of_le_one h0 h1 hm

/-- **... strictly, with two or more** (clean): for `0 < p < 1` and `m ≥ 2`, `p ^ m < p`. -/
theorem coup_chance_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {m : ℕ} (hm : 2 ≤ m) : p ^ m < p := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk : p ^ (k + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
  have e : p ^ (k + 2) = p * p ^ (k + 1) := by ring
  rw [e]
  have hpk : p ^ (k + 1) ≤ p := pow_le_of_le_one h0.le h1.le (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hpk h0.le]

/-- **The armed forces are not used at home where the police suffice** (every chooser weakly, the utilitarian
strictly). Read premise H (`Contract.Harms C k t lI lP`): `k` commands the armed forces; `lI` lets them be used at home
for tasks the police can do, `lP` leaves those tasks to the police (Lex.Policing's rules of force); where `k` is bad it
turns the forces on `t`, a being they are meant to protect. Then `lI` is not justified. -/
theorem internal_use_not_justified {k t : W.Being} {lI lP : C.Law} (h : Contract.Harms C k t lI lP)
    (hk : W.actor k) (hP : lP ∈ C.feasible) : C.Superior lP lI ∧ ¬ C.Justified lI :=
  ⟨h.superior hk, h.not_justified hk hP⟩

end Civilian

/-! ## 2. (002.58(a), C-26) Deployment by concurrence -/

section Deployment

/-- **Deployment with prior concurrence** (clean): the executive deploys only with the consent of an independently
chosen legislature (both good: the gain `aR`; both bad: the pretext harm `H`; otherwise nothing), and the wait costs
`D`. -/
def prior (p aR H D : ℝ) : ℝ := Peace.concur2 p aR H - D

/-- **Deployment with ex post concurrence** (clean): the executive deploys at once; the legislature, chosen
independently, approves or ends the deployment after the share `θ ∈ [0, 1]` of its course. A good deployment ended by a
bad legislature yields `θ aR`; a bad one ended by a good legislature does `θ H`. -/
def expost (p θ aR H : ℝ) : ℝ := (1 - p) ^ 2 * aR + p * (1 - p) * θ * aR - p * (1 - p) * θ * H - p ^ 2 * H

/-- **Ex post concurrence against the executive alone** (clean): it changes the worth by `p(1 - p)(1 - θ)(H - aR)`. -/
theorem expost_sub_solo (p θ aR H : ℝ) :
    expost p θ aR H - Peace.ivalue p aR H = p * (1 - p) * (1 - θ) * (H - aR) := by
  unfold expost Peace.ivalue
  ring

/-- **Prior against ex post concurrence** (clean): the difference is `p(1 - p)θ(H - aR) - D`. -/
theorem prior_sub_expost (p θ aR H D : ℝ) :
    prior p aR H D - expost p θ aR H = p * (1 - p) * θ * (H - aR) - D := by
  unfold prior expost Peace.concur2
  ring

/-- **Concurrence pays exactly where misuse is worse than good use is good** (clean, `0 < p < 1`, `θ < 1`): ex post
concurrence beats the executive alone exactly when the expected gain of a good deployment is below the pretext harm of
a bad one, `aR < H`. Force is a domain of irreversible harm (Lex.Catastrophe), where this is the case. -/
theorem expost_beats_solo_iff {p θ aR H : ℝ} (h0 : 0 < p) (h1 : p < 1) (hθ : θ < 1) :
    Peace.ivalue p aR H < expost p θ aR H ↔ aR < H := by
  have e := expost_sub_solo p θ aR H
  have hp : 0 < p * (1 - p) * (1 - θ) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  · intro h
    nlinarith [mul_pos hp (sub_pos.2 h)]

/-- **Prior consent beats ex post consent exactly when waiting costs little** (clean): `expost < prior` exactly when
`D < p(1 - p)θ(H - aR)`. -/
theorem prior_beats_expost_iff {p θ aR H D : ℝ} :
    expost p θ aR H < prior p aR H D ↔ D < p * (1 - p) * θ * (H - aR) := by
  have e := prior_sub_expost p θ aR H D
  constructor <;> intro h <;> linarith

/-- **Against an attack under way, consent may follow** (clean): where waiting costs at least `p(1 - p)θH` (the attack
succeeds meanwhile) and a good deployment gains something (`aR ≥ 0`), ex post consent is at least as good as prior
consent. Hence the exception for immediate defence, with the legislature's decision after the fact. -/
theorem immediate_defence_expost {p θ aR H D : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hθ : 0 ≤ θ) (haR : 0 ≤ aR)
    (hD : p * (1 - p) * θ * H ≤ D) : prior p aR H D ≤ expost p θ aR H := by
  have e := prior_sub_expost p θ aR H D
  have : 0 ≤ p * (1 - p) * θ * aR := mul_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) hθ) haR
  nlinarith

/-- **Every deployment needs two offices under different control** (every chooser, under `Checks.CheckPremiseC`;
`Checks.justified_checkedC`): in a justified law every coercive act, a deployment of armed force included, needs the
concurrence of two offices whose holders are not under common control. -/
theorem deployment_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (hj : C.Justified l)
    (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  (Checks.justified_checkedC hj P).2.1 a ha

/-- **The executive does not consent to its own deployment** (`Organs.concurrence_incompatible`): if a deployment needs
exactly the executive `oE` and the legislature `oL`, their holders are not under common control. -/
theorem deployment_two_offices {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.CheckedC holder K l) {a : C.Act} (ha : C.coercive a) {oE oL : C.Office}
    (honly : ∀ o, o ∈ C.needs l a → o = oE ∨ o = oL) : ¬ K.Same (holder oE) (holder oL) :=
  Organs.concurrence_incompatible h ha honly

end Deployment

/-! ## 3. (008.41 continued) National consent and the pooled force -/

section Pooled

/-- **National vetoes make the pool a coalition of volunteers** (clean): if each contributing legislature in `S`
consents to each deployment of its contingent independently with chance `π i ∈ [0, 1]`, and the command acts with
chance `k ∈ [0, 1]`, the pooled force acts with chance `k ∏ π i`, at most the least willing contributor's `π j`
(`Peace.volunteers_less_credible`). Under the cap no contingent suffices alone (`Peace.single_cannot`). -/
theorem national_vetoes_coalition {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {k : ℝ} (hk1 : k ≤ 1) :
    k * ∏ i ∈ S, π i ≤ π j := by
  have hP : 0 ≤ ∏ i ∈ S, π i := Finset.prod_nonneg h0
  calc k * ∏ i ∈ S, π i ≤ 1 * ∏ i ∈ S, π i := mul_le_mul_of_nonneg_right hk1 hP
    _ = ∏ i ∈ S, π i := one_mul _
    _ ≤ π j := Peace.volunteers_less_credible h0 h1 hj

/-- **One reluctant legislature undoes deterrence** (clean; `International.undeterred`): if some contributor's chance
of consent is below the threshold `g / (g + k')`, so is the pool's, and an attack pays. -/
theorem national_vetoes_undeter {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {k g k' : ℝ} (hk1 : k ≤ 1)
    (hgk : 0 < g + k') (hw : π j < g / (g + k')) : 0 < International.attackGain (k * ∏ i ∈ S, π i) g k' :=
  International.undeterred hgk (lt_of_le_of_lt (national_vetoes_coalition h0 h1 hj hk1) hw)

/-- **Consent at accession keeps the pool credible** (clean, G3): consent given once, when the polity joins (and
revocable only by withdrawing with notice), leaves the pool's credibility at `1 - maj3 p`; per-deployment vetoes can
only lower it. -/
theorem accession_more_credible {ι : Type*} {S : Finset ι} {π : ι → ℝ} (h0 : ∀ i ∈ S, 0 ≤ π i)
    (h1 : ∀ i ∈ S, π i ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (1 - Majority.maj3 p) * ∏ i ∈ S, π i ≤ 1 - Majority.maj3 p := by
  have hm : Majority.maj3 p < p := Majority.maj3_lt hp0 hp1
  have hle : ∏ i ∈ S, π i ≤ 1 := Finset.prod_le_one₀ h0 h1
  have hpos : 0 ≤ 1 - Majority.maj3 p := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hle hpos]

end Pooled

/-! ## 4. (002.14(b), 002.58(b)) Conscription as a tax in kind (Oi 1967) -/

section Conscription

/-- **A volunteer force costs least** (clean; Oi 1967). At the wage `w0`, the volunteers `S` are beings whose cost of
serving is at most `w0`, and every being of another force `S'` of the same size outside `S` has cost at least `w0`.
Then the volunteers' total real cost is at most the drafted force's. -/
theorem oi_total {ι : Type*} [DecidableEq ι] {S S' : Finset ι} {c : ι → ℝ} {w0 : ℝ}
    (hS : ∀ i ∈ S, c i ≤ w0) (hS' : ∀ j ∈ S', j ∉ S → w0 ≤ c j) (hcard : S.card = S'.card) :
    ∑ i ∈ S, c i ≤ ∑ j ∈ S', c j := by
  have hIS : S ∩ S' ⊆ S := Finset.inter_subset_left
  have hIS' : S ∩ S' ⊆ S' := Finset.inter_subset_right
  rw [← Finset.sum_sdiff hIS, ← Finset.sum_sdiff hIS']
  have hc1 := Finset.card_sdiff_add_card_eq_card hIS
  have hc2 := Finset.card_sdiff_add_card_eq_card hIS'
  have hcd : (S \ (S ∩ S')).card = (S' \ (S ∩ S')).card := by omega
  have a1 : ∑ i ∈ S \ (S ∩ S'), c i ≤ (S \ (S ∩ S')).card • w0 :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi => hS i (Finset.mem_sdiff.1 hi).1
  have a2 : (S' \ (S ∩ S')).card • w0 ≤ ∑ j ∈ S' \ (S ∩ S'), c j :=
    Finset.card_nsmul_le_sum _ _ _ fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
      exact hS' j h1 fun hjS => h2 (Finset.mem_inter.2 ⟨hjS, h1⟩)
  rw [hcd] at a1
  linarith

/-- **Every being loses less under the paid force** (clean). The force is paid the wage `w` and financed by a tax
spread evenly, so that each being pays `π w`, `π ∈ [0, 1]` being the chance of being drafted; a being whose cost of
serving is `c` volunteers exactly when `c ≤ w` and then earns the rent `w - c`. Its loss, `π w - max (w - c) 0`, is at
most its expected loss under the draft, `π c`. -/
theorem oi_each {π w c : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) : π * w - max (w - c) 0 ≤ π * c := by
  rcases le_total c w with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h h0]

/-! The premise `Draft` (a draft against a paid force) and its theorems `Draft.expect_le`, `Draft.prefers`,
`Draft.superior` moved to the core as `International.SureLoss` (fields unchanged), with
`SureLoss.expect_le`, `SureLoss.prefers`, `SureLoss.superior`; `International.Security` is a sure loss of this kind
(`International.Security.toSureLoss`). -/

/-- **Conscription is rejected wherever a paid force of the same strength is feasible** (every chooser). -/
theorem draft_not_justified {lD lP : C.Law} {w V c : W.Being → ℝ} (h : International.SureLoss C lD lP w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b))
    (hP : lP ∈ C.feasible) : ¬ C.Justified lD :=
  fun hj => hj.2 lP hP (h.superior hstrict)

/-- **A buy-out gains for both** (clean): a drafted being with cost `cd` that pays `x` to fund a substitute with cost
`cv < cd`, `cv ≤ x ≤ cd`, gains `cd - x ≥ 0`; the substitute gains `x - cv ≥ 0`; together they gain `cd - cv > 0`. -/
theorem buyout_gains {cd cv x : ℝ} (hv : cv ≤ x) (hd : x ≤ cd) (hlt : cv < cd) :
    0 ≤ cd - x ∧ 0 ≤ x - cv ∧ 0 < (cd - x) + (x - cv) :=
  ⟨by linarith, by linarith, by linarith⟩

/-- **A draft without buy-out is rejected** (every chooser; `Contract.not_justified_of_better`): where the buy-out
leaves nobody worse off (the substitute serves in the polity's own force, under its command, so the distribution of
force is unchanged) and someone better off (`buyout_gains`), the draft without it is not justified. -/
theorem buyout_not_justified {lD lB : C.Law} (hB : lB ∈ C.feasible) (hle : ∀ s b, C.welfare lD s b ≤ C.welfare lB s b)
    (hlt : ∃ s b, C.welfare lD s b < C.welfare lB s b) : ¬ C.Justified lD :=
  Contract.not_justified_of_better hB hle hlt

/-- **A fair draw beats selection by discretion** (every chooser weakly, the utilitarian strictly). Read premise H
(`Contract.Harms C k t lS lF`): `k`, the official who selects whom to draft under `lS`, is an actor; where it is bad it
drafts `t` to punish it (or spares its friends at others' cost); under `lF` the draft is by lot. Then `lS` is not
justified. -/
theorem lottery_beats_discretion {k t : W.Being} {lS lF : C.Law} (h : Contract.Harms C k t lS lF)
    (hk : W.actor k) (hF : lF ∈ C.feasible) : C.Superior lF lS ∧ ¬ C.Justified lS :=
  ⟨h.superior hk, h.not_justified hk hF⟩

/-- **No strike in the armed forces, with an independent award** (every chooser weakly, the utilitarian strictly; the
reading of Lex.Policing's police strikes). Where no minimum service keeps others as well off (deterrence must not
lapse), read `Contract.PairShift C lS lA pay sol`: `lS` lets soldiers strike; `lA` bans it and has an independent body
set pay at what the strike would win. The payer `pay s` and the soldier `sol s` are no better off under `lS`, no
other being is, and somewhere a third party is worse off (an aggressor acts while the force is out, G). -/
theorem forceStrike_not_justified {lS lA : C.Law} {pay sol : C.State → W.Being}
    (h : Contract.PairShift C lS lA pay sol) (hA : lA ∈ C.feasible) : C.Superior lA lS ∧ ¬ C.Justified lS :=
  ⟨h.superior, h.not_justified hA⟩

end Conscription

/-! ## 5. (002.15(c), 002.58(c)) Conscientious objection with alternative service -/

section Objection

/-- **Who gains by claiming** (clean): a being with moral cost `m` of bearing arms, besides the cost `c` of serving,
gains by claiming exemption with alternative service of burden `a` exactly when `a < c + m`. -/
theorem sincere_claims_iff {a c m : ℝ} : -(c + m) < -a ↔ a < c + m := by
  constructor <;> intro h <;> linarith

/-- **An insincere claim does not pay** (clean): where alternative service is at least as burdensome as service in all
but conscience (`c ≤ a`), a being without objection (`m = 0`) gains nothing by claiming. -/
theorem insincere_no_gain {a c : ℝ} (h : c ≤ a) : -a ≤ -(c + 0) := by linarith

/-- **... so only the sincere claim** (clean): with `c ≤ a`, a being that gains by claiming has `m > 0`. Alternative
service screens the claims without an inquiry into conscience. -/
theorem only_sincere_claim {a c m : ℝ} (hca : c ≤ a) (h : -(c + m) < -a) : 0 < m := by linarith

/-- **Conscientious objection with alternative service is superior** (every chooser weakly, the utilitarian strictly;
`Contract.PairShift`). Read with `sub s` the substitute who serves in the objector's place and `obj s` the objector,
of equal standing: under `lN` (no exemption) the objector serves at cost `c + m`; under `lE` it performs alternative
service `a < c + m` and the substitute serves at its cost, no more than the objector's under `lN`. The pair loses no
more in total under `lE`, no other being is worse off, and somewhere the pair gains. -/
theorem objection_superior {lN lE : C.Law} {sub obj : C.State → W.Being}
    (h : Contract.PairShift C lN lE sub obj) (hE : lE ∈ C.feasible) : C.Superior lE lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hE⟩

end Objection

/-! ## 6. (002.75) Resistance as a last resort -/

section Resistance

/-- **The worth of a right to resist** (clean): `μ` the chance that the order is captured (every office held by beings
abolishing it), `R` what resistance then saves, `q` the chance an invoker is bad, `P` the harm of a pretextual
"resistance", `ρ` the share of pretexts that later review leaves undeterred. -/
def rvalue (μ R q ρ P : ℝ) : ℝ := μ * R - (1 - μ) * q * ρ * P

/-- **Confining the right never lowers its worth** (clean): a right reviewed afterwards (`ρ ≤ 1`) is worth at least as
much as a right without review (`ρ = 1`), a right to resist whatever the resister deems unjust. -/
theorem lastResort_ge_broad {μ R q ρ P : ℝ} (hρ : ρ ≤ 1) (hμ : μ ≤ 1) (hq : 0 ≤ q) (hP : 0 ≤ P) :
    rvalue μ R q 1 P ≤ rvalue μ R q ρ P := by
  unfold rvalue
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hμ) hq) (sub_nonneg.2 hρ)) hP]

/-- **When the right pays** (clean): exactly when what resistance saves under capture exceeds the expected harm of
undeterred pretexts. -/
theorem resistance_pays_iff {μ R q ρ P : ℝ} : 0 < rvalue μ R q ρ P ↔ (1 - μ) * q * ρ * P < μ * R := by
  unfold rvalue
  constructor <;> intro h <;> linarith

/-- **With review the right pays wherever capture is possible** (clean): where later review deters every pretext
(`ρ = 0`) and resistance saves something under capture (`μ R > 0`), the right is worth having. -/
theorem reviewed_pays {μ R q P : ℝ} (h : 0 < μ * R) : 0 < rvalue μ R q 0 P := by
  unfold rvalue
  simpa using h

/-- **Without capture the right gains nothing** (clean): if the order is never captured (`μ = 0`), the right is worth
nothing or less. Hence "only where no other remedy exists". -/
theorem no_capture_no_gain {R q ρ P : ℝ} (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hP : 0 ≤ P) : rvalue 0 R q ρ P ≤ 0 := by
  unfold rvalue
  have : 0 ≤ q * ρ * P := mul_nonneg (mul_nonneg hq hρ) hP
  nlinarith

/-- **Premise (resistance as a last resort).** `captured s`: in state `s` every office is held by beings attempting to
abolish the order, so no other remedy exists. In a captured state resistance is defence of the order: between the
usurper `u s` and the victim `v s` (equal standing) the right moves welfare as a defence does (`Contract.PairShift`'s
second case), and no other being is worse off. Outside capture the courts work and review deters pretexts, so the right
changes nothing. Somewhere under capture the right saves something. -/
structure LastResort (C : Contract W) (lN lR : C.Law) (captured : C.State → Prop) (u v : C.State → W.Being) :
    Prop where
  ne : ∀ s, u s ≠ v s
  alike : ∀ s, C.chance (u s) = C.chance (v s)
  inside : ∀ s, captured s → C.welfare lN s (v s) ≤ C.welfare lR s (u s) ∧
    C.welfare lN s (v s) ≤ C.welfare lR s (v s) ∧
    C.welfare lN s (u s) + C.welfare lN s (v s) ≤ C.welfare lR s (u s) + C.welfare lR s (v s)
  others : ∀ s, captured s → ∀ b, b ≠ u s → b ≠ v s → C.welfare lN s b ≤ C.welfare lR s b
  outside : ∀ s b, ¬ captured s → C.welfare lR s b = C.welfare lN s b
  saves : ∃ s, captured s ∧ (C.welfare lN s (u s) + C.welfare lN s (v s) <
    C.welfare lR s (u s) + C.welfare lR s (v s) ∨ ∃ b, b ≠ u s ∧ b ≠ v s ∧ C.welfare lN s b < C.welfare lR s b)

/-- **Resistance as a last resort is a defence** (`Contract.PairShift`). -/
theorem LastResort.toPairShift {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : LastResort C lN lR captured u v) : Contract.PairShift C lN lR u v := by
  classical
  refine ⟨h.ne, h.alike, fun s => ?_, fun s b hu hv => ?_, ?_⟩
  · by_cases hc : captured s
    · exact Or.inr (h.inside s hc)
    · exact Or.inl ⟨(h.outside s _ hc).ge, (h.outside s _ hc).ge⟩
  · by_cases hc : captured s
    · exact h.others s hc b hu hv
    · exact (h.outside s b hc).ge
  · obtain ⟨s, -, hs⟩ := h.saves
    exact ⟨s, hs⟩

/-- **The right to resist, as a last resort, is derived** (every chooser weakly, the utilitarian strictly): the law
with it is superior and the law without it is not justified. The usurpers' gain from abolishing the order is malice
and is not counted. -/
theorem resistance_superior {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : LastResort C lN lR captured u v) (hR : lR ∈ C.feasible) : C.Superior lR lN ∧ ¬ C.Justified lN :=
  ⟨h.toPairShift.superior, h.toPairShift.not_justified hR⟩

/-- **A right to resist whatever one deems unjust is rejected** (every chooser weakly, the utilitarian strictly). Read
premise H (`Contract.Harms C k t lG lR`): under the broad right `lG` an actor `k`, where bad, invokes it outside
capture against `t`; the confined right `lR` is the same under capture. Then `lG` is not justified. -/
theorem broad_right_not_justified {k t : W.Being} {lG lR : C.Law} (h : Contract.Harms C k t lG lR)
    (hk : W.actor k) (hR : lR ∈ C.feasible) : C.Superior lR lG ∧ ¬ C.Justified lG :=
  ⟨h.superior hk, h.not_justified hk hR⟩

end Resistance

/-! ## 7. Models: every premise consistent, and the needed ones needed

The model builder of `Lex.Worlds` (`Worlds.Tab3.mk3`): three individuals, all actors, one bad actor in each of
three equally likely states (G3), welfare a table of values at most 0. Every axiom of `Lex.Axioms` holds. -/

namespace Models

open Worlds.Tab3

/-! ### Civilian control -/

/-- **Model A.** `false`: the checking office also commands force; `true`: it holds none. In state 1 (its holder,
being 1, bad) the armed checker seizes power and harms being 2 (−3); otherwise every being gets −1. -/
def wA (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 1 ∧ b = 2 then -3 else -1

/-- Every value of model A's table is at most 0. -/
theorem wA_le (l : Bool) (s b : Fin 3) : wA l s b ≤ 0 := by
  unfold wA; split_ifs <;> norm_num

/-- **The armed-checker reading of premise H is consistent** (G3): the armed check is not justified, the unarmed one
is. -/
theorem armed_model :
    Contract.Harms (mk3 Bool wA wA_le) 1 2 false true ∧ ¬ (mk3 Bool wA wA_le).Justified false ∧
      (mk3 Bool wA wA_le).Justified true := by
  have h : Contract.Harms (mk3 Bool wA wA_le) 1 2 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wA]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wA]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wA]
  refine ⟨h, h.not_justified trivial (Set.mem_univ _), justified_bool (φ := id) chooser_id ?_⟩
  norm_num [Fin.sum_univ_three, wA]

/-! ### Conscription -/

/-- The cost of serving in model C: 1, 2 or 3 for beings 0, 1, 2. -/
def cC (b : Fin 3) : ℝ := if b = 0 then 1 else if b = 1 then 2 else 3

/-- **Model C.** One place in the force. `false`: a draft by lot, being `s` drafted in state `s` and losing its cost
of serving `cC s`, unpaid. `true`: a paid force at the wage 3/2, financed by a tax of 1/2 on each; being 0 volunteers
and its rent equals its tax (0); beings 1 and 2 pay 1/2. -/
noncomputable def wC (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true then (if b = 0 then 0 else -1 / 2) else (if b = s then -cC b else 0)

/-- Every value of model C's table is at most 0. -/
theorem wC_le (l : Bool) (s b : Fin 3) : wC l s b ≤ 0 := by
  unfold wC cC; split_ifs <;> norm_num

/-- **Premise `Draft` (`International.SureLoss`) is consistent** (G3), and the draft is not justified. -/
theorem draft_model :
    International.SureLoss (mk3 Bool wC wC_le) false true (fun _ => 0) cC
      (fun b => if b = 0 then 0 else 1 / 2) ∧ ¬ (mk3 Bool wC wC_le).Justified false := by
  have h : International.SureLoss (mk3 Bool wC wC_le) false true (fun _ => 0) cC
      (fun b => if b = 0 then 0 else 1 / 2) := by
    refine ⟨fun s b => ?_, fun b => by unfold cC; split_ifs <;> norm_num, fun s b => ?_, fun b => ?_, fun b => ?_⟩
    · rw [welfare_mk3]
      unfold wC
      by_cases e : b = s
      · right; simp [e]
      · left; simp [e]
    · rw [welfare_mk3]
      fin_cases b <;> simp (config := {decide := true}) [wC] <;> norm_num
    · fin_cases b <;> simp (config := {decide := true}) [cC] <;> norm_num
    · show ∑ s : Fin 3, 1 * -(-wC false s b) ≤ ∑ s : Fin 3, 1 * (0 - (if b = 0 then 0 else 1 / 2))
      fin_cases b <;> simp (config := {decide := true}) [wC, cC] <;> norm_num
  refine ⟨h, draft_not_justified h ⟨1, ?_⟩ (Set.mem_univ _)⟩
  show ∑ s : Fin 3, 1 * -(-wC false s 1) < ∑ s : Fin 3, 1 * (0 - (if (1 : Fin 3) = 0 then 0 else 1 / 2))
  simp (config := {decide := true}) [wC, cC]
  norm_num

/-! ### Conscientious objection -/

/-- **Model O.** Being 2 objects in conscience; being 1 is the next drawn. `false`: no exemption; being 2 serves at
cost `c + m = 1 + 2`. `true`: being 2 performs alternative service of burden `3/2` (at least `c = 1`, so only a sincere
objector claims it) and being 1 serves at its cost 1. Being 0 is untouched. -/
noncomputable def wO (l : Bool) (_s b : Fin 3) : ℝ :=
  if l = true then (if b = 1 then -1 else if b = 2 then -3 / 2 else 0) else (if b = 2 then -3 else 0)

/-- Every value of model O's table is at most 0. -/
theorem wO_le (l : Bool) (s b : Fin 3) : wO l s b ≤ 0 := by
  unfold wO; split_ifs <;> norm_num

/-- **The objection reading of `Contract.PairShift` is consistent** (G3), and the law without exemption is not
justified. -/
theorem objection_model :
    Contract.PairShift (mk3 Bool wO wO_le) false true (fun _ => 1) (fun _ => 2) ∧
      ¬ (mk3 Bool wO wO_le).Justified false := by
  have h : Contract.PairShift (mk3 Bool wO wO_le) false true (fun _ => 1) (fun _ => 2) := by
    refine ⟨fun s => by decide, fun s => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_, ⟨0, Or.inl ?_⟩⟩
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wO]
    · rw [welfare_mk3, welfare_mk3]
      simp [wO, h1, h2]
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wO]
  exact ⟨h, (objection_superior h (Set.mem_univ _)).2⟩

/-! ### Resistance -/

/-- **Model R.** Laws: `0` no right to resist, `1` the right confined to the last resort, `2` a broad right. State 0 is
captured: being 0 (bad there) holds every office and abolishes the order; without resistance beings 1 and 2 fall to
−3; resisting, they stay at −1 and the usurper, stopped by force, falls to −2. Under the broad right being 1, where bad
(state 1), invokes it as a pretext against being 2 (−5). Otherwise every being gets −1. -/
def wR (l s b : Fin 3) : ℝ :=
  if s = 0 then (if l = 0 then (if b = 0 then -1 else -3) else (if b = 0 then -2 else -1))
  else if l = 2 ∧ s = 1 ∧ b = 2 then -5 else -1

/-- Every value of model R's table is at most 0. -/
theorem wR_le (l s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; split_ifs <;> norm_num

/-- **`LastResort` and the broad-right reading of premise H are consistent** (G3): the confined right is justified;
the law without a right, and the broad right, are not. -/
theorem resistance_model :
    LastResort (mk3 (Fin 3) wR wR_le) 0 1 (fun s => s = 0) (fun s => s) (fun s => s + 1) ∧
      Contract.Harms (mk3 (Fin 3) wR wR_le) 1 2 2 1 ∧ (mk3 (Fin 3) wR wR_le).Justified 1 ∧
      ¬ (mk3 (Fin 3) wR wR_le).Justified 0 ∧ ¬ (mk3 (Fin 3) wR wR_le).Justified 2 := by
  have hL : LastResort (mk3 (Fin 3) wR wR_le) 0 1 (fun s => s = 0) (fun s => s) (fun s => s + 1) := by
    refine ⟨fun s => ?_, fun s => rfl, fun s hs => ?_, fun s hs b h1 h2 => ?_, fun s b hs => ?_, ⟨0, rfl, Or.inl ?_⟩⟩
    · fin_cases s <;> decide
    · subst hs
      norm_num [wR]
    · subst hs
      rw [welfare_mk3, welfare_mk3]
      fin_cases b <;> simp_all [wR]
    · rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> fin_cases b <;> simp_all [wR]
    · norm_num [wR]
  have hH : Contract.Harms (mk3 (Fin 3) wR wR_le) 1 2 2 1 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wR]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wR]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wR]
  have s10 := (resistance_superior hL (Set.mem_univ _)).1
  have s12 := hH.superior trivial
  refine ⟨hL, hH, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, (resistance_superior hL (Set.mem_univ _)).2,
    hH.not_justified trivial (Set.mem_univ _)⟩
  fin_cases l'
  · exact Contract.superior_asymm s10 hs
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm s12 hs

/-- **Model R'.** As model R, but the right is not reviewed afterwards: `false` no right; `true` an unreviewed right,
which saves beings 1 and 2 under capture (state 0) and is invoked as a pretext by being 1 against being 2 in state 1
(−5). -/
def wR' (l : Bool) (s b : Fin 3) : ℝ := if l = true then wR 2 s b else wR 0 s b

/-- Every value of model R''s table is at most 0. -/
theorem wR'_le (l : Bool) (s b : Fin 3) : wR' l s b ≤ 0 := by
  unfold wR'; split_ifs <;> exact wR_le _ _ _

/-- **Review is needed.** Without later review deterring pretexts, the right is not derived: the law without it is
justified (the utilitarian strictly prefers it). -/
theorem review_needed : (mk3 Bool wR' wR'_le).Justified false := by
  refine justified_bool (φ := id) chooser_id ?_
  norm_num [Fin.sum_univ_three, wR', wR]

end Models

/-! ## Names moved to the core (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Draft := International.SureLoss
@[deprecated (since := "2026-12-11")] alias Draft.expect_le := International.SureLoss.expect_le
@[deprecated (since := "2026-12-11")] alias Draft.prefers := International.SureLoss.prefers
@[deprecated (since := "2026-12-11")] alias Draft.superior := International.SureLoss.superior

end Lex.Defence
