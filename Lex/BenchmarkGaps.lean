/-
Lex.BenchmarkGaps: questions that a comparison with national law found the derivations had never asked. Imports
`Lex.Torts`, `Lex.Courts` (with `Lex.Majority`),
`Lex.Insolvency` (with `Lex.Corporations`), `Lex.Worlds`.

A comparison of the Codex with US, German and French law found five questions where the national law uses a rule
that the models had never compared with the Codex's. Each section settles one.
Every chooser means every increasing concave `φ` (Rawls and Harsanyi at once); a result for fewer says so.

**1. Apportionment by fault (Article V57; BGB § 254, French case law, loi 85-677 art. 3).** Clean model (bilateral
care, `Torts.Nash`, `Torts.Efficient2`): strict liability with an apportioning defence of share `θ` (`apInjurer`,
`apVictim`; `θ = 1` is V57, `apInjurer_one`). The efficient pair is an equilibrium exactly when the victim's share of
the expected harm covers its saving from less care (`ap_nash_iff`); a larger share never loses it (`ap_nash_mono`);
V57 always keeps it (`ap_one_nash`); every share below one loses it in some world (`ap_fails`); the traffic-victim
regime loses the victim's care wherever inexcusable fault is cheaper than due care (`inexcusable_not_nash`);
apportionment under NEGLIGENCE keeps the efficient pair for every share (`compNeg_nash`: the German fault rule is as
good at care as V13/V14). The injurer's incentives are the same under all these rules (it bears the harm whenever the
victim meets the standard). Veil: where victims' care responds (premise RV: `Torts.Reciprocal` for the rule,
`Torts.Insured` at the efficient pair), a rule that loses the efficient pair is rejected in favour of V57
(`inefficientRule_not_justified`; every chooser weakly, the utilitarian strictly); where the share keeps it, the rules
give the same welfare and tie (`samePath_tie`); where the victims who fall short cannot respond and cannot pay
(premise IV: the rule changes no care, only who bears the loss), full recovery is superior (`fullRecovery_superior`;
every chooser weakly, a cautious chooser strictly). With both kinds of victim the CHOOSERS SPLIT: the utilitarian
prefers V57, the cautious chooser full recovery, both are justified (`ApModels.split_justified`). RV is needed for V57
(`ApModels.inadvertent_only`), IV for full recovery (`ApModels.responsive_only`); both consistent with G3 (the
models, `ApModels.g3`). Verdict: V57 is superior to apportionment and to the traffic-victim regime only where the
victims' care responds and apportionment's share falls short; elsewhere it ties (apportionment that keeps the pair)
or loses (victims who cannot respond); in mixed populations it is a DEFAULT.

**2. Ties on an even bench (Article K11; BVerfGG § 15(4)).** In Condorcet's model (`Majority.tail`), an even bench of
`2m + 2` whose tie keeps the status quo decides keep cases rightly with `evenKeep` and change cases with `evenChange`;
their mean is the odd bench of `2m + 1` (`even_avg`), their gap the tie chance (`even_gap`, `tieChance_pos`): the
rule errs toward the status quo by exactly the tie chance (`even_bias`). Its expected loss less the odd bench's is
`tieChance/2 · (a − b)`, `a` the weight of change cases, `b` of keep cases (`even_loss_sub`): it errs less exactly
when wrongly changing weighs more (`even_lt_iff`), and is worth its extra judge exactly when `κ < tieChance/2 · (b − a)`
(`even_worth_iff`). Veil (`Courts.Reform`): the harm prevented is `tieChance/2` times the keep side's stake less the
change side's (`evenSQ_gain`); below the judge's cost the even bench is not superior (`evenSQ_not_superior`); with a
favoured status quo and progressive funding the cautious chooser prefers it, so the odd bench is not superior
(`odd_not_superior`), and the utilitarian prefers it exactly when worth its cost (`evenSQ_util`). Verdict: K11(1)'s
exclusion holds where errors either way weigh alike (its premise); where the status quo deserves favour, the even
bench with a status-quo tie is in the justified range, as K11(2)'s larger benches are: a DEFAULT, and section 4 shows
the general form (a quota on any bench).

**3. Unanimity (Articles K11, K36; FRCrP 31(a), Ramos).** Jurors vote guilty with chance `a` if guilty, `b < a` if
innocent, independently. The likelihood ratio of `k` guilty votes rises with `k` (`lr_strictMono`); the verdict
"convict iff the chance of guilt given the votes exceeds `t`" (`postG`, `post_gt_iff`) is a quota rule (`quota_iff`).
Unanimity IS the verdict at standard `t` exactly for `t` in a band (`unanimity_iff_threshold`); majority for another
band (`majority_iff_threshold`); the bands are disjoint (`unanimity_ne_majority`). The best rule on the votes, for the
losses `c1` (convicting the innocent) and `c2`, is the verdict at `t* = c1/(c1 + c2)` (`bayes_le`, `bayes_lt`,
`bayes_iff_lr`, `tStar_odds`); unanimity is best exactly in its band (`unanimity_best_iff`) and strictly worse outside
it (`unanimity_worse`). Worked case (`jury_example`): jurors right 3/4, a jury of three, prior 1/3 (G3): Blackstone's
10/11 and Due3's 2/3 call for unanimity, 1/2 for majority. So unanimity is not a second guard on top of a threshold:
it is equivalent to a single verdict at a standard of proof, for the standards in its band, and to majority at no
standard. Which is superior depends on the chooser's threshold (Article K36 and Chapter 4, Article R3: each chooser
has its own): the
choosers whose threshold lies in the band get unanimity.

**4. Debts from negligent harm in insolvency (Articles V149, V151; InsO §§ 286, 302).** A discharge ends the debt's
reach at what the estate and the waiting period's income cover. Less reach never buys more care (`reach_more_care`);
below the harm it under-deters (`discharge_underdeters`); a surviving debt whose later income covers the harm
restores efficient care (`exclusion_deters`); where the waiting period already covers the harm discharge changes
nothing (`discharge_harmless`: the premise that the reach falls short is needed). Veil: under reciprocal exposure and
the insurance of Articles V58 to V60 (`Corporations.Reciprocal`, `Corporations.Insured`; consistent in
`Corporations.Models.tort_consistent`), discharging debts from negligent harm is rejected where it under-deters
(`negligentDebt_not_justified`; every chooser weakly, the utilitarian strictly). Discharge's own argument
(`Insolvency.discharge_superior`, `Contract.Cut`) needs the discharge priced into credit, which an involuntary creditor
cannot do; the rule does not reach debts from no agreement (`Insolvency.rule_ignores_nonconsensual`). Worked case:
`negligentDebt_example`. Verdict: such debts are not discharged; the floor (V150) applies to them.

**5. The oral hearing (Article K82(2); ZPO § 495a, ECHR Art. 6(1)).** A `Hearing` moves from written procedure to a
hearing: parties gain state by state, at least their value of being heard `voice ≥ 0` (zero where only error
detection counts), payers pay under progressive funding. Every chooser weakly prefers the hearing exactly when its
worth to the parties is at least its cost (`Hearing.prefers_iff`); worth more, it is superior (`Hearing.superior`);
worth less, not (`Hearing.not_superior`). Premise V (being heard is worth its cost: `burden < voiceWorth`) makes the
hearing always due (`Hearing.always_due`; every chooser weakly, the utilitarian strictly), however little it adds to
accuracy. V is needed (`HearModels.without_voice`: with error detection only and no gain in accuracy, written
procedure is justified and the hearing is not) and consistent with G3 (`HearModels.with_voice`). Verdict: K82(2)
stands as derived where being heard counts only for accuracy; its test should count the value of being heard;
with V, the hearing is due on request (as § 495a ZPO).

**Premises introduced.** RV and IV (section 2, stated with the core's `Torts.Reciprocal`, `Torts.Insured` and the
full-insurance form), each needed and consistent (models above, G3). Premise H (`Hearing`: no right decision made wrong,
progressive funding) and premise V (`Hearing.voiceWorth` above `Hearing.burden`), V needed and consistent. Sections 3
and 4 use the core's error model and `Lex.Corporations`' premises, consistent in their own modules. No rule above the
veil is added.

**Not derivable.** (1) V57 in a mixed population of responsive and inadvertent victims: the choosers split (DEFAULT).
(2) Every chooser's verdict between the even and odd bench where the status quo is favoured: the utilitarian and the
cautious chooser are derived; other choosers weigh the two sides' errors at their own slopes (DEFAULT, within the
range). (3) Which threshold, hence which quota, a chooser's crime calls for is Article K36's and Chapter 4's (R3).
(4) Premise V is a premise about the value of being heard, left to the legislator.

**Choices made.** D1: V57(1) stays the default (the
utilitarian's choice where victims' care responds); apportionment and full recovery for victims who could not respond
are within the justified range; an addition: full recovery from the liable being's insurer where the victim
lacked the capacity to take care. D2: K11(1) becomes a default: an even bench whose tie keeps the status quo is
admissible where wrongly changing weighs more than wrongly keeping. D3: K11 and K36: a trier of fact of `n` convicts
only where at least the quota `k*` its threshold fixes (the least number of guilty votes whose chance of guilt passes
the threshold) find guilt; unanimity where that quota is `n`. D4: V151(1) extended to harm caused by negligence. D5:
K82(2)'s test counts the value of being heard; premise V left to the legislator.
-/

import Lex.Torts
import Lex.Courts
import Lex.Insolvency
import Lex.Worlds

open Finset

namespace Lex.BenchmarkGaps

/-! ## 1. Apportionment by fault (Article V57): the clean model -/

section Apportion

variable {X Y : Type*}

/-- **Strict liability with an apportioning defence**, the injurer's cost. When the victim's care `y` falls short of
the standard `ybar`, the victim bears the share `θ` of the harm and the injurer the rest; otherwise the injurer bears it
all. `θ = 1` is Article V57 (`apInjurer_one`); `0 < θ < 1` is apportionment by fault (BGB § 254 applied to strict
liability, ProdHaftG, StVG); a standard `ybar` below due care with `θ = 1` is the traffic-victim regime of loi 85-677
art. 3 (only inexcusable fault counts). -/
def apInjurer [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h θ : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  c x + if y < ybar then (1 - θ) * (π x y * h) else π x y * h

/-- Strict liability with an apportioning defence, the victim's cost: its care, and the share `θ` of the harm when its
care falls short of the standard. -/
def apVictim [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h θ : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  d y + if y < ybar then θ * (π x y * h) else 0

/-- With the share `θ = 1` the apportioning defence is Article V57's defence of contributory negligence
(`Torts.cnInjurer`): the injurer's cost. -/
theorem apInjurer_one [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) :
    apInjurer c π h 1 ybar = Torts.cnInjurer c π h ybar := by
  funext x y
  simp [apInjurer, Torts.cnInjurer]

/-- With the share `θ = 1` the apportioning defence is Article V57's defence (`Torts.cnVictim`): the victim's cost. -/
theorem apVictim_one [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) :
    apVictim d π h 1 ybar = Torts.cnVictim d π h ybar := by
  funext x y
  simp [apVictim, Torts.cnVictim]

/-- **When apportionment keeps the efficient pair (exact condition).** With the standard at the victim's part `ys` of
an efficient pair `(xs, ys)` and the victim's care costly (`d` monotone), the efficient pair is a Nash equilibrium of
strict liability with an apportioning defence of share `θ` exactly when, for every lesser care `y`, the victim's share
of the expected harm, `θ π(xs, y) h`, covers what it saves by taking `y`, `d ys − d y`. The injurer, who bears the harm
whenever the victim meets the standard, always takes its efficient care. -/
theorem ap_nash_iff [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h θ : ℝ} (hd : Monotone d)
    {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (apInjurer c π h θ ys) (apVictim d π h θ ys) xs ys ↔
      ∀ y, y < ys → d ys ≤ d y + θ * (π xs y * h) := by
  constructor
  · intro hN y hy
    have h1 := hN.2 y
    simp only [apVictim] at h1
    rw [ite_eq_right (lt_irrefl ys), ite_eq_left hy, add_zero] at h1
    exact h1
  · intro hv
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · simp only [apInjurer]
      rw [ite_eq_right (lt_irrefl ys), ite_eq_right (lt_irrefl ys)]
      have h1 := hE x' ys
      unfold Torts.socialCost2 at h1
      linarith
    · simp only [apVictim]
      rw [ite_eq_right (lt_irrefl ys), add_zero]
      by_cases hy : y' < ys
      · rw [ite_eq_left hy]
        exact hv y' hy
      · rw [ite_eq_right hy, add_zero]
        exact hd (not_lt.1 hy)

/-- **A larger victim's share never loses the efficient pair.** If the efficient pair is an equilibrium under the
share `θ`, it is one under every larger share `θ'`. -/
theorem ap_nash_mono [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hd : Monotone d)
    (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) {θ θ' : ℝ}
    (hθ : θ ≤ θ') (hN : Torts.Nash (apInjurer c π h θ ys) (apVictim d π h θ ys) xs ys) :
    Torts.Nash (apInjurer c π h θ' ys) (apVictim d π h θ' ys) xs ys :=
  (ap_nash_iff hd hE).2 fun y hy => by
    have h1 := (ap_nash_iff hd hE).1 hN y hy
    have h2 := mul_le_mul_of_nonneg_right hθ (hπh xs y)
    linarith

/-- **Article V57 always keeps the efficient pair** (`θ = 1`): the victim at fault bears the whole harm, which by
efficiency covers whatever it saves by taking less care. -/
theorem ap_one_nash [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hd : Monotone d)
    (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (apInjurer c π h 1 ys) (apVictim d π h 1 ys) xs ys :=
  (ap_nash_iff hd hE).2 fun y _ => by
    have h1 := hE xs y
    unfold Torts.socialCost2 at h1
    linarith [hπh xs ys]

/-- **Every apportioning share below one loses the efficient pair in some world.** For each share `0 ≤ θ < 1` there
is a bilateral-care problem (a victim who can take care at cost 1, which removes a harm of `2/(1 + θ) > 1`) in which
taking care is efficient and Article V57 keeps the efficient pair as an equilibrium, while apportionment with share
`θ` does not: the victim's share of the harm, `2θ/(1 + θ) < 1`, is less than its saving. -/
theorem ap_fails {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ (d : Bool → ℝ) (π : Unit → Bool → ℝ) (h : ℝ), Monotone d ∧
      Torts.Efficient2 (fun _ : Unit => (0 : ℝ)) d π h () true ∧
      ¬ Torts.Nash (apInjurer (fun _ : Unit => (0 : ℝ)) π h θ true) (apVictim d π h θ true) () true ∧
      Torts.Nash (apInjurer (fun _ : Unit => (0 : ℝ)) π h 1 true) (apVictim d π h 1 true) () true := by
  set d : Bool → ℝ := fun b => if b then 1 else 0 with hd
  set π : Unit → Bool → ℝ := fun _ b => if b then 0 else 1 with hπ
  have hh : 1 < 2 / (1 + θ) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hmono : Monotone d := by
    intro a b hab
    cases a <;> cases b
    · exact le_rfl
    · simp [hd]
    · exact absurd hab (by decide)
    · exact le_rfl
  have hE : Torts.Efficient2 (fun _ : Unit => (0 : ℝ)) d π (2 / (1 + θ)) () true := by
    intro a' b'
    cases b' <;> simp [Torts.socialCost2, hd, hπ]
    linarith
  refine ⟨d, π, 2 / (1 + θ), hmono, hE, fun hN => ?_, ap_one_nash hmono (fun x y => ?_) hE⟩
  · have h2 := hN.2 false
    simp [apVictim, hd, hπ] at h2
    have h3 : θ * (2 / (1 + θ)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by linarith)]
      linarith
    linarith
  · cases y <;> simp [hπ]
    linarith

/-- **The traffic-victim regime loses the victim's care.** If only fault below an "inexcusable" level `y0` defeats
recovery (loi 85-677 art. 3), and that level costs less than due care `ys` (`d y0 < d ys`), no pair in which the victim
takes due care is an equilibrium: the victim saves by dropping to `y0` and still recovers in full. -/
theorem inexcusable_not_nash [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {y0 ys : Y}
    (hy : y0 ≤ ys) (hlow : d y0 < d ys) (x : X) :
    ¬ Torts.Nash (apInjurer c π h 1 y0) (apVictim d π h 1 y0) x ys := by
  intro hN
  have h1 := hN.2 y0
  simp only [apVictim] at h1
  rw [ite_eq_right (not_lt.2 hy), ite_eq_right (lt_irrefl y0)] at h1
  linarith

/-- **Apportionment under negligence**, the injurer's cost (BGB § 254 with § 823; comparative negligence). The injurer
bears nothing when its care `x` meets its standard `xbar`; below it, the whole harm if the victim met its standard, and
the share `σ` if the victim fell short too. -/
def cnegInjurer [LinearOrder X] [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h σ : ℝ) (xbar : X) (ybar : Y)
    (x : X) (y : Y) : ℝ :=
  c x + if x < xbar then (if y < ybar then σ * (π x y * h) else π x y * h) else 0

/-- Apportionment under negligence, the victim's cost: the rest of the harm. -/
def cnegVictim [LinearOrder X] [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h σ : ℝ) (xbar : X) (ybar : Y)
    (x : X) (y : Y) : ℝ :=
  d y + if x < xbar then (if y < ybar then (1 - σ) * (π x y * h) else 0) else π x y * h

/-- **Apportionment under negligence keeps the efficient pair, whatever the shares.** With both standards at an
efficient pair `(xs, ys)`, costly care for the injurer and expected harm never negative, `(xs, ys)` is a Nash
equilibrium for every share `σ`: the shares apply only off the equilibrium path, where both fall short. (The German
rule of fault-based liability with § 254 is, in this model, as good at care as Articles V55 and V57.) -/
theorem compNeg_nash [LinearOrder X] [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h σ : ℝ}
    (hc : Monotone c) (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (cnegInjurer c π h σ xs ys) (cnegVictim d π h σ xs ys) xs ys := by
  refine ⟨fun x' => ?_, fun y' => ?_⟩
  · simp only [cnegInjurer]
    rw [ite_eq_right (lt_irrefl xs), add_zero]
    by_cases hx : x' < xs
    · rw [ite_eq_left hx, ite_eq_right (lt_irrefl ys)]
      have h1 := hE x' ys
      unfold Torts.socialCost2 at h1
      linarith [hπh xs ys]
    · rw [ite_eq_right hx, add_zero]
      exact hc (not_lt.1 hx)
  · simp only [cnegVictim]
    rw [ite_eq_right (lt_irrefl xs), ite_eq_right (lt_irrefl xs)]
    have h1 := hE xs y'
    unfold Torts.socialCost2 at h1
    linarith

end Apportion

/-! ## 2. Apportionment by fault: the veil -/

section ApportionVeil

variable {W : World} {C : Contract W}

/-- **A rule that loses the efficient pair is rejected (every chooser weakly, the utilitarian strictly).** Under
premise R (reciprocal risk: `Torts.Reciprocal`) for the rule `lA`, whose equilibrium care in each state is
`(x s, y s)`, and insured liability (`Torts.Insured`) at an efficient pair for the rule `lV`: if `lA`'s equilibrium is
inefficient in some state, `lV` is superior and `lA` is not justified. Read with `ap_nash_iff` and `ap_fails`:
apportionment whose share does not cover the victim's saving, and the traffic-victim regime where the victim's care
responds (`inexcusable_not_nash`), are rejected in favour of Article V57 (`ap_one_nash`). -/
theorem inefficientRule_not_justified {X Y : Type*} {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ}
    {G : Finset W.Being} {base : W.Being → ℝ} {lA lV : C.Law} {x : C.State → X} {y : C.State → Y}
    (hR : Torts.Reciprocal C G lA base fun s => Torts.socialCost2 c d π h (x s) (y s)) {s0 : C.State}
    (hne : ¬ Torts.Efficient2 c d π h (x s0) (y s0)) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys)
    (hI : Torts.Insured C G lV base (Torts.socialCost2 c d π h xs ys))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b = C.welfare lA s b) (hG : G.Nonempty) (hlV : lV ∈ C.feasible) :
    C.Superior lV lA ∧ ¬ C.Justified lA := by
  have hlt : Torts.socialCost2 c d π h xs ys < Torts.socialCost2 c d π h (x s0) (y s0) := by
    obtain ⟨x', hx'⟩ := not_forall.1 hne
    obtain ⟨y', hy'⟩ := not_forall.1 hx'
    exact lt_of_le_of_lt (hE x' y') (not_le.1 hy')
  obtain ⟨b0, hb0⟩ := hG
  have hsup := Torts.reciprocal_superior hR hI (fun s => hE (x s) (y s)) hout hb0 hlt
  exact ⟨hsup, Contract.not_justified_of_superior hlV hsup⟩

/-- **Where apportionment keeps the efficient pair, it ties with Article V57.** If the two rules give every being the
same welfare in every state (as they do where the share covers the victim's saving, `ap_nash_iff`, and nobody falls
short of the standard on the equilibrium path), neither is superior to the other: both may be justified, and the
choice between them is not the veil's. -/
theorem samePath_tie {lA lV : C.Law} (h : ∀ s b, C.welfare lA s b = C.welfare lV s b) :
    ¬ C.Superior lA lV ∧ ¬ C.Superior lV lA :=
  ⟨Contract.not_superior_of_le fun s b => (h s b).le, Contract.not_superior_of_le fun s b => (h s b).ge⟩

/-- **Where victims fall short whatever the rule, full recovery is superior (every chooser weakly, a cautious chooser
strictly).** If the victims who fall short of due care cannot respond to the rule (inadvertence, incapacity: the rule
changes no one's care), the rules differ only in who bears the loss. A law `lF` that spreads it, giving each being its
mean under `lV` in every state (full recovery from the liable being, whose insurance spreads it), is superior to `lV`
wherever `lV` leaves some being below its mean (`Torts.full_insurance_superior`); then `lV` is not justified. The same
holds of apportionment, which leaves the victim its share. -/
theorem fullRecovery_superior {lV lF : C.Law}
    (h : ∀ s b, C.welfare lF s b = (∑ t ∈ C.states, C.prob t * C.welfare lV t b) / Contract.mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare lV s0 b0 < C.welfare lF s0 b0) (hf : lF ∈ C.feasible) :
    C.Superior lF lV ∧ ¬ C.Justified lV :=
  ⟨Torts.full_insurance_superior h h0, Contract.not_justified_of_superior hf (Torts.full_insurance_superior h h0)⟩

end ApportionVeil

/-! ### Models: three individuals, one bad actor per state (G3), two laws: `true` is Article V57, `false` full
recovery (the traffic-victim regime, or apportionment's limit) -/

namespace ApModels

open Worlds Tab3

/-- **Both kinds of victim (premises RV and IV together).** In state `s` the individual `s` is the victim whose care
fell short by inadvertence; its harm is 3. Under Article V57 it bears it, and the others bear 1/2 each (their care and
the accidents left); under full recovery the loss is spread through the liable being's insurance, 3/2 each, more in
sum because the victims whose care responds take less of it. -/
noncomputable def wS (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = s then -3 else -1 / 2) else -3 / 2

/-- The table is a welfare table: no value above zero. -/
theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; split_ifs <;> norm_num

/-- **The choosers split: both laws are justified (a DEFAULT).** In the model with both kinds of victim, the
utilitarian strictly prefers Article V57 (total −12 against −13.5) and the cautious chooser `min (·, −3/2)` strictly
prefers full recovery: neither is superior, and each is justified. G3 holds (`badMinority_mk3`). -/
theorem split_justified : (mk3 Bool wS wS_nonpos).Justified true ∧ (mk3 Bool wS wS_nonpos).Justified false := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-3 / 2)) ?_⟩
  · simp [wS, Fin.sum_univ_three]
    norm_num
  · simp [wS, Fin.sum_univ_three]
    norm_num

/-- **Victims whose care responds, none inadvertent (premise RV alone).** Under Article V57 every individual bears 1,
under full recovery 3/2 (the care lost). -/
noncomputable def wR (l : Bool) (_s _b : Fin 3) : ℝ := if l then -1 else -3 / 2

/-- The table is a welfare table: no value above zero. -/
theorem wR_nonpos (l : Bool) (s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; split_ifs <;> norm_num

/-- **Premise IV is needed for full recovery.** Where every victim's care responds and none falls short by
inadvertence, Article V57 is superior to full recovery (better for all): full recovery is not justified, Article V57
is. G3 holds. -/
theorem responsive_only : (mk3 Bool wR wR_nonpos).Justified true ∧ ¬ (mk3 Bool wR wR_nonpos).Justified false := by
  have hsup : (mk3 Bool wR wR_nonpos).Superior true false := by
    refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 0, ?_⟩
    · rw [welfare_mk3, welfare_mk3]; simp [wR]; norm_num
    · rw [welfare_mk3, welfare_mk3]; simp [wR]; norm_num
  exact ⟨justified_bool chooser_id (by simp [wR]; norm_num),
    Contract.not_justified_of_superior (Set.mem_univ _) hsup⟩

/-- **Inadvertent victims, none responsive (premise IV alone).** In state `s` the individual `s` falls short by
inadvertence and suffers 3. Under Article V57 it bears it; under full recovery each bears 1 in every state. -/
noncomputable def wI (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = s then -3 else 0) else -1

/-- The table is a welfare table: no value above zero. -/
theorem wI_nonpos (l : Bool) (s b : Fin 3) : wI l s b ≤ 0 := by
  unfold wI; split_ifs <;> norm_num

/-- **Premise RV is needed for Article V57.** Where the victims who fall short cannot respond to the rule, full recovery
gives every individual its mean for sure and is superior: Article V57 is not justified. G3 holds. -/
theorem inadvertent_only : ¬ (mk3 Bool wI wI_nonpos).Justified true := by
  refine (fullRecovery_superior (C := mk3 Bool wI wI_nonpos) (lV := true) (lF := false) (s0 := (0 : Fin 3))
    (b0 := (0 : Fin 3)) (fun s b => ?_) ?_
    (Set.mem_univ _)).2
  · rw [welfare_mk3, mass_mk3]
    fin_cases b <;> simp [wI]
  · rw [welfare_mk3, welfare_mk3]; simp [wI]

/-- **G3 holds in the three models**: three actors, each bad with chance one third (`Worlds.Tab3.badMinority_mk3`). -/
theorem g3 : BadMinority (mk3 Bool wS wS_nonpos) ∧ BadMinority (mk3 Bool wR wR_nonpos) ∧
    BadMinority (mk3 Bool wI wI_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3, badMinority_mk3⟩

end ApModels

/-! ## 3. Ties on an even bench (Article K11): the status-quo rule -/

section EvenBench

/-- On an even bench of `2m + 2` judges whose tie keeps the status quo (BVerfGG § 15(4)), the chance of deciding
rightly a case that calls for change: at least `m + 2` judges must be right. -/
noncomputable def evenChange (q : ℝ) (m : ℕ) : ℝ := Majority.tail q (2 * m + 2) (m + 2)

/-- On an even bench with the status-quo rule, the chance of deciding rightly a case that calls for keeping the status
quo: `m + 1` right judges suffice, the tie included. -/
noncomputable def evenKeep (q : ℝ) (m : ℕ) : ℝ := Majority.tail q (2 * m + 2) (m + 1)

/-- The chance of a tie on an even bench of `2m + 2`: exactly `m + 1` judges right. -/
noncomputable def tieChance (q : ℝ) (m : ℕ) : ℝ := Majority.point q (2 * m + 2) (m + 1)

/-- **On average over the two kinds of case, the even bench with the status-quo rule is the odd bench one smaller**
(`Courts.even_bench_eq_odd_jury`): the mean of its two chances of deciding rightly is `Majority.jury q m`, the chance of
a majority of `2m + 1`. -/
theorem even_avg (q : ℝ) (m : ℕ) : (evenKeep q m + evenChange q m) / 2 = Majority.jury q m := by
  have h := Courts.even_bench_eq_odd_jury q m
  rw [Courts.tail_eq_majority, Courts.tail_eq_majority, Courts.tail_eq_majority] at h
  unfold evenKeep evenChange Majority.jury
  linarith

/-- **The status-quo rule's bias is the tie chance.** The even bench decides a keep case rightly more often than a
change case, by exactly the chance of a tie. -/
theorem even_gap (q : ℝ) (m : ℕ) : evenKeep q m - evenChange q m = tieChance q m := by
  unfold evenKeep evenChange tieChance
  rw [show m + 2 = m + 1 + 1 by ring]
  exact Majority.tail_sub_succ q (2 * m + 2) (m + 1)

/-- A tie has positive chance whenever judges err sometimes but not always. -/
theorem tieChance_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) : 0 < tieChance q m := by
  unfold tieChance Majority.point
  have : 0 < ((2 * m + 2).choose (m + 1) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have : 0 < 1 - q := by linarith
  positivity

/-- **The bias of the status-quo rule.** Its chance of wrongly keeping the status quo in a change case exceeds its
chance of wrongly changing it in a keep case by the tie chance, which is positive for `0 < q < 1`. -/
theorem even_bias {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    (1 - evenChange q m) - (1 - evenKeep q m) = tieChance q m ∧ 0 < tieChance q m :=
  ⟨by linarith [even_gap q m], tieChance_pos h0 h1 m⟩

/-- **The expected loss of the status-quo rule against the odd bench one smaller.** Let `a` be the weight of change
cases (their chance times the loss of wrongly keeping) and `b` that of keep cases (their chance times the loss of
wrongly changing). The even bench's expected loss less the odd bench's is `tieChance/2 · (a − b)`. -/
theorem even_loss_sub (q : ℝ) (m : ℕ) (a b : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) - (a + b) * (1 - Majority.jury q m) =
      tieChance q m / 2 * (a - b) := by
  have h1 := even_avg q m
  have h2 := even_gap q m
  rw [← h1, ← h2]
  ring

/-- **The even bench errs less exactly where the status quo deserves favour.** For `0 < q < 1`, the even bench with
the status-quo rule has a strictly lower expected loss than the odd bench one smaller exactly when wrongly changing
weighs more than wrongly keeping (`a < b`); where they weigh alike (`a = b`, the premise of Article K11) it errs exactly
as the odd bench and only costs a judge more. -/
theorem even_lt_iff {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) (a b : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) < (a + b) * (1 - Majority.jury q m) ↔ a < b := by
  have h := even_loss_sub q m a b
  have hp := tieChance_pos h0 h1 m
  constructor
  · intro hlt
    by_contra hab
    have : 0 ≤ tieChance q m / 2 * (a - b) := mul_nonneg (by linarith) (by linarith [not_lt.1 hab])
    linarith
  · intro hab
    have : tieChance q m / 2 * (a - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- **When the extra judge is worth its cost.** With `κ` the cost of the extra judge, in the units of the losses, the
even bench with the status-quo rule beats the odd bench one smaller exactly when `κ < tieChance/2 · (b − a)`. -/
theorem even_worth_iff (q : ℝ) (m : ℕ) (a b κ : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) + κ < (a + b) * (1 - Majority.jury q m) ↔
      κ < tieChance q m / 2 * (b - a) := by
  have h := even_loss_sub q m a b
  constructor <;> intro h' <;> nlinarith

variable {W : World} {C : Contract W}

open Classical in
/-- **The reform from the odd bench to the even bench with the status-quo rule, in the core's terms.** For a court
reform (`Courts.Reform`) from the odd bench `lO` of `2m + 1` to the even bench `lE` of `2m + 2`, in which each party's
chance of a wrong decision is its case weight `case b` times `1 − jury` under `lO`, and times `1 − evenKeep` (a party
whose case calls for keeping the status quo, `keep b`) or `1 − evenChange` (one whose case calls for change) under `lE`:
the harm the reform prevents is `tieChance/2` times the stake of the keep side less that of the change side. -/
theorem evenSQ_gain {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b) :
    R.gain = tieChance q m / 2 *
      ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1) := by
  unfold Courts.Reform.gain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hO b hb, hE b hb, ← even_avg q m]
  have h2 := even_gap q m
  split_ifs
  · rw [← h2]; ring
  · rw [← h2]; ring

open Classical in
/-- **Where the status quo deserves no favour, the even bench is not superior** (whoever pays). If the stake of the
keep side, less that of the change side, times half the tie chance, is below the cost of the extra judge (in
particular where the two sides weigh alike and the judge costs anything), the even bench is not superior to the odd
bench one smaller: the utilitarian rejects it. -/
theorem evenSQ_not_superior {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hlt : tieChance q m / 2 * ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1) <
      R.burden) : ¬ C.Superior lE lO :=
  R.not_superior (by rw [evenSQ_gain R keep hO hE]; exact hlt)

open Classical in
/-- **Where the status quo deserves favour, the odd bench is not superior to the even one (the choosers split).**
Under progressive funding, if the keep side's stake exceeds the change side's, the cautious chooser `min (·, t)` sees
only the harm prevented (`Courts.Reform.value_min_sub`) and strictly prefers the even bench with the status-quo rule;
so the odd bench one smaller is not superior to it. Where moreover the prevented harm exceeds the extra judge's cost,
the utilitarian prefers it as well (`evenSQ_util`). -/
theorem odd_not_superior {lO lE : C.Law} (R : Courts.Reform C lO lE) (hp : R.Progressive) (keep : W.Being → Prop)
    {q : ℝ} {m : ℕ} {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hpos : 0 < tieChance q m / 2 * ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1)) :
    ¬ C.Superior lO lE := by
  rw [← evenSQ_gain R keep hO hE] at hpos
  exact Contract.not_superior_of_lt (chooser_min R.t)
    ((R.eventually_value_min_sub hp).mono fun T hT => by linarith)

open Classical in
/-- **The utilitarian's verdict on the even bench.** Over every long enough horizon the utilitarian strictly prefers
the even bench with the status-quo rule to the odd bench one smaller exactly when half the tie chance times the keep
side's stake less the change side's exceeds the extra judge's cost. -/
theorem evenSQ_util {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hgt : R.burden < tieChance q m / 2 *
      ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1)) :
    ∀ᶠ T in Filter.atTop, C.value T id lO < C.value T id lE := by
  rw [← evenSQ_gain R keep hO hE] at hgt
  exact R.eventually_value_id_sub.mono fun T hT => by linarith

end EvenBench

/-! ## 4. Unanimity (Articles K11 and K36): vote rules as thresholds -/

section Unanimity

/-- **A threshold on a strictly increasing score is a quota.** For a strictly increasing `f` and `1 ≤ j ≤ n`, the rule
"convict on `k` votes of `n` iff `τ < f k`" is the quota rule "iff `j ≤ k`" exactly when `f (j − 1) ≤ τ < f j`. -/
theorem quota_iff {f : ℕ → ℝ} (hf : StrictMono f) {τ : ℝ} {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (∀ k ≤ n, (τ < f k ↔ j ≤ k)) ↔ (f (j - 1) ≤ τ ∧ τ < f j) := by
  constructor
  · intro h
    refine ⟨not_lt.1 fun hlt => ?_, (h j hjn).2 le_rfl⟩
    have := (h (j - 1) (by omega)).1 hlt
    omega
  · rintro ⟨h1, h2⟩ k _
    constructor
    · intro hk'
      by_contra hjk
      have : f k ≤ f (j - 1) := hf.monotone (by omega)
      linarith
    · intro hjk
      exact lt_of_lt_of_le h2 (hf.monotone hjk)

/-- **The likelihood ratio of `k` guilty votes of `n`.** Each juror votes guilty with chance `a` if the accused is
guilty and `b` if innocent, independently (the core's error model of `Lex.Majority`, with the two error rates allowed to
differ). The ratio of the chances of the vote count under guilt and under innocence is `(a/b)^k ((1−a)/(1−b))^(n−k)`
(the binomial coefficient cancels). -/
noncomputable def lr (a b : ℝ) (n k : ℕ) : ℝ := (a / b) ^ k * ((1 - a) / (1 - b)) ^ (n - k)

/-- The likelihood ratio is positive. -/
theorem lr_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) (n k : ℕ) : 0 < lr a b n k := by
  have : 0 < (1 - a) / (1 - b) := div_pos (by linarith) (by linarith)
  have : 0 < a / b := div_pos (by linarith) hb
  unfold lr
  positivity

/-- **More guilty votes are stronger evidence**: for `0 < b < a < 1` the likelihood ratio strictly increases with the
number of guilty votes. -/
theorem lr_strictMono {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) (n : ℕ) : StrictMono (lr a b n) := by
  have hr : 1 < a / b := (one_lt_div hb).2 hba
  have hs0 : 0 < (1 - a) / (1 - b) := div_pos (by linarith) (by linarith)
  have hs1 : (1 - a) / (1 - b) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold lr
  rcases lt_or_ge k n with hk | hk
  · obtain ⟨e, he⟩ : ∃ e, n - k = e + 1 := ⟨n - k - 1, by omega⟩
    have he' : n - (k + 1) = e := by omega
    rw [he, he', pow_succ, pow_succ]
    have hpos : 0 < (a / b) ^ k * ((1 - a) / (1 - b)) ^ e := by positivity
    have := mul_pos hpos (by linarith : 0 < a / b - (1 - a) / (1 - b))
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega : n ≤ k + 1), pow_zero, mul_one, mul_one,
      pow_succ]
    have : 0 < (a / b) ^ k := by positivity
    nlinarith

/-- **The chance of guilt given `k` guilty votes of `n`**, for a prior chance `p` of guilt (Bayes; the binomial
coefficient cancels). -/
noncomputable def postG (p a b : ℝ) (n k : ℕ) : ℝ :=
  p * (a ^ k * (1 - a) ^ (n - k)) / (p * (a ^ k * (1 - a) ^ (n - k)) + (1 - p) * (b ^ k * (1 - b) ^ (n - k)))

/-- The chance of the vote count under guilt is the likelihood ratio times its chance under innocence. -/
theorem like_eq {a b : ℝ} (hb : b ≠ 0) (hb1 : 1 - b ≠ 0) (n k : ℕ) :
    a ^ k * (1 - a) ^ (n - k) = lr a b n k * (b ^ k * (1 - b) ^ (n - k)) := by
  unfold lr
  rw [div_pow, div_pow]
  field_simp

/-- **The verdict at standard `t` on the votes is a threshold on the likelihood ratio.** For `0 < p < 1`,
`0 < b < a < 1` and `0 < t < 1`: the chance of guilt given `k` guilty votes exceeds `t` exactly when the likelihood
ratio exceeds the odds `t/(1−t)` divided by the prior odds `p/(1−p)`. -/
theorem post_gt_iff {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (_ht0 : 0 < t) (ht1 : t < 1) (n k : ℕ) :
    t < postG p a b n k ↔ t * (1 - p) / ((1 - t) * p) < lr a b n k := by
  unfold postG
  rw [like_eq hb.ne' (by linarith) n k]
  have hB : 0 < b ^ k * (1 - b) ^ (n - k) := by
    have : 0 < 1 - b := by linarith
    positivity
  have hL := lr_pos hb hba ha n k
  set B := b ^ k * (1 - b) ^ (n - k)
  set L := lr a b n k
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by nlinarith)]
  constructor
  · intro h
    have : t * (1 - p) * B < L * ((1 - t) * p) * B := by nlinarith
    exact lt_of_mul_lt_mul_right this hB.le
  · intro h
    have := mul_lt_mul_of_pos_right h hB
    nlinarith

/-- **Unanimity is a single verdict at a standard of proof, for a band of standards.** On a jury of `n ≥ 1`, the
verdict "convict iff the chance of guilt given the votes exceeds `t`" is unanimity ("iff all `n` vote guilty") exactly
when the odds threshold `t(1−p)/((1−t)p)` lies in `[lr(n−1), lr(n))`. So in the core's error model unanimity is not a
second guard on top of a standard: it IS the standard, for the standards in that band, and for no other. -/
theorem unanimity_iff_threshold {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, (t < postG p a b n k ↔ k = n)) ↔
      (lr a b n (n - 1) ≤ t * (1 - p) / ((1 - t) * p) ∧ t * (1 - p) / ((1 - t) * p) < lr a b n n) := by
  rw [← quota_iff (lr_strictMono hb hba ha n) hn le_rfl]
  refine forall₂_congr fun k hk => ?_
  rw [post_gt_iff hp0 hp1 hb hba ha ht0 ht1]
  have : k = n ↔ n ≤ k := by omega
  rw [this]

/-- **Majority is a single verdict at a standard of proof, for another band.** On a jury of `2m + 1`, the verdict at
standard `t` is majority ("iff at least `m + 1` vote guilty") exactly when the odds threshold lies in
`[lr(m), lr(m+1))`. -/
theorem majority_iff_threshold {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (m : ℕ) :
    (∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ m + 1 ≤ k)) ↔
      (lr a b (2 * m + 1) m ≤ t * (1 - p) / ((1 - t) * p) ∧
        t * (1 - p) / ((1 - t) * p) < lr a b (2 * m + 1) (m + 1)) := by
  have h := quota_iff (lr_strictMono hb hba ha (2 * m + 1)) (τ := t * (1 - p) / ((1 - t) * p))
    (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← h]
  refine forall₂_congr fun k _ => ?_
  rw [post_gt_iff hp0 hp1 hb hba ha ht0 ht1]

/-- **Unanimity and majority are never the same verdict** on a jury of three or more (`m ≥ 1`): their bands of
standards are disjoint, so no standard of proof makes both the verdict at that standard. -/
theorem unanimity_ne_majority {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ k = 2 * m + 1)) ∧
      ∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ m + 1 ≤ k)) := by
  rintro ⟨hU, hM⟩
  have h1 := ((unanimity_iff_threshold hp0 hp1 hb hba ha ht0 ht1 (by omega : 1 ≤ 2 * m + 1)).1 hU).1
  have h2 := ((majority_iff_threshold hp0 hp1 hb hba ha ht0 ht1 m).1 hM).2
  have h3 : lr a b (2 * m + 1) (m + 1) ≤ lr a b (2 * m + 1) (2 * m + 1 - 1) :=
    (lr_strictMono hb hba ha _).monotone (by omega)
  linarith

/-- **The expected loss of a vote rule.** On `k` guilty votes of `n` the rule `D` convicts (`D k`) or acquits; `i k`
is the weight of a wrongful conviction on `k` votes (the chance of innocence and of `k` votes, times its loss), `g k`
that of a wrongful acquittal. -/
noncomputable def voteLoss (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] : ℝ :=
  ∑ k ∈ range (n + 1), if D k then i k else g k

open Classical in
/-- **The best vote rule convicts exactly where conviction weighs less** (Bayes). No rule on the vote count has a lower
expected loss than "convict on `k` votes iff `i k < g k`". -/
theorem bayes_le (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] :
    voteLoss g i n (fun k => i k < g k) ≤ voteLoss g i n D := by
  unfold voteLoss
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> linarith

open Classical in
/-- **Any other rule is strictly worse wherever it differs on a count that matters.** If a rule `D` decides some count
`k0 ≤ n` otherwise than the best rule, and the two errors weigh differently there (`g k0 ≠ i k0`), its expected loss
is strictly higher. -/
theorem bayes_lt (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] {k0 : ℕ} (hk0 : k0 ≤ n)
    (hdiff : ¬ (D k0 ↔ i k0 < g k0)) (hne : g k0 ≠ i k0) :
    voteLoss g i n (fun k => i k < g k) < voteLoss g i n D := by
  unfold voteLoss
  refine Finset.sum_lt_sum (fun k _ => by split_ifs <;> linarith)
    ⟨k0, Finset.mem_range.2 (by omega), ?_⟩
  by_cases hD : D k0 <;> by_cases hb : i k0 < g k0
  · exact absurd ⟨fun _ => hb, fun _ => hD⟩ hdiff
  · rw [ite_eq_right hb, ite_eq_left hD]
    exact lt_of_le_of_ne (not_lt.1 hb) hne
  · rw [ite_eq_left hb, ite_eq_right hD]
    exact hb
  · exact absurd ⟨fun h => absurd h hD, fun h => absurd h hb⟩ hdiff

/-- The weight of a wrongful acquittal on `k` guilty votes: the prior chance of guilt `p`, the chance of the count
under guilt, and the loss `c2` of acquitting the guilty. -/
noncomputable def gW (p a c2 : ℝ) (n k : ℕ) : ℝ := p * c2 * ((n.choose k : ℝ) * (a ^ k * (1 - a) ^ (n - k)))

/-- The weight of a wrongful conviction on `k` guilty votes: the prior chance of innocence `1 − p`, the chance of the
count under innocence, and the loss `c1` of convicting the innocent. -/
noncomputable def iW (p b c1 : ℝ) (n k : ℕ) : ℝ := (1 - p) * c1 * ((n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k)))

/-- **The best vote rule is the threshold verdict**: on every count `k ≤ n`, conviction weighs less than acquittal
exactly when the likelihood ratio exceeds `c1(1−p)/(c2 p)`, the odds threshold of the standard `t* = c1/(c1 + c2)`
(`tStar_odds`). -/
theorem bayes_iff_lr {p a b c1 c2 : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (_hc1 : 0 < c1) (hc2 : 0 < c2) {n k : ℕ} (hk : k ≤ n) :
    (iW p b c1 n k < gW p a c2 n k ↔ c1 * (1 - p) / (c2 * p) < lr a b n k) ∧
      (gW p a c2 n k < iW p b c1 n k ↔ lr a b n k < c1 * (1 - p) / (c2 * p)) := by
  unfold iW gW
  rw [like_eq (a := a) hb.ne' (by linarith) n k]
  have hB : 0 < (n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k)) := by
    have : 0 < 1 - b := by linarith
    have : 0 < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk)
    positivity
  set B := (n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k))
  have e : (n.choose k : ℝ) * (lr a b n k * (b ^ k * (1 - b) ^ (n - k))) = lr a b n k * B := by ring
  rw [e]
  set L := lr a b n k
  have hpc : 0 < c2 * p := mul_pos hc2 hp0
  rw [div_lt_iff₀ hpc, lt_div_iff₀ hpc]
  constructor
  · constructor
    · intro h
      have : c1 * (1 - p) * B < L * (c2 * p) * B := by nlinarith
      exact lt_of_mul_lt_mul_right this hB.le
    · intro h
      have := mul_lt_mul_of_pos_right h hB
      nlinarith
  · constructor
    · intro h
      have : L * (c2 * p) * B < c1 * (1 - p) * B := by nlinarith
      exact lt_of_mul_lt_mul_right this hB.le
    · intro h
      have := mul_lt_mul_of_pos_right h hB
      nlinarith

/-- The odds threshold of the standard `t* = c1/(c1 + c2)` is `c1(1−p)/(c2 p)`: the best vote rule is the verdict at
`t*` on the votes (with `post_gt_iff`). -/
theorem tStar_odds {p c1 c2 : ℝ} (hp0 : 0 < p) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    c1 / (c1 + c2) * (1 - p) / ((1 - c1 / (c1 + c2)) * p) = c1 * (1 - p) / (c2 * p) := by
  have h : c1 + c2 ≠ 0 := by linarith
  have h2 : 1 - c1 / (c1 + c2) = c2 / (c1 + c2) := by field_simp; ring
  rw [h2]
  field_simp

open Classical in
/-- **Unanimity is the best vote rule exactly in its band.** For the losses `c1` (wrongful conviction) and `c2`
(wrongful acquittal), the unanimity rule is the best rule on the vote count (`bayes_le`) on every count exactly when
the odds threshold `c1(1−p)/(c2 p)` lies in `[lr(n−1), lr(n))`. -/
theorem unanimity_best_iff {p a b c1 c2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (hc1 : 0 < c1) (hc2 : 0 < c2) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, (iW p b c1 n k < gW p a c2 n k ↔ k = n)) ↔
      (lr a b n (n - 1) ≤ c1 * (1 - p) / (c2 * p) ∧ c1 * (1 - p) / (c2 * p) < lr a b n n) := by
  rw [← quota_iff (lr_strictMono hb hba ha n) hn le_rfl]
  refine forall₂_congr fun k hk => ?_
  rw [(bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 hk).1]
  have : k = n ↔ n ≤ k := by omega
  rw [this]

open Classical in
/-- **Outside its band, unanimity is strictly worse than the threshold verdict.** If `n − 1` guilty votes already pass
the odds threshold, or `n` do not reach it, the unanimity rule has a strictly higher expected loss than the best rule:
as a "second guard" it either coincides with the standard or costs more errors than the standard alone. -/
theorem unanimity_worse {p a b c1 c2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (hc1 : 0 < c1) (hc2 : 0 < c2) {n : ℕ} (hn : 1 ≤ n)
    (hout : c1 * (1 - p) / (c2 * p) < lr a b n (n - 1) ∨ lr a b n n < c1 * (1 - p) / (c2 * p)) :
    voteLoss (gW p a c2 n) (iW p b c1 n) n (fun k => iW p b c1 n k < gW p a c2 n k) <
      voteLoss (gW p a c2 n) (iW p b c1 n) n (fun k => k = n) := by
  rcases hout with h | h
  · have hlt := (bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 (by omega : n - 1 ≤ n)).1.2 h
    refine bayes_lt _ _ n _ (k0 := n - 1) (by omega) (fun hiff => ?_) (ne_of_gt hlt)
    have := hiff.2 hlt
    omega
  · have hlt := (bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 (le_refl n)).2.2 h
    refine bayes_lt _ _ n _ (k0 := n) le_rfl (fun hiff => ?_) (ne_of_lt hlt)
    exact absurd (hiff.1 rfl) (not_lt.2 hlt.le)

/-- **A worked jury (G3 prior).** Jurors right with chance 3/4 either way (`a = 3/4`, `b = 1/4`), a jury of three,
prior chance of guilt 1/3 (one bad actor in three, as in `ThreeActors.Due3`): the likelihood ratios of two and three
guilty votes are 3 and 27. Blackstone's standard 10/11 (odds threshold 20) and the standard 2/3 of
`ThreeActors.Due3` (odds threshold 4) both lie in unanimity's band `[3, 27)`; the standard 1/2 (odds threshold 2) lies
in majority's band `[1/3, 3)`. -/
theorem jury_example :
    (lr (3 / 4) (1 / 4) 3 2 = 3 ∧ lr (3 / 4) (1 / 4) 3 3 = 27 ∧ lr (3 / 4) (1 / 4) 3 1 = 1 / 3) ∧
    (∀ k ≤ 3, ((10 / 11 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) 3 k ↔ k = 3)) ∧
    (∀ k ≤ 3, ((2 / 3 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) 3 k ↔ k = 3)) ∧
    (∀ k ≤ 2 * 1 + 1, ((1 / 2 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) (2 * 1 + 1) k ↔ 1 + 1 ≤ k)) := by
  have e2 : lr (3 / 4) (1 / 4) 3 2 = 3 := by norm_num [lr]
  have e3 : lr (3 / 4) (1 / 4) 3 3 = 27 := by norm_num [lr]
  have e1 : lr (3 / 4) (1 / 4) 3 1 = 1 / 3 := by norm_num [lr]
  refine ⟨⟨e2, e3, e1⟩, ?_, ?_, ?_⟩
  · refine (unanimity_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 ?_
    rw [show 3 - 1 = 2 from rfl, e2, e3]
    norm_num
  · refine (unanimity_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 ?_
    rw [show 3 - 1 = 2 from rfl, e2, e3]
    norm_num
  · refine (majority_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1).2 ?_
    rw [show 2 * 1 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl, e1, e2]
    norm_num

end Unanimity

/-! ## 5. Debts from negligent harm in insolvency (Articles V149, V151) -/

section NegligentDebt

variable {X : Type*}

/-- **More reach, no less care.** If a negligent injurer's liability reaches `K` under one law and `K' > K` under
another, with `K` below the harm, the care it chooses under the larger reach leaves no greater chance of an accident.
(What a debtor's liability reaches: its assets, and its income above the floor for as long as the debt survives; a
discharge after the waiting period ends the reach there.) -/
theorem reach_more_care {c q : X → ℝ} {h K K' : ℝ} (hK : K < K') (hKh : K < h) {x x' : X}
    (hx : Minimizes (Corporations.cappedCost c q h K) x) (hx' : Minimizes (Corporations.cappedCost c q h K') x') :
    q x' ≤ q x := by
  have h1 := hx x'
  have h2 := hx' x
  unfold Corporations.cappedCost at h1 h2
  rw [min_eq_right hKh.le] at h1
  have hm : K < min h K' := lt_min hKh hK
  by_contra hc
  rw [not_le] at hc
  have := mul_pos (sub_pos.2 hc) (sub_pos.2 hm)
  nlinarith

/-- **Discharge leaves a negligent injurer under-deterred** (`Corporations.judgmentProof_more_risk`). If what the
injurer's estate and its income over the waiting period reach, `R`, is below the harm, the care it chooses leaves at
least the chance of an accident that efficient care leaves. -/
theorem discharge_underdeters {c q : X → ℝ} {h R : ℝ} (hR : R < h) {xD xs : X}
    (hxD : Minimizes (Corporations.cappedCost c q h R) xD) (hs : Corporations.EfficientCare c q h xs) :
    q xs ≤ q xD :=
  Corporations.judgmentProof_more_risk hR hxD hs

/-- **Excluding the debt from discharge restores deterrence where the debtor's later income covers the harm**
(`Corporations.minimumCapital_iff`): if what the surviving debt reaches, `R'`, is at least the harm, the injurer bears
the social cost and chooses exactly the efficient care. -/
theorem exclusion_deters {c q : X → ℝ} {h R' : ℝ} (hR' : h ≤ R') {x : X} :
    Minimizes (Corporations.cappedCost c q h R') x ↔ Corporations.EfficientCare c q h x :=
  Corporations.minimumCapital_iff hR'

/-- **Where the waiting period already covers the harm, discharge changes nothing.** If the estate and the income over
the waiting period reach the harm (`h ≤ R ≤ R'`), the injurer's cost is the same whether the debt is discharged or not:
the exclusion buys no deterrence, and the debt is paid in full during the period either way. -/
theorem discharge_harmless {c q : X → ℝ} {h R R' : ℝ} (hR : h ≤ R) (hRR : R ≤ R') :
    Corporations.cappedCost c q h R = Corporations.cappedCost c q h R' := by
  funext x
  simp only [Corporations.cappedCost, min_eq_left hR, min_eq_left (hR.trans hRR)]

variable {W : World} {C : Contract W}

/-- **The veil keeps debts from negligent harm out of the discharge where it would under-deter (every chooser weakly,
the utilitarian strictly)** (`Corporations.tortShield_not_justified`, read for discharge). Under the law `lD` that
discharges them, the injurer chooses the care `xD` that minimizes what its reach `R < h` makes it bear
(`discharge_underdeters`); every being of `G` bears the social cost of `xD` on average (premise R, reciprocal exposure:
behind the veil one may be the injurer or its victim, `Corporations.Reciprocal`). Under the law `lX` that excludes them
(with the insurance of Articles V58 to V60 as the first line), the injurer chooses efficient care (`exclusion_deters`)
and every being of `G` bears its social cost for sure (`Corporations.Insured`). If `xD` is not efficient, `lX` is
superior and `lD` is not justified. -/
theorem negligentDebt_not_justified {c q : X → ℝ} {h : ℝ} {xD xs : X} {G : Finset W.Being} {lD lX : C.Law}
    {base : W.Being → ℝ} (hs : Corporations.EfficientCare c q h xs)
    (hne : ¬ Corporations.EfficientCare c q h xD)
    (hR : Corporations.Reciprocal C G lD base (Corporations.socialCost c q h xD))
    (hI : Corporations.Insured C G lX base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b = C.welfare lD s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lX ∈ C.feasible) : C.Superior lX lD ∧ ¬ C.Justified lD :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

/-- **A worked case: the premise holds and bites.** Care costs 1 and removes an accident of chance 1/2 and harm 4. A
debtor whose estate and waiting-period income reach only 1 takes no care (its capped cost 1/2 against 1), which is
inefficient (social cost 2 against 1); if the debt survives and its later income reaches 4, it takes care. -/
theorem negligentDebt_example :
    Minimizes (Corporations.cappedCost (fun b : Bool => if b then (1 : ℝ) else 0)
        (fun b => if b then 0 else 1 / 2) 4 1) false ∧
      ¬ Corporations.EfficientCare (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => if b then 0 else 1 / 2) 4
        false ∧
      Corporations.EfficientCare (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => if b then 0 else 1 / 2) 4
        true ∧
      Minimizes (Corporations.cappedCost (fun b : Bool => if b then (1 : ℝ) else 0)
        (fun b => if b then 0 else 1 / 2) 4 4) true := by
  refine ⟨fun y => ?_, fun hE => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [Corporations.cappedCost]
  · have := hE true
    norm_num [Corporations.socialCost] at this
  · cases y <;> norm_num [Corporations.socialCost]
  · cases y <;> norm_num [Corporations.cappedCost]

end NegligentDebt

/-! ## 6. The oral hearing (Article K82(2)): the value of being heard -/

section Hearing

variable {W : World} {C : Contract W}

/-- **The move from written procedure `l` to an oral hearing `l'`.** The parties are no worse off in any state, and
each gains at least `voice b ≥ 0`, the worth to it of being heard in person whatever the outcome (premise H: the
hearing never makes a right decision wrong, and being heard has a value of its own, zero where only error detection
counts); no party ends above the level `t`. The payers bear the hearing's cost and stay at or above `t` (progressive
funding, as in `Courts.Reform`). No other being is affected. -/
structure Hearing (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  voice : W.Being → ℝ
  voice_nonneg : ∀ b ∈ parties, 0 ≤ voice b
  party_ge : ∀ s, ∀ b ∈ parties, C.welfare l s b + voice b ≤ C.welfare l' s b
  party_le : ∀ s, ∀ b ∈ parties, C.welfare l' s b ≤ t
  cost : C.State → W.Being → ℝ
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  payer : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - cost s j
  progressive : ∀ s, ∀ j ∈ payers, t ≤ C.welfare l' s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace Hearing

variable {l l' : C.Law} (H : Hearing C l l')

/-- What the hearing is worth to the parties behind the veil: their gain in expected welfare (fewer wrong decisions,
and the value of being heard), weighted by the chance of being each party. -/
noncomputable def worth : ℝ := ∑ b ∈ H.parties, C.chance b * (C.expect id l' b - C.expect id l b)

/-- What being heard is worth to the parties behind the veil, apart from accuracy. -/
noncomputable def voiceWorth : ℝ := ∑ b ∈ H.parties, C.chance b * (Contract.mass C * H.voice b)

/-- The hearing's expected cost behind the veil. -/
noncomputable def burden : ℝ := ∑ j ∈ H.payers, C.chance j * ∑ s ∈ C.states, C.prob s * H.cost s j

/-- **The hearing separates every being by the level `t`** (`Courts.Separated`): parties gain and stay at or below
it, payers pay and stay at or above it, the rest are untouched. -/
theorem separated (b : W.Being) : Courts.Separated C H.t l l' b := by
  by_cases hb : b ∈ H.parties
  · exact Or.inr (Or.inl fun s => ⟨by linarith [H.party_ge s b hb, H.voice_nonneg b hb], H.party_le s b hb⟩)
  · by_cases hj : b ∈ H.payers
    · exact Or.inr (Or.inr (Or.inl fun s => ⟨H.progressive s b hj, by
        rw [H.payer s b hj]; linarith [H.cost_nonneg s b]⟩))
    · exact Or.inl fun s => H.other s b hb hj

/-- The value of being heard is part of the parties' gain: the worth is at least the voice worth. -/
theorem voiceWorth_le : H.voiceWorth ≤ H.worth := by
  unfold voiceWorth worth
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect Contract.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  have := H.party_ge s b hb
  simp only [id]
  nlinarith [C.prob_pos s]

/-- **The utilitarian value of the hearing** is its worth to the parties less its cost, over every horizon that
reaches them all. -/
theorem value_id_sub {T : ℕ} (hP : H.parties ⊆ W.upto T) (hQ : H.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = H.worth - H.burden := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    Courts.sum_split H.disjoint hP hQ _ fun b hb hj => by
      rw [show C.expect id l' b = C.expect id l b from by
        unfold Contract.expect; exact Finset.sum_congr rfl fun s _ => by rw [H.other s b hb hj], sub_self]]
  have e1 : ∑ b ∈ H.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = H.worth := by
    unfold worth
    exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ j ∈ H.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -H.burden := by
    unfold burden
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold Contract.expect
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [H.payer s j hj]
    simp only [id]
    ring
  rw [e1, e2]
  ring

/-- Over every long enough horizon the utilitarian value of the hearing is its worth less its cost. -/
theorem eventually_value_id_sub :
    ∀ᶠ T in Filter.atTop, C.value T id l' - C.value T id l = H.worth - H.burden :=
  (Courts.eventually_subset₂ H.parties H.payers).mono fun _ hT => H.value_id_sub hT.1 hT.2

/-- **The exact condition, for every chooser** (Rawls and Harsanyi agree, `Courts.prefers_iff_of_separated`): every
chooser weakly prefers the hearing exactly when its worth to the parties is at least its cost. -/
theorem prefers_iff : C.Prefers l' l ↔ H.burden ≤ H.worth := by
  rw [Courts.prefers_iff_of_separated H.separated]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and H.eventually_value_id_sub).exists
    linarith
  · intro h
    exact H.eventually_value_id_sub.mono fun T hT => by linarith

/-- **A hearing worth more than its cost is superior** (every chooser weakly, the utilitarian strictly): Article
K82(2)'s test, with the worth counting the value of being heard. -/
theorem superior (h : H.burden < H.worth) : C.Superior l' l :=
  Courts.superior_of_separated H.separated (H.eventually_value_id_sub.mono fun T hT => by linarith)

/-- **A hearing worth less than its cost is never superior** (the utilitarian rejects it). -/
theorem not_superior (h : H.worth < H.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and H.eventually_value_id_sub).exists
  linarith

/-- **With premise V (being heard is worth its cost), the hearing is always due** (every chooser weakly, the
utilitarian strictly): if the value of being heard alone exceeds the hearing's cost, the hearing is superior to
written procedure however little it adds to accuracy, and written procedure is not justified where the hearing is
feasible. -/
theorem always_due (hV : H.burden < H.voiceWorth) (hf : l' ∈ C.feasible) :
    C.Superior l' l ∧ ¬ C.Justified l :=
  ⟨H.superior (lt_of_lt_of_le hV H.voiceWorth_le),
    Contract.not_justified_of_superior hf (H.superior (lt_of_lt_of_le hV H.voiceWorth_le))⟩

end Hearing

end Hearing

/-! ### Models: three individuals, one bad actor per state (G3); `true` is the oral hearing, `false` written
procedure. Individuals 0 and 1 are the parties, 2 pays. The hearing adds no accuracy. -/

namespace HearModels

open Worlds Tab3

/-- **Without premise V** (being heard has no value of its own): the hearing changes no decision and costs the payer
1/2. -/
noncomputable def w0 (l : Bool) (_s b : Fin 3) : ℝ := if b = 2 then (if l then -1 / 2 else 0) else -2

/-- The table is a welfare table: no value above zero. -/
theorem w0_nonpos (l : Bool) (s b : Fin 3) : w0 l s b ≤ 0 := by
  unfold w0; split_ifs <;> norm_num

/-- **Premise V is needed for "always due".** Where being heard counts only for accuracy and the hearing adds none,
written procedure is better for some and worse for none: the hearing is not justified, written procedure is. G3
holds. -/
theorem without_voice : (mk3 Bool w0 w0_nonpos).Justified false ∧ ¬ (mk3 Bool w0 w0_nonpos).Justified true := by
  have hsup : (mk3 Bool w0 w0_nonpos).Superior false true := by
    refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 2, ?_⟩
    · rw [welfare_mk3, welfare_mk3]; simp only [w0]; split_ifs <;> simp_all
      norm_num
    · rw [welfare_mk3, welfare_mk3]; simp [w0]; norm_num
  exact ⟨justified_bool chooser_id (by simp [w0, Fin.sum_univ_three]; norm_num),
    Contract.not_justified_of_superior (Set.mem_univ _) hsup⟩

/-- **With premise V**: each party values being heard at 1, the hearing still adds no accuracy and costs the payer
1/2. -/
noncomputable def w1 (l : Bool) (_s b : Fin 3) : ℝ := if b = 2 then (if l then -1 / 2 else 0) else
  (if l then -1 else -2)

/-- The table is a welfare table: no value above zero. -/
theorem w1_nonpos (l : Bool) (s b : Fin 3) : w1 l s b ≤ 0 := by
  unfold w1; split_ifs <;> norm_num

/-- The hearing of the model with premise V, as a `Hearing`: parties 0 and 1 with voice 1, payer 2 with cost 1/2,
the level `t = −1`. -/
noncomputable def hear1 : Hearing (mk3 Bool w1 w1_nonpos) false true where
  parties := {0, 1}
  payers := {2}
  disjoint := by decide
  t := -1
  voice _ := 1
  voice_nonneg _ _ := zero_le_one
  party_ge s b hb := by
    rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [w1] <;> norm_num
  party_le s b hb := by
    rw [welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [w1]
  cost _ b := if b = 2 then 1 / 2 else 0
  cost_nonneg _ b := by split_ifs <;> norm_num
  payer s j hj := by
    rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp [w1]
    norm_num
  progressive s j hj := by
    rw [welfare_mk3]
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp [w1]
    norm_num
  other s b hb hj := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hj
    fin_cases b <;> simp_all

/-- **Premise V is consistent, and with it the hearing is always due.** In the model with voice, the hearing's voice
worth (2 parties × 3 states × 1 = 6) exceeds its cost (3 states × 1/2): the hearing is superior, written procedure is
not justified, and the hearing is. G3 holds (`badMinority_mk3`). -/
theorem with_voice : (mk3 Bool w1 w1_nonpos).Justified true ∧ ¬ (mk3 Bool w1 w1_nonpos).Justified false := by
  have hV : hear1.burden < hear1.voiceWorth := by
    unfold Hearing.burden Hearing.voiceWorth
    simp [hear1, mass_mk3]
    norm_num
  refine ⟨justified_bool chooser_id (by simp [w1, Fin.sum_univ_three]; norm_num),
    (hear1.always_due hV (Set.mem_univ _)).2⟩

/-- **G3 holds in both models** (`Worlds.Tab3.badMinority_mk3`). -/
theorem g3 : BadMinority (mk3 Bool w0 w0_nonpos) ∧ BadMinority (mk3 Bool w1 w1_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3⟩

end HearModels

end Lex.BenchmarkGaps
