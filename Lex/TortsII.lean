/-
Lex.TortsII: the second torts module. The tools of §0 are in
`Lex.Torts`, the model builder of §7 in `Lex.Worlds` (`Worlds.Sym3`), and `makeWhole_delta` is proved by the core's
`Contract.eventually_value_sub_single`. Articles 004.31 (part (a); part (b) is in Lex.Animals), 004.33–004.38.

Imports: `Lex.Torts` (the Hand rule, judgment-proof injurers, fair insurance, activity levels),
`Lex.Speech` (Blackwell's theorem, privacy), `Lex.Worlds` (the one-bad-actor builder). Lex.Animals (D4: damages to the trustee, `care_mono_damages`), Lex.Lineages (`copy_chance`,
`deletion_cost`) and Lex.Insurance are cited, not imported: nothing here needs their declarations.

Premises used throughout: I (self-interest: an injurer, producer, principal or speaker minimizes its own expected
cost under the rule; I1 and I2 of `Lex.Axioms`, used in the clean models as "the party minimizes its private cost"),
G (bad actors exist and cannot be told apart ex ante; G3 in every model), and the veil. "Every chooser" means every
increasing concave φ (Rawls and Harsanyi at once).

WHAT IS DERIVED

§0 Tools. `minimizes_add_const`, `minimizes_mul_const`; `risk_antitone_harm` (comparative statics: an injurer that
faces a larger liability chooses a weakly lower accident risk; no order, smoothness or convexity on care is needed).
It drives every "underdeters / overdeters" result below.

§1 Uncertain causation (004.33; Shavell 1985). Clean models.
- `proportional_efficient`: liability in proportion to the probability of causation, calibrated on average (the
  expected number of attributable harms times the probability of causation equals the injurer's own accident risk),
  makes the injurer's private cost its social cost: its best care is exactly the efficient care.
- `prep_below`, `prep_below_inefficient`: under the preponderance rule (full liability when the probability of
  causation exceeds 1/2, none below), an injurer whose probability of causation never exceeds 1/2 (a toxic exposure
  that less than doubles the background risk) is never liable: it takes no care, which is inefficient when care pays.
- `prep_above_cost`, `prep_above_care`, `prep_above_activity`: one whose probability of causation always exceeds 1/2
  pays for the background harms too; its care is still efficient (the extra is a constant), but its activity is too
  low (`Torts.activity_excess`).
- `prep_overcare` (worked case): where care moves the probability of causation across 1/2, the injurer buys
  wasteful care to escape liability altogether, while the calibrated proportional rule gets care right.
- Market share (Sindell 1980). `riskShare_efficient`: liability by each producer's contribution to the risk (its share
  of the market times its product's own defect chance) gives efficient care; `marketShare_dilutes`,
  `marketShare_more_risk`: pure market-share liability (each pays its share of the total harm) is, for each producer,
  liability for only its share of the harm of its own carelessness: too little care; `marketShare_alike`,
  `marketShare_total`: where the products are alike (the same care, as with fungible DES), market share equals risk
  share and the victims are paid in full. Market share is the proportional rule exactly when the products carry like
  risk.
- `lossOfChance`: damages for a lost chance in proportion to the chance lost equal the expected harm caused; the
  all-or-nothing rule never does strictly inside (0, 1).
- In the general axiom system, `prepBelow_not_justified` (every chooser weakly, the utilitarian strictly; premise R of
  `Lex.Torts`, I1, I2): where the probability of causation stays below 1/2, the preponderance law is no liability for
  the injurer and is beaten by the insured law that prices efficient care.

§2 Several injurers (004.34; Landes–Posner 1980; Kornhauser–Revesz 1989). Clean models.
- `joint_nash`: under negligence with joint and several liability, the efficient pair of care levels is a Nash
  equilibrium for EVERY contribution share θ between negligent injurers: efficiency does not fix the contribution rule.
- `joint_protects`, `joint_protects_strict`, `several_eq_joint_of_solvent`: with judgment-proof injurers, joint and
  several liability pays the victim at least what several liability pays, strictly more when one injurer cannot pay
  its share and the other can; with solvent injurers the two coincide.
- `contribution_insures` (every chooser): contribution in proportion to a share is a sure loss with the same mean as
  the lottery "the victim picks whom to sue"; every concave chooser prefers it.

§3 Vicarious liability (004.35; Sykes 1984). Clean models.
- `vicarious_restores`: an agent with assets below the harm leaves at least the efficient risk; a principal liable for
  the agent's torts that controls the agent's care (by monitoring or contract) faces the social cost and sets care
  efficiently. `vicarious_compensates`: the victim is paid in full rather than up to the agent's assets.
- In the general axiom system, `agentOnly_not_justified` (every chooser weakly, the utilitarian strictly; premise R,
  I1, I2): liability of an assetless agent alone is beaten by the principal's insured liability (extends V60, V88).
- `selection_efficient`, `selection_example`: a principal choosing among agents of different risk selects efficiently
  when liable, and the cheapest, riskier agent when not.

§4 Damages (004.36, 004.31(a)). Clean models, and one theorem in the general axiom system.
- (a) The multiplier (Polinsky–Shavell 1998). `multiplier_restores`: if the injurer is held liable only with chance
  `p`, damages `h/p` restore efficient care; `escape_more_risk`: damages `h` then underdeter; `overmultiplier_less_risk`:
  more than `h/p` overdeters (care beyond the efficient level, a waste). `multiplier_example`.
- (b) The insurance view (Cook–Graham 1977; Friedman 1982), every concave chooser. `fair_cover_best`,
  `fair_cover_full`: the best fair cover closes the gap in what the chooser's valuation is applied to.
  `offset_full`: where money can offset the loss (the core's welfare: goods minus suffering, valued together), the best
  fair cover is the whole loss, non-pecuniary loss included; `irreplaceable_pecuniary`, `irreplaceable_strict`: where
  money cannot offset it (the valuation is applied to money alone, the loss stands outside), the best cover is the
  pecuniary loss only, strictly so for strictly concave choosers. Death is the extreme case.
- (c) Death. `death_deterrence`: damages limited to the dependants' loss `d` below the value of the life `V`
  underdeter; the deterrence measure is `V`.
- (d) Copies (004.31(a)). `makeWhole_weightFree`, `makeWhole_efficient`: with damages equal to the victim's own loss,
  the veil's weighted utilitarian objective is the injurer's weight times minus its social cost, for EVERY pair of
  weights: the copy's weight `1/k` drops out, and the injurer's own choice is the veil's. `diluted_more_risk`: damages
  divided by `k` underdeter. `dilution_split` (worked case): for harm that is not suffering, a weighted utilitarian
  chooser can prefer the diluted measure while the copy is worse off: the choosers split; with suffering, step 1 keeps
  the full measure (fewer accidents, `π` 0 against 1/2 in the case). In the general axiom system:
  `makeWhole_delta` (every chooser): two laws under which the victim is made whole alike differ in value by the
  injurer's weight times its own change: the victim's weight, and a copy's `1/k` (`Lineages.copy_chance`), do not
  enter; `makeWhole_superior`.

§5 Product defects (004.37). Clean models, and one theorem in the general axiom system.
- `manufacturing`: under strict liability the producer's cost is the social cost; under no liability with care
  unobservable it takes no care; buyers who underestimate the risk buy where the product is not worth its full cost.
- `design_defect_iff`: the risk–utility test (a reasonable alternative design that costs less than the risk it
  removes) finds exactly the inefficient designs (`Torts.hand_iff`).
- `disclosure_value`: a warning is information; for every decision problem of the user, and every attitude to risk,
  a warning is worth at least silence (`Speech.blackwell`); strictly in some problem (`Speech.silence_strict`).
- `devRisk_no_deterrence`: where no care could reveal or avoid the defect, liability does not change care.
  `devRisk_defence` (every chooser; premise `OnlyInsures`): liability that only insures, at a loading, is beaten by
  the development-risk defence with first-party insurance.

§6 Defamation and privacy (004.38). Clean models.
- `truth_defence` (utilitarian: total surplus): a true statement that stops a value-destroying deal raises the total;
  a false one that stops a valuable deal lowers it. Liability for false statements deters only harmful speech;
  liability for true statements would deter valuable speech. With `disclosure_value`: a true statement is information.
- `strict_chills`, `negligence_overpublishes`: when the speaker captures only a share `s < 1` of its speech's value,
  strict liability suppresses some speech worth more than its costs, and negligence lets through some speech worth
  less; the trade-off is decided by the value of the speech (larger for speech about offices under G).
- Privacy: misuse of personal data as a tort with damages at the subject's loss is the strict rule
  (`Torts.strict_iff`), its ground the core's `Speech.privacy_superior`; no new theorem is needed.

§7 Models (every axiom of `Lex.Axioms` holds; G3 in each: three individuals, one bad actor per state, built with
`Lex.Worlds.buildOneBad`). `M.dr1_defence` (development risk, care ineffective: `OnlyInsures` consistent, the
defence justified, strict liability not), `M.dr2_needed` (care effective: `OnlyInsures` fails and strict liability is
superior to the defence: the premise is needed), `M.mw_superior` (the make-whole hypothesis consistent; the law with
care superior and justified).

PREMISES INTRODUCED (each shown consistent and needed; details in the docstrings)
- Calibration `m x * q x = π x` (§1): consistent (`prep_overcare`, its last clause); needed (`prep_overcare`: the
  preponderance rule replaces `q` by an indicator and misprices care).
- Control by the principal (§3): needed (without it the principal's liability does not enter the agent's problem:
  `vicarious_restores` (1)); consistent (`selection_example`).
- `OnlyInsures` (§5): consistent (`M.dr1_defence`); needed (`M.dr2_needed`).
- Make-whole (§4(d), the hypothesis `hout`): consistent (`M.mw_superior`); needed (`dilution_split`: without it the
  victim's weight enters and the choosers split).
- Offset against irreplaceable loss (§4(b)): two readings of where the loss enters the chooser's valuation; both are
  consistent (each theorem holds for every concave φ); which one applies to a loss is a fact about the loss.

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. The measure for harm to one of `k` copies that is not suffering: the choosers split (`dilution_split`). DEFAULT
   below the veil: the full loss (make-whole), because `makeWhole_delta` shows the full measure makes the veil's
   verdict independent of the weights, and step 1 decides for it wherever the harm includes suffering.
2. The development-risk defence where buyers cannot insure themselves as cheaply, or where the producer's price
   would carry an estimate of unknown risks into the buyers' activity level: not derived; DEFAULT, the defence with
   the health rule (strict liability with compulsory insurance for products outside approval).
3. Negligence against strict liability for defamation: the trade-off of `strict_chills` and
   `negligence_overpublishes` is empirical; DEFAULT, negligence (fault as to falsity) for statements about offices
   and matters of public concern, where speech is a check under G; strict liability with the truth defence elsewhere.
4. Contribution shares among negligent injurers: efficiency is silent (`joint_nash` holds for every θ); DEFAULT,
   shares by fault and causal contribution, equal shares where these cannot be told apart.

CHOICES MADE
- Proportional liability by the probability of causation replaces the preponderance rule for causation where the
  probability can be estimated (statistical, toxic, mass exposure; loss of chance); market-share liability weighted by
  the product's risk. This departs from the intuitive absolute "no liability without proof that the injurer more likely
  than not caused the harm".
- Damages: the deterrence measure is `h/p`; the victim receives the insurance measure; the part above it goes to the
  victims' fund. Non-pecuniary loss money can offset is compensated to the victim in full; for death the
  deterrence measure is the value of the life, paid as the dependants' loss to them and the rest to the fund.
- Copies: damages are the copy's full loss, never divided by `k` (DEFAULT).
-/
import Lex.Torts
import Lex.Speech
import Lex.Worlds

open Finset Filter

namespace Lex.TortsII

open Lex.Torts (socialCost EfficientCare cappedCost HandNegligent hand_iff Nash Efficient2 socialCost2
  judgmentProof_more_risk activity_excess fair_insurance none_inefficient none_minimal minimizes_add_const
  minimizes_mul_const risk_antitone_harm)

/-! ## 0. Tools

`minimizes_add_const`, `minimizes_mul_const` and `risk_antitone_harm` (comparative statics in the harm) moved to
`Lex.Torts`; the old names remain as deprecated aliases at the end of this file. -/

/-! ## 1. Uncertain causation (004.33) -/

section Causation

variable {X : Type*}

/-- **Proportional liability.** At care `x` the injurer is a possible cause of `m x` harms (on average), each of size
`h`; for each, the court finds the probability `q x` that the injurer caused it and awards `q x * h`. -/
def propCost (c q m : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + m x * (q x * h)

/-- **(004.33) Proportional liability gives efficient care** (Shavell 1985). If the court's probabilities of
causation are calibrated on average (the attributable harms times the probability of causation equal the injurer's own
accident risk, `m x * q x = π x`), the injurer's private cost under proportional liability is its social cost, so it
minimizes its cost exactly when its care is efficient. -/
theorem proportional_efficient {c π q m : X → ℝ} {h : ℝ} (hcal : ∀ x, m x * q x = π x) {x : X} :
    Minimizes (propCost c q m h) x ↔ EfficientCare c π h x := by
  have e : propCost c q m h = socialCost c π h := by
    funext y
    show c y + m y * (q y * h) = c y + π y * h
    rw [← hcal y]
    ring
  rw [e]
  exact Iff.rfl

open Classical in
/-- **The preponderance rule**: the injurer pays the whole harm of every case in which its probability of causation
exceeds 1/2, and nothing otherwise. -/
noncomputable def prepCost (c q m : X → ℝ) (h : ℝ) (x : X) : ℝ :=
  c x + if 1 / 2 < q x then m x * h else 0

/-- **(004.33) Below the threshold the preponderance rule is no liability.** If the injurer's probability of causation
never exceeds 1/2, it never pays: its cost is its care alone. -/
theorem prep_below {c q m : X → ℝ} {h : ℝ} (hq : ∀ x, q x ≤ 1 / 2) : prepCost c q m h = c := by
  funext y
  simp only [prepCost, ite_eq_right (not_lt.2 (hq y)), add_zero]

/-- **(004.33) The preponderance rule underdeters below the threshold.** If care is costly and pays, and the
injurer's probability of causation never exceeds 1/2 (an exposure that less than doubles the background risk), the
injurer takes no care, which is not efficient. -/
theorem prep_below_inefficient [LinearOrder X] [OrderBot X] {c π q m : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) (hq : ∀ x, q x ≤ 1 / 2) {x : X}
    (hx : Minimizes (prepCost c q m h) x) : x = ⊥ ∧ ¬ EfficientCare c π h x := by
  rw [prep_below hq] at hx
  exact ⟨(none_minimal hc).1 hx, none_inefficient hc hpays hx⟩

/-- **(004.33) Above the threshold the injurer pays for the background harms too.** If its probability of causation
always exceeds 1/2 and the attributable harms are its own risk plus a background risk `β`, its cost is the social cost
plus `β h`. -/
theorem prep_above_cost {c π q : X → ℝ} {h β : ℝ} (hq : ∀ x, 1 / 2 < q x) :
    prepCost c q (fun x => π x + β) h = fun x => socialCost c π h x + β * h := by
  funext y
  simp only [prepCost, ite_eq_left (hq y), socialCost]
  ring

/-- **(004.33) Above the threshold care is still efficient.** The background harms add a constant, which changes no
choice of care. -/
theorem prep_above_care {c π q : X → ℝ} {h β : ℝ} (hq : ∀ x, 1 / 2 < q x) {x : X} :
    Minimizes (prepCost c q (fun x => π x + β) h) x ↔ EfficientCare c π h x := by
  rw [prep_above_cost hq]
  show Minimizes (fun y => socialCost c π h y + β * h) x ↔ Minimizes (socialCost c π h) x
  exact minimizes_add_const

/-- **(004.33) Above the threshold the activity is too low.** An injurer that bears a cost `a + βh` per unit of
activity, `βh > 0` for the background harms it did not cause, carries its activity no further than is efficient (the
efficient activity maximizes `u s - s a`). -/
theorem prep_above_activity {u : ℝ → ℝ} {S : Set ℝ} {a βh sE sP : ℝ} (hβ : 0 < βh) (hsE : sE ∈ S) (hsP : sP ∈ S)
    (hE : ∀ s ∈ S, u s - s * a ≤ u sE - sE * a) (hP : ∀ s ∈ S, u s - s * (a + βh) ≤ u sP - sP * (a + βh)) :
    sP ≤ sE :=
  activity_excess (by linarith) hsE hsP hE hP

/-- The worked case: care costs 2. -/
def ocC : Bool → ℝ := fun x => if x then 2 else 0

/-- The worked case: the injurer's own accident risk, 1/2 without care, 1/4 with. -/
noncomputable def ocπ : Bool → ℝ := fun x => if x then 1 / 4 else 1 / 2

/-- The worked case: the attributable harms, the injurer's risk plus a background risk 1/4. -/
noncomputable def ocm : Bool → ℝ := fun x => ocπ x + 1 / 4

/-- The worked case: the probability of causation, the injurer's share of the attributable harms. -/
noncomputable def ocq : Bool → ℝ := fun x => ocπ x / ocm x

/-- **(004.33) The preponderance rule buys wasteful care** (worked case; harm 4). Without care the probability of
causation is 2/3 and the injurer pays every attributable harm (cost 3); with care it is exactly 1/2 and the injurer
pays nothing (cost 2). So it takes care, although care is not efficient (social cost 2 without care against 3 with).
The calibrated proportional rule gets it right: no care minimizes the injurer's cost under it. -/
theorem prep_overcare :
    EfficientCare ocC ocπ 4 false ∧ ¬ EfficientCare ocC ocπ 4 true ∧
      Minimizes (prepCost ocC ocq ocm 4) true ∧ ¬ Minimizes (prepCost ocC ocq ocm 4) false ∧
      Minimizes (propCost ocC ocq ocm 4) false := by
  have hcal : ∀ x, ocm x * ocq x = ocπ x := fun x => by cases x <;> norm_num [ocm, ocq, ocπ]
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun hm => ?_, (proportional_efficient hcal).2 fun y => ?_⟩
  · cases y <;> norm_num [socialCost, ocC, ocπ]
  · have := he false
    norm_num [socialCost, ocC, ocπ] at this
  · cases y <;> norm_num [prepCost, ocC, ocq, ocm, ocπ]
  · have := hm true
    norm_num [prepCost, ocC, ocq, ocm, ocπ] at this
  · cases y <;> norm_num [socialCost, ocC, ocπ]

/-! ### Market-share liability (Sindell 1980) -/

/-- **Liability by risk share.** A producer with market share `σ` (its share of the units) pays, per unit of the
market, its care `σ c x` and its own contribution to the expected harm, `σ π x h`. -/
def rsCost (σ : ℝ) (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := σ * c x + σ * (π x * h)

/-- **Pure market-share liability.** The producer pays its care and its share `σ` of the total expected harm, which is
its own contribution `σ π x h` plus the others' `rest`. -/
def msCost (σ : ℝ) (c π : X → ℝ) (h rest : ℝ) (x : X) : ℝ := σ * c x + σ * (σ * (π x * h) + rest)

/-- **(004.33) Liability by risk share gives efficient care.** A producer with a positive share that pays its own
contribution to the risk minimizes its cost exactly when its care is efficient. -/
theorem riskShare_efficient {σ : ℝ} {c π : X → ℝ} {h : ℝ} (hσ : 0 < σ) {x : X} :
    Minimizes (rsCost σ c π h) x ↔ EfficientCare c π h x := by
  have e : rsCost σ c π h = fun y => σ * socialCost c π h y := by
    funext y
    simp only [rsCost, socialCost]
    ring
  rw [e]
  exact minimizes_mul_const hσ

/-- **(004.33) Pure market-share liability dilutes.** For a producer with share `σ > 0`, paying its share of the
total harm is, for its choice of care, the same as bearing only `σ h` of the harm of its own carelessness. -/
theorem marketShare_dilutes {σ : ℝ} {c π : X → ℝ} {h rest : ℝ} (hσ : 0 < σ) {x : X} :
    Minimizes (msCost σ c π h rest) x ↔ Minimizes (fun y => c y + π y * (σ * h)) x := by
  have e : msCost σ c π h rest = fun y => σ * (c y + π y * (σ * h)) + σ * rest := by
    funext y
    simp only [msCost]
    ring
  rw [e]
  exact minimizes_add_const.trans (minimizes_mul_const hσ)

/-- **(004.33) Pure market-share liability underdeters.** A producer with a share below one leaves at least the
efficient risk. -/
theorem marketShare_more_risk {σ : ℝ} {c π : X → ℝ} {h rest : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hh : 0 < h)
    {x xs : X} (hx : Minimizes (msCost σ c π h rest) x) (hs : EfficientCare c π h xs) : π xs ≤ π x :=
  risk_antitone_harm (by nlinarith) ((marketShare_dilutes hσ).1 hx) hs

/-- **(004.33) Where the products are alike, market share is risk share.** If every producer's product carries the
same expected harm per unit `r` (the same care, fungible products such as DES) and the shares sum to one, the share
`σ i` of the total harm is the producer's own contribution `σ i * r`. -/
theorem marketShare_alike {ι : Type*} {J : Finset ι} {σ : ι → ℝ} (hsum : ∑ j ∈ J, σ j = 1) (i : ι) (r : ℝ) :
    σ i * ∑ j ∈ J, σ j * r = σ i * r := by
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **(004.33) Market-share liability pays the victims in full**: the shares of the total harm `H` sum to `H`. -/
theorem marketShare_total {ι : Type*} {J : Finset ι} {σ : ι → ℝ} (hsum : ∑ j ∈ J, σ j = 1) (H : ℝ) :
    ∑ i ∈ J, σ i * H = H := by
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **(004.33) Loss of a chance.** The injurer's act lowers the victim's chance of avoiding a harm `H` from `p₀` to
`p₁ ≤ p₀`. Proportional damages `(p₀ - p₁) H` equal the expected harm the act causes; the all-or-nothing rule, which
awards `H` only when the act more likely than not caused the harm and nothing otherwise, awards either more or less:
for `p₀ - p₁ ≠ 0, 1` it is never exact. -/
theorem lossOfChance {p₀ p₁ H : ℝ} (hH : 0 < H) (h0 : 0 < p₀ - p₁) (h1 : p₀ - p₁ < 1) :
    (p₀ - p₁) * H < H ∧ 0 < (p₀ - p₁) * H :=
  ⟨by nlinarith, mul_pos h0 hH⟩

/-! ### Behind the veil -/

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

/-- **(004.33) The veil rejects the preponderance rule below the threshold (every chooser weakly, the utilitarian
strictly).** Under premise R (reciprocal risk, `Torts.Reciprocal`) and with I1 and I2: where the injurer's probability
of causation never exceeds 1/2, the preponderance law `lN` is no liability for it (`prep_below`); the injurer, an
actor, takes no care in a state where it is self-interested; the insured law `lS` that prices the efficient care (the
calibrated proportional rule with insurance) is superior, and `lN` is not justified (`Torts.noLiability_not_justified`).
-/
theorem prepBelow_not_justified [LinearOrder X] [OrderBot X] {c π q m : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) (hq : ∀ x, q x ≤ 1 / 2) {lN lS : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lN s i a = r s - prepCost c q m h (care a))
    (hR : Lex.Torts.Reciprocal C G lN base fun s => socialCost c π h (care (C.act lN s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Lex.Torts.Insured C G lS base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) (hG : G.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN :=
  Lex.Torts.noLiability_not_justified hc hpays hi hcare (fun s a => by rw [hpay, prep_below hq]) hR hxs hI hout
    hG hlS

end Causation

/-! ## 2. Several injurers (004.34) -/

section Several

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- **Negligence with joint and several liability, injurer A.** A pays nothing if it met its due care `as`; if it did
not, it pays the whole harm when B met its due care, and the share `θ` when both were negligent (contribution). -/
def jsA (ca : α → ℝ) (π : α → β → ℝ) (h θ : ℝ) (as : α) (bs : β) (a : α) (b : β) : ℝ :=
  ca a + if a < as then (if b < bs then θ else 1) * (π a b * h) else 0

/-- **Negligence with joint and several liability, injurer B**, symmetrically, with the share `1 - θ`. -/
def jsB (cb : β → ℝ) (π : α → β → ℝ) (h θ : ℝ) (as : α) (bs : β) (a : α) (b : β) : ℝ :=
  cb b + if b < bs then (if a < as then 1 - θ else 1) * (π a b * h) else 0

/-- **(004.34) Joint and several negligence liability supports efficient care, for every contribution share**
(Landes and Posner 1980). If the due care levels form an efficient pair, care is costly for each injurer, and expected
harm is never negative, then the efficient pair is a Nash equilibrium whatever the share `θ` the negligent injurers
bear between them. Efficiency therefore does not fix the contribution rule. -/
theorem joint_nash {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} (hca : Monotone ca) (hcb : Monotone cb)
    (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β} (hE : Efficient2 ca cb π h as bs) (θ : ℝ) :
    Nash (jsA ca π h θ as bs) (jsB cb π h θ as bs) as bs := by
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · simp only [jsA]
    rw [ite_eq_right (lt_irrefl as), ite_eq_right (lt_irrefl bs)]
    split_ifs with ha
    · have h1 := hE a' bs
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hca (not_lt.1 ha)]
  · simp only [jsB]
    rw [ite_eq_right (lt_irrefl bs), ite_eq_right (lt_irrefl as)]
    split_ifs with hb
    · have h1 := hE as b'
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hcb (not_lt.1 hb)]

/-- **(004.34) Joint and several liability protects the victim.** With two injurers whose assets are `A` and `B`,
several liability pays the victim at most each injurer's share `θ h`, `(1 - θ) h`, capped by its assets; joint and
several liability pays up to the whole harm, capped by their joint assets. The second is never less. -/
theorem joint_protects (θ h A B : ℝ) : min (θ * h) A + min ((1 - θ) * h) B ≤ min h (A + B) := by
  have e : θ * h + (1 - θ) * h = h := by ring
  refine le_min ?_ ?_
  · linarith [min_le_left (θ * h) A, min_le_left ((1 - θ) * h) B]
  · linarith [min_le_right (θ * h) A, min_le_right ((1 - θ) * h) B]

/-- **(004.34) Strictly, where one injurer is judgment-proof.** With equal shares, one injurer without assets and the
other able to pay the whole harm `h > 0`, several liability pays the victim `h/2` and joint and several liability `h`. -/
theorem joint_protects_strict {h : ℝ} (hh : 0 < h) :
    min (1 / 2 * h) 0 + min ((1 - 1 / 2) * h) h = h / 2 ∧ min h (0 + h) = h := by
  constructor
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [zero_add, min_self]

/-- **(004.34) With solvent injurers the two coincide.** If each injurer can pay its share, several liability pays the
whole harm, as joint and several liability does. -/
theorem several_eq_joint_of_solvent {θ h A B : ℝ} (hA : θ * h ≤ A) (hB : (1 - θ) * h ≤ B) :
    min (θ * h) A + min ((1 - θ) * h) B = h ∧ min h (A + B) = h := by
  have e : θ * h + (1 - θ) * h = h := by ring
  refine ⟨by rw [min_eq_left hA, min_eq_left hB, e], min_eq_left (by linarith)⟩

/-- **(004.34) Contribution insures the injurers (every chooser).** Without contribution the victim sues one negligent
injurer, which then bears the whole harm `h`, with chance `θ`; contribution gives it the share `θ h` for sure. Every
concave chooser prefers the sure share (Jensen). -/
theorem contribution_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {θ w h : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * φ (w - h) + (1 - θ) * φ w ≤ φ (w - θ * h) :=
  fair_insurance hφ.2 hθ0 hθ1

end Several

/-! ## 3. Vicarious liability (004.35) -/

section Vicarious

variable {X : Type*}

/-- **(004.35) Vicarious liability restores care** (Sykes 1984). (1) An agent liable alone, with assets `A` below the
harm, leaves at least the efficient risk (`Torts.judgmentProof_more_risk`); the principal's liability does not enter
that problem unless the principal can act on the agent's care. (2) A principal liable for the agent's torts that
controls the agent's care (by monitoring, or by a contract that pays for care) faces the care cost and the whole
expected harm, the social cost: it sets care exactly at the efficient levels. -/
theorem vicarious_restores {c π : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs x : X}
    (hxA : Minimizes (cappedCost c π h A) xA) (hs : EfficientCare c π h xs) :
    π xs ≤ π xA ∧ (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) :=
  ⟨judgmentProof_more_risk hA hxA hs, Iff.rfl⟩

/-- **(004.35) Vicarious liability compensates.** The victim of an agent with assets `A` below the harm is paid
`min h A < h` by the agent alone, and `h` by a solvent principal. -/
theorem vicarious_compensates {h A : ℝ} (hA : A < h) : min h A < h :=
  lt_of_le_of_lt (min_le_right h A) hA

/-- **(004.35) Selection.** A principal choosing among agents `i` with wages `w i` and risks `ρ i`, liable for their
torts, minimizes `w i + ρ i h`: it selects exactly the efficient agents. -/
theorem selection_efficient {ι : Type*} {w ρ : ι → ℝ} {h : ℝ} {i : ι} :
    Minimizes (fun j => w j + ρ j * h) i ↔ EfficientCare w ρ h i := Iff.rfl

/-- The worked case: the careful agent (`true`) costs a wage of 1 more. -/
def selW : Bool → ℝ := fun i => if i then 1 else 0

/-- The worked case: the careless agent causes the harm with chance 1/2, the careful one never. -/
noncomputable def selρ : Bool → ℝ := fun i => if i then 0 else 1 / 2

/-- **(004.35) Without liability the principal selects the riskier agent** (worked case; harm 4). The principal that
is not liable minimizes the wage and hires the careless agent, which is not efficient (social cost 2 against 1); the
careful agent is efficient. -/
theorem selection_example :
    Minimizes selW false ∧ ¬ EfficientCare selW selρ 4 false ∧ EfficientCare selW selρ 4 true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_⟩
  · cases y <;> norm_num [selW]
  · have := he true
    norm_num [socialCost, selW, selρ] at this
  · cases y <;> norm_num [socialCost, selW, selρ]

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

/-- **(004.35) The veil rejects liability of an assetless agent alone (every chooser weakly, the utilitarian
strictly).** Under premise R, with I1 and I2: an agent without assets (an AI, a worker without means) that alone is
liable pays only its care (`Torts.judgmentProof_assetless`); the law `lM` under which the principal answers, with
insurance rated on the care it sets, is superior (`Torts.assetless_not_justified`). This extends V60 (controllers of
AIs) and V88 (entities) to every principal that can monitor or select. -/
theorem agentOnly_not_justified [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lJ lM : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lJ s i a = r s - cappedCost c π h 0 (care a))
    (hR : Lex.Torts.Reciprocal C G lJ base fun s => socialCost c π h (care (C.act lJ s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Lex.Torts.Insured C G lM base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) (hG : G.Nonempty) (hlM : lM ∈ C.feasible) :
    C.Superior lM lJ ∧ ¬ C.Justified lJ :=
  Lex.Torts.assetless_not_justified h0 hc hpays hi hcare hpay hR hxs hI hout hG hlM

end Vicarious

/-! ## 4. Damages (004.36, 004.31(a)) -/

section Damages

variable {X : Type*}

/-- **(004.36(a)) The multiplier restores deterrence** (Polinsky and Shavell 1998). If the injurer is held liable
only with chance `p > 0`, damages `h / p` make its expected payment `h`: it minimizes its cost exactly when its care is
efficient. -/
theorem multiplier_restores {c π : X → ℝ} {h p : ℝ} (hp : 0 < p) {x : X} :
    Minimizes (fun y => c y + π y * (p * (h / p))) x ↔ EfficientCare c π h x := by
  have e : p * (h / p) = h := by
    calc p * (h / p) = h * (p / p) := by ring
      _ = h := by rw [div_self hp.ne', mul_one]
  rw [e]
  exact Iff.rfl

/-- **(004.36(a)) Escape underdeters.** Damages equal to the harm, paid only with chance `p < 1`, leave at least the
efficient risk. -/
theorem escape_more_risk {c π : X → ℝ} {h p : ℝ} (hp1 : p < 1) (hh : 0 < h) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (p * h)) x) (hs : EfficientCare c π h xs) : π xs ≤ π x :=
  risk_antitone_harm (by nlinarith) hx hs

/-- **(004.36(a)) More than the multiplier overdeters.** If the expected payment `p D` exceeds the harm, the injurer
takes at least the efficient care: any care beyond it is a waste. Punitive damages are justified only up to `h / p`. -/
theorem overmultiplier_less_risk {c π : X → ℝ} {h p D : ℝ} (hD : h < p * D) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (p * D)) x) (hs : EfficientCare c π h xs) : π x ≤ π xs :=
  risk_antitone_harm hD hs hx

/-- The worked case of the multiplier: care costs 1. -/
def dmC : Bool → ℝ := fun x => if x then 1 else 0

/-- The worked case of the multiplier: without care the harm happens with chance 1/2, with care never. -/
noncomputable def dmπ : Bool → ℝ := fun x => if x then 0 else 1 / 2

/-- **(004.36(a)) A worked case of the multiplier.** The harm is 10, the injurer is held liable with chance 1/10.
Care is efficient (social cost 1 against 5). Damages equal to the harm leave the injurer without care (its expected
payment 1/2 is below the cost of care); damages `h / p = 100` restore care. -/
theorem multiplier_example :
    EfficientCare dmC dmπ 10 true ∧ ¬ EfficientCare dmC dmπ 10 false ∧
      Minimizes (fun y => dmC y + dmπ y * (1 / 10 * 10)) false ∧
      Minimizes (fun y => dmC y + dmπ y * (1 / 10 * (10 / (1 / 10)))) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, dmC, dmπ]
  · have := he true
    norm_num [socialCost, dmC, dmπ] at this
  · cases y <;> norm_num [dmC, dmπ]
  · cases y <;> norm_num [dmC, dmπ]

/-- **(004.36(b)) The best fair cover** (every concave chooser). A being values outcomes by a concave `φ`; harmed
(chance `p`), the quantity `φ` is applied to is `y₁`, unharmed `y₀`. Any cover `I` bought at the fair premium `p I`
is worth at most `φ` of the mean, `p y₁ + (1 - p) y₀` (Jensen). -/
theorem fair_cover_best {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p y₁ y₀ I : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (y₁ + I - p * I) + (1 - p) * φ (y₀ - p * I) ≤ φ (p * y₁ + (1 - p) * y₀) := by
  have key := hφ.2 (Set.mem_univ (y₁ + I - p * I)) (Set.mem_univ (y₀ - p * I)) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (y₁ + I - p * I) + (1 - p) * (y₀ - p * I) = p * y₁ + (1 - p) * y₀ := by ring
  rw [e] at key
  exact key

/-- **(004.36(b)) The cover that closes the gap attains it.** Cover `I = y₀ - y₁` makes the outcome sure, at the
mean: every chooser's best fair cover. -/
theorem fair_cover_full (φ : ℝ → ℝ) (p y₁ y₀ : ℝ) :
    p * φ (y₁ + (y₀ - y₁) - p * (y₀ - y₁)) + (1 - p) * φ (y₀ - p * (y₀ - y₁)) = φ (p * y₁ + (1 - p) * y₀) := by
  have e1 : y₁ + (y₀ - y₁) - p * (y₀ - y₁) = p * y₁ + (1 - p) * y₀ := by ring
  have e2 : y₀ - p * (y₀ - y₁) = p * y₁ + (1 - p) * y₀ := by ring
  rw [e1, e2]
  ring

/-- **(004.36(b)) Where money can offset the loss, full compensation** (every concave chooser). If the non-pecuniary
loss `L` enters what the chooser values together with money (the core's welfare: goods minus suffering), so that the
harmed being has `w - h - L` and the unharmed `w`, then cover of `h + L`, the whole loss, is at least as good as any
other fair cover. -/
theorem offset_full {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (w - h - L + I - p * I) + (1 - p) * φ (w - p * I) ≤
      p * φ (w - h - L + (h + L) - p * (h + L)) + (1 - p) * φ (w - p * (h + L)) := by
  have h1 := fair_cover_best (y₁ := w - h - L) (y₀ := w) (I := I) hφ hp0 hp1
  have h2 := fair_cover_full φ p (w - h - L) w
  have e : w - (w - h - L) = h + L := by ring
  rw [e] at h2
  linarith

/-- **(004.36(b)) Where money cannot offset the loss, only the pecuniary loss is insured** (every concave chooser;
Cook and Graham 1977). If the chooser values money by `φ` and the non-pecuniary loss `L` stands outside (`φ (money) -
L` when harmed), cover of the pecuniary loss `h` is at least as good as any other fair cover, including `h + L`. -/
theorem irreplaceable_pecuniary {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) ≤
      p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h) := by
  have h1 := fair_cover_best (y₁ := w - h) (y₀ := w) (I := I) hφ hp0 hp1
  have h2 := fair_cover_full φ p (w - h) w
  have e : w - (w - h) = h := by ring
  rw [e] at h2
  nlinarith

/-- **(004.36(b)) Strictly, for strictly concave choosers.** Where money cannot offset the loss and the risk is real
(`0 < p < 1`), every fair cover other than the pecuniary loss `h`, in particular `h + L` for `L ≠ 0`, is strictly
worse. -/
theorem irreplaceable_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hI : I ≠ h) :
    p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) <
      p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h) := by
  have hne : w - h + I - p * I ≠ w - p * I := fun e => hI (by linarith)
  have key := hφ.2 (Set.mem_univ (w - h + I - p * I)) (Set.mem_univ (w - p * I)) hne hp0 (sub_pos.2 hp1)
    (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h + I - p * I) + (1 - p) * (w - p * I) = w - p * h := by ring
  rw [e] at key
  have e3 : w - h + h - p * h = w - p * h := by ring
  rw [e3]
  nlinarith

/-- **(004.36(c)) Death: the deterrence measure is the value of the life.** Damages limited to the dependants' loss
`d`, below the value `V` of the life lost, leave at least the efficient risk of death. -/
theorem death_deterrence {c π : X → ℝ} {d V : ℝ} (hdV : d < V) {xd xV : X}
    (hxd : Minimizes (fun y => c y + π y * d) xd) (hxV : EfficientCare c π V xV) : π xV ≤ π xd :=
  risk_antitone_harm hdV hxd hxV

/-! ### Copies (004.31(a)) -/

/-- **The veil's weighted utilitarian objective** for an injurer of weight `ωi` and a victim of weight `ωv` (a copy of
a lineage of `k` weighs `1/k` of an individual, `Lineages.copy_chance`): the injurer bears its care and the damages
`D` paid when the harm happens; the victim bears the loss `L` and receives `D`. -/
def weightedObj (ωi ωv : ℝ) (c π : X → ℝ) (L D : ℝ) (x : X) : ℝ :=
  ωi * (-c x - π x * D) + ωv * (-(π x * L) + π x * D)

/-- **(004.31(a)) With make-whole damages the victim's weight drops out.** If the damages equal the victim's own loss,
the veil's weighted objective is the injurer's weight times minus the social cost, whatever the victim's weight. -/
theorem makeWhole_weightFree (ωi ωv : ℝ) (c π : X → ℝ) (L : ℝ) (x : X) :
    weightedObj ωi ωv c π L L x = -(ωi * socialCost c π L x) := by
  simp only [weightedObj, socialCost]
  ring

/-- **(004.31(a)) Make-whole damages: the injurer's choice is the veil's, for every pair of weights.** With damages
equal to the victim's full loss, care maximizes the veil's weighted objective exactly when it is efficient, which is
exactly what the injurer chooses. A copy's damages are its full loss; its weight `1/k` in the veil needs no division
of the damages. -/
theorem makeWhole_efficient {ωi ωv : ℝ} (hωi : 0 < ωi) {c π : X → ℝ} {L : ℝ} {x : X} :
    (∀ y, weightedObj ωi ωv c π L L y ≤ weightedObj ωi ωv c π L L x) ↔ EfficientCare c π L x := by
  simp only [makeWhole_weightFree]
  constructor
  · intro h y
    by_contra hlt
    have hlt := not_le.1 hlt
    have := mul_lt_mul_of_pos_left hlt hωi
    linarith [h y]
  · intro h y
    have := mul_le_mul_of_nonneg_left (h y) hωi.le
    linarith

/-- **(004.31(a)) Damages divided by `k` underdeter.** Damages `L / k` for a copy of a lineage of `k > 1` leave at
least the efficient risk. -/
theorem diluted_more_risk {c π : X → ℝ} {L k : ℝ} (hk : 1 < k) (hL : 0 < L) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (L / k)) x) (hs : EfficientCare c π L xs) : π xs ≤ π x :=
  risk_antitone_harm (div_lt_self hL hk) hx hs

/-- The worked case of dilution: care costs 6/5. -/
noncomputable def cpC : Bool → ℝ := fun x => if x then 6 / 5 else 0

/-- The worked case of dilution: without care the harm happens with chance 1/2, with care never. -/
noncomputable def cpπ : Bool → ℝ := fun x => if x then 0 else 1 / 2

/-- **(004.31(a)) The choosers split on dilution** (worked case: an individual injurer of weight 1, a victim that is
one of two copies, weight 1/2, a loss of 3 that is not suffering). With full damages 3 the injurer takes care; with
damages 3/2 it does not. The weighted utilitarian objective is higher under the diluted measure (-9/8 against -6/5),
while the copy's expected welfare is lower (-3/4 against 0) and accidents are more likely (1/2 against 0). The
utilitarian chooser prefers dilution, a maximin-type chooser full damages; were the loss suffering, step 1 (blind to
standing) would keep the full measure. -/
theorem dilution_split :
    Minimizes (fun y => cpC y + cpπ y * 3) true ∧ Minimizes (fun y => cpC y + cpπ y * (3 / 2)) false ∧
      weightedObj 1 (1 / 2) cpC cpπ 3 3 true < weightedObj 1 (1 / 2) cpC cpπ 3 (3 / 2) false ∧
      -(cpπ false * 3) + cpπ false * (3 / 2) < -(cpπ true * 3) + cpπ true * 3 ∧ cpπ true < cpπ false := by
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_, ?_⟩
  · cases y <;> norm_num [cpC, cpπ]
  · cases y <;> norm_num [cpC, cpπ]
  · norm_num [weightedObj, cpC, cpπ]
  · norm_num [cpπ]
  · norm_num [cpπ]

/-! ### Behind the veil: make-whole damages, any weights -/

variable {W : World} {C : Contract W}

/-- **(004.31(a), 004.36) Make-whole damages take the victim's weight out of the veil (every chooser).** If two laws
give every being other than the injurer `i` the same welfare in every state (the victims are made whole under both),
then, over every long enough horizon, the difference of their values to any chooser is the injurer's weight times its
own expected change. The victims' weights, a copy's `1/k` among them (`Lineages.copy_chance`), do not enter (the
core's `Contract.eventually_value_sub_single`). -/
theorem makeWhole_delta {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      C.chance i * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s i) - φ (C.welfare l' s i)) :=
  Contract.eventually_value_sub_single hout φ

/-- **(004.31(a), 004.36) Under make-whole damages the injurer's gain decides (every chooser).** If the victims are
made whole alike under two laws and the injurer is no worse off under `l` in any state and better off in some, `l` is
superior. -/
theorem makeWhole_superior {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b)
    (hle : ∀ s, C.welfare l' s i ≤ C.welfare l s i) (hlt : ∃ s, C.welfare l' s i < C.welfare l s i) :
    C.Superior l l' := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = i
    · subst hb
      exact hle s
    · exact (hout s b hb).ge
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, i, hs⟩

end Damages

/-! ## 5. Product defects (004.37) -/

section Products

variable {X : Type*}

/-- **(004.37) Manufacturing defects: strict liability.** (1) Under strict liability the producer's cost per unit is
its care plus the expected harm, the social cost: it minimizes its cost exactly when its quality control is efficient.
(2) Under no liability, with care unobservable to buyers, it minimizes its care cost alone: no care, which is not
efficient when care pays. (3) Buyers who underestimate the risk (`πb < π`) and are not compensated buy where the
product is worth less than its full cost: a buyer valuing it at `c x + πb h` buys, though the full cost is
`c x + π h`. Under strict liability the price carries the true expected harm and the buyer's belief does not matter. -/
theorem manufacturing [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {x xN : X} (hxN : Minimizes c xN) {πb : ℝ}
    (hπb : πb * h < π x * h) :
    (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) ∧ (xN = ⊥ ∧ ¬ EfficientCare c π h xN) ∧
      (c x + πb * h ≤ c x + πb * h ∧ c x + πb * h < c x + π x * h) :=
  ⟨Iff.rfl, ⟨(none_minimal hc).1 hxN, none_inefficient hc hpays hxN⟩, le_rfl, by linarith⟩

/-- **(004.37) Design defects: the risk–utility test is the Hand rule on the design.** A design `d` is defective under
the risk–utility test (some reasonable alternative design costs less than the expected harm it removes) exactly when
it is not efficient (`Torts.hand_iff`). -/
theorem design_defect_iff {c π : X → ℝ} {h : ℝ} {d : X} :
    HandNegligent c π h d ↔ ¬ EfficientCare c π h d :=
  hand_iff

/-- No statement: every signal is replaced by silence. -/
noncomputable def noStatement {Z : Type*} : Z → Unit → ℝ := fun _ _ => 1

/-- Silence is a garbling. -/
theorem stochastic_noStatement {Z : Type*} : Speech.Stochastic (noStatement (Z := Z)) :=
  ⟨fun _ _ => zero_le_one, fun _ => by simp [noStatement]⟩

/-- **(004.37, 004.38) A warning, or a true statement, is worth at least silence.** For every decision problem of the
user or listener (any prior, any utility, so any attitude to risk) and every experiment `P` (the warning or the
statement), acting on `P` is worth at least as much as acting on nothing (`Speech.blackwell`). Strictly in some
decision problem: `Speech.silence_strict`. -/
theorem disclosure_value {Θ Z A : Type*} [Fintype Θ] [Fintype Z] [Fintype A] [Nonempty A] (π : Θ → ℝ)
    (u : A → Θ → ℝ) (P : Θ → Z → ℝ) :
    Speech.value π u (Speech.garble P noStatement) ≤ Speech.value π u P :=
  Speech.blackwell stochastic_noStatement

/-- **(004.37) Development risk: liability does not deter.** If no care could reveal or avoid the defect (the chance
of harm `π0` is the same at every care level), the producer's choice of care is the same with liability as without. -/
theorem devRisk_no_deterrence {c π : X → ℝ} {π0 h : ℝ} (hπ : ∀ x, π x = π0) {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ Minimizes c x := by
  simp only [hπ]
  exact minimizes_add_const

variable {W : World} {C : Contract W}

/-- **Premise `OnlyInsures`** (development risk). Under strict liability `lS` no being is better off than under the
development-risk defence `lD` with first-party insurance, and some being is worse off in some state. This is what
`devRisk_no_deterrence` gives when care is the same under both laws, the buyers can insure themselves at no greater
cost than the producer's liability insurance, and the liability insurance carries a loading (claims, litigation). -/
structure OnlyInsures (C : Contract W) (lD lS : C.Law) : Prop where
  no_better : ∀ s b, C.welfare lS s b ≤ C.welfare lD s b
  loading : ∃ s b, C.welfare lS s b < C.welfare lD s b

/-- **(004.37) The development-risk defence (every chooser).** Under `OnlyInsures`, the defence is superior to strict
liability, and strict liability is not justified. -/
theorem devRisk_defence {lD lS : C.Law} (h : OnlyInsures C lD lS) (hD : lD ∈ C.feasible) :
    C.Superior lD lS ∧ ¬ C.Justified lS :=
  ⟨Contract.superior_of_paretoBetter ⟨h.no_better, h.loading⟩,
    Contract.not_justified_of_better hD h.no_better h.loading⟩

end Products

/-! ## 6. Defamation and privacy (004.38) -/

section Defamation

/-- **(004.38) Truth as a defence (utilitarian: total surplus).** A listener decides whether to deal with the target
of a statement. Dealing with a bad target is worth `gT - ℓ` in all (the target gains `gT`, the listener loses `ℓ`);
with a good one `gT + gL > 0`. (1) A true statement that the target is bad stops a deal that destroys value
(`gT < ℓ`): the total rises by `ℓ - gT > 0`. (2) A false statement that a good target is bad stops a valuable deal: the
total falls by `gT + gL`. So liability for false statements deters only harmful speech, while liability for true
statements would deter speech that adds value. -/
theorem truth_defence {gT gL ℓ : ℝ} (hbad : gT < ℓ) (hgood : 0 < gT + gL) :
    0 < 0 - (gT - ℓ) ∧ 0 - (gT + gL) < 0 :=
  ⟨by linarith, by linarith⟩

/-- **(004.38) Strict liability chills speech.** A speaker captures a share `s` of the value `V` of a statement; it
costs `c` to verify, and leaves a chance `π` of falsehood harming the target by `h`. If the statement is worth its
costs (`c + π h ≤ V`), but the speaker's share does not cover them (`s V < c + π h`), while it covers the verification
(`c ≤ s V`), then under strict liability the speaker does not publish (its net is negative) and under negligence (due
care met, no liability) it does: strict liability suppresses speech worth more than its costs. -/
theorem strict_chills {s V c π h : ℝ} (hval : c + π * h ≤ V) (hchill : s * V < c + π * h) (hneg : c ≤ s * V) :
    0 ≤ V - (c + π * h) ∧ s * V - (c + π * h) < 0 ∧ 0 ≤ s * V - c :=
  ⟨by linarith, by linarith, by linarith⟩

/-- **(004.38) Negligence lets some harmful speech through.** If a statement is worth less than its costs
(`V < c + π h`) but the speaker's share covers the verification (`c ≤ s V`), under negligence it is published. Which
error is larger depends on how much the speech is worth to others; speech about offices, a check under G, is worth
most. -/
theorem negligence_overpublishes {s V c π h : ℝ} (hharm : V < c + π * h) (hneg : c ≤ s * V) :
    V - (c + π * h) < 0 ∧ 0 ≤ s * V - c :=
  ⟨by linarith, by linarith⟩

end Defamation

/-! ## 7. Models (every axiom of `Lex.Axioms` holds; G3) -/

namespace M

open Lex.Worlds

/-! The builder (`mk`, `badMinority_mk`, `value_mk`, `justified_of_superior`, `superior_mk`) moved to
`Lex.Worlds` as `Worlds.Sym3`: the same contracts by definition. -/

open Worlds.Sym3 (mk badMinority_mk value_mk justified_of_superior superior_mk)

/-! ### Model DR1: development risk where care cannot change the risk -/

/-- Individual 0 is the producer, 1 and 2 are buyers. Law `true` (the defence): every being insures itself at the fair
premium 1. Law `false` (strict liability): the buyers are insured through the producer's liability at the same cost,
and the producer bears a loading of 1 on top. Care is the same under both. -/
def dr1σ (l : Bool) (b : Fin 3) : ℝ := if l then 1 else if b = 0 then 2 else 1

/-- The model's sufferings are not negative. -/
theorem dr1σ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ dr1σ l b := by
  unfold dr1σ
  split_ifs <;> norm_num

/-- Model DR1. -/
noncomputable abbrev dr1 : Contract (humans 3) := mk dr1σ dr1σ_nonneg

/-- **`OnlyInsures` is consistent** (model DR1, every axiom and G3): it holds, the defence is superior to strict
liability and justified, and strict liability is not justified. -/
theorem dr1_defence :
    BadMinority dr1 ∧ OnlyInsures dr1 true false ∧ dr1.Superior true false ∧ dr1.Justified true ∧
      ¬ dr1.Justified false := by
  have hO : OnlyInsures dr1 true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show -dr1σ false b ≤ -dr1σ true b
      fin_cases b <;> norm_num [dr1σ]
    · show -dr1σ false 0 < -dr1σ true 0
      norm_num [dr1σ]
  obtain ⟨hs, hn⟩ := devRisk_defence hO (Set.mem_univ _)
  exact ⟨badMinority_mk _ _, hO, hs, justified_of_superior hs, hn⟩

/-! ### Model DR2: care changes the risk (the premise is needed) -/

/-- Law `true` (the defence): the producer 0 takes no care, and buyer 1 bears a harm of 4. Law `false` (strict
liability): the producer takes care at a cost of 1, and no harm happens. -/
def dr2σ (l : Bool) (b : Fin 3) : ℝ := if l then (if b = 1 then 4 else 0) else if b = 0 then 1 else 0

/-- The model's sufferings are not negative. -/
theorem dr2σ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ dr2σ l b := by
  unfold dr2σ
  split_ifs <;> norm_num

/-- Model DR2. -/
noncomputable abbrev dr2 : Contract (humans 3) := mk dr2σ dr2σ_nonneg

/-- **`OnlyInsures` is needed** (model DR2, every axiom and G3): where care changes the risk, `OnlyInsures` fails,
strict liability is superior to the defence (every chooser weakly, the utilitarian strictly) and justified, and the
defence is not justified. -/
theorem dr2_needed :
    BadMinority dr2 ∧ ¬ OnlyInsures dr2 true false ∧ dr2.Superior false true ∧ dr2.Justified false ∧
      ¬ dr2.Justified true := by
  have hs : dr2.Superior false true := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have := hφ.1 (show (-4 : ℝ) ≤ -1 by norm_num)
      norm_num [dr2σ]
      linarith
    · norm_num [dr2σ]
  refine ⟨badMinority_mk _ _, fun hO => ?_, hs, justified_of_superior hs,
    Contract.not_justified_of_superior (Set.mem_univ _) hs⟩
  have := hO.no_better 0 1
  change -dr2σ false 1 ≤ -dr2σ true 1 at this
  norm_num [dr2σ] at this

/-! ### Model MW: make-whole damages -/

/-- Individual 0 is the injurer; 1 and 2 are potential victims, made whole under both laws. Law `true`: the injurer
takes care at a cost of 1. Law `false`: it takes none and pays insured damages costing it 3/2. -/
noncomputable def mwσ (l : Bool) (b : Fin 3) : ℝ := if b = 0 then (if l then 1 else 3 / 2) else 0

/-- The model's sufferings are not negative. -/
theorem mwσ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ mwσ l b := by
  unfold mwσ
  split_ifs <;> norm_num

/-- Model MW. -/
noncomputable abbrev mw : Contract (humans 3) := mk mwσ mwσ_nonneg

/-- **The make-whole hypothesis is consistent** (model MW, every axiom and G3): the victims have the same welfare
under both laws, the injurer is better off with care, and by `makeWhole_superior` the law with care is superior and
justified. -/
theorem mw_superior :
    BadMinority mw ∧ (∀ s b, b ≠ 0 → mw.welfare true s b = mw.welfare false s b) ∧ mw.Superior true false ∧
      mw.Justified true := by
  have hout : ∀ s b, b ≠ 0 → mw.welfare true s b = mw.welfare false s b := fun s b hb => by
    show -mwσ true b = -mwσ false b
    simp [mwσ, hb]
  have hs : mw.Superior true false := makeWhole_superior hout
    (fun s => by show -mwσ false 0 ≤ -mwσ true 0; norm_num [mwσ])
    ⟨0, by show -mwσ false 0 < -mwσ true 0; norm_num [mwσ]⟩
  exact ⟨badMinority_mk _ _, hout, hs, justified_of_superior hs⟩

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mk := Worlds.Sym3.mk
@[deprecated (since := "2026-12-11")] alias badMinority_mk := Worlds.Sym3.badMinority_mk
@[deprecated (since := "2026-12-11")] alias value_mk := Worlds.Sym3.value_mk
@[deprecated (since := "2026-12-11")] alias justified_of_superior := Worlds.Sym3.justified_of_superior
@[deprecated (since := "2026-12-11")] alias superior_mk := Worlds.Sym3.superior_mk

end M

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias minimizes_add_const := Torts.minimizes_add_const
@[deprecated (since := "2026-12-11")] alias minimizes_mul_const := Torts.minimizes_mul_const
@[deprecated (since := "2026-12-11")] alias risk_antitone_harm := Torts.risk_antitone_harm

end Lex.TortsII
