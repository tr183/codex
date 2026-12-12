/-
Lex.Remedies: interim relief, protection orders, coercive enforcement of non-money orders, contempt, and declaratory
relief. Its tool `loss_ratio`, `err_le` moved to the core (`Contract.loss_ratio`,
`Contract.err_le`; deprecated aliases here). Articles 003.61 and 003.62.

Imports: `Lex.Worlds` (the one-bad-actor model builder; it imports `Lex.Axioms`). Cited, not imported (no declaration of theirs is needed in a proof): Lex.CriminalProcedure (`detain_iff`,
`least_bond`: the detention threshold D/(D + H) of Courts K15b, of which the protection-order threshold below is the
same form), Lex.Contracts (`expectation_paretoBetter_specific`: V7(2), no compelled performance of contracts, not
re-derived), Lex.ContractsII (agreed sums, V7a, not re-derived), Lex.TortsII (damages, not re-derived), Lex.Litigation
(settlement), Lex.CriminalGeneral (the R14 boundary and R4(3): non-monetary sanctions only where a fine cannot deter),
Lex.Family, Lex.Adjudication, Lex.Property (V-property (5): property rules where bargaining is cheap).

Premises used throughout: I (a party chooses what is best for itself under the rule: I1, I2 of `Lex.Axioms`, used in
the clean models as "the party applies, complies or obstructs when that pays it"), G (bad actors exist and cannot be
told apart ex ante; G3 in every model), the malice and windfall rules (a bad applicant's gain from relief it is not
entitled to is not counted), and the veil. "Every chooser" means every increasing concave φ (Rawls and Harsanyi at
once). "Clean" means a statement about real numbers, or premise I applied to one party.

WHAT IS DERIVED

§0 Tool (now in the core: `Contract.err_le`, `Contract.loss_ratio`). `err_le`: for a concave chooser the loss of
value from a loss `x`, `φ 0 - φ (-x)`, grows at least in proportion to `x`; so if the expected size of one error is
at most another's and its harm is no larger, every chooser weighs it no more. `loss_ratio` is the one-line form.

§1 Interim relief (003.61): the Leubsdorf–Posner formula.
- `errGrant`, `errDeny`, `lp_threshold_iff`: granting relief costs, in expected error, `(1 - p) Hd` (the defendant's
  irreparable harm if the plaintiff turns out wrong), denying it `p Hp` (the plaintiff's irreparable harm if it turns out
  right); granting is the lower error cost exactly when `p > Hd / (Hp + Hd)` (Leubsdorf 1978; American Hospital Supply v.
  Hospital Products, 7th Cir. 1986). `lpErr_le`: the rule "grant iff `p Hp > (1 - p) Hd`" has the least expected error
  cost of every rule.
- `reparable_deny`: harm that final damages repair in full is no ground for relief (`Hp = 0`): irreparable harm is not a
  separate requirement but the measure `Hp` itself.
- `likelihood_rule_errs`, `likely_rule_errs`: a rigid "likely to succeed" requirement (Winter v. NRDC) denies where
  granting costs less (`p = 1/3`, `Hp = 3`, `Hd = 1`), and a likely plaintiff can still be the wrong one to protect
  (`p = 2/3`, `Hp = 1`, `Hd = 3`).
- `lp_every_chooser`, `lp_deny_every_chooser` (EVERY CHOOSER): where the formula's verdict also avoids the larger of the
  two harms, every chooser agrees with it. `lp_split`, `splitφ_chooser` (worked case): where the formula grants to avoid
  a likelier but smaller harm at the risk of a larger one, a concave chooser denies: the choosers split.
- Security (Lichtman 2003; ZPO 945). `full_liability_aligns`: if the plaintiff answers for the defendant's whole loss
  from relief that turns out wrong, its private gain from applying is the social gain: it applies exactly when relief
  is worth its error cost, using what only it knows about its case. `undercap_overapplies`: liability capped below the
  loss (a bond that caps recovery, FRCP 65(c); none at all) lets a plaintiff gain from relief that costs more than it
  saves. `least_security`: the security needed is only the shortfall of the plaintiff's reachable assets.
- Protection orders (Family; K15b form). `protection_threshold`: an order restricting a respondent pays exactly when
  the posterior of danger `q` exceeds `D / (D + H)`, the same form as pre-trial detention. `lighter_dominates`,
  `monitoring_example`: a lighter measure that prevents at least as much at no more cost is never worse; a lighter
  measure that prevents less can still be strictly better.

§2 Coercive enforcement of non-money orders; contempt (003.62).
- `Complies`, `least_fine`: a coercive fine per breach (astreinte, Zwangsgeld, civil contempt fine) secures compliance
  exactly when the expected fine is at least the gain from disobedience; the least such fine is `g / q`.
- `fine_fails_iff`: no fine the respondent can pay coerces it exactly when `q A < g`: coercive detention is a
  candidate only then (R4(3), the judgment-proof).
- `post`, `post_le`, `coercion_ends` (Bayesian): a respondent who complies with chance `ρ > 0` per period of detention
  if it is a complier, and never if it is a resister, is ever less likely to be a complier the longer it holds out;
  the value of a further period, `post t · ρ · V`, falls below its cost `D` from some period on. Coercive detention has
  a limit derived from its purpose. `inability_never`: a being that cannot comply (`ρ = 0`) is never detained for it.
- `nonPurgeable_neutral`, `purgeable_coerces`: a sanction the respondent cannot end by complying does not change its
  choice to comply; only a purgeable sanction coerces. A non-purgeable sanction is punishment for past conduct and
  falls under the R14 boundary and criminal procedure.
- `payee_creditor_iff`, `astreinte_obstructs`, `payee_neutral`: a coercive fine paid to the creditor gives it a gain
  from continued non-compliance whenever the fine exceeds its loss, and with imperfect detection (`q < 1`) the least
  coercive fine always does; paid to the public fund, the debtor's incentive is the same and the creditor's is neutral.
- `sure_beats_noisy` (EVERY CHOOSER): where enforcement can hand over the thing itself or obtain the act by substitute
  performance at the debtor's cost (ZPO 883, 887), the creditor gets its value for sure, which every chooser prefers to
  damages at a court's estimate with symmetric error.

§3 Declaratory relief (003.62).
- `declValue`, `declValue_nonneg`: the value of a declaration before acting (the value of information) is never
  negative. `declValue_pos`: positive when the question is uncertain and the party's decision turns on the answer.
  `declValue_certain`, `declValue_sameSign`: zero when the answer is known or would not change what the party does.
  The legal-interest requirement (ZPO 256 "Feststellungsinteresse", the "actual controversy" of 28 U.S.C. § 2201) is
  derived as: the declaration's value exceeds its cost.
- `common_estimate_settles`, `optimism_blocks`: once the legal question is declared, the parties' estimates agree and
  a settlement range always exists; diverging estimates can close it (Priest and Klein 1984; Lex.Litigation).

§4 General statements and models (every axiom of `Lex.Axioms` holds; G3 in each: three individuals, one bad actor per
state, `Lex.Worlds.buildOneBad`, welfare depending on the state).
- `Burdens`, `Burdens.not_justified`: a law that imposes a burden that buys nothing for any being is not justified
  (from `Contract.superior_of_paretoBetter`). Instances: relief obtained by a bad applicant without liability
  (`M.bond_superior`), coercive detention after it has stopped coercing (`M.cap_superior`).
- `M.lowP_grant`: relief on a likelihood of 1/3 is superior (every chooser weakly, the utilitarian strictly) and
  justified; denial is not justified. `M.split_needed`: with the larger harm on the defendant, neither law is superior: the
  premise `Hd ≤ Hp` of `lp_every_chooser` is needed. `M.bond_superior`, `M.bond_needed`: liability for wrongful relief
  is superior where bad applicants cannot be told apart, and not justified where the court can tell them apart and the
  security costs something. `M.cap_superior`, `M.cap_needed`: release when detention no longer coerces is superior;
  where detention still coerces and compliance is worth more than the detention costs, continuing is superior.

PREMISES INTRODUCED (each shown consistent and needed)
- `Hd ≤ Hp` (for `lp_every_chooser`): consistent (`M.lowP_grant`); needed (`M.split_needed`).
- Applicants in the wrong cannot be told apart by the court (`Burdens` for the bond): consistent (`M.bond_superior`);
  needed (`M.bond_needed`).
- Futility of further detention (`Burdens` for the cap): consistent (`M.cap_superior`); needed (`M.cap_needed`).
- `ρ > 0` and a prior below one (for `coercion_ends`): needed (`inability_never` for `ρ = 0`; with prior one the
  posterior never falls); consistent (any `0 < ρ ≤ 1`, `0 ≤ π₀ < 1`).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. Interim relief where the formula grants to avoid a likelier, smaller harm at the risk of a larger one: the choosers
   split (`lp_split`, `M.split_needed`). DEFAULT below the veil: the Leubsdorf–Posner formula (the least expected error cost,
   `lpErr_le`), with the step-0 reading that a harm which is suffering counts at full weight whatever the standing.
2. The numbers: the limit of coercive detention (DEFAULT 6 months per order, the German figure (ZPO 802j(1), formerly
   913; to confirm), as a backstop to the derived futility test), the interval of review, the period within which an order made without hearing the
   respondent must be heard. Only their forms are derived.
3. Waiver of security for a plaintiff that cannot provide it: not derived (screening and access pull apart). DEFAULT:
   the court may reduce security where its own estimate of `p` makes the expected error cost small.

CHOICES MADE
- RM1: interim relief by the Leubsdorf–Posner formula, no separate "likely to succeed" or "irreparable harm" prong.
- RM2: strict liability for the defendant's loss from relief that turns out wrong, uncapped; security only for the
  shortfall of reachable assets.
- RM3: protection orders by the same threshold, the least restrictive sufficient measure, for every kind of respondent.
- RM4: coercive fines paid to the public fund, never to the creditor; the creditor's loss from delay is paid as damages.
- RM5: coercive detention only where no payable fine coerces, only while it still coerces, never for inability, with a
  fixed maximum as backstop. Note: this decides against detention for civil contempt without limit, and against an
  absolute bar on detention to enforce a non-money order.
- RM6: a sanction that cannot be purged is criminal and needs criminal procedure.
- RM7: declaratory relief wherever its value exceeds its cost.
-/
import Lex.Worlds

open Finset

namespace Lex.Remedies

/-! ## §0. The tool: `Contract.loss_ratio` and `Contract.err_le` (moved there from this module):
a concave chooser weighs larger losses at least in proportion, so if the expected size of one error is
at most another's and its harm is no larger, every chooser weighs it no more. -/

/-! ## §1. Interim relief (003.61) -/

/-- The expected error cost of granting interim relief: with chance `1 - p` the plaintiff turns out wrong, and the
defendant has borne the irreparable harm `Hd` of the relief. -/
def errGrant (p Hd : ℝ) : ℝ := (1 - p) * Hd

/-- The expected error cost of denying interim relief: with chance `p` the plaintiff turns out right, and it has borne
the irreparable harm `Hp` of waiting for the judgment (harm that final damages do not repair). -/
def errDeny (p Hp : ℝ) : ℝ := p * Hp

/-- **The Leubsdorf–Posner threshold.** With harms not both zero, granting has the lower expected error cost exactly
when the plaintiff's chance of success exceeds `Hd / (Hp + Hd)`. The threshold is the form of Courts K15b
(`CriminalProcedure.detain_iff`, `D / (D + H)`). -/
theorem lp_threshold_iff {p Hp Hd : ℝ} (hs : 0 < Hp + Hd) :
    errGrant p Hd < errDeny p Hp ↔ Hd / (Hp + Hd) < p := by
  unfold errGrant errDeny
  rw [div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- The error cost of the formula's verdict: grant when granting errs less, else deny. -/
noncomputable def lpErr (p Hp Hd : ℝ) : ℝ :=
  if errGrant p Hd < errDeny p Hp then errGrant p Hd else errDeny p Hp

/-- **The formula has the least expected error cost of every rule.** Whatever a rule decides on a case (grant or
deny), its expected error cost is at least the formula's. -/
theorem lpErr_le (p Hp Hd : ℝ) (grant : Bool) :
    lpErr p Hp Hd ≤ if grant then errGrant p Hd else errDeny p Hp := by
  unfold lpErr
  split_ifs <;> linarith

/-- **Irreparable harm is the measure, not a prong.** Where final damages repair the plaintiff's harm in full
(`Hp = 0`: a solvent defendant, a harm a court can value), denying relief costs nothing in expected error, and
granting costs `(1 - p) Hd > 0` whenever the plaintiff may be wrong and the relief harms the defendant: deny. -/
theorem reparable_deny {p Hd : ℝ} (hp : p < 1) (hd : 0 < Hd) : errDeny p 0 < errGrant p Hd := by
  unfold errDeny errGrant
  have : 0 < (1 - p) * Hd := mul_pos (by linarith) hd
  linarith

/-- **A rigid "likely to succeed" requirement errs (worked case).** With `p = 1/3`, `Hp = 3`, `Hd = 1`, the plaintiff
is not likely to succeed, yet granting has the lower expected error cost (`2/3` against `1`). -/
theorem likelihood_rule_errs :
    (1 / 3 : ℝ) < 1 / 2 ∧ errGrant (1 / 3) 1 < errDeny (1 / 3) 3 := by
  unfold errGrant errDeny
  constructor <;> norm_num

/-- **Likelihood is not enough either (worked case).** With `p = 2/3`, `Hp = 1`, `Hd = 3`, the plaintiff is likely to
succeed and has an irreparable harm, yet denying has the lower expected error cost (`2/3` against `1`). -/
theorem likely_rule_errs :
    (1 / 2 : ℝ) < 2 / 3 ∧ (0 : ℝ) < 1 ∧ errDeny (2 / 3) 1 < errGrant (2 / 3) 3 := by
  unfold errGrant errDeny
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Every chooser grants where the formula grants and the larger harm is the plaintiff's.** The plaintiff and the
defendant are positions of equal chance. Granting leaves the defendant a loss `Hd` with chance `1 - p`; denying leaves
the plaintiff a loss `Hp` with chance `p`. If `Hd ≤ Hp` and `(1 - p) Hd ≤ p Hp`, every chooser values granting at
least as highly. -/
theorem lp_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {p Hp Hd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 ≤ Hd) (hdp : Hd ≤ Hp) (hlp : errGrant p Hd ≤ errDeny p Hp) :
    (p * φ (-Hp) + (1 - p) * φ 0) + φ 0 ≤ φ 0 + ((1 - p) * φ (-Hd) + p * φ 0) := by
  have := Contract.err_le hφ (by linarith) hp0 hd hdp hlp
  nlinarith [this]

/-- **Every chooser denies where the formula denies and the larger harm is the defendant's.** If `Hp ≤ Hd` and
`p Hp ≤ (1 - p) Hd`, every chooser values denying at least as highly as granting. -/
theorem lp_deny_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {p Hp Hd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpo : 0 ≤ Hp) (hpd : Hp ≤ Hd) (hlp : errDeny p Hp ≤ errGrant p Hd) :
    φ 0 + ((1 - p) * φ (-Hd) + p * φ 0) ≤ (p * φ (-Hp) + (1 - p) * φ 0) + φ 0 := by
  have := Contract.err_le hφ hp0 (by linarith) hpo hpd hlp
  nlinarith [this]

/-- A concave chooser that weighs losses beyond one three times as heavily: `min x (3 x + 2)`. -/
def splitφ (x : ℝ) : ℝ := min x (3 * x + 2)

/-- `splitφ` is a chooser: increasing and concave (the minimum of two increasing affine functions). -/
theorem splitφ_chooser : Chooser splitφ := by
  have hA : ConcaveOn ℝ Set.univ (fun x : ℝ => 3 * x + 2) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have e : a * (3 * x + 2) + b * (3 * y + 2) = 3 * (a * x + b * y) + 2 := by linear_combination 2 * hab
    linarith [e]
  exact ⟨fun x y h => min_le_min h (by linarith), (concaveOn_id convex_univ).inf hA⟩

/-- **The choosers split (worked case).** With `p = 2/3`, `Hp = 1`, `Hd = 3/2`, the formula grants (expected error
`1/2` against `2/3`), but the concave chooser `splitφ` values denying strictly higher: the larger harm is the
defendant's. -/
theorem lp_split :
    errGrant (2 / 3) (3 / 2) < errDeny (2 / 3) 1 ∧
      splitφ 0 + ((1 - 2 / 3) * splitφ (-(3 / 2)) + 2 / 3 * splitφ 0) <
        (2 / 3 * splitφ (-1) + (1 - 2 / 3) * splitφ 0) + splitφ 0 := by
  unfold errGrant errDeny splitφ
  refine ⟨by norm_num, ?_⟩
  rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 3 * 0 + 2), min_eq_right (by norm_num : 3 * (-(3 / 2) : ℝ) + 2 ≤ -(3 / 2)),
    min_eq_left (by norm_num : (-1 : ℝ) ≤ 3 * -1 + 2)]
  norm_num

/-! ### Security for the defendant's loss -/

/-- The plaintiff's private net gain from applying for relief: it gains `Hp` with chance `p`, answers for `L` with
chance `1 - p` (the part of the defendant's loss it is liable for), and pays the cost `c` of applying. -/
def privateNet (p Hp c L : ℝ) : ℝ := p * Hp - (1 - p) * L - c

/-- The social net gain from an application: the plaintiff's harm avoided, less the defendant's expected loss and the
cost of applying. -/
def socialNet (p Hp Hd c : ℝ) : ℝ := p * Hp - (1 - p) * Hd - c

/-- **Full liability aligns (Lichtman).** A plaintiff liable for the defendant's whole loss from relief that turns out
wrong (`L = Hd`) has the social net gain as its private gain: it applies exactly when relief is worth its error cost,
judged by its own knowledge of its case. -/
theorem full_liability_aligns (p Hp Hd c : ℝ) : privateNet p Hp c Hd = socialNet p Hp Hd c := rfl

/-- **Capped liability lets bad applications pay.** If the plaintiff answers for less than the loss (`L < Hd`, a cap
at the bond, or no liability) and may be wrong (`p < 1`), there is a cost of applying at which applying pays the
plaintiff but costs society more than it saves. -/
theorem undercap_overapplies {p Hp Hd L : ℝ} (hp : p < 1) (hL : L < Hd) :
    ∃ c, 0 < privateNet p Hp c L ∧ socialNet p Hp Hd c < 0 := by
  have hgap : 0 < (1 - p) * (Hd - L) := mul_pos (by linarith) (by linarith)
  refine ⟨(p * Hp - (1 - p) * L + (p * Hp - (1 - p) * Hd)) / 2, ?_, ?_⟩
  · unfold privateNet; nlinarith [hgap]
  · unfold socialNet; nlinarith [hgap]

/-- **The least security is the shortfall.** With reachable assets `A`, security `S ≥ 0` makes the plaintiff answer for
the whole loss `Hd` (`min Hd (A + S) = Hd`) exactly from `S = max 0 (Hd - A)` on: no more need be required. -/
theorem least_security (A Hd : ℝ) :
    min Hd (A + max 0 (Hd - A)) = Hd ∧ ∀ S, 0 ≤ S → min Hd (A + S) = Hd → max 0 (Hd - A) ≤ S := by
  refine ⟨min_eq_left (by linarith [le_max_right 0 (Hd - A)]), fun S hS h => max_le hS ?_⟩
  have : Hd ≤ A + S := by rw [← h]; exact min_le_right _ _
  linarith

/-! ### Protection orders -/

/-- **Protection orders: the same threshold.** An order restricting a respondent costs it `D` (its lawful liberty) if it
is not dangerous, and prevents a harm `H` to the petitioner if it is (posterior `q`); the order lowers the expected
cost exactly when `q > D / (D + H)` (Lex.CriminalProcedure's detention threshold; a dangerous respondent's loss of the
chance to harm is malice and is not counted). -/
theorem protection_threshold {q D H : ℝ} (hs : 0 < H + D) :
    errGrant q D < errDeny q H ↔ D / (H + D) < q :=
  lp_threshold_iff hs

/-- The expected cost of a protective measure that costs a respondent who is not dangerous `D` and prevents a share
`e` of the harm `H` that a dangerous one would do (posterior of danger `q`). -/
def measureCost (q D e H : ℝ) : ℝ := (1 - q) * D + q * (1 - e) * H

/-- **The least restrictive sufficient measure.** A measure that prevents at least as much (`e₂ ≤ e₁`) at no more cost
to the respondent (`D₁ ≤ D₂`) never costs more. -/
theorem lighter_dominates {q D₁ D₂ e₁ e₂ H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hD : D₁ ≤ D₂)
    (he : e₂ ≤ e₁) : measureCost q D₁ e₁ H ≤ measureCost q D₂ e₂ H := by
  unfold measureCost
  have h1 : (1 - q) * D₁ ≤ (1 - q) * D₂ := mul_le_mul_of_nonneg_left hD (by linarith)
  have h2 : q * (1 - e₁) * H ≤ q * (1 - e₂) * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0) hH
  linarith

/-- **A lighter measure can beat the strongest (worked case).** With `q = 1/2`, `H = 10`: exclusion from the home
(prevents all, costs 6) has expected cost 3; monitoring (prevents nine tenths, costs 1) has expected cost 1. -/
theorem monitoring_example : measureCost (1 / 2) 1 (9 / 10) 10 < measureCost (1 / 2) 6 1 10 := by
  unfold measureCost
  norm_num

/-! ## §2. Coercive enforcement of non-money orders; contempt (003.62) -/

/-- A respondent facing a fine `f` per breach, detected with chance `q`, complies when the expected fine is at least
its gain `g` from disobeying. -/
def Complies (q f g : ℝ) : Prop := g ≤ q * f

/-- **The least coercive fine.** With detection chance `q > 0`, the fine `g / q` coerces, and every fine that coerces
is at least `g / q` (proportionality: no more than is needed). -/
theorem least_fine {q g : ℝ} (hq : 0 < q) : Complies q (g / q) g ∧ ∀ f, Complies q f g → g / q ≤ f := by
  refine ⟨by unfold Complies; rw [mul_div_cancel₀ _ hq.ne'], fun f hf => ?_⟩
  unfold Complies at hf
  rw [div_le_iff₀ hq]
  linarith

/-- **When no fine coerces.** A respondent with reachable assets `A` pays at most `min f A`. No fine coerces it
exactly when `q A < g`. Only then is coercive detention a candidate (Chapter 4, R4(3): non-monetary measures only for
those a fine cannot move). -/
theorem fine_fails_iff {q A g : ℝ} (hq : 0 ≤ q) : (∀ f, ¬ g ≤ q * min f A) ↔ q * A < g := by
  constructor
  · intro h
    by_contra hc
    exact h A (by rw [min_self]; linarith)
  · intro h f hf
    have : q * min f A ≤ q * A := mul_le_mul_of_nonneg_left (min_le_right _ _) hq
    linarith

/-- The posterior that a respondent who has held out `t` periods is a complier: prior `π₀`, and a complier complies
in each period of detention with chance `ρ`, a resister never. -/
noncomputable def post (π₀ ρ : ℝ) (t : ℕ) : ℝ := π₀ * (1 - ρ) ^ t / (π₀ * (1 - ρ) ^ t + (1 - π₀))

/-- The posterior is at most `π₀ (1 - ρ)^t / (1 - π₀)`. -/
theorem post_le {π₀ ρ : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ1 : ρ ≤ 1) (t : ℕ) :
    post π₀ ρ t ≤ π₀ * (1 - ρ) ^ t / (1 - π₀) := by
  unfold post
  have hp : 0 ≤ (1 - ρ) ^ t := pow_nonneg (by linarith) t
  have hn : 0 ≤ π₀ * (1 - ρ) ^ t := mul_nonneg h0 hp
  exact div_le_div_of_nonneg_left hn (by linarith) (by linarith)

/-- **Coercive detention ends (Bayesian).** If a complier complies with chance `ρ > 0` in each period and the prior
that the respondent is a complier is below one, then from some period on the value of a further period of detention
(the chance it brings compliance, `post t · ρ`, times the value `V` of compliance to the creditor) is below its cost
`D > 0` to the detained being. Detention to coerce has a limit derived from its purpose: once it no longer coerces it
is punishment. -/
theorem coercion_ends {π₀ ρ V D : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hV : 0 ≤ V)
    (hD : 0 < D) : ∃ T : ℕ, ∀ t, T ≤ t → post π₀ ρ t * ρ * V < D := by
  have hlim : Filter.Tendsto (fun t : ℕ => π₀ * (1 - ρ) ^ t / (1 - π₀) * ρ * V) Filter.atTop (nhds 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ)
      (by linarith : 1 - ρ < 1)).const_mul π₀).div_const (1 - π₀)).mul_const ρ |>.mul_const V
    simpa using h
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hD))
  refine ⟨T, fun t ht => lt_of_le_of_lt ?_ (hT t ht)⟩
  have := post_le h0 h1 hρ1 t
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hρ0.le) hV

/-- **No detention for inability.** A being that cannot comply (`ρ = 0`) gains the creditor nothing by its detention:
every period's value is `-D < 0`. -/
theorem inability_never {π₀ V D : ℝ} (hD : 0 < D) (t : ℕ) : post π₀ 0 t * 0 * V - D < 0 := by
  simp only [mul_zero, zero_mul, zero_sub, neg_lt_zero]
  exact hD

/-- **A sanction that cannot be purged does not coerce.** If the sanction `s` falls whether or not the respondent now
complies, the difference between complying (`uc`) and not (`un`) is unchanged by it. -/
theorem nonPurgeable_neutral (uc un s : ℝ) : (uc - s) - (un - s) = uc - un := by ring

/-- **A purgeable sanction coerces.** If the sanction `s` falls only on continued disobedience, complying is at least as
good for the respondent exactly when the sanction is at least its gain from disobeying. -/
theorem purgeable_coerces (uc un s : ℝ) : un - s ≤ uc ↔ un - uc ≤ s := by
  constructor <;> intro h <;> linarith

/-- **A fine paid to the creditor rewards obstruction.** If a coercive fine `F` per period of non-compliance goes to
the creditor, whose loss from the non-compliance is `ℓ`, the creditor gains from non-compliance exactly when `F > ℓ`. -/
theorem payee_creditor_iff (F ℓ : ℝ) : 0 < F - ℓ ↔ ℓ < F := sub_pos

/-- **With imperfect detection the least coercive fine always exceeds the loss it enforces.** If detection is
uncertain (`0 < q < 1`) and the debtor's gain from disobedience is at least the creditor's loss (`0 < ℓ ≤ g`), the
least coercive fine `g / q` exceeds `ℓ`: paid to the creditor (the French astreinte), it rewards the creditor for
non-compliance. -/
theorem astreinte_obstructs {q g ℓ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hℓ : 0 < ℓ) (hg : ℓ ≤ g) : ℓ < g / q := by
  rw [lt_div_iff₀ hq0]
  nlinarith

/-- **Paid to the fund, the fine coerces as well and rewards no one.** The debtor pays the fine either way, so its
choice is unchanged by the payee; the creditor's gain from non-compliance is then `-ℓ ≤ 0`. -/
theorem payee_neutral {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (uc un F : ℝ) :
    (uc - (un - F) = uc - (un - F)) ∧ -ℓ ≤ 0 := ⟨rfl, by linarith⟩

/-- **Handing over beats damages at an estimate, every chooser.** Where enforcement can give the creditor the thing
itself, or the act by substitute performance at the debtor's cost (ZPO 883, 887), the creditor gets its value `v` for
sure; damages at a court's estimate `v ± e` with symmetric error are worth less to every chooser (Jensen). -/
theorem sure_beats_noisy {φ : ℝ → ℝ} (hφ : Chooser φ) {v e : ℝ} (he : 0 ≤ e) :
    (φ (v + e) + φ (v - e)) / 2 ≤ φ v := by
  rcases he.eq_or_lt with h | h
  · subst h; simp
  · have hc := Contract.chord hφ.2 (u := v - e) (t := v) (v := v + e) (by linarith) (by linarith)
    have e1 : v + e - v = e := by ring
    have e2 : v - (v - e) = e := by ring
    have e3 : v + e - (v - e) = 2 * e := by ring
    rw [e1, e2, e3] at hc
    have : e * (φ (v - e) + φ (v + e)) ≤ e * (2 * φ v) := by linarith
    have := le_of_mul_le_mul_left this h
    linarith

/-! ## §3. Declaratory relief (003.62) -/

/-- The value of a declaration before acting. With chance `q` the act is lawful and acting is worth `x` to society;
with chance `1 - q` it is unlawful and acting is worth `y` (its gain less the harm it does). Knowing the answer, one
acts only when acting is worth something; not knowing it, one acts on the average. -/
noncomputable def declValue (q x y : ℝ) : ℝ := q * max 0 x + (1 - q) * max 0 y - max 0 (q * x + (1 - q) * y)

/-- **A declaration is never worth less than nothing** (the value of information; Blackwell). -/
theorem declValue_nonneg {q x y : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ declValue q x y := by
  unfold declValue
  have hx := le_max_right 0 x
  have hy := le_max_right 0 y
  have hx0 := le_max_left 0 x
  have hy0 := le_max_left 0 y
  have : max 0 (q * x + (1 - q) * y) ≤ q * max 0 x + (1 - q) * max 0 y := by
    refine max_le ?_ ?_
    · exact add_nonneg (mul_nonneg h0 hx0) (mul_nonneg (by linarith) hy0)
    · exact add_le_add (mul_le_mul_of_nonneg_left hx h0) (mul_le_mul_of_nonneg_left hy (by linarith))
  linarith

/-- **A declaration has value where the question is open and the decision turns on it.** If the act may be lawful or
not (`0 < q < 1`), and acting is worth something if lawful (`x > 0`) and a loss if not (`y < 0`), the declaration's
value is positive. -/
theorem declValue_pos {q x y : ℝ} (h0 : 0 < q) (h1 : q < 1) (hx : 0 < x) (hy : y < 0) : 0 < declValue q x y := by
  unfold declValue
  rw [max_eq_right hx.le, max_eq_left hy.le]
  have : max 0 (q * x + (1 - q) * y) < q * x + (1 - q) * 0 := by
    refine max_lt (by nlinarith) ?_
    have : (1 - q) * y < 0 := mul_neg_of_pos_of_neg (by linarith) hy
    linarith
  linarith

/-- **No declaration where the answer is known.** If the act is surely lawful (`q = 1`) or surely unlawful (`q = 0`), a
declaration is worth nothing. -/
theorem declValue_certain (x y : ℝ) : declValue 1 x y = 0 ∧ declValue 0 x y = 0 := by
  unfold declValue
  constructor <;> simp

/-- **No declaration where the answer would not change the decision.** If acting is worth something either way, or a
loss either way, a declaration is worth nothing. -/
theorem declValue_sameSign {q x y : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ((0 ≤ x ∧ 0 ≤ y) → declValue q x y = 0) ∧ ((x ≤ 0 ∧ y ≤ 0) → declValue q x y = 0) := by
  unfold declValue
  constructor
  · rintro ⟨hx, hy⟩
    have : 0 ≤ q * x + (1 - q) * y := add_nonneg (mul_nonneg h0 hx) (mul_nonneg (by linarith) hy)
    rw [max_eq_right hx, max_eq_right hy, max_eq_right this]
    ring
  · rintro ⟨hx, hy⟩
    have : q * x + (1 - q) * y ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hx) (mul_nonpos_of_nonneg_of_nonpos (by linarith) hy)
    rw [max_eq_left hx, max_eq_left hy, max_eq_left this]
    ring

/-- **A common estimate leaves room to settle.** After the legal question is declared, both parties estimate the
judgment `J` with the same chance `p`; with trial costs `cP, cD ≥ 0`, the least the plaintiff accepts is at most the
most the defendant pays. -/
theorem common_estimate_settles {p J cP cD : ℝ} (hP : 0 ≤ cP) (hD : 0 ≤ cD) : p * J - cP ≤ p * J + cD := by
  linarith

/-- **Diverging estimates can block settlement.** If the plaintiff's estimate exceeds the defendant's by more than the
two trial costs, no settlement range exists (Priest and Klein): a declaration that brings the estimates together
removes this cause of trial. -/
theorem optimism_blocks {pP pD J cP cD : ℝ} (h : cP + cD < (pP - pD) * J) : pD * J + cD < pP * J - cP := by
  nlinarith

/-! ## §4. General statements -/

section General

variable {W : World} {C : Contract W}

/-- **Premise: a burden that buys nothing.** Law `l'` leaves no being better off than law `l` in any state and some
being worse off in some state. Its instances here: relief obtained by a bad applicant that a liable applicant would
not have sought (the applicant's gain from it is malice or a windfall, which the veil does not count), and coercive
detention continued after it has stopped coercing. It is `Contract.ParetoBetter C l l'` with its two parts named for
this use (`Burdens.superior` goes through it); it is kept as a structure because replacing it would change the
statements of this module's theorems. -/
structure Burdens (C : Contract W) (l l' : C.Law) : Prop where
  no_better : ∀ s b, C.welfare l' s b ≤ C.welfare l s b
  some_worse : ∃ s b, C.welfare l' s b < C.welfare l s b

/-- **A law with a burden that buys nothing is not justified** (every chooser weakly, the utilitarian strictly): the
law without the burden is superior, whenever it is feasible. -/
theorem Burdens.not_justified {l l' : C.Law} (hp : Burdens C l l') (hl : l ∈ C.feasible) : ¬ C.Justified l' :=
  Contract.not_justified_of_superior hl (Contract.superior_of_paretoBetter ⟨hp.no_better, hp.some_worse⟩)

/-- The law without the burden is superior. -/
theorem Burdens.superior {l l' : C.Law} (hp : Burdens C l l') : C.Superior l l' :=
  Contract.superior_of_paretoBetter ⟨hp.no_better, hp.some_worse⟩

end General

/-! ## §5. Models: every axiom of `Lex.Axioms` holds, G3 in each -/

namespace M

open Lex.Worlds

/-- **The model builder of this module**: three individuals, one bad actor per state (`Worlds.buildOneBad`), two laws
(`true` and `false`), the welfare `-σ l s b` depending on the state, no conduct to choose (`Unit`), no malice. Every
axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) :=
  buildOneBad (n := 3) (by norm_num) Bool Unit σ hσ (fun _ _ _ => ())
    (fun l s b _ => -σ l s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

/-- **G3 holds in these models**: three actors, each bad with chance one third. -/
theorem badMinority_mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : BadMinority (mk σ hσ) :=
  oneBad_badMinority (by norm_num) le_rfl

/-- What a law is worth to a chooser in these models: every state and every being has weight one. -/
theorem value_mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mk σ hσ).value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

/-- In a two-law model, a law superior to the other is justified. -/
theorem justified_of_superior {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l : Bool}
    (h : (mk σ hσ).Superior l (!l)) : (mk σ hσ).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l' <;> first | exact Contract.superior_irrefl _ hs | exact Contract.superior_asymm h hs

/-- A law superior to the other in these models, from the sums of the nine welfare levels: every chooser weakly
prefers the first, the utilitarian strictly. -/
theorem superior_mk {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l l' : Bool}
    (h : ∀ φ, Chooser φ → ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l' s b) ≤ ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b))
    (hid : ∑ s : Fin 3, ∑ b : Fin 3, -σ l' s b < ∑ s : Fin 3, ∑ b : Fin 3, -σ l s b) :
    (mk σ hσ).Superior l l' := by
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_mk, value_mk]; exact h φ hφ
  · rw [value_mk, value_mk]; exact hid

/-- A law is not superior to another if some chooser strictly prefers the other. -/
theorem not_superior_mk {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l l' : Bool} {φ : ℝ → ℝ}
    (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) < ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l' s b)) :
    ¬ (mk σ hσ).Superior l l' := by
  intro hs
  obtain ⟨T, hT⟩ := (hs.1 φ hφ).exists
  rw [value_mk, value_mk] at hT
  linarith

/-! ### Model LOWP: relief on a likelihood of one third -/

/-- Individual 0 is the plaintiff, 1 the defendant, 2 a bystander. The plaintiff is right only in state 1 (the
defendant is the bad actor): `p = 1/3`. In state 0 the plaintiff is bad and its claim false; in state 2 the dispute is
honest and the defendant right. Law `true` (grant on the formula): the defendant bears `Hd = 1` in states 0 and 2.
Law `false` (deny): the plaintiff bears `Hp = 3` in state 1. -/
def lowσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 ∧ s ≠ 1 then 1 else 0) else (if b = 0 ∧ s = 1 then 3 else 0)

/-- The model's sufferings are not negative. -/
theorem lowσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ lowσ l s b := by
  unfold lowσ; split_ifs <;> norm_num

/-- Model LOWP. -/
noncomputable abbrev lowP : Contract (humans 3) := mk lowσ lowσ_nonneg

/-- **Relief on a likelihood of one third (model LOWP, every axiom and G3).** Granting is superior to denying (every
chooser weakly, by `Contract.loss_ratio`; the utilitarian strictly) and justified; denying is not justified. The premise
`Hd ≤ Hp` of `lp_every_chooser` is consistent. -/
theorem lowP_grant : BadMinority lowP ∧ lowP.Superior true false ∧ lowP.Justified true ∧ ¬ lowP.Justified false := by
  have hs : lowP.Superior true false := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have lr := Contract.loss_ratio hφ (a := 1) (b := 3) (by norm_num) (by norm_num)
      have hm : φ (-3) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [Fin.sum_univ_three]
      norm_num [lowσ]
      linarith
    · simp only [Fin.sum_univ_three]
      norm_num [lowσ]
  exact ⟨badMinority_mk _ _, hs, justified_of_superior hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

/-! ### Model SPLIT: the larger harm on the defendant -/

/-- The plaintiff is right in states 1 and 2 (`p = 2/3`), wrong in state 0 (it is the bad actor). Law `true` (grant):
the defendant bears `Hd = 3/2` in state 0. Law `false` (deny): the plaintiff bears `Hp = 1` in states 1 and 2. -/
noncomputable def splitσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 ∧ s = 0 then 3 / 2 else 0) else (if b = 0 ∧ s ≠ 0 then 1 else 0)

/-- The model's sufferings are not negative. -/
theorem splitσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ splitσ l s b := by
  unfold splitσ; split_ifs <;> norm_num

/-- Model SPLIT. -/
noncomputable abbrev split : Contract (humans 3) := mk splitσ splitσ_nonneg

/-- **The premise `Hd ≤ Hp` is needed (model SPLIT, every axiom and G3).** The utilitarian strictly prefers granting
(the formula's verdict), the chooser `splitφ` strictly prefers denying: neither law is superior, and both are
justified. The choosers split; the formula is a DEFAULT here. -/
theorem split_needed : BadMinority split ∧ ¬ split.Superior true false ∧ ¬ split.Superior false true ∧
    split.Justified true ∧ split.Justified false := by
  have h1 : ¬ split.Superior true false := by
    refine not_superior_mk splitφ_chooser ?_
    simp only [Fin.sum_univ_three]
    norm_num [splitφ, splitσ, min_def]
  have h2 : ¬ split.Superior false true := by
    refine not_superior_mk chooser_id ?_
    simp only [Fin.sum_univ_three]
    norm_num [splitσ]
  refine ⟨badMinority_mk _ _, h1, h2, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩⟩
  · cases l'
    · exact h2 hs
    · exact Contract.superior_irrefl _ hs
  · cases l'
    · exact Contract.superior_irrefl _ hs
    · exact h1 hs

/-! ### Models BOND: liability for wrongful relief -/

/-- Individual 0 is an applicant, 1 the defendant. In state 0 the applicant is bad and its claim false. Law `true`
(strict liability for the defendant's loss): the bad applicant does not apply (`full_liability_aligns`). Law `false`
(no liability): it applies, the court cannot tell it from an honest one, relief is granted, and the defendant bears 1.
The applicant's gain from that relief is malice, not counted. -/
def bondσ (l : Bool) (s b : Fin 3) : ℝ := if l then 0 else (if s = 0 ∧ b = 1 then 1 else 0)

/-- The model's sufferings are not negative. -/
theorem bondσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ bondσ l s b := by
  unfold bondσ; split_ifs <;> norm_num

/-- Model BOND. -/
noncomputable abbrev bond : Contract (humans 3) := mk bondσ bondσ_nonneg

/-- **Liability for wrongful relief (model BOND, every axiom and G3).** The premise `Burdens` holds; liability is
superior and justified; no liability is not justified. -/
theorem bond_superior : BadMinority bond ∧ Burdens bond true false ∧ bond.Superior true false ∧
    bond.Justified true ∧ ¬ bond.Justified false := by
  have hB : Burdens bond true false := by
    refine ⟨fun s b => ?_, ⟨0, 1, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -bondσ false s b ≤ -bondσ true s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [bondσ]
      exact key s b
    · show -bondσ false 0 1 < -bondσ true 0 1
      norm_num [bondσ]
  exact ⟨badMinority_mk _ _, hB, hB.superior, justified_of_superior hB.superior,
    hB.not_justified (Set.mem_univ _)⟩

/-- The court can tell a false claim from a true one, so no wrongful relief is granted under either law; security
costs an honest applicant 1/2 in every state (law `true`), and nothing without it (law `false`). -/
noncomputable def bond2σ (l : Bool) (_s b : Fin 3) : ℝ := if l ∧ b = 0 then 1 / 2 else 0

/-- The model's sufferings are not negative. -/
theorem bond2σ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ bond2σ l s b := by
  unfold bond2σ; split_ifs <;> norm_num

/-- Model BOND2. -/
noncomputable abbrev bond2 : Contract (humans 3) := mk bond2σ bond2σ_nonneg

/-- **The premise is needed (model BOND2, every axiom and G3).** Where the court can tell bad applicants apart and
security costs something, required security is a burden that buys nothing: it is not justified, and the law without
it is. -/
theorem bond_needed : BadMinority bond2 ∧ Burdens bond2 false true ∧ bond2.Justified false ∧
    ¬ bond2.Justified true := by
  have hB : Burdens bond2 false true := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -bond2σ true s b ≤ -bond2σ false s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [bond2σ]
      exact key s b
    · show -bond2σ true 0 0 < -bond2σ false 0 0
      norm_num [bond2σ]
  exact ⟨badMinority_mk _ _, hB, justified_of_superior hB.superior, hB.not_justified (Set.mem_univ _)⟩

/-! ### Models CAP: the limit of coercive detention -/

/-- Individual 0 is detained to coerce, 1 the creditor. Detention has stopped coercing: the creditor bears its loss 1
either way. Law `true` (release when futile): nothing more. Law `false` (no limit): the detained being bears a further
1. -/
def capσ (l : Bool) (_s b : Fin 3) : ℝ := if b = 1 then 1 else if b = 0 ∧ l = false then 1 else 0

/-- The model's sufferings are not negative. -/
theorem capσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ capσ l s b := by
  unfold capσ; split_ifs <;> norm_num

/-- Model CAP. -/
noncomputable abbrev cap : Contract (humans 3) := mk capσ capσ_nonneg

/-- **Release when detention no longer coerces (model CAP, every axiom and G3).** Detention without limit is a burden
that buys nothing: release is superior and justified; detention without limit is not justified. -/
theorem cap_superior : BadMinority cap ∧ Burdens cap true false ∧ cap.Justified true ∧ ¬ cap.Justified false := by
  have hB : Burdens cap true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -capσ false s b ≤ -capσ true s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [capσ]
      exact key s b
    · show -capσ false 0 0 < -capσ true 0 0
      norm_num [capσ]
  exact ⟨badMinority_mk _ _, hB, justified_of_superior hB.superior, hB.not_justified (Set.mem_univ _)⟩

/-- Detention still coerces. Law `false` (continue): the detained being complies at its cost 1. Law `true` (release):
it does not comply, and the creditor bears its loss 2. -/
def cap2σ (l : Bool) (_s b : Fin 3) : ℝ := if l then (if b = 1 then 2 else 0) else (if b = 0 then 1 else 0)

/-- The model's sufferings are not negative. -/
theorem cap2σ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ cap2σ l s b := by
  unfold cap2σ; split_ifs <;> norm_num

/-- Model CAP2. -/
noncomputable abbrev cap2 : Contract (humans 3) := mk cap2σ cap2σ_nonneg

/-- **Futility is needed (model CAP2, every axiom and G3).** Where detention still coerces and compliance is worth
more to the creditor than it costs the detained being, continuing is superior (every chooser weakly, the utilitarian
strictly) and justified, and release is not justified. -/
theorem cap_needed : BadMinority cap2 ∧ cap2.Superior false true ∧ cap2.Justified false ∧ ¬ cap2.Justified true := by
  have hs : cap2.Superior false true := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have h1 : φ (-2) ≤ φ (-1) := hφ.1 (by norm_num)
      have h2 : φ (-1) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [Fin.sum_univ_three]
      norm_num [cap2σ]
      linarith
    · simp only [Fin.sum_univ_three]
      norm_num [cap2σ]
  exact ⟨badMinority_mk _ _, hs, justified_of_superior hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

end M

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias loss_ratio := Contract.loss_ratio
@[deprecated (since := "2026-12-11")] alias err_le := Contract.err_le

end Lex.Remedies
