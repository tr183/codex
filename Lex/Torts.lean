/-
Lex.Torts: liability for accidents and harm. Groundwork for the civil-law chapter (torts: negligence and strict
liability, the Hand rule).

Premises used: I (self-interest: an injurer, or the controller of an AI, chooses care and activity to minimize its own
cost under the liability rule; I1 and I2 of `Lex.Axioms`), G (some actors are bad; a bad actor's welfare counts, its
gain from malice does not), and the veil (one may be the injurer or the victim). AIs and robots hold positions as
injurers and as victims: nothing below depends on a being's kind, and the models put an AI in a robot in both roles.

**What is derived.**

In clean economic models (hypotheses on real functions; no veil). Care levels are any type (finite where a best
response must exist), or the reals where derivatives are used.
- (a) Unilateral accidents (Shavell). `none_minimal`, `none_inefficient`: under no liability the injurer takes minimal
  care, which is inefficient when care pays. `strict_iff`: under strict liability its best responses are exactly the
  efficient care levels. `hand_iff`: the Hand rule (negligent iff some untaken precaution costs less than the expected
  harm it prevents, `B < P L`) finds exactly the inefficient care. `hand_rule`: under negligence by the Hand rule a best
  response exists and every best response is efficient (no order on care, no monotonicity). `negligence_efficient`:
  with due care set at the efficient level, due care is a best response and every best response is efficient (Brown
  1973). `hand_margin`: `B = P L` at the margin at an efficient care level; `hand_marginal_below`: with a convex social
  cost, `B < P L` at the margin means care below every efficient level.
- (b) Bilateral care. `negligence_bilateral`, `contributory_bilateral`: under negligence, and under strict liability
  with a contributory-negligence defense, the efficient pair is a Nash equilibrium and every Nash equilibrium is
  efficient (one general lemma, `dueCare_nash` and `dueCare_efficient`, with the roles swapped).
  `strict_victim_care`, `strict_bilateral_inefficient`: under strict liability alone the victim takes no care, and no
  equilibrium is efficient when the victim's care pays.
- (c) Activity levels. `activity_excess`: whoever does not bear the residual harm carries the activity at least as far
  as is efficient (monotone comparative statics, no smoothness). `activity_strict`: strictly further, with a strict loss
  of welfare. `negligence_joint`: under negligence the injurer takes due care and sets its activity as if there were no
  residual harm. `strict_activity_iff`: under strict liability the injurer's payoff is the social welfare.
  `quad_activity`: a worked case (excess `r`, loss `r²/2`). `strict_victim_activity`: under strict liability the
  victims' activity is excessive, so no rule gets both parties' activity levels right.
- (d) Insurance, judgment-proof injurers, malice. `rated_premium_iff`: care-rated premiums keep deterrence;
  `flat_premium_iff`: flat premiums do not (moral hazard). `judgmentProof_more_risk`: an injurer with assets below the
  harm leaves at least the efficient accident risk; `judgmentProof_inefficient`: strictly inefficient where care still
  changes the risk; `judgmentProof_assetless`: no assets is no liability; `minimumAssets_iff`,
  `mandatoryInsurance_iff`: minimum assets, or mandatory insurance at rated premiums, restore efficient care;
  `judgmentProof_example`. `fair_insurance`, `fair_insurance_strict`, `full_compensation`: every concave chooser prefers
  fair insurance, and full compensation, to bearing the risk. `malice_and_damages`: compensatory damages give the right
  incentive for acts whose gains the veil counts, but deter malice only up to the harm, and not at all beyond the
  injurer's assets.
- (e) AI and robot harm. `aiOnly_inefficient`, `aiOnly_activity`: liability on an AI without assets leaves its
  controller choosing no care and too much activity; `controller_insured_iff`: under strict liability of the controller
  with mandatory insurance, the controller's payoff is the social welfare.

From the veil, in the general axiom system (any world, any contract). Every chooser weakly prefers the law named
superior; the chooser who prefers it strictly is named.
- `full_insurance_superior`: a law giving each being its expectation for sure is superior to one under which some
  being bears risk (strictly: a maximin-type chooser, `min (·, t)`).
- Under premise R (reciprocal risk): `reciprocal_prefers`, `reciprocal_superior` (strictly: the utilitarian),
  `reciprocal_superior_of_risk` (strictly: a maximin-type chooser). With I1 and I2:
  - (a) `noLiability_not_justified`: no liability is rejected in favour of insured strict liability (utilitarian
    strictly);
  - (b) `strictAlone_not_justified`: strict liability without a defense is rejected when the victim's care pays;
  - (c) `negligence_activity_not_justified`: negligence is rejected where activity levels matter;
  - (d) `assetless_not_justified`: liability of an injurer without assets (an AI, say) is rejected in favour of
    mandatory insurance; `uninsured_not_justified`: uninsured liability, or negligence leaving victims the residual harm
    uninsured, is rejected (maximin-type chooser strictly);
  - the core's `Contract.justified_congr` (formerly `justified_of_same_welfare` here): insured strict liability
    and negligence with first-party insurance tie where activity levels do not matter.
- Under premise O (compensation by a better-off payer): `Compensation.gap_nonneg` (Pigou–Dalton with chances and
  risk: every chooser approves a compensating transfer that the utilitarian approves; stated with the core's
  `Contract.delta`, formerly called `gap` here), `payer_superior`, and (e)
  `controller_superior`: strict liability of an AI's controller with mandatory insurance is superior to liability on
  the AI alone (utilitarian strictly).

**Premises introduced.**
- `Reciprocal C G l base k` (premise R): under `l` each being of `G` expects its `base` less the per-being cost of the
  accidents, as when each is as likely to injure as to be injured. Consistent (`Models.modelA_reciprocal`, model D);
  needed (`Models.modelB_reciprocity_needed`: every other hypothesis of `noLiability_not_justified` holds, and no
  liability is justified; `Models.modelB_not_reciprocal`).
- `Compensation C l l' k R y d` (premise O): the payer is no worse off after paying than those it compensates.
  Consistent (`Models.modelC_compensation`); needed (`Models.modelB_order_needed`).
- `Insured C G l' base k'` describes the insured law's outcome (premiums and full compensation); it is not a premise
  about the world. Realized in models A and D.
- Clean-model hypotheses, stated inline: costly care (`StrictMono c` or `Monotone c`), care pays, more care never
  raising the chance of an accident (`Antitone π`), harm not negative, residual harm positive for (c), derivatives
  where marked. For (e): the controller sets care and activity (I1 applies to it), the AI's assets are below the harm,
  insurers can rate premiums on care and activity, and the controller and those it may harm have equal standing per
  being (`chance v = chance k`).
All models are `Contract`s over a three-being world (an individual, an AI in a robot, a second individual), so all
the axioms of `Lex.Axioms` hold in them.

**Not derivable, and the suggested priority rules.**
1. Strict liability against negligence where both parties' activity levels matter: each rule leaves one party's
   activity excessive (`activity_excess`, `strict_victim_activity`), and which loss is larger is an empirical matter.
   Suggested: a tie-break below the veil, "the residual harm falls on the party whose activity level matters more":
   strict liability for abnormally dangerous activities and for autonomous AIs and robots (the controller sets the
   activity level), negligence elsewhere.
2. Liability where the risk is neither reciprocal nor borne by a better-off payer (model B): the veil does not reject
   no liability; the utilitarian wants liability, a maximin-type chooser does not when the injurer is the worst-off.
   Suggested: a tie-break below the veil for liability (insured strict liability or negligence), since its gain in
   deterrence is certain, with the distribution left to the safety net (`Lex.MarketFailures` (f)). Left to the legislator.
3. Damages for malice: compensatory damages are derived only for harm whose gains the veil counts; deterring
   intentional harm needs sanctions scaled to the gain, which is criminal law's (`Lex.Proportionality`).
-/
import Lex.Axioms

open Finset Filter

namespace Lex.Torts

open Contract (expect mass jensen_states not_justified_of_superior not_superior_of_lt superior_irrefl superior_asymm
  justified_congr gain_loss exists_selfish delta eventually_value_sub prefers_of_delta superior_of_delta)

/-! ## 1. Unilateral accidents (Shavell) -/

section Unilateral

variable {X : Type*}

/-- **The social cost of care `x`**: what the care costs the injurer, `c x`, plus the expected harm, the chance of an
accident `π x` times the harm `h`. -/
def socialCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + π x * h

/-- **Efficient care**: care that minimizes the social cost. -/
def EfficientCare (c π : X → ℝ) (h : ℝ) (x : X) : Prop := Minimizes (socialCost c π h) x

/-- **(a) No liability: the injurer takes minimal care.** Under no liability the injurer pays only for its own care,
`c`. If care is costly (`c` strictly increasing in the care level, whose least element `⊥` is no care), the one care
level that minimizes the injurer's cost is minimal care. -/
theorem none_minimal [LinearOrder X] [OrderBot X] {c : X → ℝ} (hc : StrictMono c) {x : X} :
    Minimizes c x ↔ x = ⊥ := by
  constructor
  · intro hx
    by_contra hne
    exact absurd (hx ⊥) (not_le.2 (hc (bot_lt_iff_ne_bot.2 hne)))
  · rintro rfl y
    exact hc.monotone bot_le

/-- **(a) No liability is inefficient when care pays.** If care is costly and some care level has a lower social cost
than no care, the care the injurer chooses under no liability is not efficient. -/
theorem none_inefficient [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {x : X} (hx : Minimizes c x) :
    ¬ EfficientCare c π h x := by
  rw [(none_minimal hc).1 hx]
  obtain ⟨y, hy⟩ := hpays
  exact fun he => absurd (he y) (not_le.2 hy)

/-- **(a) Strict liability gives efficient care.** Under strict liability the injurer pays for its care and for the
harm it causes, so its expected cost is the social cost: it minimizes its own cost exactly when its care is
efficient. -/
theorem strict_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

/-- **The Hand rule** (Learned Hand, *United States v. Carroll Towing*, 1947): the injurer at care `x` is negligent
when some untaken precaution `y` costs less than the expected harm it would prevent: `B < P L`, with the burden
`B = c y - c x` and `P L = (π x - π y) * h`. -/
def HandNegligent (c π : X → ℝ) (h : ℝ) (x : X) : Prop := ∃ y, c y - c x < (π x - π y) * h

/-- **(a) The Hand rule finds exactly the inefficient care.** An injurer is negligent by the Hand rule if and only if
its care is not efficient. -/
theorem hand_iff {c π : X → ℝ} {h : ℝ} {x : X} : HandNegligent c π h x ↔ ¬ EfficientCare c π h x := by
  constructor
  · rintro ⟨y, hy⟩ he
    have h1 := he y
    unfold socialCost at h1
    have e : (π x - π y) * h = π x * h - π y * h := by ring
    linarith
  · intro hne
    obtain ⟨y, hy⟩ := not_forall.1 hne
    have hy := not_le.1 hy
    unfold socialCost at hy
    exact ⟨y, by linarith [show (π x - π y) * h = π x * h - π y * h by ring]⟩

open Classical in
/-- **Negligence by the Hand rule**: the injurer pays the harm only when it is negligent by the Hand rule. -/
noncomputable def handCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ :=
  c x + if HandNegligent c π h x then π x * h else 0

/-- **(a) Negligence by the Hand rule gives efficient care.** If expected harm is never negative and some care level is
efficient, every care level that minimizes the injurer's cost under negligence by the Hand rule is efficient. No
order on care levels, and no monotonicity, is needed. -/
theorem hand_br_efficient {c π : X → ℝ} {h : ℝ} (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hs : EfficientCare c π h xs)
    {x : X} (hx : Minimizes (handCost c π h) x) : EfficientCare c π h x := by
  by_contra hne
  have hneg : HandNegligent c π h x := hand_iff.2 hne
  have hsn : ¬ HandNegligent c π h xs := fun h' => hand_iff.1 h' hs
  have h1 := hx xs
  simp only [handCost] at h1
  rw [ite_eq_left hneg, ite_eq_right hsn, add_zero] at h1
  obtain ⟨y, hy⟩ := not_forall.1 hne
  have hy := not_le.1 hy
  have h2 := hs y
  unfold socialCost at hy h2
  linarith [hπh xs]

/-- **(a) The Hand rule, complete.** With finitely many care levels and expected harm never negative, under negligence
by the Hand rule the injurer has a best care level, and every best care level is efficient. -/
theorem hand_rule [Finite X] [Nonempty X] {c π : X → ℝ} {h : ℝ} (hπh : ∀ x, 0 ≤ π x * h) :
    (∃ x, Minimizes (handCost c π h) x) ∧ ∀ x, Minimizes (handCost c π h) x → EfficientCare c π h x := by
  obtain ⟨xs, hs⟩ := Finite.exists_min (socialCost c π h)
  exact ⟨Finite.exists_min _, fun x hx => hand_br_efficient hπh hs hx⟩

/-- **Negligence with due care `xbar`**: the injurer pays the harm only when its care falls short of the due care. -/
def negCost [LinearOrder X] (c π : X → ℝ) (h : ℝ) (xbar x : X) : ℝ :=
  c x + if x < xbar then π x * h else 0

/-- Under negligence, an injurer that takes due care pays only for its care. -/
theorem negCost_self [LinearOrder X] (c π : X → ℝ) (h : ℝ) (xs : X) : negCost c π h xs xs = c xs := by
  simp only [negCost]
  rw [ite_eq_right (lt_irrefl xs), add_zero]

/-- **(a) Negligence with due care at the efficient level: due care is a best response.** If care is costly (`c`
monotone) and expected harm is never negative, the efficient care level minimizes the injurer's cost when it is also
the due care. -/
theorem due_care_br [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hc : Monotone c) (hπh : ∀ x, 0 ≤ π x * h) {xs : X}
    (hs : EfficientCare c π h xs) : Minimizes (negCost c π h xs) xs := by
  intro y
  rw [negCost_self]
  simp only [negCost]
  split_ifs with hy
  · have h1 := hs y
    unfold socialCost at h1
    linarith [hπh xs]
  · linarith [hc (not_lt.1 hy)]

/-- **(a) Negligence with due care at the efficient level: every best response is efficient.** If more care never
raises the chance of an accident (`π` antitone) and the harm is not negative, every care level that minimizes the
injurer's cost under negligence, with the efficient level as due care, is efficient. -/
theorem due_care_efficient [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hπ : Antitone π) (h0 : 0 ≤ h)
    (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hs : EfficientCare c π h xs) {x : X}
    (hx : Minimizes (negCost c π h xs) x) : EfficientCare c π h x := by
  intro y
  have h1 := hx xs
  rw [negCost_self] at h1
  simp only [negCost] at h1
  have h2 := hs y
  unfold socialCost at h2 ⊢
  split_ifs at h1 with hlt
  · linarith [hπh xs]
  · have h3 : π x * h ≤ π xs * h := mul_le_mul_of_nonneg_right (hπ (not_lt.1 hlt)) h0
    linarith

/-- **(a) Negligence reaches efficient care** (Brown 1973; Shavell 1980). With due care set at an efficient level,
costly care, more care never raising the chance of an accident, and a harm that is not negative: due care is a best
response of the injurer, and every best response is efficient. -/
theorem negligence_efficient [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hc : Monotone c) (hπ : Antitone π)
    (h0 : 0 ≤ h) (hπ0 : ∀ x, 0 ≤ π x) {xs : X} (hs : EfficientCare c π h xs) :
    Minimizes (negCost c π h xs) xs ∧ ∀ x, Minimizes (negCost c π h xs) x → EfficientCare c π h x :=
  ⟨due_care_br hc (fun x => mul_nonneg (hπ0 x) h0) hs,
    fun _ hx => due_care_efficient hπ h0 (fun x => mul_nonneg (hπ0 x) h0) hs hx⟩

/-- **(a) The Hand rule at the margin.** At an efficient care level where the cost of care and the chance of an
accident are differentiable, the marginal burden of care equals the marginal reduction in expected harm:
`c'(x*) = -π'(x*) h`, that is, `B = P L` at the margin. -/
theorem hand_margin {c π : ℝ → ℝ} {h c' π' xs : ℝ} (hc : HasDerivAt c c' xs) (hπ : HasDerivAt π π' xs)
    (hs : EfficientCare c π h xs) : c' = -(π' * h) := by
  have hmin : IsLocalMin (socialCost c π h) xs := Filter.Eventually.of_forall hs
  have hd : HasDerivAt (socialCost c π h) (c' + π' * h) xs := hc.add (hπ.mul_const h)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

/-- **(a) The Hand rule at the margin finds care below the efficient level.** If the social cost is convex and, at
care `x`, a little more care would cost less than the expected harm it prevents (the social cost has a negative
derivative `d` at `x`: `c'(x) < -π'(x) h`), then `x` lies below every efficient care level. -/
theorem hand_marginal_below {c π : ℝ → ℝ} {h d x xs : ℝ} (hconv : ConvexOn ℝ Set.univ (socialCost c π h))
    (hd : HasDerivAt (socialCost c π h) d x) (hneg : d < 0) (hs : EfficientCare c π h xs) : x < xs := by
  by_contra hle
  have hle := not_lt.1 hle
  have htan : socialCost c π h x + d * (xs - x) ≤ socialCost c π h xs := by
    rcases hle.lt_or_eq with hlt | heq
    · have := hconv.slope_le_of_hasDerivAt (Set.mem_univ xs) (Set.mem_univ x) hlt hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
      nlinarith
    · rw [heq]; simp
  have h2 : socialCost c π h x ≤ socialCost c π h xs := by nlinarith
  have hmin : IsLocalMin (socialCost c π h) x := Filter.Eventually.of_forall fun y => h2.trans (hs y)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

end Unilateral

/-! ## 2. Bilateral care -/

section Bilateral

variable {α β : Type*}

/-- **A Nash equilibrium** of a game between two parties who each minimize their own cost: `fA` is the first party's
cost and `fB` the second's, as functions of both choices. -/
def Nash (fA fB : α → β → ℝ) (a : α) (b : β) : Prop :=
  (∀ a', fA a b ≤ fA a' b) ∧ ∀ b', fB a b ≤ fB a b'

/-- The social cost when both parties take care: their costs of care, `ca a + cb b`, and the expected harm. -/
def socialCost2 (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (a : α) (b : β) : ℝ :=
  ca a + cb b + π a b * h

/-- **An efficient pair of care levels**: it minimizes the social cost. -/
def Efficient2 (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (a : α) (b : β) : Prop :=
  ∀ a' b', socialCost2 ca cb π h a b ≤ socialCost2 ca cb π h a' b'

/-- A due-care rule, the party held to due care: it bears the harm only when its care `a` falls short of `abar`. -/
def dueA [LinearOrder α] (ca : α → ℝ) (π : α → β → ℝ) (h : ℝ) (abar : α) (a : α) (b : β) : ℝ :=
  ca a + if a < abar then π a b * h else 0

/-- A due-care rule, the other party: it bears the harm whenever the first party met its due care. -/
def dueB [LinearOrder α] (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (abar : α) (a : α) (b : β) : ℝ :=
  cb b + if a < abar then 0 else π a b * h

/-- **A due-care rule at the efficient level has the efficient pair as an equilibrium.** One party is held to due care
`as`, the other bears the harm when the first meets it. If `(as, bs)` is efficient, the first party's care is costly
and expected harm is never negative, then `(as, bs)` is a Nash equilibrium. -/
theorem dueCare_nash [LinearOrder α] {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} (hca : Monotone ca)
    (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β} (hE : Efficient2 ca cb π h as bs) :
    Nash (dueA ca π h as) (dueB cb π h as) as bs := by
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · simp only [dueA]
    rw [ite_eq_right (lt_irrefl as), add_zero]
    split_ifs with ha
    · have h1 := hE a' bs
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hca (not_lt.1 ha)]
  · simp only [dueB]
    rw [ite_eq_right (lt_irrefl as), ite_eq_right (lt_irrefl as)]
    have h1 := hE as b'
    unfold socialCost2 at h1
    linarith

/-- **Every equilibrium of a due-care rule at the efficient level is efficient.** If more care by the party held to due
care never raises the chance of an accident and the harm is not negative, every Nash equilibrium of the rule is an
efficient pair. -/
theorem dueCare_efficient [LinearOrder α] {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ}
    (hπ : ∀ b, Antitone fun a => π a b) (h0 : 0 ≤ h) (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β}
    (hE : Efficient2 ca cb π h as bs) {a : α} {b : β} (hN : Nash (dueA ca π h as) (dueB cb π h as) a b) :
    Efficient2 ca cb π h a b := by
  intro a' b'
  have hA := hN.1 as
  have hB := hN.2 bs
  have hE' := hE a' b'
  simp only [dueA] at hA
  rw [ite_eq_right (lt_irrefl as), add_zero] at hA
  simp only [dueB] at hB
  unfold socialCost2 at hE' ⊢
  by_cases ha : a < as
  · rw [ite_eq_left ha] at hA
    rw [ite_eq_left ha, ite_eq_left ha, add_zero, add_zero] at hB
    linarith [hπh as bs]
  · rw [ite_eq_right ha, add_zero] at hA
    rw [ite_eq_right ha, ite_eq_right ha] at hB
    have h3 : π a bs * h ≤ π as bs * h := mul_le_mul_of_nonneg_right (hπ bs (not_lt.1 ha)) h0
    linarith

variable {X Y : Type*}

/-- **Negligence in bilateral care**: the injurer (care `x`) is held to due care `xbar` and bears the harm only below
it; otherwise the victim (care `y`) bears it. The injurer's cost. -/
def negInjurer [LinearOrder X] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (xbar : X) (x : X) (y : Y) : ℝ :=
  dueA c π h xbar x y

/-- Negligence in bilateral care: the victim's cost. -/
def negVictim [LinearOrder X] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (xbar : X) (x : X) (y : Y) : ℝ :=
  dueB d π h xbar x y

/-- **(b) Negligence reaches the efficient pair** (Brown 1973). With due care for the injurer set at its part of an
efficient pair `(xs, ys)`, costly care for the injurer, more care by the injurer never raising the chance of an
accident, and a harm that is not negative: `(xs, ys)` is a Nash equilibrium, and every Nash equilibrium is efficient.
The victim, who bears the harm when the injurer was careful, takes efficient care of its own accord. -/
theorem negligence_bilateral [LinearOrder X] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hc : Monotone c)
    (hπ : ∀ y, Antitone fun x => π x y) (h0 : 0 ≤ h) (hπ0 : ∀ x y, 0 ≤ π x y) {xs : X} {ys : Y}
    (hE : Efficient2 c d π h xs ys) :
    Nash (negInjurer c π h xs) (negVictim d π h xs) xs ys ∧
      ∀ x y, Nash (negInjurer c π h xs) (negVictim d π h xs) x y → Efficient2 c d π h x y :=
  ⟨dueCare_nash hc (fun x y => mul_nonneg (hπ0 x y) h0) hE,
    fun _ _ hN => dueCare_efficient hπ h0 (fun x y => mul_nonneg (hπ0 x y) h0) hE hN⟩

/-- **Strict liability with a defense of contributory negligence**: the injurer bears the harm unless the victim's care
`y` fell short of due care `ybar`. The injurer's cost. -/
def cnInjurer [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  c x + if y < ybar then 0 else π x y * h

/-- Strict liability with contributory negligence: the victim's cost. -/
def cnVictim [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  d y + if y < ybar then π x y * h else 0

/-- Strict liability with contributory negligence is the due-care rule with the victim held to due care. -/
theorem cn_nash_iff [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {ybar : Y} {x : X} {y : Y} :
    Nash (cnInjurer c π h ybar) (cnVictim d π h ybar) x y ↔
      Nash (dueA d (fun y x => π x y) h ybar) (dueB c (fun y x => π x y) h ybar) y x :=
  ⟨fun hN => ⟨hN.2, hN.1⟩, fun hN => ⟨hN.2, hN.1⟩⟩

/-- Efficiency does not depend on which party is named first. -/
theorem efficient2_swap {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {x : X} {y : Y} :
    Efficient2 c d π h x y ↔ Efficient2 d c (fun y x => π x y) h y x := by
  unfold Efficient2 socialCost2
  constructor
  · intro hE y' x'
    linarith [hE x' y']
  · intro hE x' y'
    linarith [hE y' x']

/-- **(b) Strict liability with a defense of contributory negligence reaches the efficient pair.** With due care for
the victim set at its part of an efficient pair `(xs, ys)`, costly care for the victim, more care by the victim never
raising the chance of an accident, and a harm that is not negative: `(xs, ys)` is a Nash equilibrium, and every Nash
equilibrium is efficient. The injurer, who bears the harm when the victim was careful, takes efficient care. -/
theorem contributory_bilateral [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ}
    (hd : Monotone d) (hπ : ∀ x, Antitone fun y => π x y) (h0 : 0 ≤ h) (hπ0 : ∀ x y, 0 ≤ π x y) {xs : X}
    {ys : Y} (hE : Efficient2 c d π h xs ys) :
    Nash (cnInjurer c π h ys) (cnVictim d π h ys) xs ys ∧
      ∀ x y, Nash (cnInjurer c π h ys) (cnVictim d π h ys) x y → Efficient2 c d π h x y := by
  have hE' := efficient2_swap.1 hE
  refine ⟨cn_nash_iff.2 (dueCare_nash hd (fun y x => mul_nonneg (hπ0 x y) h0) hE'), fun x y hN => ?_⟩
  exact efficient2_swap.2 (dueCare_efficient hπ h0 (fun y x => mul_nonneg (hπ0 x y) h0) hE' (cn_nash_iff.1 hN))

/-- **(b) Strict liability alone gives the victim no reason to take care.** Under strict liability with full
compensation the victim's cost is its own care alone, so in every equilibrium the victim's care minimizes its own cost
of care. -/
theorem strict_victim_care {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {x : X} {y : Y}
    (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) x y) : Minimizes d y :=
  hN.2

/-- **(b) Strict liability alone is inefficient when the victim's care pays.** If the victim's care is costly (`d`
strictly increasing, least element `⊥`, no care) and some pair of care levels beats every pair in which the victim
takes no care, no Nash equilibrium of strict liability without a defense is efficient. -/
theorem strict_bilateral_inefficient [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ}
    {h : ℝ} (hd : StrictMono d) (hpays : ∃ x' y', ∀ x, socialCost2 c d π h x' y' < socialCost2 c d π h x ⊥)
    {x : X} {y : Y} (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) x y) : ¬ Efficient2 c d π h x y := by
  rw [(none_minimal hd).1 (strict_victim_care hN)]
  obtain ⟨x', y', hlt⟩ := hpays
  exact fun hE => absurd (hE x' y') (not_le.2 (hlt x))

end Bilateral

/-! ## 3. Activity levels -/

section Activity

/-- **(c) Monotone comparative statics.** If `sN` maximizes `u s - s a` and `sE` maximizes `u s - s b` over a set `S`
of activity levels, and `a < b`, then `sE ≤ sN`. Read `b` as the full social cost per unit of activity and `a` as the
part the actor bears: whoever does not bear the residual harm of an activity carries it on at least as far as is
efficient. No smoothness or concavity is needed. -/
theorem activity_excess {u : ℝ → ℝ} {S : Set ℝ} {a b sN sE : ℝ} (hab : a < b) (hsN : sN ∈ S) (hsE : sE ∈ S)
    (hN : ∀ s ∈ S, u s - s * a ≤ u sN - sN * a) (hE : ∀ s ∈ S, u s - s * b ≤ u sE - sE * b) : sE ≤ sN := by
  have h1 := hN sE hsE
  have h2 := hE sN hsN
  nlinarith

/-- A maximum over the nonnegative reals at a positive point is a local maximum. -/
theorem isLocalMax_of_nonneg {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h : ∀ y, 0 ≤ y → f y ≤ f x) : IsLocalMax f x :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h y (le_of_lt hy)

/-- **(c) Negligence: the activity level is strictly excessive, and welfare is lost.** Activity levels are the
nonnegative reals and the benefit `u` is differentiable at the two levels. If `sN` maximizes `u s - s a` (the
injurer's payoff under negligence: it pays for its due care `a` per unit but not for the residual expected harm), `sE`
maximizes `u s - s b` (the social welfare, `b = a +` the residual expected harm per unit), `a < b` and `sE > 0`, then
`sE < sN` and the social welfare at `sN` is strictly below its maximum. -/
theorem activity_strict {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN)
    (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) :
    sE < sN ∧ u sN - sN * b < u sE - sE * b := by
  have hle : sE ≤ sN := activity_excess (S := Set.Ici 0) hab hsN hsE.le hN hE
  have hlt : sE < sN := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := (isLocalMax_of_nonneg (f := fun s => u s - s * b) hsE hE).hasDerivAt_eq_zero
      (huE.sub (hasDerivAt_mul_const b))
    have h2 := (isLocalMax_of_nonneg (f := fun s => u s - s * a) hsE fun s hs => heq ▸ hN s hs).hasDerivAt_eq_zero
      (huE.sub (hasDerivAt_mul_const a))
    linarith
  refine ⟨hlt, ?_⟩
  by_contra hge
  have hge := not_lt.1 hge
  have hsN' : 0 < sN := hsE.trans hlt
  have h1 := (isLocalMax_of_nonneg (f := fun s => u s - s * b) hsN' fun s hs => (hE s hs).trans hge).hasDerivAt_eq_zero
    (huN.sub (hasDerivAt_mul_const b))
  have h2 := (isLocalMax_of_nonneg (f := fun s => u s - s * a) hsN' hN).hasDerivAt_eq_zero
    (huN.sub (hasDerivAt_mul_const a))
  linarith

variable {X : Type*}

/-- **(c) Strict liability: the injurer's payoff is the social welfare.** An injurer that carries on its activity at
level `s` with care `x` per unit, earning `u s`, pays under strict liability for its care and for the expected harm:
its payoff `u s - s (c x + π x h)` is the social welfare, so its best choices of activity and care are exactly the
efficient ones. -/
theorem strict_activity_iff {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {S : Set ℝ} {s : ℝ} {x : X} :
    (∀ s' ∈ S, ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔
      ∀ s' ∈ S, ∀ x', u s' - s' * socialCost c π h x' ≤ u s - s * socialCost c π h x := Iff.rfl

/-- **(c) Under negligence the injurer takes due care and sets its activity as if there were no residual harm.**
Activity levels are nonnegative. With due care at the efficient level, costly care and expected harm never negative:
due care with the activity level `sN` that maximizes `u s - s c(xs)` (benefit less the cost of due care alone) is a
best choice of the injurer, whose payoff is `u s - s` times its cost per unit under negligence. -/
theorem negligence_joint [LinearOrder X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (hS : ∀ s ∈ S, 0 ≤ s)
    (hc : Monotone c) (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hxs : EfficientCare c π h xs) {sN : ℝ}
    (hN : ∀ s ∈ S, u s - s * c xs ≤ u sN - sN * c xs) :
    ∀ s ∈ S, ∀ x, u s - s * negCost c π h xs x ≤ u sN - sN * negCost c π h xs xs := by
  intro s hs x
  have h1 := due_care_br hc hπh hxs x
  rw [negCost_self] at h1 ⊢
  have := mul_le_mul_of_nonneg_left h1 (hS s hs)
  linarith [hN s hs]

/-- **(c) A worked case.** Benefit of the activity `k s - s²/2`, cost of due care `a` per unit, residual expected harm
`r > 0` per unit at due care. Under negligence the injurer carries the activity to `k - a`; the efficient level is
`k - a - r`; the excess is `r` and the loss of welfare is `r²/2 > 0`. -/
theorem quad_activity {k a r : ℝ} (hr : 0 < r) :
    (∀ s, k * s - s ^ 2 / 2 - s * a ≤ k * (k - a) - (k - a) ^ 2 / 2 - (k - a) * a) ∧
    (∀ s, k * s - s ^ 2 / 2 - s * (a + r) ≤
      k * (k - a - r) - (k - a - r) ^ 2 / 2 - (k - a - r) * (a + r)) ∧
    (k - a) - (k - a - r) = r ∧
    (k * (k - a - r) - (k - a - r) ^ 2 / 2 - (k - a - r) * (a + r)) -
      (k * (k - a) - (k - a) ^ 2 / 2 - (k - a) * (a + r)) = r ^ 2 / 2 ∧ 0 < r ^ 2 / 2 :=
  ⟨fun s => by nlinarith [sq_nonneg (s - (k - a))], fun s => by nlinarith [sq_nonneg (s - (k - a - r))],
    by ring, by ring, by positivity⟩

/-- **(c) Bilateral activity: under strict liability the victims' activity is carried too far** (Shavell 1980). A victim
that is fully compensated bears none of the expected harm its own activity level `t` exposes it to: it maximizes
`v t - t a` (its benefit less its own care per unit), while efficiency asks for `v t - t b`, `b = a +` the expected
harm per unit of its exposure. If the harm is positive, its activity level is at least the efficient one. This is
`activity_excess` with the victim as the actor: no rule that makes one party bear the residual harm gets both parties'
activity levels right, so the choice between strict liability and negligence turns on whose activity level matters
more. -/
theorem strict_victim_activity {v : ℝ → ℝ} {a b tV tE : ℝ} (hab : a < b) (htV : 0 ≤ tV) (htE : 0 ≤ tE)
    (hV : ∀ t, 0 ≤ t → v t - t * a ≤ v tV - tV * a) (hE : ∀ t, 0 ≤ t → v t - t * b ≤ v tE - tE * b) : tE ≤ tV :=
  activity_excess (S := Set.Ici 0) hab htV htE hV hE

end Activity

/-! ## 4. Insurance, judgment-proof injurers, malice -/

section Insurance

variable {X : Type*}

/-- **(d) Insurance with premiums rated on care keeps deterrence.** An injurer insured against its liability pays a
premium `π x * h` that the insurer sets from the care `x` it observes; its cost `c x + π x h` is the social cost, so it
takes efficient care exactly as under strict liability. -/
theorem rated_premium_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

/-- **(d) A flat premium removes deterrence (moral hazard).** If the insurer cannot observe care and charges a flat
premium `P`, the insured injurer's cost is `c x + P`: it chooses care as under no liability. -/
theorem flat_premium_iff {c : X → ℝ} {P : ℝ} {x : X} : Minimizes (fun y => c y + P) x ↔ Minimizes c x := by
  simp only [Minimizes, add_le_add_iff_right]

/-- **The cost of an injurer whose liability is capped by its assets `A`**: in an accident it pays `min h A`. -/
def cappedCost (c π : X → ℝ) (h A : ℝ) (x : X) : ℝ := c x + π x * min h A

/-- **(d) A judgment-proof injurer is under-deterred.** If its assets are below the harm (`A < h`), the care it chooses
leaves at least the chance of an accident that efficient care leaves. No order on care levels is needed. -/
theorem judgmentProof_more_risk {c π : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Minimizes (cappedCost c π h A) xA) (hs : EfficientCare c π h xs) : π xs ≤ π xA := by
  have h1 := hxA xs
  have h2 := hs xA
  unfold cappedCost at h1
  unfold socialCost at h2
  rw [min_eq_right hA.le] at h1
  nlinarith

/-- **(d) A judgment-proof injurer's care is strictly inefficient.** With care levels in the reals and differentiable
costs: if the injurer's assets are below the harm and, at the care it chooses, more care still lowers (or changes) the
chance of an accident (`π' ≠ 0`), its care is not efficient. -/
theorem judgmentProof_inefficient {c π : ℝ → ℝ} {h A c' π' xA : ℝ} (hA : A < h)
    (hxA : Minimizes (cappedCost c π h A) xA) (hc : HasDerivAt c c' xA) (hπ : HasDerivAt π π' xA)
    (hπ' : π' ≠ 0) : ¬ EfficientCare c π h xA := by
  intro hs
  have e1 := hand_margin hc hπ hs
  have hmin : IsLocalMin (cappedCost c π h A) xA := Filter.Eventually.of_forall hxA
  have hd : HasDerivAt (cappedCost c π h A) (c' + π' * min h A) xA := hc.add (hπ.mul_const _)
  have e2 := hmin.hasDerivAt_eq_zero hd
  rw [min_eq_right hA.le] at e2
  have h3 : π' * (h - A) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hπ' h4
  · linarith

/-- **(d) An injurer without assets acts as under no liability.** With assets `0` and a harm that is not negative, the
injurer's cost is its care alone. -/
theorem judgmentProof_assetless {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h) : cappedCost c π h 0 = c := by
  funext x
  simp only [cappedCost, min_eq_right h0, mul_zero, add_zero]

/-- **(d) Minimum assets restore deterrence.** If the injurer's assets cover the harm (`h ≤ A`), its cost is the social
cost, and it takes efficient care. -/
theorem minimumAssets_iff {c π : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Minimizes (cappedCost c π h A) x ↔ EfficientCare c π h x := by
  simp only [EfficientCare, Minimizes, cappedCost, socialCost, min_eq_left hA]

/-- **(d) Mandatory insurance restores deterrence whatever the assets.** If the injurer must hold cover for the full
harm at a premium rated on its care (`π x * h`), paid before it acts, its cost is `c x + π x h` whatever its assets: it
takes efficient care, and the victim is paid in full. -/
theorem mandatoryInsurance_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

/-- The cost of care in the worked case: care (`true`) costs `1`, no care nothing. -/
def exCare : Bool → ℝ := fun x => if x then 1 else 0

/-- The chance of an accident in the worked case: `1/2` without care, `0` with care. -/
noncomputable def exProb : Bool → ℝ := fun x => if x then 0 else 1 / 2

/-- **(d) A worked case of a judgment-proof injurer.** Care costs `1` and prevents a harm of `10` that otherwise happens
with chance `1/2`. Care is efficient (social cost `1` against `5`). An injurer with assets `1` takes no care (its cost
`1/2` against `1`); with assets of at least `10`, it takes care. -/
theorem judgmentProof_example :
    EfficientCare exCare exProb 10 true ∧ ¬ EfficientCare exCare exProb 10 false ∧
      Minimizes (cappedCost exCare exProb 10 1) false ∧ ¬ Minimizes (cappedCost exCare exProb 10 1) true ∧
      Minimizes (cappedCost exCare exProb 10 10) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun hm => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, exCare, exProb]
  · have := he true
    norm_num [socialCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]
  · have := hm false
    norm_num [cappedCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]

/-- **(d) Every concave chooser prefers fair insurance to bearing the risk.** A victim with wealth `w` loses `h` with
chance `p`. Insurance at the fair premium `p h` leaves it `w - p h` for sure, which every concave valuation weakly
prefers (Jensen). -/
theorem fair_insurance {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (w - h) + (1 - p) * φ w ≤ φ (w - p * h) := by
  have key := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h) + (1 - p) * w = w - p * h := by ring
  rw [e] at key
  exact key

/-- **(d) Strictly concave choosers strictly prefer fair insurance** when the risk is real (`0 < p < 1`, `h ≠ 0`). -/
theorem fair_insurance_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {p w h : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hh : h ≠ 0) : p * φ (w - h) + (1 - p) * φ w < φ (w - p * h) := by
  have hne : w - h ≠ w := fun e => hh (by linarith)
  have key := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hne hp0 (sub_pos.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h) + (1 - p) * w = w - p * h := by ring
  rw [e] at key
  exact key

/-- **(d) Full compensation is worth at least the risk to every chooser.** A victim made whole keeps `w` for sure,
which every increasing valuation weakly prefers to losing `h ≥ 0` with chance `p`. -/
theorem full_compensation {φ : ℝ → ℝ} (hφ : Chooser φ) {p w h : ℝ} (hp0 : 0 ≤ p) (hh : 0 ≤ h) :
    p * φ (w - h) + (1 - p) * φ w ≤ φ w := by
  have h1 := hφ.1 (show w - h ≤ w by linarith)
  nlinarith

/-- **Malice and damages** (premise G, and the rule that the veil does not count a bad actor's gain from harming
others). An act gives its actor a gain `g` the veil counts and, if the actor is bad, a gain `m ≥ 0` from the harm
itself (malice), which the veil does not count; it harms another by `h`. The actor pays damages `D`, capped by its
assets `A`. Then:
1. the veil counts the act as a change of welfare `g - h` (the damages are a transfer);
2. with compensatory damages and assets that cover them (`D = h ≤ A`), an actor without malice acts exactly when the
   veil gains (`0 < g - min D A ↔ 0 < g - h`);
3. a bad actor with no counted gain (`g = 0`) acts whenever its malice exceeds what it can be made to pay
   (`min D A < m`), although the veil loses `h`; so damages equal to the harm deter malice only up to the harm, and an
   actor without assets is not deterred by damages at all. -/
theorem malice_and_damages {g m h D A : ℝ} :
    ((g - D) + D - h = g - h) ∧
    (D = h → h ≤ A → (0 < g - min D A ↔ 0 < g - h)) ∧
    (min D A < m → 0 < 0 + m - min D A) := by
  refine ⟨by ring, fun hD hA => ?_, fun hm => by linarith⟩
  rw [hD, min_eq_left hA]

end Insurance

/-! ## 5. Behind the veil -/

section Veil

variable {W : World} {C : Contract W}

/-! What a being can expect (`Contract.expect`, the copy here was `ex`), the total chance of the states
(`Contract.mass`), Jensen over the states (`Contract.jensen_states`), the bridges from expectations to the veil's order
(`Contract.value_eq`, `prefers_of_expect`, `superior_of_expect'`; here `value_eq_ex`, `prefers_of_ex`,
`superior_of_ex`), and the order lemmas (`not_justified_of_superior`, `not_superior_of_lt`, here
`not_superior_of_value_lt'`; `superior_irrefl`, here `not_superior_refl`; `justified_congr`, here
`justified_of_same_welfare`: laws with the same outcome are judged alike, so negligence with first-party insurance and
insured strict liability tie where activity levels do not matter) moved to the core. -/

/-! Insurance behind the veil, one being (`ex_le_of_mean_floor`), moved to the core
(`Contract.expect_le_of_mean_floor`; a deprecated alias remains at the end of this file). -/

/-- **Full insurance is superior (every chooser).** If a feasible law `l'` gives every being, in every state, exactly
what it can expect under `l`, and some being bears risk under `l` (in some state it gets less than its expectation),
then `l'` is superior to `l` and `l` is not justified. The core unifies the three forms of full insurance at a fair
price: this every-being form is `Contract.superior_of_fullInsurance` (the certainty equivalent, one Jensen step,
`Contract.expect_le_of_mean_floor`), insurance at one's own fair price over a group is `Contract.Fair`, and `Fair` is a
case of the stop-loss cut `Contract.Cut` (`Contract.Fair.toCut`). -/
theorem full_insurance_superior {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare l s0 b0 < C.welfare l' s0 b0) : C.Superior l' l :=
  Contract.superior_of_fullInsurance h h0

/-! ### Reciprocal risk: one may be the injurer or the victim -/

/-- **Premise R (reciprocal risk), for a law `l` and a group `G`.** Every being in `G` can expect, under `l`, its own
`base` less the per-being cost `k s` of the accidents in the state `s`: the cost of care taken plus the expected harm.
This holds whatever the liability rule when every being in `G` is as likely to injure as to be injured, as with
traffic among similar road users, or AIs and robots that act among one another and among people: liability then moves
a harm from one being to another but leaves each being's expectation unchanged. -/
structure Reciprocal (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ)
    (k : C.State → ℝ) : Prop where
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (base b - k s)

/-- **Insured liability, for a law `l'` and a group `G`.** Every being in `G` gets, in every state, its `base` less the
per-being cost `k'`: it pays for its care and a premium for its liability, and is paid in full when harmed. -/
structure Insured (C : Contract W) (G : Finset W.Being) (l' : C.Law) (base : W.Being → ℝ) (k' : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b - k'

variable {G : Finset W.Being} {l l' : C.Law} {base : W.Being → ℝ} {k : C.State → ℝ} {k' : ℝ}

/-- Under reciprocal risk, a being in `G` can expect under `l` no more, on average, than `base - k'` if `k' ≤ k s` in
every state. -/
theorem Reciprocal.mean_le (hR : Reciprocal C G l base k) (hk : ∀ s, k' ≤ k s) {b : W.Being} (hb : b ∈ G)
    (hne : C.states.Nonempty) : (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C ≤ base b - k' := by
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  rw [div_le_iff₀ hP, hR.mean b hb, mass, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [hk s]) (C.prob_pos s).le

/-- Under premise R for `l`, if the insured law `l'` costs each being in `G` no more than `l` does in any state and
leaves every other being as it was, every chooser finds every being no worse off under `l'`. -/
theorem reciprocal_ex_le (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ l b ≤ C.expect φ l' b := by
  by_cases hb : b ∈ G
  · rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [Contract.expect, he]
    exact Contract.expect_le_of_mean_floor hφ fun s => by rw [hI.sure s b hb]; exact hR.mean_le hk hb hne
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])

/-- **Reciprocal risk: insured liability is preferred by every chooser.** Under premise R for `l`, if the insured law
`l'` costs each being in `G` no more than `l` does in any state (`k' ≤ k s`) and leaves every other being as it was,
every chooser behind the veil weakly prefers `l'`. -/
theorem reciprocal_prefers (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l :=
  Contract.prefers_of_expect fun _ hφ b => reciprocal_ex_le hR hI hk hout hφ b

/-- **Reciprocal risk: insured liability is superior when it saves cost.** If moreover some being is in `G` and in some
state `k' < k s`, the utilitarian chooser strictly prefers `l'`, so `l'` is superior to `l`. -/
theorem reciprocal_superior (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State}
    (hs0 : k' < k s0) : C.Superior l' l := by
  refine Contract.superior_of_expect' (fun φ hφ b => ?_) chooser_id (b0 := b0) ?_
  · exact reciprocal_ex_le hR hI hk hout hφ b
  · unfold Contract.expect
    simp only [id]
    rw [hR.mean b0 hb0]
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, C.mem_states s0, ?_⟩
    · rw [hI.sure s b0 hb0]
      exact mul_le_mul_of_nonneg_left (by linarith [hk s]) (C.prob_pos s).le
    · rw [hI.sure s0 b0 hb0]
      exact mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s0)

/-- **Reciprocal risk: insurance is superior when the cost is the same but risk is borne.** Under premise R for `l`
with a constant per-being cost `k'`, if the insured law `l'` has the same cost and some being of `G` is, in some
state, below its insured level under `l` (it bears risk), the chooser `min (·, base b0 - k')` strictly prefers `l'`:
`l'` is superior to `l`. This is the case of strict liability without insurance, and of negligence where victims bear
the residual harm uninsured. -/
theorem reciprocal_superior_of_risk (hR : Reciprocal C G l base fun _ => k') (hI : Insured C G l' base k')
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State}
    (hs0 : C.welfare l s0 b0 < base b0 - k') : C.Superior l' l := by
  refine Contract.superior_of_expect' (fun φ hφ b => reciprocal_ex_le hR hI (fun _ => le_rfl) hout hφ b)
    (chooser_min (base b0 - k')) (b0 := b0) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hI.sure s b0 hb0]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · rw [hI.sure s0 b0 hb0]
    dsimp only
    rw [min_self, min_eq_left hs0.le]
    exact hs0

/-! ### Incentives: I1 and I2 at work -/

/-! I2 at work (every actor follows its self-interest in some state) is the core's `Contract.exists_selfish` (the
copy here was `exists_selfish_state`). -/

/-- **I1 at work: the injurer's care minimizes its private cost.** If, under the law `l` in the state `s`, the
injurer's payoff from an action is a constant less the private cost `pc` of the care level the action sets (`care`,
onto the care levels), then, when the injurer follows its self-interest, the care it takes minimizes `pc`. -/
theorem care_minimizes {l : C.Law} {s : C.State} {i : W.Being} (hi : W.actor i) (hs : C.selfish s i)
    {X : Type*} {care : C.Action → X} (hcare : Function.Surjective care) {pc : X → ℝ} {r : ℝ}
    (hpay : ∀ a, C.payoffIf l s i a = r - pc (care a)) : Minimizes pc (care (C.act l s i)) := by
  intro y
  obtain ⟨a, rfl⟩ := hcare y
  have h1 := C.self_interest l s i hi hs a
  rw [hpay, hpay] at h1
  linarith

/-! ### (a), (c), (d) behind the veil -/

/-- **(a) The veil rejects no liability (every chooser weakly, the utilitarian strictly).** Derived from I1, I2 and the
veil under premise R. Under the no-liability law `lN` the injurer `i` (an actor) pays only for its care (`hpay`); care
is costly and pays (`hc`, `hpays`). By I2 the injurer is self-interested in some state, by I1 it then takes no care,
which is inefficient. Under premise R each being of `G` bears, on average, the social cost of the care taken; under the
insured strict-liability law `lS` it bears the social cost of efficient care, for sure. So `lS` is superior to `lN`,
and `lN` is not justified. -/
theorem noLiability_not_justified {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ}
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lN lS : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lN s i a = r s - c (care a))
    (hR : Reciprocal C G lN base fun s => socialCost c π h (care (C.act lN s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Insured C G lS base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) (hG : G.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hi
  have hne := none_inefficient hc hpays (care_minimizes hi hs0 hcare (hpay s0))
  obtain ⟨b0, hb0⟩ := hG
  have hlt : socialCost c π h xs < socialCost c π h (care (C.act lN s0 i)) := by
    obtain ⟨y, hy⟩ := not_forall.1 hne
    exact lt_of_le_of_lt (hxs y) (not_le.1 hy)
  have hsup := reciprocal_superior hR hI (fun _ => hxs _) hout hb0 hlt
  exact ⟨hsup, not_justified_of_superior hlS hsup⟩

/-- **(d) Liability on an injurer without assets is no liability: the veil rejects it in favour of mandatory insurance
(every chooser weakly, the utilitarian strictly).** The same as `noLiability_not_justified`, for an injurer that is
liable but has no assets (an AI or robot without assets, say): its cost is `cappedCost c π h 0`, which is its care
alone (`judgmentProof_assetless`). Under premise R, the law with mandatory insurance at rated premiums (`lM`) is
superior. -/
theorem assetless_not_justified {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lJ lM : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lJ s i a = r s - cappedCost c π h 0 (care a))
    (hR : Reciprocal C G lJ base fun s => socialCost c π h (care (C.act lJ s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Insured C G lM base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) (hG : G.Nonempty) (hlM : lM ∈ C.feasible) :
    C.Superior lM lJ ∧ ¬ C.Justified lJ :=
  noLiability_not_justified hc hpays hi hcare (fun s a => by rw [hpay, judgmentProof_assetless h0]) hR hxs hI
    hout hG hlM

/-- **(d) The veil rejects uninsured liability (every chooser weakly, a maximin-type chooser strictly).** Under premise
R with the same per-being cost `k'` as under the insured law `lI`, a law `lU` under which some being of `G` bears
risk (strict liability without insurance, or negligence with victims bearing the residual harm) is not justified. -/
theorem uninsured_not_justified {lU lI : C.Law} (hR : Reciprocal C G lU base fun _ => k')
    (hI : Insured C G lI base k') (hout : ∀ s b, b ∉ G → C.welfare lI s b = C.welfare lU s b)
    {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State} (hs0 : C.welfare lU s0 b0 < base b0 - k')
    (hlI : lI ∈ C.feasible) : C.Superior lI lU ∧ ¬ C.Justified lU := by
  have hsup := reciprocal_superior_of_risk hR hI hout hb0 hs0
  exact ⟨hsup, not_justified_of_superior hlI hsup⟩

/-- **(c) The veil rejects negligence where activity levels matter (every chooser weakly, the utilitarian
strictly).** Under negligence the injurer sets its activity `sN` to maximize `u s - s a` (it pays its due care `a`
per unit, not the residual harm); the efficient activity `sE > 0` maximizes `u s - s b`, `b = a +` the residual
expected harm per unit `> 0`. Under premise R each being of `G` bears, on average, the per-being net cost of the
activity, `-(u sN - sN b)`; under insured strict liability, `-(u sE - sE b)` for sure. By `activity_strict` the
second is lower, so insured strict liability is superior and negligence is not justified. -/
theorem negligence_activity_not_justified {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE)
    (hsN : 0 ≤ sN) (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b)
    {lN lS : C.Law} (hR : Reciprocal C G lN base fun _ => -(u sN - sN * b))
    (hI : Insured C G lS base (-(u sE - sE * b))) (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b)
    (hG : G.Nonempty) (hst : C.states.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN := by
  have hlt := (activity_strict hab hsE hsN huE huN hN hE).2
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0, -⟩ := hst
  have hsup := reciprocal_superior hR hI (fun _ => by linarith) hout hb0 (s0 := s0) (by linarith)
  exact ⟨hsup, not_justified_of_superior hlS hsup⟩

/-- **(b) The veil rejects strict liability without a defense when the victim's care pays (every chooser weakly, the
utilitarian strictly).** Under premise R for the strict-liability law `lS`, with the care pair taken in each state
`(x s, y s)`: if in some state the pair is a Nash equilibrium of strict liability (both parties self-interested, I1),
the victim's care is costly and pays, then the insured law `lN` that reaches an efficient pair (negligence, or strict
liability with a contributory-negligence defense, by `negligence_bilateral` and `contributory_bilateral`) is
superior, and `lS` is not justified. -/
theorem strictAlone_not_justified {X Y : Type*} [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ}
    {π : X → Y → ℝ} {h : ℝ} (hd : StrictMono d)
    (hpays : ∃ x' y', ∀ x, socialCost2 c d π h x' y' < socialCost2 c d π h x ⊥) {lS lN : C.Law}
    {x : C.State → X} {y : C.State → Y} (hR : Reciprocal C G lS base fun s => socialCost2 c d π h (x s) (y s))
    {s0 : C.State} (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) (x s0) (y s0)) {xs : X} {ys : Y}
    (hE : Efficient2 c d π h xs ys) (hI : Insured C G lN base (socialCost2 c d π h xs ys))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lS s b) (hG : G.Nonempty) (hlN : lN ∈ C.feasible) :
    C.Superior lN lS ∧ ¬ C.Justified lS := by
  have hne := strict_bilateral_inefficient hd hpays hN
  have hlt : socialCost2 c d π h xs ys < socialCost2 c d π h (x s0) (y s0) := by
    obtain ⟨x', hx'⟩ := not_forall.1 hne
    obtain ⟨y', hy'⟩ := not_forall.1 hx'
    exact lt_of_le_of_lt (hE x' y') (not_le.1 hy')
  obtain ⟨b0, hb0⟩ := hG
  have hsup := reciprocal_superior hR hI (fun s => hE (x s) (y s)) hout hb0 hlt
  exact ⟨hsup, not_justified_of_superior hlN hsup⟩

/-! ### (e) Compensation by a better-off payer: the controller of an AI -/

/-! A concave chooser's slopes (`Contract.gain_loss`, the copy here was `concave_slopes`) and the change in a
chooser's value between laws that differ on a finite set of beings (`Contract.delta`, the copy here was `gap`, with the
same order of the laws; `eventually_value_sub`, here `eventually_value_sub_gap`; `prefers_of_delta` and
`superior_of_delta`, here `superior_of_gap`) are in the core. -/

open Classical

/-- `delta` over a payer `k` and the beings `R` it pays. -/
theorem delta_insert {k : W.Being} {R : Finset W.Being} (hk : k ∉ R) (φ : ℝ → ℝ) :
    delta C (insert k R) φ l' l = ∑ s ∈ C.states, (C.prob s * C.chance k * (φ (C.welfare l' s k) -
      φ (C.welfare l s k)) + ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v))) := by
  unfold delta
  exact Finset.sum_congr rfl fun s _ => Finset.sum_insert hk

/-- The chance mass of the states times a constant. -/
theorem sum_prob_mul (K d : ℝ) : ∑ s ∈ C.states, C.prob s * K * d = K * mass C * d := by
  unfold mass
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Premise O (compensation by a better-off payer).** Under `l'` the payer `k` (the controller of an AI, say) pays
`d ≥ 0` more than under `l`, whose welfare `y` is the same in every state; the beings `R` it compensates are no worse
off under `l'` in any state, and even when compensated they are no better off than the payer after paying (`y - d`);
nobody else is affected. -/
structure Compensation (C : Contract W) (l l' : C.Law) (k : W.Being) (R : Finset W.Being) (y d : ℝ) : Prop where
  notin : k ∉ R
  pays : 0 ≤ d
  payer : ∀ s, C.welfare l s k = y
  payer' : ∀ s, C.welfare l' s k = y - d
  gain : ∀ s, ∀ v ∈ R, C.welfare l s v ≤ C.welfare l' s v
  order : ∀ s, ∀ v ∈ R, C.welfare l' s v ≤ y - d
  outside : ∀ s b, b ≠ k → b ∉ R → C.welfare l' s b = C.welfare l s b

variable {k : W.Being} {R : Finset W.Being} {y d : ℝ}

/-- Under premise O, beings other than the payer and the paid are unaffected. -/
theorem Compensation.out (hC : Compensation C l l' k R y d) :
    ∀ s b, b ∉ insert k R → C.welfare l' s b = C.welfare l s b := fun s b hb => by
  rw [Finset.mem_insert, not_or] at hb
  exact hC.outside s b hb.1 hb.2

/-- The utilitarian's `delta` under premise O: what the paid gain, chance-weighted, less what the payer pays. -/
theorem Compensation.gap_id (hC : Compensation C l l' k R y d) :
    delta C (insert k R) id l' l = ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) - C.chance k * mass C * d := by
  rw [delta_insert hC.notin, Finset.sum_add_distrib, ← sum_prob_mul (C.chance k) d]
  simp only [id]
  have e : ∀ s, C.prob s * C.chance k * (C.welfare l' s k - C.welfare l s k) = -(C.prob s * C.chance k * d) :=
    fun s => by rw [hC.payer' s, hC.payer s]; ring
  simp only [e, Finset.sum_neg_distrib]
  ring

/-- **A compensating transfer from a better-off payer is approved by every chooser if the utilitarian approves it**
(Pigou–Dalton with chances and risk). Under premise O, if the chance-weighted expected gain of the paid is at least
the chance-weighted cost to the payer, every chooser's `delta` is nonnegative. -/
theorem Compensation.gap_nonneg (hC : Compensation C l l' k R y d)
    (hU : C.chance k * mass C * d ≤ ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v)) {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ delta C (insert k R) φ l' l := by
  rw [delta_insert hC.notin]
  rcases hC.pays.eq_or_lt with hd0 | hdpos
  · refine Finset.sum_nonneg fun s _ => ?_
    rw [hC.payer' s, hC.payer s, ← hd0, sub_zero, sub_self, mul_zero, zero_add]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos v)).le
      (sub_nonneg.2 (hφ.1 (hC.gain s v hv)))
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = φ y - φ (y - d) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; exact sub_nonneg.2 (hφ.1 (by linarith))
  have hv : ∀ s, ∀ v ∈ R, Δ * (C.welfare l' s v - C.welfare l s v) ≤
      (φ (C.welfare l' s v) - φ (C.welfare l s v)) * d := by
    intro s v hv
    have hg := hC.gain s v hv
    have ho := hC.order s v hv
    have := gain_loss hφ (x := C.welfare l s v) (g := C.welfare l' s v - C.welfare l s v) (y := y) (d := d)
      (sub_nonneg.2 hg) hC.pays (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    rw [hΔ]
    exact this
  have key : ∀ s ∈ C.states, Δ * (∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v)) -
      Δ * (C.prob s * C.chance k * d) ≤ d * (C.prob s * C.chance k * (φ (C.welfare l' s k) -
      φ (C.welfare l s k)) + ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v))) := by
    intro s _
    rw [hC.payer' s, hC.payer s]
    have h1 : Δ * (∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v)) ≤
        d * ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hvR => ?_
      have hw : 0 ≤ C.prob s * C.chance v := (mul_pos (C.prob_pos s) (C.chance_pos v)).le
      have := mul_le_mul_of_nonneg_left (hv s v hvR) hw
      nlinarith
    have h2 : d * (C.prob s * C.chance k * (φ (y - d) - φ y)) = -(Δ * (C.prob s * C.chance k * d)) := by
      rw [hΔ]; ring
    rw [mul_add, h2]
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prob_mul, ← Finset.mul_sum] at hsum
  have h3 : 0 ≤ Δ * (∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) -
      C.chance k * mass C * d) := mul_nonneg hΔ0 (by linarith)
  by_contra hneg
  have h4 := mul_neg_of_pos_of_neg hdpos (not_le.1 hneg)
  nlinarith

/-- **(e) Compensation by a better-off payer is superior (every chooser weakly, the utilitarian strictly).** Under
premise O, if the chance-weighted expected gain of the paid exceeds the chance-weighted cost to the payer, `l'` is
superior to `l`. -/
theorem payer_superior (hC : Compensation C l l' k R y d)
    (hU : C.chance k * mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v)) : C.Superior l' l :=
  superior_of_delta (insert k R) hC.out (fun _ hφ => hC.gap_nonneg hU.le hφ) (by rw [hC.gap_id]; linarith)

/-- **(e) Strict liability of an AI's controller, with mandatory insurance, is superior to leaving the harm where it
falls (every chooser weakly, the utilitarian strictly).** Premise O with the controller `k` as payer and the beings it
may harm, `R`, as the paid; the controller and those beings have equal standing per being (`chance v = chance k`, as
for persons who are not copies); under `l'` the controller's extra cost `d` is less than the expected compensation the
beings of `R` receive (in the AI economy, `d = V0 - VE` and the compensation is the expected harm `H0`, so this is
`V0 - H0 < VE`: the outcome under `l` is inefficient, `aiOnly_inefficient`). Then `l'` is superior to `l`. -/
theorem controller_superior (hC : Compensation C l l' k R y d) (heq : ∀ v ∈ R, C.chance v = C.chance k)
    (hgain : mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v))
    (hl' : l' ∈ C.feasible) : C.Superior l' l ∧ ¬ C.Justified l := by
  have hU : C.chance k * mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
    have e : ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) =
        C.chance k * ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [heq v hv]; ring
    rw [e, mul_assoc]
    exact mul_lt_mul_of_pos_left hgain (C.chance_pos k)
  have hsup := payer_superior hC hU
  exact ⟨hsup, not_justified_of_superior hl' hsup⟩

end Veil

/-! ## 6. Who is liable for an AI's or a robot's harm -/

section AIHarm

variable {X : Type*}

/-- **(e) Liability on the AI alone leaves its controller undeterred, in care and in activity.** The controller sets
the AI's (or robot's) activity `s ≥ 0` and its care per unit `x`; the AI is liable but has no assets, so the
controller's payoff is the benefit less the cost of care alone, `u s - s c x`. If care is costly (`c` strictly
increasing, `⊥` no care), its best choice `(s0, x0)` with `s0 > 0` has `x0 = ⊥`, and, when efficient care is cheaper
socially than no care (`socialCost xs < socialCost ⊥`), the social welfare at `(s0, x0)` is strictly below the
welfare at the efficient choice `(sE, xs)`. -/
theorem aiOnly_inefficient [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} (hc : StrictMono c)
    {s0 sE : ℝ} {x0 xs : X} (hs0 : 0 < s0) (h0 : ∀ s, 0 ≤ s → ∀ x, u s - s * c x ≤ u s0 - s0 * c x0)
    (hE : ∀ s, 0 ≤ s → ∀ x, u s - s * socialCost c π h x ≤ u sE - sE * socialCost c π h xs)
    (hpays : socialCost c π h xs < socialCost c π h ⊥) :
    x0 = ⊥ ∧ u s0 - s0 * socialCost c π h x0 < u sE - sE * socialCost c π h xs := by
  have hmin : Minimizes c x0 := fun y => by
    have := h0 s0 hs0.le y
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) hs0
    linarith
  have hx0 := (none_minimal hc).1 hmin
  refine ⟨hx0, ?_⟩
  rw [hx0]
  have := mul_lt_mul_of_pos_left hpays hs0
  linarith [hE s0 hs0.le xs]

/-- **(e) Liability on the AI alone: the activity is carried too far.** Under the hypotheses of `aiOnly_inefficient`,
if no care costs the controller less per unit than efficient care costs society (`c ⊥ < socialCost xs`; it does
whenever efficient care is some care, or leaves some residual harm), the controller's activity level is at least the
efficient one. -/
theorem aiOnly_activity [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} {s0 sE : ℝ} {xs : X}
    (hs0 : 0 ≤ s0) (hsE : 0 ≤ sE) (h0 : ∀ s, 0 ≤ s → u s - s * c ⊥ ≤ u s0 - s0 * c ⊥)
    (hE : ∀ s, 0 ≤ s → u s - s * socialCost c π h xs ≤ u sE - sE * socialCost c π h xs)
    (hlt : c ⊥ < socialCost c π h xs) : sE ≤ s0 :=
  activity_excess (S := Set.Ici 0) hlt hs0 hsE h0 hE

/-- **(e) Strict liability of the controller with mandatory insurance makes its payoff the social welfare.** Insured at
a premium rated on care and activity, `s π x h`, the controller pays for its care and the expected harm: its best
choices of activity and care are exactly the efficient ones (`strict_activity_iff`), whatever the AI's and the
controller's assets, and every victim, human or AI, is paid in full. -/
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

end AIHarm

/-! ## 7. Models: every axiom of `Lex.Axioms` holds -/

namespace Models

/-- The three beings of the models: 0 an individual, 1 an AI in a robot, 2 an individual (in model C the controller of
the AI). All are actors on Earth in the present generation. -/
abbrev B3 := Fin 3

/-- Kinds: an individual, an AI, an individual. -/
def kindM : B3 → Kind := ![.human, .ai, .human]

/-- Substrates: a body, a robot, a body. -/
def substrateM : B3 → Substrate := ![.body, .robot, .body]

/-- The models' world: an individual, an AI in a robot (not sentient), and a second individual; one legal entity, the
company of the second individual. -/
abbrev world : World where
  Being := B3
  Entity := Unit
  kind := kindM
  substrate := substrateM
  place _ := .earth
  gen _ := 0
  sentient b := b ≠ 1
  party _ := True
  actor _ := True
  members _ := {2}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed := fun _ => ⟨2, by simp⟩
  animal_sentient := fun b hb => by fin_cases b <;> simp_all [kindM]
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindM]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- Who is bad: in states 0 and 2 the first two beings, in states 1 and 3 the third. Each is bad with chance `1/2`. -/
def badM (s : Fin 4) (b : B3) : Prop := ((s = 0 ∨ s = 2) ∧ b ≠ 2) ∨ ((s = 1 ∨ s = 3) ∧ b = 2)

/-- **A contract over the models' world for any tort economy.** The laws are `L`, all feasible; `w` is each being's
welfare under each law in each of four equally likely states (which also say which accident happens); an action is a
care level (`0` none, `1` care), `pc` the private cost of care under the law and `care` the level each being takes, a
best one (I1). Every actor is self-interested (I2); resources and the environment are slack. Every axiom of
`Lex.Axioms` holds. -/
noncomputable abbrev econ (L : Type) (w : L → Fin 4 → B3 → ℝ) (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200)
    (pc : L → B3 → Fin 2 → ℝ) (care : L → B3 → Fin 2) (hbr : ∀ l b a, pc l b (care l b) ≤ pc l b a) :
    Contract world where
  Law := L
  feasible := Set.univ
  State := Fin 4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨Or.inl rfl, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨Or.inl rfl, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨Or.inr rfl, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨Or.inr rfl, rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨2, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
    · exact ⟨2, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases b <;> fin_cases b' <;> simp [badM]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp_all [kindM]
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := Fin 2
  act l _ b := care l b
  payoffIf l s b a := w l s b + pc l b (care l b) - pc l b a
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by ring
  selfish _ _ := True
  self_interest := fun l _ b _ _ a => by linarith [hbr l b a]
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-- The veil covers all three beings at every horizon. -/
theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)

/-- The veil's value in an `econ` contract. -/
theorem econ_value {L : Type} {w : L → Fin 4 → B3 → ℝ} {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200}
    {pc : L → B3 → Fin 2 → ℝ} {care : L → B3 → Fin 2} {hbr : ∀ l b a, pc l b (care l b) ≤ pc l b a} (T : ℕ)
    (φ : ℝ → ℝ) (l : L) : (econ L w hw pc care hbr).value T φ l = ∑ s : Fin 4, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ]
  simp

/-- The cost of care in the models: care (`1`) costs `1`, no care (`0`) nothing. -/
def careCost : Fin 2 → ℝ := ![0, 1]

/-- The chance that a being causes an accident: `1/4` without care, `0` with care. The harm is `8`. -/
noncomputable def accProb : Fin 2 → ℝ := ![1 / 4, 0]

/-- Care is costly. -/
theorem careCost_strictMono : StrictMono careCost := fun a b hab => by
  fin_cases a <;> fin_cases b <;> revert hab <;> norm_num [careCost]

/-- Care pays: its social cost `1` is below the social cost of no care, `2`. -/
theorem care_pays : socialCost careCost accProb 8 1 < socialCost careCost accProb 8 ⊥ := by
  norm_num [socialCost, careCost, accProb, bot_eq_zero]

/-- Care is efficient. -/
theorem care_efficient : EfficientCare careCost accProb 8 1 := fun y => by
  fin_cases y <;> norm_num [socialCost, careCost, accProb]

/-- The care level a law makes the beings take: care under insured strict liability (`true`), none otherwise. -/
def careL (l : Bool) (_ : B3) : Fin 2 := if l then 1 else 0

/-- The private cost of care for the being `i` that acts: the social cost under insured strict liability (`true`), the
cost of care alone otherwise; other beings choose nothing that matters. -/
noncomputable def pcL (i : B3 → Prop) [DecidablePred i] (l : Bool) (b : B3) (a : Fin 2) : ℝ :=
  if i b then (if l then socialCost careCost accProb 8 a else careCost a) else 0

/-- The care each law makes a being take is its best (I1). -/
theorem pcL_best (i : B3 → Prop) [DecidablePred i] (l : Bool) (b : B3) (a : Fin 2) :
    pcL i l b (careL l b) ≤ pcL i l b a := by
  unfold pcL careL
  split_ifs <;> fin_cases a <;> norm_num [socialCost, careCost, accProb]

/-! ### Model A: reciprocal risk between a person and a robot; the premises of (a) are consistent -/

/-- Welfare in model A. The individual (0) and the AI in a robot (1) may each injure the other: without liability
(`false`) neither takes care, and in state 0 the individual harms the robot, in state 1 the robot harms the individual
(harm `8`, from `10`). Under insured strict liability (`true`) both take care (cost `1`) and no accident happens. The
third being is unaffected. -/
noncomputable def wA (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if l then 9 else if (b = 0 ∧ s = 1) ∨ (b = 1 ∧ s = 0) then 2 else 10

theorem wA_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wA l s b ∧ wA l s b ≤ 200 := by
  unfold wA; split_ifs <;> norm_num

/-- Model A. -/
noncomputable abbrev modelA : Contract world :=
  econ Bool wA wA_bounds (pcL fun b => b ≠ 2) careL (pcL_best _)

/-- **Premise R holds in model A** for no liability: each of the two can expect `10` less the social cost of no care,
`2`. -/
theorem modelA_reciprocal : Reciprocal modelA {0, 1} false (fun _ => 10)
    fun s => socialCost careCost accProb 8 (id (modelA.act false s 0)) := by
  refine ⟨fun b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [Fin.sum_univ_four, wA, socialCost, careCost, accProb, careL] <;> norm_num

/-- Insured strict liability in model A: each of the two gets `10` less the social cost of care, `1`, for sure. -/
theorem modelA_insured : Insured modelA {0, 1} true (fun _ => 10) (socialCost careCost accProb 8 1) := by
  refine ⟨fun s b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> norm_num [wA, socialCost, careCost, accProb]

/-- **(a) in model A: the veil rejects no liability**, by `noLiability_not_justified`; all its premises hold. -/
theorem modelA_noLiability : modelA.Superior true false ∧ ¬ modelA.Justified false :=
  noLiability_not_justified careCost_strictMono ⟨1, care_pays⟩ (i := 0) trivial (care := id)
    Function.surjective_id (r := fun s => wA false s 0)
    (fun s a => by simp [pcL, careL, careCost]) modelA_reciprocal care_efficient modelA_insured
    (fun s b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      fin_cases b <;> simp_all [wA])
    ⟨0, by simp⟩ (Set.mem_univ _)

/-- **Insured strict liability is justified in model A.** -/
theorem modelA_justified : modelA.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm modelA_noLiability.1
  · exact superior_irrefl _

/-! ### Model B: the AI in a robot injures the individual, and is the worst-off; premises R and O are needed -/

/-- Welfare in model B. Only the AI in a robot (1) can injure, and only the individual (0): without liability
(`false`) the AI takes no care and in state 0 harms the individual (harm `8`, from `10`); its own welfare is `0`, the
lowest of all. Under insured strict liability (`true`) it takes care (cost `1`, welfare `-1`) and the individual is
safe. Care pays, exactly as in model A; only the reciprocity is missing. -/
noncomputable def wB (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if b = 1 then (if l then -1 else 0) else if l then 10 else if s = 0 then 2 else 10

theorem wB_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wB l s b ∧ wB l s b ≤ 200 := by
  unfold wB; split_ifs <;> norm_num

/-- Model B. -/
noncomputable abbrev modelB : Contract world :=
  econ Bool wB wB_bounds (pcL fun b => b = 1) careL (pcL_best _)

/-- **No liability is justified in model B**: the chooser `min (·, 0)`, who looks to the worst-off, strictly prefers
it, because insured liability lowers the AI, the worst-off being, further. -/
theorem modelB_none_justified : modelB.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall fun T => ?_)
    rw [econ_value, econ_value]
    norm_num [Fin.sum_univ_four, Fin.sum_univ_three, wB]

/-- **Insured strict liability is justified in model B too**: the utilitarian chooser strictly prefers it. -/
theorem modelB_insured_justified : modelB.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
    rw [econ_value, econ_value]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, wB]
    norm_num
  · exact superior_irrefl _

/-- **Premise R fails in model B**: no base levels and costs make no liability reciprocal and insured liability
certain for the individual and the AI together. -/
theorem modelB_not_reciprocal :
    ¬ ∃ (base : B3 → ℝ) (k : Fin 4 → ℝ) (k' : ℝ), Reciprocal modelB {0, 1} false base k ∧
      Insured modelB {0, 1} true base k' := by
  rintro ⟨base, k, k', hR, hI⟩
  have h0 := hR.mean 0 (by simp)
  have h1 := hR.mean 1 (by simp)
  have i0 := hI.sure 0 0 (by simp)
  have i1 := hI.sure 0 1 (by simp)
  simp [Fin.sum_univ_four, wB] at h0 h1 i0 i1
  linarith

/-- **(a) Premise R is needed.** In model B every axiom of `Lex.Axioms` holds, and every hypothesis of
`noLiability_not_justified` except premise R: care is costly and pays (the same `careCost`, `accProb`, harm `8` as in
model A), the AI's payoff under no liability is its welfare less its cost of care (I1), efficient care is insured
strict liability. Yet no liability is justified. -/
theorem modelB_reciprocity_needed :
    StrictMono careCost ∧ socialCost careCost accProb 8 1 < socialCost careCost accProb 8 ⊥ ∧
      EfficientCare careCost accProb 8 1 ∧
      (∀ s a, modelB.payoffIf false s 1 a = wB false s 1 - careCost (id a)) ∧
      modelB.Justified false :=
  ⟨careCost_strictMono, care_pays, care_efficient, fun s a => by simp [pcL, careL, careCost],
    modelB_none_justified⟩

/-- **(e) Premise O is needed.** In model B the AI pays for care and the individual is compensated: every clause of
premise O holds except the order (the AI, after paying, is worse off than the individual it compensates), the expected
compensation exceeds the payer's cost, and the two have equal standing; yet the law without liability is justified. -/
theorem modelB_order_needed :
    (1 : B3) ∉ ({0} : Finset B3) ∧ (∀ s, modelB.welfare false s 1 = 0) ∧
      (∀ s, modelB.welfare true s 1 = 0 - 1) ∧
      (∀ s, ∀ v ∈ ({0} : Finset B3), modelB.welfare false s v ≤ modelB.welfare true s v) ∧
      (∀ s b, b ≠ 1 → b ∉ ({0} : Finset B3) → modelB.welfare true s b = modelB.welfare false s b) ∧
      mass modelB * 1 < ∑ s ∈ modelB.states, ∑ v ∈ ({0} : Finset B3),
        modelB.prob s * (modelB.welfare true s v - modelB.welfare false s v) ∧
      ¬ (∀ s, ∀ v ∈ ({0} : Finset B3), modelB.welfare true s v ≤ 0 - 1) ∧ modelB.Justified false := by
  refine ⟨by decide, fun s => by simp [wB], fun s => by norm_num [wB], fun s v hv => ?_, fun s b h1 h0 => ?_, ?_,
    fun h => ?_, modelB_none_justified⟩
  · simp only [Finset.mem_singleton] at hv
    subst hv
    fin_cases s <;> norm_num [wB]
  · simp only [Finset.mem_singleton] at h0
    fin_cases b <;> simp_all [wB]
  · simp [mass, Fin.sum_univ_four, wB]
    norm_num
  · have := h 0 0 (by simp)
    norm_num [wB] at this

/-! ### Model C: the controller of an AI is liable; premise O is consistent -/

/-- Welfare in model C. The AI in a robot (1) acts for its controller, the individual 2, who chooses the care. With
liability on the AI alone (`false`; the AI has no assets, so the controller pays nothing), the controller takes no
care, earns `20`, and in state 0 the robot harms the individual 0 (harm `8`, from `10`). With strict liability of the
controller and mandatory insurance (`true`) the controller takes care (cost `1`, welfare `19`) and no accident
happens. The AI's own welfare is `5` either way. -/
noncomputable def wC (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 1 then 5 else if b = 2 then (if l then 19 else 20) else if l then 10 else if s = 0 then 2 else 10

theorem wC_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wC l s b ∧ wC l s b ≤ 200 := by
  unfold wC; split_ifs <;> norm_num

/-- Model C. -/
noncomputable abbrev modelC : Contract world :=
  econ Bool wC wC_bounds (pcL fun b => b = 2) careL (pcL_best _)

/-- **Premise O holds in model C**: the controller pays `1` and, after paying (`19`), is better off than the
individual it compensates (`10`). -/
theorem modelC_compensation : Compensation modelC false true 2 {0} 20 1 := by
  refine ⟨by decide, by norm_num, fun s => by simp [wC], fun s => by norm_num [wC], fun s v hv => ?_,
    fun s v hv => ?_, fun s b h2 h0 => ?_⟩
  · simp only [Finset.mem_singleton] at hv
    subst hv
    fin_cases s <;> norm_num [wC]
  · simp only [Finset.mem_singleton] at hv
    subst hv
    norm_num [wC]
  · simp only [Finset.mem_singleton] at h0
    fin_cases b <;> simp_all [wC]

/-- **(e) in model C: strict liability of the controller with mandatory insurance is superior**, by
`controller_superior`; all its premises hold. -/
theorem modelC_controller : modelC.Superior true false ∧ ¬ modelC.Justified false :=
  controller_superior modelC_compensation (fun _ _ => rfl)
    (by simp [mass, Fin.sum_univ_four, wC]; norm_num) (Set.mem_univ _)

/-- **Strict liability of the controller with mandatory insurance is justified in model C.** -/
theorem modelC_justified : modelC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm modelC_controller.1
  · exact superior_irrefl _

/-! ### Model D: residual risk; the premises of (d) are consistent -/

/-- Welfare in model D. The individual and the AI in a robot each face a residual harm of `4` that care cannot
prevent: under negligence (`false`) it falls on the victim (the AI in state 0, the individual in state 1); under
insured strict liability (`true`) each pays a premium of `1` (the expected harm, `4 · 1/4`) and is made whole. -/
noncomputable def wD (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if l then 9 else if (b = 0 ∧ s = 1) ∨ (b = 1 ∧ s = 0) then 6 else 10

theorem wD_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wD l s b ∧ wD l s b ≤ 200 := by
  unfold wD; split_ifs <;> norm_num

/-- Model D: the care choice plays no part (nobody's private cost depends on it). -/
noncomputable abbrev modelD : Contract world :=
  econ Bool wD wD_bounds (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => le_rfl)

/-- **(d) in model D: the veil rejects leaving the residual harm uninsured**, by `uninsured_not_justified`; premise R
holds with the same per-being cost `1` under both laws. -/
theorem modelD_uninsured : modelD.Superior true false ∧ ¬ modelD.Justified false := by
  refine uninsured_not_justified (G := {0, 1}) (base := fun _ => 10) (k' := 1) ⟨fun b hb => ?_⟩
    ⟨fun s b hb => ?_⟩ (fun s b hb => ?_) (b0 := 0) (by simp) (s0 := 1) (by norm_num [wD]) (Set.mem_univ _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Fin.sum_univ_four, wD] <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wD]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    fin_cases b <;> simp_all [wD]

end Models

/-! ## Moved here from `Lex.ContractsII` -/

/-! ### The least-cost avoider and the superior risk bearer (clean)

A loss `L` happens with chance `q`. The party that bears it either prevents it, at cost `k`, or insures it, at the
fair premium `q L` loaded by the share `η ≥ 0` (a diversified party pools it nearly at the fair price, `η = 0`); a
self-interested bearer takes the cheaper (I1). A default rule that puts the risk on a party sets the pair's joint cost
to that party's `bearerCost`. -/

section Bearer

/-- **What a risk costs the party that bears it** (clean, I1): the cheaper of preventing it and insuring it. -/
noncomputable def bearerCost (k q L η : ℝ) : ℝ := min k (q * L * (1 + η))

/-- **Posner and Rosenfield (1977): the loss on the superior risk bearer.** A party that prevents the loss no dearer
and insures it no dearer bears it at no higher joint cost. -/
theorem bearerCost_le {k k' q L η η' : ℝ} (hk : k ≤ k') (hη : η ≤ η') (hqL : 0 ≤ q * L) :
    bearerCost k q L η ≤ bearerCost k' q L η' := by
  unfold bearerCost
  exact min_le_min hk (mul_le_mul_of_nonneg_left (by linarith) hqL)

/-- **Strictly cheaper** where the better bearer's cost is below both of the other's options. -/
theorem bearerCost_lt {k k' q L η η' : ℝ} (h1 : bearerCost k q L η < k')
    (h2 : bearerCost k q L η < q * L * (1 + η')) : bearerCost k q L η < bearerCost k' q L η' :=
  lt_min h1 h2

/-- **Two risks, each to the party that controls it.** Risk 1 is prevented more cheaply by `a` (`a₁ ≤ b₁`), risk 2 by
`b` (`b₂ ≤ a₂`), and both insure alike. Putting each risk on its controller costs no more than any other assignment.
Read: the risk of loss of goods passes with control of them (the seller before delivery, the buyer after); the
contractor bears the risk of the work until acceptance, the client the risk of its own specifications and materials;
the payment provider bears forgeries and failures of its system, the user its own gross negligence; the principal is
bound by its agent within the authority it set. -/
theorem by_control {a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ} (h1 : a₁ ≤ b₁) (h2 : b₂ ≤ a₂)
    (hk₁ : k₁ = a₁ ∨ k₁ = b₁) (hk₂ : k₂ = b₂ ∨ k₂ = a₂) :
    bearerCost a₁ q₁ L₁ η + bearerCost b₂ q₂ L₂ η ≤ bearerCost k₁ q₁ L₁ η + bearerCost k₂ q₂ L₂ η := by
  have e1 : a₁ ≤ k₁ := by rcases hk₁ with rfl | rfl <;> linarith
  have e2 : b₂ ≤ k₂ := by rcases hk₂ with rfl | rfl <;> linarith
  unfold bearerCost
  exact add_le_add (min_le_min e1 le_rfl) (min_le_min e2 le_rfl)

end Bearer

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias ex_le_of_mean_floor := Contract.expect_le_of_mean_floor

end Lex.Torts

/-! ## Moved here: comparative statics (from `Lex.TortsII`) -/

namespace Lex.Torts

open Finset
variable {X : Type*}

/-- Adding a constant to a cost changes none of its minimizers. -/
theorem minimizes_add_const {f : X → ℝ} {k : ℝ} {x : X} :
    Minimizes (fun y => f y + k) x ↔ Minimizes f x := by
  simp only [Minimizes, add_le_add_iff_right]

/-- Scaling a cost by a positive factor changes none of its minimizers. -/
theorem minimizes_mul_const {f : X → ℝ} {k : ℝ} (hk : 0 < k) {x : X} :
    Minimizes (fun y => k * f y) x ↔ Minimizes f x := by
  constructor
  · intro h y
    exact not_lt.1 fun hlt => absurd (h y) (not_le.2 (mul_lt_mul_of_pos_left hlt hk))
  · intro h y
    exact mul_le_mul_of_nonneg_left (h y) hk.le

/-- **More liability, less risk** (comparative statics in the harm). If an injurer facing the liability `h₁` chooses
care `x₁`, and facing a larger liability `h₂` chooses `x₂`, then the accident risk at `x₂` is no higher than at `x₁`.
No order on care, no smoothness and no convexity is needed: add the two optimality conditions. -/
theorem risk_antitone_harm {c π : X → ℝ} {h₁ h₂ : ℝ} (h12 : h₁ < h₂) {x₁ x₂ : X}
    (hx₁ : Minimizes (fun y => c y + π y * h₁) x₁) (hx₂ : Minimizes (fun y => c y + π y * h₂) x₂) :
    π x₂ ≤ π x₁ := by
  have a := hx₁ x₂
  have b := hx₂ x₁
  simp only at a b
  by_contra hne
  have hne := not_le.1 hne
  nlinarith [mul_pos (sub_pos.2 hne) (sub_pos.2 h12)]

/-! ## Names moved (deprecated aliases, continued) -/

@[deprecated (since := "2026-12-11")] alias Minimizes := Lex.Minimizes

end Lex.Torts
