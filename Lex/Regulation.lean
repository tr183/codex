/-
Lex.Regulation: how offices make rules and decide on single beings, and when courts review them. Rulemaking procedure
(notice, comment, the record, interim rules, guidance, rules against case-by-case decision), central review of rules,
petitions and inaction, hearings when an office decides on one being (Mathews v. Eldridge as an error-cost theorem;
separation of functions), and the timing of review (exhaustion, ripeness, pre-enforcement review, finality).
Moved: the Mathews test and its before-or-after comparison (`mathewsLoss`, `mathews_iff`, `mathews_mono_stake`,
`mathews_mono_risk`, `preLoss`, `postLoss`, `pre_better_iff`, `post_of_emergency`, `pre_vs_none_iff`) to `Lex.Courts`,
and `hearing_band_both_justified` to `Courts.Reform.band_both_justified` (deprecated aliases here); `finalErr` is
the core's `Courts.finalErr`.

Imports: Lex.Administration (it brings Lex.Policing, Lex.Property, Lex.PublicDebt with Lex.CostBenefit and Lex.Organs,
Lex.Litigation, Lex.ThreeActors, Lex.Courts, Lex.Checks) and Lex.HumanRights. Cited, not imported: Lex.Simplicity (Kaplow's trade-off), Lex.Adjudication, Lex.Transitions,
Lex.Evidence, Lex.DueProcess, Lex.Accountability.

Articles: 002.86, 002.87, 003.59, 003.60. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi
at once); where a result holds for fewer it says so. "Clean" means hypotheses on real numbers, no veil (premise I where
an actor's conduct is used).

WHAT IS DERIVED
1. Notice and comment (002.86). `n` commenters, each finding a flaw of a proposed rule with chance `δ`, leave it
   unnoticed with chance `(1 − δ)ⁿ`: the rate of wrong rules falls from `e` to `commentErr e δ n = e (1 − δ)ⁿ`,
   falling in `n` (`commentErr_antitone`, strictly `commentErr_strictAnti`) toward zero (`commentErr_tendsto`). In the
   contract a comment procedure is superior where its cost, progressively funded, is below `e (1 − (1 − δ)ⁿ)` times
   the stake (`comment_superior`; every chooser weakly, the utilitarian strictly), and not owed where it is not worth
   it (`comment_not_superior`). The same count is the check on capture: a hidden deal is a flaw comment can find
   (McCubbins, Noll and Weingast).
2. The record (002.86). Review that cannot test the grounds of a rule catches nothing; confining the office to the
   grounds in the record (comments answered there) raises the value of review strictly (`record_raises_review`, from
   `Administration.reasons_raise_review_strict`).
3. Interim rules (002.86). Acting at once, with comment afterwards recovering the share `θ` of what prior comment
   would catch, beats waiting for comment exactly when the harm of delay exceeds the lost part (`interim_better_iff`);
   with no harm of delay prior comment wins (`prior_comment_of_no_delay`); comment must follow an interim rule
   (`interim_comment_after`).
4. Guidance binds no one (002.86; premise I). Where the procedure attaches to a label, a self-interested office issues
   every rule under the label that escapes it (`label_escape`): the procedure must attach to the effect, so a document
   that binds is a rule, and guidance issued without the procedure binds no one.
5. Rules against case-by-case decision (002.86; Kaplow 1992). Over `n` cases a rule costs `K + n (c_r + e_r H)`, a
   standard `n (c_s + e_s H)`. Where the rule saves per case, it is better exactly when `n > K / gap`
   (`rule_better_iff`), so for every frequent enough question (`rule_better_eventually`); where it saves nothing per
   case it is never better (`standard_better_of_no_saving`). The office chooses the form by the frequency of the
   question.
6. Central review (002.87). A reviewer under the same control as the rulemaking office is bad when it is, so it
   catches honest errors only (`same_review_gain`: `(1 − p) ε r`); an independent reviewer catches more, by exactly
   `p (1 − p) r (1 − ε)` (`same_sub_indep`, `indep_lt_same`): Art. 25's `p (1 − p)` term. Central review is superior
   where it lowers wrong rules by more than its cost (`central_review_superior`). A captured reviewer is checked by
   publishing its changes (`publish_changes_superior`, from `Administration.disclosure_superior`).
7. Petitions and inaction (002.87). A duty to answer petitions with reasons is worth it exactly when its cost is
   below the chance a petition shows a needed rule times its worth (`petition_worth_iff`). An office whose budget
   reflects only the share `α < 1` of an act's value omits acts worth more than their cost (`office_omits`); review of
   an omission that a duty of the code makes wrongful is superior where worth its cost (`inaction_review_superior`),
   while review of inaction no duty requires, where the court errs no less than the office, prevents nothing and is
   not superior (`discretionary_inaction_not_superior`; utilitarian rejects, whoever pays).
8. Hearings when an office decides on one being (003.59). The Mathews balance as an error-cost theorem: a hearing that
   takes the rate of wrong deprivations from `e₀` to `e₁` is worth its cost `h` exactly when `h < (e₀ − e₁) L`
   (`Courts.mathews_iff`), monotone in the private interest `L` (`Courts.mathews_mono_stake`) and in the reduction of risk
   (`Courts.mathews_mono_risk`); before or after: a hearing before the deprivation beats a prompt one after it exactly when
   the wrongly deprived's interim loss exceeds the expected harm of delay (`Courts.pre_better_iff`, `Courts.pre_vs_none_iff`), so in
   emergencies the hearing comes after (`Courts.post_of_emergency`). In the contract: the hearing is superior where worth its cost (`hearing_superior`; every
   chooser weakly, the utilitarian strictly), not where not (`hearing_not_superior`), and the cautious chooser
   `min (·) t` strictly prefers it whenever it lowers errors at all, progressively funded (`hearing_cautious`): between
   the two the choosers split and both laws are justified (`Courts.Reform.band_both_justified`). Separation of functions: a
   decider who investigated (stake `β > 0`) errs strictly more (`separation_lowers_error`), and separation is superior
   where worth its cost (`separation_superior`).
9. Timing of review (003.60). Exhaustion (restating `HumanRights.exhaust_le_direct_iff` for one polity): with the delay
   it imposes counted (`δ`), an internal remedy first costs no more than going to court exactly when
   `c_L + δ ≤ (1 − q)(p_S H + c_S)` (`exhaust_delay_iff`); a futile remedy (`q = 1`: the same office or its controller)
   or a delay as large as what the court corrects makes exhaustion strictly worse (`exhaust_futile`,
   `exhaust_irreparable`). Ripeness: waiting for facts is better exactly when the hardship of waiting is below the
   error it avoids (`ripe_iff`). Pre-enforcement review: without it a being tests a rule only by breaking it; with it
   (cost `c`, error `e`) its loss is `c + e v` (`preenforcement_iff`), and where the sanction is high this is the
   condition `c < (1 − e) v` (`preenforcement_of_high_sanction`). Finality: reviewing only final acts is better exactly
   when the harm of waiting is below the cost of reviews that later steps would make moot (`finality_iff`).

PREMISES, EACH CONSISTENT AND NEEDED (models of §5: `ThreeActors.Courts3`'s court model with three individuals, one bad
in each state, so G3 holds; every axiom of `Lex.Axioms` holds)
- Comment, hearings, separation, central review as court reforms (progressively funded, worth the cost): consistent
  (`Models.comment_model`, `Models.hearing_model`, `Models.separation_model`, `Models.central_model`); worth the cost
  needed (`Models.hearing_band_model`: at cost `1/2` the law without the hearing is justified too;
  `ThreeActors.Courts3.worth_needed`); progressive funding needed (`ThreeActors.Courts3.progressive_needed`, cited).
- The duty in review of inaction: needed (`discretionary_inaction_not_superior`: without the lower error a duty
  defines, review is not superior).
- Independence of the central reviewer: needed (`same_review_gain`: under common control it catches no bad rule).
- Clean premises are exact (`iff`) and their numeric instances are in §5 (`Models.kaplow_example`,
  `Models.mathews_example`, `Models.exhaust_example`, `Models.ripe_example`).

NOT DERIVABLE, AND THE RANK (no rule is added above the veil)
- The numbers: which rules are worth comment (the classes exempted), the length of the comment period, the interim
  share `θ`, the frequency at which an office must use a rule, the classes of decisions owing a hearing and its form,
  the time limits for answering petitions and for review. DEFAULTs below the veil, set by the legislature.
- In the band where the hearing lowers errors but costs more than it saves, the utilitarian rejects it and the
  cautious chooser requires it: both laws are justified (`Courts.Reform.band_both_justified`). DEFAULT: the utilitarian test
  (Mathews), except where the deprivation would leave the being below the safety-net minimum, where the hearing comes
  first (the cautious chooser's verdict, which the veil admits).

CHOICES MADE: RG1 comment where worth it, every being
may comment, the office answers in the record; RG2 decisions only on the record; RG3 interim rules only on a finding of
urgency, lapsing unless confirmed after comment; RG4 guidance binds no one, the procedure attaches to the effect; RG5
the office chooses rule or case-by-case by frequency (DEFAULT); RG6 central review by an office independent of the
rulemaking office's controller, by the veil's test, its changes published; RG7 petitions answered with reasons within
a time limit, silence a refusal open to review; RG8 inaction reviewable only where a duty is breached; RG9 hearings by
the Mathews test, before the deprivation unless urgent, before it wherever the being would fall below the safety-net
minimum (DEFAULT); RG10 separation of investigating and deciding; RG11 exhaustion only of effective internal remedies,
never of futile ones or where delay does irreparable harm; RG12 ripeness by fitness and hardship; pre-enforcement review
of every rule; review of final acts, with interim review where waiting causes harm that cannot be undone.
-/
import Lex.Administration
import Lex.HumanRights

open Finset Filter

namespace Lex.Regulation

/-! ## 1. Rulemaking procedure (002.86) -/

section Comment

/-- **The rate of wrong rules after comment.** A proposed rule is wrong (a flaw, an error, a hidden deal with an
interest) with chance `e`; each of `n` commenters, independently, finds the flaw with chance `δ`, and a flaw found is
corrected. The rule stays wrong with chance `e (1 − δ)ⁿ`. -/
noncomputable def commentErr (e δ : ℝ) (n : ℕ) : ℝ := e * (1 - δ) ^ n

/-- Without comment the rate is the office's own. -/
theorem commentErr_zero (e δ : ℝ) : commentErr e δ 0 = e := by
  simp [commentErr]

/-- **What comment prevents**: the fall in the rate of wrong rules is `e (1 − (1 − δ)ⁿ)`. -/
theorem comment_drop (e δ : ℝ) (n : ℕ) : e - commentErr e δ n = e * (1 - (1 - δ) ^ n) := by
  unfold commentErr; ring

/-- **More commenters, fewer wrong rules** (clean). -/
theorem commentErr_antitone {e δ : ℝ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Antitone (commentErr e δ) :=
  fun _ _ hmn => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) hmn) he

/-- **Strictly, where flaws occur and each commenter may find one** (clean). -/
theorem commentErr_strictAnti {e δ : ℝ} (he : 0 < e) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictAnti (commentErr e δ) :=
  fun _ _ hmn => mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hmn) he

/-- **With enough commenters, almost no flaw survives** (clean). -/
theorem commentErr_tendsto {e δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (commentErr e δ) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
  have h2 := h.const_mul e
  rw [mul_zero] at h2
  exact h2

/-- Comment never raises the rate of wrong rules. -/
theorem commentErr_le {e δ : ℝ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) : commentErr e δ n ≤ e := by
  have := commentErr_antitone he hδ0 hδ1 (Nat.zero_le n)
  rwa [commentErr_zero] at this

variable {W : World} {C : Contract W}

/-- **Notice and comment is superior where it is worth its cost** (002.86; every chooser weakly, the utilitarian
strictly). Read `Courts.Reform C l l'` as the move to a law under which an office publishes a proposed rule and any
being may comment before it is made: the beings the rule may wrong (`parties`) face the rate `e` of wrong rules
without comment and `commentErr e δ n` with it; the cost of the procedure (the office's work, the delay) falls on
payers no worse off than the parties. Where that cost is below `e (1 − (1 − δ)ⁿ)` times the stake, comment is
superior. -/
theorem comment_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e δ : ℝ} {n : ℕ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * case b ∧
      Courts.mass C R.wrong' b = commentErr e δ n * case b)
    (hlt : R.burden < e * (1 - (1 - δ) ^ n) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (commentErr_le he hδ0 hδ1 n) hc (by rw [comment_drop]; exact hlt)

/-- **Comment is not owed where it is not worth its cost** (002.86; the utilitarian rejects, whoever pays): a rule whose
expected flaws comment would hardly reduce (a technical correction, a rule restating a statute) may be made without
it. -/
theorem comment_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e δ : ℝ} {n : ℕ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e * case b ∧
      Courts.mass C R.wrong' b = commentErr e δ n * case b)
    (hlt : e * (1 - (1 - δ) ^ n) * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [comment_drop]; exact hlt)

end Comment

section Record

/-- **Deciding on the record raises the value of review** (002.86; clean). Where an office may rest a rule on grounds
outside the record, a reviewing court can test nothing and catches no wrong rule (catch rate `0`); confined to the
record, with the comments and its answers in it, the court catches the share `r > 0`. Where wrong rules occur
(`e > 0`), review is then strictly worth more (`Administration.reasons_raise_review_strict`). -/
theorem record_raises_review {e r e' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : 0 < r) :
    Courts.drop (Courts.errAfter e 0 e') 0 < Courts.drop (Courts.errAfter e r e') 0 :=
  Administration.reasons_raise_review_strict he0 he1 hr le_rfl

end Record

section Interim

/-- **The loss of acting at once** without prior comment, with comment afterwards recovering the share `θ` of the
flaws prior comment would catch (worth `g`): the rest, `(1 − θ) g`. -/
def interimLoss (θ g : ℝ) : ℝ := (1 - θ) * g

/-- **Interim rules: acting at once beats waiting for comment exactly when the harm of the delay exceeds the part of
comment's value that comment afterwards cannot recover** (002.86; clean). Waiting loses `D`, the harm a delay of the
rule does (an emergency the rule meets); acting at once and taking comment afterwards loses `(1 − θ) g`. -/
theorem interim_better_iff (θ g D : ℝ) : interimLoss θ g < D ↔ g - D < θ * g := by
  unfold interimLoss
  constructor <;> intro h <;> linarith

/-- **Without harm of delay, prior comment wins** (clean): where comment afterwards recovers less than all (`θ < 1`)
and comment is worth something (`g > 0`), an interim rule does strictly worse than waiting, whose loss is then
nothing. Urgency, not convenience, is the only ground for an interim rule. -/
theorem prior_comment_of_no_delay {θ g : ℝ} (hθ : θ < 1) (hg : 0 < g) : 0 < interimLoss θ g :=
  mul_pos (by linarith) hg

/-- **An interim rule must be followed by comment** (clean): comment afterwards (`θ > 0`) leaves strictly less of the
flaws than none (`interimLoss 0 g = g`). Hence an interim rule lapses unless it is confirmed after comment. -/
theorem interim_comment_after {θ g : ℝ} (hθ : 0 < θ) (hg : 0 < g) : interimLoss θ g < interimLoss 0 g := by
  unfold interimLoss
  nlinarith

end Interim

section Guidance

variable {W : World} {C : Contract W}

/-- **Guidance binds no one: a procedure attached to a label is escaped** (002.86; premise I). Where the procedure
(comment, the record, review) is owed for documents called "rules" and not for documents called "guidance", and
issuing the same binding text as guidance spares the office the procedure's cost `κ > 0`, a self-interested office
never issues it as a rule. So the procedure must attach to the effect: a document that binds beings or courts is a
rule, and guidance made without the procedure binds no one. -/
theorem label_escape {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {asRule asGuidance : C.Action} {κ : ℝ} (hκ : 0 < κ)
    (h : C.payoffIf l s o asGuidance = C.payoffIf l s o asRule + κ) : C.act l s o ≠ asRule :=
  Contract.act_ne_of_lt ho hs (a' := asGuidance) (by linarith)

end Guidance

section RulesStandards

/-- **The expected cost of deciding `n` cases under a rule**: making it once (`K`), then per case its cost `cr` and
its error `er` times the harm `H` of a wrong decision. -/
def ruleCost (K cr er H n : ℝ) : ℝ := K + n * (cr + er * H)

/-- **The expected cost of deciding `n` cases one by one** under a standard: per case its cost `cs` and its error `es`
times `H`. -/
def standardCost (cs es H n : ℝ) : ℝ := n * (cs + es * H)

/-- **Kaplow: a rule is better exactly when the question is frequent enough** (002.86; clean; Kaplow 1992). Where the
rule saves `gap > 0` per case (cheaper or more accurate application), it is better than deciding case by case exactly
when the number of cases exceeds `K / gap`. -/
theorem rule_better_iff {K cr er cs es H n : ℝ} (hgap : 0 < (cs + es * H) - (cr + er * H)) :
    ruleCost K cr er H n < standardCost cs es H n ↔ K / ((cs + es * H) - (cr + er * H)) < n := by
  unfold ruleCost standardCost
  rw [div_lt_iff₀ hgap]
  constructor <;> intro h <;> nlinarith

/-- **Every frequent enough question is decided by a rule** (clean). -/
theorem rule_better_eventually {K cr er cs es H : ℝ} (hgap : 0 < (cs + es * H) - (cr + er * H)) :
    ∃ N : ℝ, ∀ n, N < n → ruleCost K cr er H n < standardCost cs es H n :=
  ⟨K / ((cs + es * H) - (cr + er * H)), fun _ hn => (rule_better_iff hgap).2 hn⟩

/-- **A rule that saves nothing per case is never better** (clean): it only adds the cost of making it. -/
theorem standard_better_of_no_saving {K cr er cs es H n : ℝ} (hK : 0 < K) (hn : 0 ≤ n)
    (hno : cs + es * H ≤ cr + er * H) : standardCost cs es H n < ruleCost K cr er H n := by
  unfold ruleCost standardCost
  nlinarith [mul_le_mul_of_nonneg_left hno hn]

end RulesStandards

/-! ## 2. Central review of rules; petitions; inaction (002.87) -/

section CentralReview

/-- **The rate of wrong rules after review by an independent reviewer.** The rulemaking office is bad (or captured)
with chance `p` and otherwise errs with chance `ε`; the reviewer, independent, is bad with the same chance `p` (G2) and,
when good, catches a wrong rule with chance `r`. A wrong rule passes when the reviewer is bad or misses it. -/
def indepRate (p ε r : ℝ) : ℝ := (p + (1 - p) * ε) * (p + (1 - p) * (1 - r))

/-- **The rate after review by a reviewer under the same control** as the rulemaking office (the same government
directs both): it is bad exactly when the office is, so a bad rule always passes; only honest errors are caught. -/
def sameRate (p ε r : ℝ) : ℝ := p + (1 - p) * ε * (1 - r)

/-- **A reviewer under the same control catches honest errors only** (002.87; clean): it lowers the rate of wrong
rules by `(1 − p) ε r`, the honest errors it catches, and by nothing of what a bad or captured office does. -/
theorem same_review_gain (p ε r : ℝ) : (p + (1 - p) * ε) - sameRate p ε r = (1 - p) * ε * r := by
  unfold sameRate; ring

/-- **What independence adds is Art. 25's term** (002.87; clean): `p (1 − p) r (1 − ε)`, the chance that the office is
bad and the reviewer good, times the catch rate. -/
theorem same_sub_indep (p ε r : ℝ) : sameRate p ε r - indepRate p ε r = p * (1 - p) * r * (1 - ε) := by
  unfold sameRate indepRate; ring

/-- **An independent reviewer leaves strictly fewer wrong rules** (002.87; clean), wherever the office may be bad
(`0 < p < 1`), the reviewer can catch something (`r > 0`) and the office is not always wrong (`ε < 1`). -/
theorem indep_lt_same {p ε r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hε : ε < 1) :
    indepRate p ε r < sameRate p ε r := by
  have h := same_sub_indep p ε r
  have : 0 < p * (1 - p) * r * (1 - ε) := mul_pos (mul_pos (mul_pos hp0 (by linarith)) hr) (by linarith)
  linarith

variable {W : World} {C : Contract W}

/-- **Central review is superior where it lowers wrong rules by more than it costs** (002.87; every chooser weakly, the
utilitarian strictly). Read `Courts.Reform C l l'` as the move to a law under which a central office reviews proposed
rules by the veil's test (Lex.CostBenefit: the unweighted test only for separated or compensated measures), taking
the rate of wrong rules from `E` to `E'`; its cost, the delay included, progressively funded. -/
theorem central_review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hE hc hlt

/-- **A captured reviewer is checked by publishing its changes** (002.87; every chooser weakly, the utilitarian
strictly; `Administration.disclosure_superior`). Read the reform as the move to a law under which every change the
central reviewer makes to a proposed rule, and every meeting with an interest about it, is published: a change bought
by an interest goes ahead only where no one detects it (`det`). Where publishing costs less than the harm it
prevents, it is superior. -/
theorem publish_changes_superior {l l' : C.Law} (R : Courts.Reform C l l') {det : C.State → Prop}
    (hdet : ∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) (hp : R.Progressive)
    (hlt : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b) :
    C.Superior l' l :=
  Administration.disclosure_superior R hdet hp hlt

end CentralReview

section Petitions

/-- **A duty to answer petitions with reasons is worth it exactly when its cost is below what petitions show**
(002.87; clean): a petition shows a needed rule (or a needed repeal) with chance `π`, worth `G`; answering it costs
`a`. Petitions are cheap information: the office learns what it would otherwise miss. -/
theorem petition_worth_iff (π G a : ℝ) : 0 < π * G - a ↔ a < π * G := sub_pos

/-- **An office that bears only part of an act's value omits useful acts** (002.87; clean). Where the office's budget
or credit reflects only the share `α < 1` of an act's value `V > 0` (the rest goes to beings outside it), every act
whose cost `κ` lies between `α V` and `V` is worth doing and yet not worth it to the office. -/
theorem office_omits {α V κ : ℝ} (hlo : α * V < κ) (hhi : κ < V) : α * V - κ < 0 ∧ 0 < V - κ :=
  ⟨by linarith, by linarith⟩

/-- Such acts exist whenever the office's share is below one (clean). -/
theorem omission_band {α V : ℝ} (hα : α < 1) (hV : 0 < V) : ∃ κ, α * V < κ ∧ κ < V :=
  ⟨(α * V + V) / 2, by nlinarith, by nlinarith⟩

variable {W : World} {C : Contract W}

/-- **Review of an omission the code makes a duty is superior where worth its cost** (002.87; every chooser weakly, the
utilitarian strictly). Read the reform as the move to a law under which a being affected by an office's failure to act
as a duty requires may ask a court to order the act, taking the rate of wrongful omissions from `E` to `E'`. -/
theorem inaction_review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h hE hc hlt

/-- **Review of inaction no duty requires is not superior** (002.87; the utilitarian rejects, whoever pays). Where no
duty marks an omission as wrong, a court ordering the act substitutes its judgment of policy for the office's; where
it errs no less (`E ≤ E'`: the rate of wrong choices is not lowered) and review costs anything, it prevents nothing.
Enforcement discretion and the choice of priorities stay with the office. -/
theorem discretionary_inaction_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    (hc : 0 ≤ R.stake case) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E ≤ E') (hcost : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by nlinarith [mul_le_mul_of_nonneg_right (sub_nonpos.2 hE) hc])

end Petitions

/-! ## 3. Hearings when an office decides on one being (003.59) -/

section Hearings

/-! The Mathews test and its before-or-after comparison (`mathewsLoss`, `mathews_iff`, `mathews_mono_stake`,
`mathews_mono_risk`, `preLoss`, `postLoss`, `pre_better_iff`, `post_of_emergency`, `pre_vs_none_iff`) moved to the core
(`Lex.Courts`): one error-cost test of a hearing for offices, courts, platforms and
associations. -/

variable {W : World} {C : Contract W}

/-- **A hearing is superior where it is worth its cost** (003.59; every chooser weakly, the utilitarian strictly). Read
`Courts.Reform C l l'` as the move to a law under which an office that withdraws a benefit, licence or status from a
being first hears it, taking the rate of wrong deprivations from `e₀` to `e₁`, its cost progressively funded. -/
theorem hearing_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hlt : R.burden < (e₀ - e₁) * R.stake case) : C.Superior l' l :=
  R.superior_rates hp h he hc hlt

/-- **A hearing not worth its cost is not superior** (003.59; the utilitarian rejects, whoever pays). -/
theorem hearing_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (hlt : (e₀ - e₁) * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h hlt

/-- **The cautious chooser wants the hearing whenever it lowers errors** (003.59; the chooser `min (·) t`). The being
an office deprives is at or below the level `t`, the payers above it; progressively funded, the chooser that counts
nothing above `t` sees only the errors prevented, so it strictly prefers the hearing whatever its cost (Goldberg v.
Kelly's verdict for those who live on the benefit). -/
theorem hearing_cautious {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hg : 0 < R.gain) :
    ∀ᶠ T in atTop, C.value T (fun x => min x R.t) l < C.value T (fun x => min x R.t) l' :=
  (R.eventually_value_min_sub hp).mono fun _ hT => by linarith

/-! Between Mathews and Goldberg the choosers split and the veil admits both: the core's
`Courts.Reform.band_both_justified` (this module's `hearing_band_both_justified`, moved there), read for
a hearing. -/

/-- **The investigator who decides errs more** (003.59; clean; Courts K12 applied to offices). A decider bad with
chance `p` and otherwise erring with chance `e` decides wrongly with chance `finalErr p e`; one who also investigated
the case, and so has a stake in its own findings (`β > 0`, read as capture), errs strictly more
(`Administration.own_power_de_novo` with equal expertise). -/
theorem separation_lowers_error {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1) :
    Courts.finalErr p e < Courts.finalErr (p + (1 - p) * β) e :=
  Administration.own_power_de_novo hp1 hβ le_rfl he1

/-- **Separating investigation from decision is superior where worth its cost** (003.59; every chooser weakly, the
utilitarian strictly): the move from a decider who investigated (rate `finalErr (p + (1 − p) β) e`) to an independent
hearing officer (rate `finalErr p e`), progressively funded. -/
theorem separation_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p β e : ℝ} (hp1 : p < 1) (hβ : 0 < β) (he1 : e < 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.finalErr (p + (1 - p) * β) e * case b ∧
      Courts.mass C R.wrong' b = Courts.finalErr p e * case b)
    (hlt : R.burden < (Courts.finalErr (p + (1 - p) * β) e - Courts.finalErr p e) *
      R.stake case) : C.Superior l' l :=
  R.superior_rates hp h (separation_lowers_error hp1 hβ he1).le hc hlt

end Hearings

/-! ## 4. Timing of review (003.60) -/

section Timing

/-- **Exhaustion with its delay counted.** `HumanRights.exhaustLoss` (an internal remedy first, cost `cL`, failing
with chance `qL`; then the court, residual harm `pS H` and cost `cS`), plus the harm `δ` the wait for the internal
remedy does. -/
def exhaustDelayLoss (qL pS H cL cS δ : ℝ) : ℝ := HumanRights.exhaustLoss qL pS H cL cS + δ

/-- **Exhaustion within one polity** (003.60; clean; `HumanRights.exhaust_le_direct_iff` with delay). Requiring an
internal remedy first costs no more than going to court at once exactly when its cost and delay together are at most
what it settles: `cL + δ ≤ (1 − qL)(pS H + cS)`. -/
theorem exhaust_delay_iff (qL pS H cL cS δ : ℝ) :
    exhaustDelayLoss qL pS H cL cS δ ≤ HumanRights.directLoss pS H cS ↔ cL + δ ≤ (1 - qL) * (pS * H + cS) := by
  have e : exhaustDelayLoss qL pS H cL cS δ - HumanRights.directLoss pS H cS =
      cL + δ - (1 - qL) * (pS * H + cS) := by
    unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss; ring
  constructor <;> intro h <;> linarith

/-- **No exhaustion of a futile remedy** (003.60; clean). An internal remedy that always fails (`qL = 1`: decided by the
office that acted, or by its controller) only adds its cost and delay. -/
theorem exhaust_futile {pS H cL cS δ : ℝ} (hc : 0 < cL + δ) :
    HumanRights.directLoss pS H cS < exhaustDelayLoss 1 pS H cL cS δ := by
  unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss
  linarith

/-- **No exhaustion where the wait does irreparable harm** (003.60; clean). Where the harm of waiting is at least what
the court's review is worth (`pS H + cS ≤ δ`) and the internal remedy costs anything, exhaustion is strictly worse,
however effective the internal remedy (`0 ≤ qL`). -/
theorem exhaust_irreparable {qL pS H cL cS δ : ℝ} (hq0 : 0 ≤ qL) (hX : 0 ≤ pS * H + cS)
    (hδ : pS * H + cS ≤ δ) (hcL : 0 < cL) :
    HumanRights.directLoss pS H cS < exhaustDelayLoss qL pS H cL cS δ := by
  unfold exhaustDelayLoss HumanRights.exhaustLoss HumanRights.directLoss
  nlinarith [mul_nonneg hq0 hX]

/-- **Ripeness: fitness against hardship** (003.60; clean; Abbott Laboratories). Reviewing a rule now errs with chance
`eN`, reviewing it once it is applied (the facts known) with chance `eL`; waiting costs the being `Wt` (complying in
the meantime, or the risk it runs). Waiting is better exactly when the hardship is below the error it avoids:
`Wt < (eN − eL) H`. The value of waiting is the quasi-option value of `CostBenefit.qov_nonneg`. -/
theorem ripe_iff (eN eL H Wt : ℝ) : eL * H + Wt < eN * H ↔ Wt < (eN - eL) * H := by
  constructor <;> intro h <;> nlinarith

/-- **Pre-enforcement review** (003.60; clean). Without it, a being that thinks a rule void (its conduct worth `v` to
it) either complies, losing `v`, or breaks the rule to test it, risking the sanction `S` should the court wrongly
uphold the rule (chance `e`) plus the cost `cB` of the proceedings: loss `min v (e S + cB)`. With it, at cost `c`, it
asks first and complies only if the court upholds the rule wrongly: loss `c + e v`. Pre-enforcement review is no worse
exactly when `c + e v` is at most both. -/
theorem preenforcement_iff (c e v S cB : ℝ) :
    c + e * v ≤ min v (e * S + cB) ↔ c + e * v ≤ v ∧ c + e * v ≤ e * S + cB := le_min_iff

/-- **Where the sanction is high, the test is `c ≤ (1 − e) v`** (003.60; clean). If testing by breach costs at least
the conduct is worth (`v ≤ e S + cB`), pre-enforcement review is no worse exactly when its cost is below the liberty it
saves from void rules, `(1 − e) v`. No being need break a rule to test it. -/
theorem preenforcement_of_high_sanction {c e v S cB : ℝ} (hS : v ≤ e * S + cB) :
    c + e * v ≤ min v (e * S + cB) ↔ c ≤ (1 - e) * v := by
  rw [min_eq_left hS]
  constructor <;> intro h <;> nlinarith

/-- **Finality** (003.60; clean). Reviewing each interim step costs `c`; reviewing only the final act saves `c` in the
cases later steps make moot (chance `m`), and costs the harm `d` that waiting does. Review of final acts only is
better exactly when `d < m c`; where waiting does harm that cannot be undone (`d` large), interim review is owed. -/
theorem finality_iff (m c d : ℝ) : (1 - m) * c + d < c ↔ d < m * c := by
  constructor <;> intro h <;> nlinarith

end Timing

/-! ## 5. Models: consistency under G3, and the premises needed -/

namespace Models

open ThreeActors.Courts3

/-- **Notice and comment, consistent with G3** (`ThreeActors.Courts3`'s court model with three individuals, one bad in
each state; cost `1/8`, progressively funded). Wrong rules at rate `1/2`, one commenter finding a flaw with chance
`1/2`: the rate falls to `commentErr (1/2) (1/2) 1 = 1/4`, and comment is superior (`comment_superior`). -/
theorem comment_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : commentErr (1 / 2) (1 / 2) 1 = 1 / 4 := by norm_num [commentErr]
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine comment_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e := 1 / 2) (δ := 1 / 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

/-- **The hearing, consistent with G3** (the model of `comment_model`): wrong deprivations fall from `1/2` to `1/4` at
cost `1/8`, and the hearing is superior (`hearing_superior`). -/
theorem hearing_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  refine hearing_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 2) (e₁ := 1 / 4)
    (RD_rates (by norm_num) Set.univ) (by norm_num) ?_
  rw [RD_burden, RD_stake]
  norm_num

/-- **Separation of functions, consistent with G3** (the model of `comment_model`): an investigating decider with stake
`β = 1/3` and honest error `1/4` errs at `finalErr (1/3) (1/4) = 1/2`, an independent hearing officer at
`finalErr 0 (1/4) = 1/4` (`separation_superior`). -/
theorem separation_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : Courts.finalErr (0 + (1 - 0) * (1 / 3)) (1 / 4) = 1 / 2 := by
    norm_num [Courts.finalErr]
  have e2 : Courts.finalErr 0 (1 / 4) = 1 / 4 := by norm_num [Courts.finalErr]
  refine separation_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (p := 0) (β := 1 / 3) (e := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1, e2]; exact hr b hb) ?_
  rw [e1, e2, RD_burden, RD_stake]
  norm_num

/-- **Central review, consistent with G3** (the model of `comment_model`): an independent reviewer with `p = 0`,
honest error and catch rate `1/2` takes wrong rules from `1/2` to `indepRate 0 (1/2) (1/2) = 1/4`
(`central_review_superior`). -/
theorem central_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : indepRate 0 (1 / 2) (1 / 2) = 1 / 4 := by norm_num [indepRate]
  refine central_review_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (E := 1 / 2)
    (E' := indepRate 0 (1 / 2) (1 / 2)) (fun b hb => by rw [e1]; exact hr b hb) (by rw [e1]; norm_num) ?_
  rw [e1, RD_burden, RD_stake]
  norm_num

/-- **Worth the cost is needed; the band of the hearing** (G3). In the same model at cost `1/2` (above the `1/4` the
hearing prevents, still progressive), with only the two laws feasible, both the law without the hearing and the law
with it are justified (`Courts.Reform.band_both_justified`): the utilitarian rejects the hearing, the cautious chooser
requires it. So the veil alone does not require a hearing that costs more than it prevents, nor forbid it. -/
theorem hearing_band_model : BadMinority (CD (1 / 2) (by norm_num) {0, 1}) ∧
    (CD (1 / 2) (by norm_num) {0, 1}).Justified 0 ∧ (CD (1 / 2) (by norm_num) {0, 1}).Justified 1 := by
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  exact Courts.Reform.band_both_justified (RD (1 / 2) (by norm_num) {0, 1}) rfl
    (RD_progressive (by norm_num) (by norm_num) _) (by rw [RD_gain]; norm_num)
    (by rw [RD_gain, RD_burden]; norm_num)

/-- **Kaplow's threshold, an instance** (clean): making a rule costs 10, it saves 2 per case; it is better from the
sixth case on, not at the fifth. -/
theorem kaplow_example : ruleCost 10 1 0 1 6 < standardCost 3 0 1 6 ∧ ¬ ruleCost 10 1 0 1 5 < standardCost 3 0 1 5 := by
  norm_num [ruleCost, standardCost]

/-- **The Mathews balance, an instance** (clean): a hearing cutting wrong deprivations from `1/2` to `1/4` on an
interest of 4 is owed at cost 0.9, not at cost 1.1. -/
theorem mathews_example : Courts.mathewsLoss (1 / 4) 4 (9 / 10) < Courts.mathewsLoss (1 / 2) 4 0 ∧
    ¬ Courts.mathewsLoss (1 / 4) 4 (11 / 10) < Courts.mathewsLoss (1 / 2) 4 0 := by
  norm_num [Courts.mathewsLoss]

/-- **Exhaustion, an instance** (clean): an internal remedy settling half the cases (`qL = 1/2`), with `pS H + cS = 2`,
is worth requiring at cost and delay `1/2`, not at `3/2`. -/
theorem exhaust_example : exhaustDelayLoss (1 / 2) 1 1 (1 / 4) 1 (1 / 4) ≤ HumanRights.directLoss 1 1 1 ∧
    ¬ exhaustDelayLoss (1 / 2) 1 1 (3 / 4) 1 (3 / 4) ≤ HumanRights.directLoss 1 1 1 := by
  norm_num [exhaustDelayLoss, HumanRights.exhaustLoss, HumanRights.directLoss]

/-- **Ripeness, an instance** (clean): waiting cuts error from `1/2` to `1/4` on a harm of 4; it is better at a
hardship of `1/2`, worse at `2`. -/
theorem ripe_example : (1 / 4 : ℝ) * 4 + 1 / 2 < 1 / 2 * 4 ∧ ¬ (1 / 4 : ℝ) * 4 + 2 < 1 / 2 * 4 := by
  norm_num

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mathewsLoss := Courts.mathewsLoss
@[deprecated (since := "2026-12-11")] alias mathews_iff := Courts.mathews_iff
@[deprecated (since := "2026-12-11")] alias mathews_mono_stake := Courts.mathews_mono_stake
@[deprecated (since := "2026-12-11")] alias mathews_mono_risk := Courts.mathews_mono_risk
@[deprecated (since := "2026-12-11")] alias preLoss := Courts.preLoss
@[deprecated (since := "2026-12-11")] alias postLoss := Courts.postLoss
@[deprecated (since := "2026-12-11")] alias pre_better_iff := Courts.pre_better_iff
@[deprecated (since := "2026-12-11")] alias post_of_emergency := Courts.post_of_emergency
@[deprecated (since := "2026-12-11")] alias pre_vs_none_iff := Courts.pre_vs_none_iff
@[deprecated (since := "2026-12-11")] alias hearing_band_both_justified := Courts.Reform.band_both_justified

end Lex.Regulation
