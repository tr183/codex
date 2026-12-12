/-
Lex.Interpretation: interpretation and conflicts of norms, derived from the veil on an error-cost model of courts.
`superior_gap` and `fidelity_gap` are aliases of `Adjudication.concurrence_gap` and `unpublished_not_applied` one of
`Transitions.unpublished_sanction_not_justified` (one copy each); `canon_superior` is proved by the core's
`Courts.Reform.superior_of_gap`. Article 002.76 (a)–(h), with two further parts: (i) interpretation as delegation from the legislature to courts, with penalty defaults, and (ii) the use
of legislative history as a strategic signal. The questions: should the constitution include interpretation rules
such as lex specialis and lex posterior, and can the laws and the axiom system guide the interpretation of existing
laws to the best outcome?

IMPORTS. `Lex.Adjudication` (it brings `Lex.Evidence`, `Lex.Courts`,
`Lex.Criminal`, `Lex.DueProcess`, `Lex.Accountability`, `Lex.Lineages`, `Lex.ThreeActors`) and
`Lex.Transitions`, whose `unpublished_sanction_not_justified` is this module's `unpublished_not_applied`. `Lex.Checks`, `Lex.Representation`, `Lex.Contracts` and `Lex.Treaties` are
cited, not used in a proof.

THE ENGINE. Every canon of interpretation is a rule telling a court how to decide a class of cases whose law is
unclear or in conflict. A canon is therefore a court reform in the sense of `Courts.Reform`: it takes the parties'
rate of wrong decisions from `E` to `E'` at some cost (drafting, the court's work), paid by progressive payers. By
`Courts.Reform.superior_of_rates` (from `Courts.Reform.superior_rates`) every chooser (every increasing concave
valuation: Rawls and Harsanyi at once) prefers it when its cost is below `(E − E')` times the stake; a canon that
raises the rate is never superior (`Courts.Reform.not_superior_of_raises`). What this module adds is each canon's pair
of rates, derived from G (every actor, legislators and judges included, is bad with an equal chance unknown ex ante),
G3 (bad actors a minority), I (self-interest), the publication results (`Lex.Transitions`) and the premises below, and the
comparison that decides each canon and the order among them. A "wrong decision" is one that departs from the law the
competent, checked maker would have chosen for the case: the meaning, not a court's preference.

DERIVED ("clean" = a statement about rates or a decision problem; "contract" = for every chooser).
(a) Lex superior. A norm of higher rank is made by more concurrences (amendment majorities, two chambers, review).
  Letting a lower norm override it hands the content to the office that makes the lower norm alone: captured with
  chance `p` instead of `p²` (G); the rate falls by `p(1−p)β(1−e₀)` (`superior_gap`, an alias of
  `Adjudication.concurrence_gap`), and lex superior is superior for every chooser (`lexSuperior_superior`). Where the
  lower specific rule is better, its gain is reached through the higher norm's own procedure (amendment, or a
  delegation clause in the higher norm): whenever amending costs no more than the capture loss, the higher rank with
  amendment is at least as good as override (`amend_ge_override`). The same comparison yields fidelity to the enacted
  text against a court's own policy (Landes–Posner durability, `fidelity_gap`).
(b) Lex posterior at equal rank. A rule fits the conditions of the time it was made; it errs more as conditions
  drift, by `d` per period (premise DRIFT). At equal rank (the same procedure, the same checks: Representation's
  majority of those affected), the later rule errs `d(τ − τ')` less (`posterior_gap`, `lexPosterior_superior`).
  Premise needed: if the later rule is made by a worse procedure the order reverses (`prior_kept_if_worse`, which is
  why posterior yields to superior). Only once published: a rule applied before publication sanctions beyond the rules
  announced, which no justified law does (`unpublished_not_applied`, an alias of Transitions' theorem); never to punish
  retroactively (`DueProcess.nulla_poena`).
(c) Lex specialis. A rule drawn for a narrower class carries more information about the case: a rule tailored to each
  class does at least as well as any one rule for the union (`finer_rule_ge`), strictly where the classes differ
  (`finer_rule_gt`). The collision of a later general rule with an earlier special rule is decided by error cost: the
  special rule keeps its place iff its drift since enactment is below its information advantage (`specialis_iff`,
  `specialis_superior`); otherwise the later general rule is better (`generalis_if_drifted`): "the special rule
  always prevails" is not derived. Under the duty of express repeal (d), a later legislature that meant to displace
  the special rule says so; silence then makes displacement unlikely by Bayes (`silence_posterior_lt_half`), so the
  special rule stands unless expressly repealed.
(d) Express repeal. A duty to name the provisions a new law repeals or displaces turns the court's guess about
  implied repeal (error `u`) into a reading of a list, wrong only when the legislature forgets to list (chance `m`):
  the rate falls by `u(1 − m)` (`express_gap`), superior when drafting costs less (`express_superior`).
(e) Lenity; contra proferentem. A criminal provision announced with several readings prescribes, as a rule known in
  advance, only what every reading prescribes (premise AMBIGUITY: the prescribed sanction is the least the readings
  give). No justified law sanctions beyond that (`lenity`, `broad_reading_not_justified`, from
  `DueProcess.nulla_poena`; every chooser). The error-cost form: convict on the broad reading only if its probability
  exceeds `Lc/(Lc+La)` (`lenity_threshold`), at least 1/2 whenever a wrongful conviction costs at least a wrongful
  acquittal (`lenity_half`), the standard of proof applied to the law. Contra proferentem: under I a drafter whose
  ambiguity is read against it drafts clearly when clarity costs less than the loss (`contra_proferentem_clarifies`);
  read for it, it never pays to clarify (`pro_drafter_obscures`).
(f) Purpose fixed by the derivation note. A purpose stated in advance (the note's supporting and rejecting theorems)
  lets review catch a purposive reading that departs from it with chance `r' > r`: the rate falls by `e(r' − r)`
  (`purpose_gap`, `purpose_superior`). Purpose invented by the court is the unchecked office of (a).
(g) The order among canons. A lexicographic order of two criteria is optimal whenever every strict difference in the
  first outweighs the whole range of the second (`lex_order_optimal`, with `dominance_of_bounds`); without dominance
  it can fail (`lex_order_needs_dominance`). The order derived: published clear text; lex
  superior; lenity (criminal law) and the publication bar; express repeal and express displacement; lex specialis;
  lex posterior; purpose fixed by the note and conforming interpretation; published legislative history.
(h) Conforming interpretation of existing law. Where the text admits several readings, the court picks the one most
  likely the law; a legislature bound by the contract makes the justified law more likely than not (premise
  PRESUMPTION), so among readings the text makes equally likely the one nearest the derived outcome has the higher
  posterior (`conforming_tiebreak`) and the lower error (`conforming_superior`). Clear text is not overridden: a
  reading the text excludes has posterior zero whatever the presumption (`clear_text_bars`), and a court free to
  override text is the unchecked office of (a). The gap between clear text and the derived outcome argues for reform,
  not for a different reading.
(i) Delegation and penalty defaults. Interpretation is delegation: the legislature specifies a contingency at
  cost `k` or leaves it to courts, who err with `e` at stake `L`; specifying exactly where `k < eL` beats both uniform
  policies (`delegation_best`; Kaplow 1992, Landes–Posner 1975). Where a court must fill a gap, a
  preference-estimating default errs `1 − q`; a penalty default, set against the likely preference so the legislature
  speaks with chance `σ`, errs `(1 − σ)q`; it is better iff `σq > 2q − 1` (`penalty_better_iff`): with an unresponsive
  legislature it is worse (`penalty_worse_if_unresponsive`), with a fully responsive one better
  (`penalty_better_if_responsive`) (Elhauge 2008). Lenity is a penalty default aimed at the legislature.
(ii) Legislative history. Material beyond the text is genuine with chance `g`, planted otherwise; using it errs
  `g(1−q_g) + (1−g)(1−q_p)` against `1 − q` for the text alone; it helps iff `(1−g)(q − q_p) < g(q_g − q)`
  (`history_useful_iff`), more so the likelier it is genuine (`history_useful_mono`), and planted material only harms
  (`planted_harms`). Under I a member plants material only when the weight courts give it pays (`planting_deterred`):
  admitting only published material of the pivotal enactors (Rodriguez–Weingast 2003) raises `g` and removes the
  gain. Contract form `history_superior`.

PREMISES (each shown needed, and consistent in the court model of `Lex.Adjudication` with three individuals and G3:
`consistent`).
- G with `0 < p < 1` (superior): needed, at `p = 0` or `p = 1` the gap is 0 (`superior_gap_zero`).
- DRIFT `d ≥ 0` and equal procedure (posterior): needed, `prior_kept_if_worse`.
- Tailoring (specialis): needed, `generalis_if_drifted` (a drifted special rule loses).
- Forgetting below certainty `m < 1` (express repeal): needed, `express_gap` is 0 at `m = 1`.
- AMBIGUITY, Announced, CostOnly (lenity): needed, `lenity_needs_ambiguity` (with the likeliest reading as
  prescribed, the broad sanction is within it); Announced and CostOnly needed by `ThreeActors.Due3.announced_needed`,
  `costOnly_needed`; consistent, `lenity_premises_consistent`.
- Review catching more with a stated purpose `r' > r`: needed, `purpose_gap` is 0 at `r' = r`.
- PRESUMPTION (conforming): needed, `conforming_needs_presumption` (with the presumption reversed the other reading
  wins).
- Responsiveness `σ` (penalty default): needed, `penalty_worse_if_unresponsive`.
- Genuineness `g` (history): needed, `planted_harms`.
- Dominance (canon order): needed, `lex_order_needs_dominance`.

NOT DERIVABLE, and the rank suggested.
- The numbers (how much drift outweighs specificity; when a legislature is responsive; which materials of which
  members are pivotal): rates the veil does not supply. Rank: below the veil, as DEFAULTs (A10) within the derived
  conditions.
- No rule above the veil is added (the paternalism rules, the rule against torture and the rule against
  killing an innocent to save others remain the only ones).
- "The special rule always prevails", "the later rule always prevails", "never look beyond the text" and "always look
  beyond the text" are rejected as absolutes; each holds under its derived condition.

CHOICES MADE.
- Const. Art. 24a (new): the order of norms and the canons, as derived above.
- Lex specialis prevails over a later general rule unless the later rule names it as displaced (express displacement);
  the duty to name repeals binds the legislature (implied repeal abolished).
- Legislative history: only material published before the vote and adopted by, or stated for, the enacting majority
  (committee reports, sponsor statements adopted by the majority); never to widen criminal liability; never against
  clear text.
- Conforming interpretation: toward the derived outcome among readings the text admits; never against clear text.
-/
import Lex.Adjudication
import Lex.Transitions

open Finset

namespace Lex.Interpretation

variable {W : World} {C : Contract W}

/-! ## 0. The engine: canons as court reforms in rates -/

/-- **A canon in rates, for every chooser.** A progressively funded canon that takes the parties' rate of wrong
decisions from `E` to `E'`, a fall of `g ≥ 0`, at an expected cost below `g` times the stake, is superior
(the core's `Courts.Reform.superior_of_gap`). Every contract theorem of this module is an instance. -/
theorem canon_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' g : ℝ} (hg : E - E' = g) (hg0 : 0 ≤ g)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hlt : R.burden < g * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h hg0 hg.ge hlt

/-- **A canon that raises the rate of wrong decisions is never superior**, whatever it costs, when something is at
stake (`Courts.Reform.not_superior_of_raises`). -/
theorem canon_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h hE hs

/-! ## (a) Lex superior, and fidelity to the enacted text -/

/-! **Lex superior** (clean): a norm of higher rank needs the concurrence of two independent offices; letting a norm
of lower rank, made by one office alone, override it makes the content captured with chance `p` instead of `p²`, and
lowers the rate by `p (1 − p) β (1 − e₀)`. This is `Adjudication.concurrence_gap` (`superior_gap`, an alias). -/

/-- **The premise G is needed for lex superior** (clean): where offices are never bad (`p = 0`) or always bad
(`p = 1`), rank buys nothing. -/
theorem superior_gap_zero (e₀ β : ℝ) : (0 : ℝ) * (1 - 0) * β * (1 - e₀) = 0 ∧
    (1 : ℝ) * (1 - 1) * β * (1 - e₀) = 0 := by
  constructor <;> ring

/-- **Lex superior, for every chooser.** The rule that a norm of lower rank yields to a norm of higher rank, where the
higher rank needs the concurrence of an independent office (different holders, different control; Checks), is
superior when its cost is below `p (1 − p) β (1 − e₀)` times the stake. -/
theorem lexSuperior_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b)
    (hlt : R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Adjudication.concurrence_superior R hp hc hp0 hp1 hβ he₀ h hlt

/-- **Amendment instead of override** (clean). A lower specific rule worth `Vs` would override a higher rule worth
`Vh`, at a capture loss `κ` (the office acting alone); keeping the rank and amending the higher rule through its own
procedure costs `A`. Whenever `A ≤ κ`, the higher rank with the option to amend is worth at least as much as
override: the specific rule's gain is not lost by lex superior. -/
theorem amend_ge_override {Vh Vs A κ : ℝ} (hA : A ≤ κ) : Vs - κ ≤ max Vh (Vs - A) :=
  le_max_of_le_right (by linarith)

/-! **Fidelity to the enacted text** (clean; Landes and Posner 1975): a statute read by a court's own current policy
changes whenever the court alone is bad (chance `p`); read as enacted, only through a new concurrence (`p²`). Faithful
reading lowers the rate by `p (1 − p) β (1 − e₀)`: `Adjudication.concurrence_gap` (`fidelity_gap`, an alias). -/

/-! ## (b) Lex posterior at equal rank; publication first -/

/-- **Lex posterior** (clean). A rule made `τ` periods ago errs `e₀ + d τ`: it fits the conditions of its time and
drifts by `d` per period. At equal rank the later rule (`τ' ≤ τ`) errs less by `d (τ − τ')`. -/
theorem posterior_gap (e₀ d τ τ' : ℝ) : (e₀ + d * τ) - (e₀ + d * τ') = d * (τ - τ') := by
  ring

/-- **Lex posterior at equal rank, for every chooser.** Where the later rule is made by the same procedure (the
majority of those affected, Representation; the same checks), the rule that the later prevails is superior when its
cost is below `d (τ − τ')` times the stake. -/
theorem lexPosterior_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ d τ τ' : ℝ} (hd : 0 ≤ d) (hτ : τ' ≤ τ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + d * τ) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + d * τ') * case b)
    (hlt : R.burden < d * (τ - τ') * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (posterior_gap e₀ d τ τ') (mul_nonneg hd (by linarith)) h hlt

/-- **Equal procedure is needed for lex posterior.** If the later rule errs more than the earlier (a worse
procedure: one office alone, no concurrence), letting it prevail raises the rate and is never superior: the reason
posterior yields to superior. -/
theorem prior_kept_if_worse {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E < E') (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  canon_not_superior R h hE hs

/-! **A later rule is not applied before it is published** (every chooser): applying a rule the actors could
not know sanctions beyond the rules announced, and no justified law does so. This is
`Transitions.unpublished_sanction_not_justified` (`unpublished_not_applied`, an alias). -/

/-! ## (c) Lex specialis -/

/-- **A finer rule is at least as good** (clean). Cases fall into classes `i ∈ S`; `v i x` is the expected accuracy
(or value) of deciding class `i` by the action `x`; `f i` is that of a rule tailored to class `i`, at least as good
there as any single action. The tailored rules together are at least as good as any one rule `x` for the union: the
more specific rule carries more information about the case. -/
theorem finer_rule_ge {ι α : Type*} (S : Finset ι) (v : ι → α → ℝ) (f : ι → ℝ) (hf : ∀ i x, v i x ≤ f i) (x : α) :
    ∑ i ∈ S, v i x ≤ ∑ i ∈ S, f i :=
  Finset.sum_le_sum fun i _ => hf i x

/-- **Strictly better where a class differs** (clean): if in some class the tailored rule beats the general one, the
tailored rules together strictly beat it. -/
theorem finer_rule_gt {ι α : Type*} (S : Finset ι) (v : ι → α → ℝ) (f : ι → ℝ) (hf : ∀ i x, v i x ≤ f i) (x : α)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hlt : v i₀ x < f i₀) : ∑ i ∈ S, v i x < ∑ i ∈ S, f i :=
  Finset.sum_lt_sum (fun i _ => hf i x) ⟨i₀, hi₀, hlt⟩

/-- **The collision: prior special against posterior general** (clean). The later general rule errs `eG` in the
special class; the earlier special rule erred `eS < eG` when made and has drifted by `d` per period for `τ` periods.
The special rule keeps the lower rate exactly when its drift is below its information advantage. -/
theorem specialis_iff (eG eS d τ : ℝ) : eS + d * τ < eG ↔ d * τ < eG - eS := by
  constructor <;> intro h <;> linarith

/-- **"The special rule always prevails" is not derived** (clean): where the special rule has drifted by more than its
information advantage, the later general rule errs less. -/
theorem generalis_if_drifted {eG eS d τ : ℝ} (h : eG - eS < d * τ) : eG < eS + d * τ := by
  linarith

/-- **Lex specialis, for every chooser.** Keeping the earlier special rule against a later general one is superior
when the special rule's drift is below its information advantage and the cost is below the gap times the stake. -/
theorem specialis_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eG eS d τ : ℝ} (hle : d * τ ≤ eG - eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = eG * case b ∧
      Courts.mass C R.wrong' b = (eS + d * τ) * case b)
    (hlt : R.burden < (eG - (eS + d * τ)) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

/-- **What silence says under the duty of express repeal** (clean; Bayes). A later legislature means to displace the
special rule with prior chance `ρ`, and then forgets to say so with chance `m`. Given silence, displacement has
posterior `ρ m / (ρ m + (1 − ρ))`, below one half exactly when `ρ m < 1 − ρ`: with a duty to name repeals and few
omissions, silence means the special rule stands. -/
theorem silence_posterior_lt_half {ρ m : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) :
    ρ * m / (ρ * m + (1 - ρ)) < 1 / 2 ↔ ρ * m < 1 - ρ := by
  have hpos : 0 < ρ * m + (1 - ρ) := by
    have := mul_nonneg hρ0 hm
    linarith
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-! ## (d) Express repeal -/

/-- **Express repeal** (clean). Without a duty to name repeals, the court guesses in each conflict whether the later
law meant to repeal the earlier, wrongly with chance `u`. With the duty, it reads the list, and errs only where the
legislature forgot to list (chance `m`) and the guess then fails: `m u`. The rate falls by `u (1 − m)`. -/
theorem express_gap (u m : ℝ) : u - m * u = u * (1 - m) := by
  ring

/-- **The duty to name repeals, for every chooser.** A progressively funded duty to list the provisions a new law
repeals or displaces is superior when its drafting cost is below `u (1 − m)` times the stake. -/
theorem express_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {u m : ℝ} (hu : 0 ≤ u) (hm : m ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = u * case b ∧ Courts.mass C R.wrong' b = (m * u) * case b)
    (hlt : R.burden < u * (1 - m) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (express_gap u m) (mul_nonneg hu (by linarith)) h hlt

/-! ## (e) Lenity; contra proferentem -/

/-- **Lenity** (every chooser; from `DueProcess.nulla_poena`). Premise AMBIGUITY: a criminal provision announced with
two readings prescribes, as a rule known in advance, the least sanction its readings give (`min narrow broad`). A
justified law then sanctions at most the narrow reading. -/
theorem lenity {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S) {l : C.Law}
    (h : C.Justified l) {s : C.State} {b : W.Being} {narrow broad : ℝ}
    (hpre : S.prescribed l s b = min narrow broad) : S.sanction l s b ≤ narrow := by
  have := DueProcess.nulla_poena hA hC h s b
  rw [hpre] at this
  exact this.trans (min_le_left _ _)

/-- **Sanctioning on the broad reading is not justified** (every chooser): a law that sanctions an ambiguous
provision's conduct beyond its narrow reading is rejected by the veil. -/
theorem broad_reading_not_justified {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} {s : C.State} {b : W.Being} {narrow broad : ℝ}
    (hpre : S.prescribed l s b = min narrow broad) (hlt : narrow < S.sanction l s b) : ¬ C.Justified l :=
  fun h => absurd (lenity hA hC h hpre) (not_le.2 hlt)

/-- **AMBIGUITY is needed** (clean): if the prescribed sanction were the broad reading (the likeliest reading, say),
nulla poena would allow the broad sanction; lenity then needs the premise that an ambiguous announcement prescribes
only what every reading prescribes. -/
theorem lenity_needs_ambiguity {narrow broad : ℝ} (h : narrow < broad) :
    broad ≤ max narrow broad ∧ ¬ broad ≤ min narrow broad := by
  refine ⟨le_max_right _ _, fun h' => ?_⟩
  have := min_le_left narrow broad
  linarith

/-- **Lenity in error costs** (clean). The court believes the broad reading is the law with chance `π`. Convicting
errs with chance `1 − π` at cost `Lc` (punishing conduct not prohibited), acquitting with chance `π` at cost `La`.
Conviction is better exactly when `π` exceeds `Lc / (Lc + La)`: the standard of proof applied to the law. -/
theorem lenity_threshold {π Lc La : ℝ} (hc : 0 < Lc) (ha : 0 < La) :
    (1 - π) * Lc < π * La ↔ Lc / (Lc + La) < π := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **The threshold is at least one half** (clean) whenever a wrongful conviction costs at least a wrongful acquittal:
ambiguity resolved for the accused unless the broad reading is clearly the law. -/
theorem lenity_half {Lc La : ℝ} (ha : 0 < La) (hle : La ≤ Lc) : 1 / 2 ≤ Lc / (Lc + La) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Contra proferentem makes the drafter clear** (premise I). A self-interested drafter of standard terms whose
ambiguous term is read against it (a loss `loss`) and whose clear term costs `c` does not draft ambiguously when
`c < loss`: the party able to clarify most cheaply is made to. -/
theorem contra_proferentem_clarifies {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {ambig clear : C.Action} {b₀ loss c : ℝ} (hw : C.payoffIf l s j ambig = b₀ - loss)
    (hcl : C.payoffIf l s j clear = b₀ - c) (hlt : c < loss) : C.act l s j ≠ ambig :=
  Contract.act_ne_of_lt (a := ambig) (a' := clear) hj hs (by rw [hw, hcl]; linarith)

/-- **Read for the drafter, ambiguity pays** (premise I): when an ambiguous term gains the drafter `g ≥ 0` and clarity
costs `c > 0`, the drafter never drafts clearly. -/
theorem pro_drafter_obscures {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {ambig clear : C.Action} {b₀ g c : ℝ} (hw : C.payoffIf l s j ambig = b₀ + g)
    (hcl : C.payoffIf l s j clear = b₀ - c) (hg : 0 ≤ g) (hc : 0 < c) : C.act l s j ≠ clear :=
  Contract.act_ne_of_lt (a := clear) (a' := ambig) hj hs (by rw [hw, hcl]; linarith)

/-! ## (f) Purpose fixed by the derivation note -/

/-- **A stated purpose** (clean). A purposive reading departs from the law with chance `e`; review catches the
departure with chance `r` when the purpose is the court's own, `r' ≥ r` when it is stated in advance (the derivation
note's supporting and rejecting theorems). The rate falls by `e (r' − r)`. -/
theorem purpose_gap (e r r' : ℝ) : e * (1 - r) - e * (1 - r') = e * (r' - r) := by
  ring

/-- **Purpose fixed by the note, for every chooser**: superior when its cost is below `e (r' − r)` times the stake. -/
theorem purpose_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' : ℝ} (he : 0 ≤ e) (hr : r ≤ r')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e * (1 - r)) * case b ∧
      Courts.mass C R.wrong' b = (e * (1 - r')) * case b)
    (hlt : R.burden < e * (r' - r) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc (purpose_gap e r r') (mul_nonneg he (by linarith)) h hlt

/-! ## (g) The order among canons -/

/-- **A lexicographic order is optimal under dominance** (clean). Two criteria cost `a` and `b` on the readings. If
`x` minimizes `a`, and among the minimizers of `a` minimizes `b`, and every strict difference in `a` outweighs any
difference in `b`, then `x` minimizes the total `a + b`: applying the first canon first, and the second only among
the readings the first leaves, is the error-cost choice. -/
theorem lex_order_optimal {X : Type*} {a b : X → ℝ} {x : X} (hax : ∀ y, a x ≤ a y)
    (hbx : ∀ y, a y = a x → b x ≤ b y) (hdom : ∀ y z, a y < a z → a y + b y ≤ a z + b z) (y : X) :
    a x + b x ≤ a y + b y := by
  rcases (hax y).lt_or_eq with h | h
  · exact hdom x y h
  · have := hbx y h.symm
    linarith

/-- **When dominance holds** (clean): if every strict difference in the first criterion is at least `δ`, and the
second criterion's range is at most `δ`, the first dominates. -/
theorem dominance_of_bounds {X : Type*} {a b : X → ℝ} {δ : ℝ} (ha : ∀ y z, a y < a z → a y + δ ≤ a z)
    (hb : ∀ y z, b y - b z ≤ δ) : ∀ y z, a y < a z → a y + b y ≤ a z + b z := by
  intro y z h
  have h1 := ha y z h
  have h2 := hb y z
  linarith

/-- **Dominance is needed** (clean): without it the lexicographic choice can cost more than the alternative. On two
readings, the first canon prefers `true` by 1 while the second prefers `false` by 10. -/
theorem lex_order_needs_dominance : ∃ a b : Bool → ℝ, (∀ y, a true ≤ a y) ∧ (∀ y, a y = a true → b true ≤ b y) ∧
    a false + b false < a true + b true := by
  refine ⟨fun y => if y then 0 else 1, fun y => if y then 10 else 0, ?_, ?_, ?_⟩
  · intro y; cases y <;> norm_num
  · intro y hy; cases y <;> simp_all
  · norm_num

/-! ## (h) Conforming interpretation of existing law -/

/-- **Conforming interpretation breaks ties toward the derived outcome** (clean; Bayes). Two readings are equally
likely on the text (`π`, positive); a legislature bound by the contract enacts the derived reading `x` with a higher
likelihood than the other (`ly < lx`, premise PRESUMPTION). The derived reading has the higher posterior weight. -/
theorem conforming_tiebreak {π lx ly : ℝ} (hπ : 0 < π) (h : ly < lx) : π * ly < π * lx :=
  mul_lt_mul_of_pos_left h hπ

/-- **PRESUMPTION is needed** (clean): with the likelihoods reversed, the other reading wins. -/
theorem conforming_needs_presumption {π lx ly : ℝ} (hπ : 0 < π) (h : lx < ly) : π * lx < π * ly :=
  mul_lt_mul_of_pos_left h hπ

/-- **Clear text bars the conforming reading** (clean). A reading the published text excludes has text weight zero;
whatever the presumption, its posterior weight is no higher than that of any reading the text admits. The gap between
the text and the derived outcome argues for reform, not for another reading. -/
theorem clear_text_bars {πx πy lx ly : ℝ} (hπy : πy = 0) (hπx : 0 ≤ πx) (hlx : 0 ≤ lx) :
    πy * ly ≤ πx * lx := by
  rw [hπy, zero_mul]
  exact mul_nonneg hπx hlx

/-- **Conforming interpretation, for every chooser.** Choosing, among readings the text admits, the one with the
higher posterior (the reading nearest the derived outcome under PRESUMPTION) takes the rate of wrong readings from
`px` (the chance the other reading's rival is the law) to `py ≤ px`; it is superior when its cost is below the gap. -/
theorem conforming_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {px py : ℝ} (hpy : py ≤ px)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = px * case b ∧ Courts.mass C R.wrong' b = py * case b)
    (hlt : R.burden < (px - py) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

/-! ## (i) Interpretation as delegation; penalty defaults -/

/-- **Delegation by contingency** (clean; Kaplow 1992, Landes and Posner 1975). Contingency `i` costs `k i` to specify
in the statute, or `e i · L` in expected court error if left to interpretation. Specifying exactly where it is cheaper
costs no more than specifying everything, and no more than delegating everything. -/
theorem delegation_best {ι : Type*} (S : Finset ι) (k e : ι → ℝ) (L : ℝ) :
    ∑ i ∈ S, min (k i) (e i * L) ≤ ∑ i ∈ S, k i ∧ ∑ i ∈ S, min (k i) (e i * L) ≤ ∑ i ∈ S, e i * L :=
  ⟨Finset.sum_le_sum fun _ _ => min_le_left _ _, Finset.sum_le_sum fun _ _ => min_le_right _ _⟩

/-- The error of a preference-estimating default: the court's guess of what the legislature would have wanted is
right with chance `q`. -/
def estimateErr (q : ℝ) : ℝ := 1 - q

/-- The error of a penalty default (Elhauge 2008; Ayres and Gertner 1989): the court sets the default against the
likeliest preference, so that the legislature speaks (and enacts the right rule) with chance `σ`; if it does not, the
default is wrong whenever the likeliest preference was right (chance `q`). -/
def penaltyErr (σ q : ℝ) : ℝ := (1 - σ) * q

/-- **When a penalty default is better** (clean): exactly when `σ q > 2q − 1`. -/
theorem penalty_better_iff {σ q : ℝ} : penaltyErr σ q < estimateErr q ↔ 2 * q - 1 < σ * q := by
  unfold penaltyErr estimateErr
  constructor <;> intro h <;> linarith

/-- **Responsiveness is needed** (clean): with a legislature that never responds (`σ = 0`) and a court that guesses
better than a coin (`q > 1/2`), the penalty default is worse. -/
theorem penalty_worse_if_unresponsive {q : ℝ} (hq : 1 / 2 < q) : estimateErr q < penaltyErr 0 q := by
  unfold penaltyErr estimateErr
  linarith

/-- **A fully responsive legislature makes the penalty default better** (clean) whenever the court's guess can fail
(`q < 1`). -/
theorem penalty_better_if_responsive {q : ℝ} (hq : q < 1) : penaltyErr 1 q < estimateErr q := by
  unfold penaltyErr estimateErr
  linarith

/-- **A penalty default, for every chooser**: superior over the preference-estimating default when the legislature's
cost of speaking is below the gap `(1 − q) − (1 − σ) q` times the stake. -/
theorem penalty_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {σ q : ℝ} (hle : penaltyErr σ q ≤ estimateErr q)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = estimateErr q * case b ∧
      Courts.mass C R.wrong' b = penaltyErr σ q * case b)
    (hlt : R.burden < (estimateErr q - penaltyErr σ q) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

/-! ## (ii) Legislative history as a strategic signal -/

/-- The error of a court that uses material beyond the text: genuine with chance `g` (then the court is right with
`qg`), planted otherwise (right with `qp`). -/
def histErr (g qg qp : ℝ) : ℝ := g * (1 - qg) + (1 - g) * (1 - qp)

/-- **When legislative history helps** (clean): using it errs less than the text alone (right with `q`) exactly when
the expected harm of planted material is below the expected help of genuine material. -/
theorem history_useful_iff {q g qg qp : ℝ} : histErr g qg qp < 1 - q ↔ (1 - g) * (q - qp) < g * (qg - q) := by
  unfold histErr
  constructor <;> intro h <;> linarith

/-- **The likelier genuine, the more useful** (clean): if history helps at `g`, it helps at every `g' ≥ g`, where
genuine material helps (`q ≤ qg`) and planted material harms (`qp ≤ q`). -/
theorem history_useful_mono {q g g' qg qp : ℝ} (hg : g ≤ g') (hqg : q ≤ qg) (hqp : qp ≤ q)
    (h : (1 - g) * (q - qp) < g * (qg - q)) : (1 - g') * (q - qp) < g' * (qg - q) := by
  have h1 : (1 - g') * (q - qp) ≤ (1 - g) * (q - qp) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : g * (qg - q) ≤ g' * (qg - q) := mul_le_mul_of_nonneg_right hg (by linarith)
  linarith

/-- **Planted material only harms** (clean, genuineness needed): material that is never genuine (`g = 0`) and
misleads (`qp < q`) raises the error above the text's. -/
theorem planted_harms {q qg qp : ℝ} (h : qp < q) : 1 - q < histErr 0 qg qp := by
  unfold histErr
  linarith

/-- **Planting is deterred when it does not pay** (premise I; Rodriguez and Weingast 2003). A self-interested member
who could plant material (cost `c`) gains `ω · gain`, where `ω` is the weight courts give such material; when courts
admit only published material of the pivotal enactors, `ω` is small for anyone else and `ω · gain < c`: it does not
plant. -/
theorem planting_deterred {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {plant abstain : C.Action} {b₀ ω gain c : ℝ} (hpl : C.payoffIf l s j plant = b₀ + ω * gain - c)
    (hn : C.payoffIf l s j abstain = b₀) (hlt : ω * gain < c) : C.act l s j ≠ plant :=
  Contract.act_ne_of_lt (a := plant) (a' := abstain) hj hs (by rw [hpl, hn]; linarith)

/-- **Admitting legislative history, for every chooser**: where it helps (`histErr ≤ 1 − q`), a progressively funded
rule admitting it is superior when its cost is below the gap times the stake. -/
theorem history_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {q g qg qp : ℝ} (hle : histErr g qg qp ≤ 1 - q)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - q) * case b ∧
      Courts.mass C R.wrong' b = histErr g qg qp * case b)
    (hlt : R.burden < ((1 - q) - histErr g qg qp) * R.stake case) : C.Superior l' l :=
  canon_superior R hp hc rfl (by linarith) h hlt

/-! ## Models: the premises consistent, with G3 -/

section Models

open Adjudication

/-- **The rate hypotheses of every contract theorem of this module are consistent, together with G3.** In the court
model of `Lex.Adjudication` (three individuals, bad actors a minority; a publicly funded reform taking the rate from
`1/2` to `1/4` at cost `1/8`) each canon receives its verdict: lex superior (`p = 1/2`), lex posterior (`d = 1/4`,
`τ = 2`, `τ' = 1`), lex specialis (`eG = 1/2`, `eS = 0`, `d = 1/4`, `τ = 1`), express repeal (`u = m = 1/2`),
purpose (`e = 1`, `r = 1/2`, `r' = 3/4`), conforming interpretation (`px = 1/2`, `py = 1/4`), the penalty default
(`q = σ = 1/2`), and legislative history (`q = g = 1/2`, `qg = 1`, `qp = 1/2`). -/
theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 := by
  have hp := RM_progressive
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- lex superior
    exact lexSuperior_superior (e₀ := 0) (β := 1) (p := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- lex posterior
    exact lexPosterior_superior (e₀ := 0) (d := 1 / 4) (τ := 2) (τ' := 1) RM hp RM_case (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- lex specialis
    exact specialis_superior (eG := 1 / 2) (eS := 0) (d := 1 / 4) (τ := 1) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- express repeal
    exact express_superior (u := 1 / 2) (m := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- purpose
    exact purpose_superior (e := 1) (r := 1 / 2) (r' := 3 / 4) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- conforming interpretation
    exact conforming_superior (px := 1 / 2) (py := 1 / 4) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- penalty default
    exact penalty_superior (σ := 1 / 2) (q := 1 / 2) RM hp RM_case (by norm_num [penaltyErr, estimateErr])
      (RM_rates (by norm_num [estimateErr]) (by norm_num [penaltyErr]))
      (RM_worth (by norm_num [penaltyErr, estimateErr]))
  · -- legislative history
    exact history_superior (q := 1 / 2) (g := 1 / 2) (qg := 1) (qp := 1 / 2) RM hp RM_case
      (by norm_num [histErr]) (RM_rates (by norm_num) (by norm_num [histErr]))
      (RM_worth (by norm_num [histErr]))

/-- **The premises of lenity are consistent and the theorem is not vacuous** (from `DueProcess.retro_consistent`): in
a world where every axiom holds, conduct depends only on the announced rules and sanctions are only costs, a law
sanctioning beyond what was announced exists and is not justified. -/
theorem lenity_premises_consistent : ∃ (C : Contract (Worlds.humans 2)) (S : DueProcess.Sanctions C),
    DueProcess.Announced S ∧ DueProcess.CostOnly S ∧ ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  obtain ⟨C, S, hA, hC, -, l, hr, hn⟩ := DueProcess.retro_consistent
  exact ⟨C, S, hA, hC, l, hr, hn⟩

/-- **Lenity bites in that world** (every chooser): reading an announcement whose two readings coincide with what was
announced (`narrow = broad = prescribed`), the law sanctioning beyond it is the one `lenity_premises_consistent`
rejects; `broad_reading_not_justified` applies with `min narrow broad` the prescribed sanction. -/
theorem lenity_bites : ∃ (C : Contract (Worlds.humans 2)) (S : DueProcess.Sanctions C) (l : C.Law) (s : C.State)
    (b : (Worlds.humans 2).Being), DueProcess.Announced S ∧ DueProcess.CostOnly S ∧
      S.prescribed l s b = min (S.prescribed l s b) (S.prescribed l s b) ∧
      S.prescribed l s b < S.sanction l s b ∧ ¬ C.Justified l := by
  obtain ⟨C, S, hA, hC, l, ⟨s, b, hlt⟩, -⟩ := lenity_premises_consistent
  exact ⟨C, S, l, s, b, hA, hC, (min_self _).symm, hlt,
    broad_reading_not_justified hA hC (min_self _).symm hlt⟩

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias superior_gap := Adjudication.concurrence_gap
@[deprecated (since := "2026-12-11")] alias fidelity_gap := Adjudication.concurrence_gap
@[deprecated (since := "2026-12-11")] alias unpublished_not_applied := Transitions.unpublished_sanction_not_justified

end Lex.Interpretation
