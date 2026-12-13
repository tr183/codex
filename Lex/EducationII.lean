/-
Lex.EducationII: rights within schools and universities (Article 006.76).
`expWelfare_le_of_only` moved to the core (`Disapproval.expWelfare_le_of_only`)
and `directHarmOnly_of_only` to Lex.Speech (`Speech.directHarmOnly_of_only`), with aliases; the Mathews test is
`Courts.mathews_iff`; the small worlds are `Worlds.Small`.

Scope: academic freedom and tenure as the insulation of a judgment from capture; speech on campus; discipline and
sexual-misconduct procedures (the standard of proof and the hearing as an error-cost choice); special education as
accommodation. Lex.Education (basic education, loans, the duty of education, vouchers, immature AIs) is not
re-derived; it is cited.

Imports: Lex.Regulation
(hearings, Mathews, separation of functions), Lex.Adjudication (terms, insulation, court reforms
in rates; brings Lex.Evidence's standards of proof), Lex.Speech (core; censorship, the ex ante weighing), Lex.Family
(the small worlds with G3). Cited, not imported: Lex.Education, Lex.EqualityII (accommodation),
Lex.Employment.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (every office, university administrations and
polities included, bad with the same chance; G3 in every model: three actors or more, one bad per state); I (an actor
follows its own interest); the code's choices that malice, windfalls from a decider's error and disapproval are not counted;
the paternalism rules (guardianship only for beings that cannot judge their own good). These are the only rules above
the veil used; none is added. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once).
"Clean" means hypotheses on real numbers, no veil (premise I where an actor's conduct is used).

WHAT IS DERIVED

1. Tenure as the condition for judging one's successors (Carmichael 1988). An incumbent who judges whom to hire, and
   who can be replaced by a stronger hire, gains `b q` from a colleague of quality `q` but risks its post (`ρ w`) by
   hiring above itself: without tenure it prefers the weaker candidate whenever `b (q_H − q_L) < ρ w`
   (`carmichael_noTenure`; in the contract a selfish incumbent does not hire the stronger, `incumbent_blocks`); with
   tenure it always prefers the stronger (`carmichael_tenure`, `tenured_hires_better`). The premise that incumbents
   judge is needed: where the threat is small or outsiders judge, the stronger is hired anyway (`carmichael_needed`).
2. Academic freedom as insulation of a judgment from capture. A scholar whose post depends on an office (the
   university's administration, a funder, the polity) errs, besides its base rate `e₀`, in the share `β` of the cases
   in which the true finding is unwelcome to that office (premise I); protection from dismissal for content takes the
   rate back to `e₀`. Progressively funded and worth its cost, the protection is superior for every chooser
   (`academicFreedom_superior`, the utilitarian strictly) and the dependent law is not justified
   (`dependent_not_justified`), `Courts.insulation_superior` read for the beings who rely on research and teaching.
   Dismissal "for cause" judged by the employer itself is no protection: it is the dependent rate again
   (`causeErr_self`); a cause found by a body independent of the employer, erring at `ε`, removes the part `(1 − ε)`
   (`cause_gap`, `independent_cause_superior`). Without dependence (`β = 0`) the protection prevents nothing and is
   not owed at any positive cost (`insulation_idle`): the premise is needed.
3. Duration. Under premise D (decline from some year on), Lex.Adjudication's results apply to the scholar's yearly
   rate unchanged: every longer appointment, lifetime tenure included, is worse (`Adjudication.longer_term_worse`,
   `Adjudication.longer_not_superior`), a best finite term exists (`Adjudication.exists_best_term`), and D is needed
   (`Adjudication.learning_longer_better`). Tenure therefore runs until an age limit, not for life.
4. Campus speech. Where lifting a restriction of a student's or scholar's speech costs every other being only
   disapproval (the rule that disapproval is not harm, the core's `Disapproval`), the restriction protects no one: by an
   interested office it is beaten for every chooser (`viewpoint_superior`, `viewpoint_not_justified`, from
   `Speech.censorship_superior`), and it fails the ex ante weighing and the cascade's freedom step
   (`viewpoint_not_weighed`, `viewpoint_not_weighedStrict`). This covers speech codes against offence and the denial of
   recognition or funds to groups by viewpoint (Healy v. James). The premise is needed: speech that harms a specific
   being directly (harassment aimed at it) may be restricted by a justified law (`Models.harassment_restriction`).
5. Discipline. Sanctioning at posterior `π` costs `(1 − π) A` in expectation (a wrongly sanctioned being loses `A`),
   clearing costs `π B` (the harm of leaving a responsible being unsanctioned): sanctioning is better exactly above the
   threshold `A / (A + B)` (`find_better_iff`, `find_le_iff`), and the threshold rule is best at every posterior
   (`thr_rule_best`). The threshold rises strictly with the severity of the sanction (`discThr_strictMono`); in the
   contract, for Lex.Evidence's `CivilTrial`, the utilitarian threshold rises with the defendant's loss
   (`graded_tOf`). So **one standard of proof for every sanction is strictly worse**, at some posterior, for one of two
   sanctions of different severity (`single_standard_worse`). Questioning: questions put through the decider keep the
   share `θ` of the error reduction direct questioning brings at a lower cost to the questioned being; they are better
   exactly when `(1 − θ) δ L < k − k'` (`indirect_better_iff`). A hearing is owed by Mathews
   (`Courts.mathews_iff`), and an investigator who decides errs more (`Regulation.separation_lowers_error`).
6. Special education. Where the school that identifies a child's need is also paid, or bears the cost, no payment
   gets identification right when the label costs less than the adaptation net of the school's own benefit: any
   payment either misses needy children or rewards labelling children with no need (`school_led_fails`; Cullen 2003).
   Assessment must be independent of the paid school, the cost repaid from general revenue at the cost of the
   cheapest adequate adaptation (EqualityII's choice (3), `EqualityII.ownCost_not_justified`, `EqualityII.cheapest_adaptation`),
   in an inclusive setting unless separation costs no one anything (`EqualityII.separation_not_justified`).

Models (namespace `Models`): `freedom_model` and `cause_model` (`ThreeActors.Courts3`'s court model, three
individuals, G3: insulation and an independent cause finding superior); `vp_badMinority`, `vp_superior`, `vp_not_justified`,
`vp_not_weighed` (Worlds.Small, G3: a student's speech disapproved of by an AI, restricted by the administration: the
restriction is beaten, not justified, and fails the weighing); `harassment_restriction` (the same world, the speech harming a being directly: the
restriction is justified); numeric instances `carmichael_example`, `threshold_example`, `questioning_example`,
`school_example`.

NOT DERIVABLE, AND THE RANK (none above the veil)
- The numbers: the age limit, the probation before tenure, the thresholds per class of sanction, the cost bands of a
  hearing, the basic level a child must reach. DEFAULTs, the legislature's.
- Where an inclusive setting costs other pupils something, the choosers split (`EqualityII.Models.split_results`):
  DEFAULT inclusion, with the legislature's surplus test.
- Whether a disclosed mission clause (a confessional university) may narrow academic freedom: the veil does not decide
  it here; DEFAULT, by consent before appointment, never extramural speech.

CHOICES MADE
EII1 academic freedom protects research, teaching and extramural speech of every scholar, of any kind, against
dismissal, demotion, non-renewal or defunding for content; cause (fabrication, plagiarism, neglect, harm to others)
found only by a body independent of the employer and funder, reviewable by a court. EII2 tenure after probation until
an age limit (DEFAULT), lifetime tenure decided against under premise D; chains of renewed fixed-term research
posts decided against. EII3 campus speech: competent students and staff hold the full freedom of Const. Art. 45;
restriction only for direct harm to specific beings or by content-neutral time, place and manner rules; offence never a
ground; no heckler's veto; for wards the school adds only guardianship over the ward's own education (unlimited
campus speech and speech codes against offence both decided against). EII4 discipline: the standard of proof graded by
the sanction (DEFAULT interim measures 1/4, ordinary sanctions 1/2, expulsion and dismissal 3/4), never by the kind of
misconduct; one standard for all discipline decided against. EII5 hearings: a live hearing before a decider who
did not investigate for severe sanctions; questioning direct or through the decider by `indirect_better_iff` (the
2020 and 2024 absolutes both decided against). EII6 special education: independent assessment, cost repaid from
general revenue at the cheapest adequate adaptation, in kind for wards, inclusion by default (an unlimited
right decided against). EII7 mission clauses disclosed before appointment may narrow freedom of teaching only (DEFAULT).
-/
import Lex.Regulation
import Lex.Adjudication
import Lex.Speech
import Lex.Family

open Finset Filter

namespace Lex.EducationII

/-! ## 1. Tenure: the incumbent who judges its successors (Carmichael 1988) -/

section Tenure

/-- **The tenured incumbent's payoff** from hiring a colleague of quality `q`: its share `b` of the department's
quality. Its own post is safe whoever it hires. -/
def payTen (b q : ℝ) : ℝ := b * q

/-- **The untenured incumbent's payoff** from hiring a colleague of quality `q`: its share `b q` of the department's
quality, less the expected loss `ρ w` of its post (worth `w`, lost with chance `ρ`) when the hire is stronger than
itself (`q₀ < q`) and the institution keeps the stronger of the two. -/
noncomputable def payNo (b w ρ q₀ q : ℝ) : ℝ := b * q - if q₀ < q then ρ * w else 0

/-- **Without tenure the incumbent prefers the weaker candidate** (clean; Carmichael 1988). A candidate stronger than
the incumbent (`q₀ < q_H`) against one no stronger (`q_L ≤ q₀`): if the incumbent's share of the quality gained,
`b (q_H − q_L)`, is below the expected loss of its post, `ρ w`, hiring the weaker pays it strictly more. -/
theorem carmichael_noTenure {b w ρ q₀ qL qH : ℝ} (hL : qL ≤ q₀) (hH : q₀ < qH) (h : b * (qH - qL) < ρ * w) :
    payNo b w ρ q₀ qH < payNo b w ρ q₀ qL := by
  unfold payNo
  simp only [hH, show ¬ q₀ < qL from not_lt.2 hL, ↓reduceIte]
  have e : b * (qH - qL) = b * qH - b * qL := by ring
  linarith

/-- **With tenure the incumbent prefers the stronger candidate** (clean): its post is safe, and it shares in the
department's quality (`b > 0`). -/
theorem carmichael_tenure {b qL qH : ℝ} (hb : 0 < b) (h : qL < qH) : payTen b qL < payTen b qH :=
  mul_lt_mul_of_pos_left h hb

/-- **The premise that incumbents judge, with a real threat, is needed** (clean). Where the expected loss of the post
is below the incumbent's share of the quality gained (outsiders decide on retention, or replacement is unlikely), the
untenured incumbent hires the stronger candidate anyway: tenure is then not needed for this reason. -/
theorem carmichael_needed {b w ρ q₀ qL qH : ℝ} (hL : qL ≤ q₀) (hH : q₀ < qH) (h : ρ * w < b * (qH - qL)) :
    payNo b w ρ q₀ qL < payNo b w ρ q₀ qH := by
  unfold payNo
  simp only [hH, show ¬ q₀ < qL from not_lt.2 hL, ↓reduceIte]
  have e : b * (qH - qL) = b * qH - b * qL := by ring
  linarith

variable {W : World} {C : Contract W}

/-- **In the contract: an untenured selfish incumbent does not hire the stronger candidate** (premise I, the core's
`Contract.act_ne_of_lt`). If hiring the stronger and the weaker pay the incumbent as `payNo` says, and the threat to
its post outweighs its share of the gain, it does not hire the stronger. -/
theorem incumbent_blocks {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {hireH hireL : C.Action} {b w ρ q₀ qL qH : ℝ} (hpH : C.payoffIf l s j hireH = payNo b w ρ q₀ qH)
    (hpL : C.payoffIf l s j hireL = payNo b w ρ q₀ qL) (hL : qL ≤ q₀) (hH : q₀ < qH)
    (h : b * (qH - qL) < ρ * w) : C.act l s j ≠ hireH :=
  Contract.act_ne_of_lt hj hs (a' := hireL) (by rw [hpH, hpL]; exact carmichael_noTenure hL hH h)

/-- **In the contract: a tenured selfish incumbent does not hire the weaker candidate** (premise I). -/
theorem tenured_hires_better {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {hireH hireL : C.Action} {b qL qH : ℝ} (hpH : C.payoffIf l s j hireH = payTen b qH)
    (hpL : C.payoffIf l s j hireL = payTen b qL) (hb : 0 < b) (h : qL < qH) : C.act l s j ≠ hireL :=
  Contract.act_ne_of_lt hj hs (a' := hireH) (by rw [hpH, hpL]; exact carmichael_tenure hb h)

end Tenure

/-! ## 2. Academic freedom: insulation of a judgment from capture -/

section Freedom

variable {W : World} {C : Contract W}

/-- **Academic freedom is superior where worth its cost** (every chooser weakly, the utilitarian strictly). Read the
court reform as the move to a law protecting scholars from dismissal, demotion or defunding for the content of their
research and teaching. The parties are the beings who rely on that work (students, patients, the public, later
generations); a dependent scholar's finding is wrong at `e₀ + β (1 − e₀)` (premise I: in the share `β` of the cases in
which the truth is unwelcome to the office it depends on, it reports what pays), a protected one at `e₀`
(`Courts.insulation_superior`). -/
theorem academicFreedom_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Courts.insulation_superior R hp hc hβ he₀ h hlt

/-- **The dependent law is not justified** (every chooser) where the protection is feasible and worth its cost. -/
theorem dependent_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (academicFreedom_superior R hp hc hβ he₀ h hlt)

/-- **The rate of wrong findings when cause is found by a body erring at `ε`.** A content dismissal labelled as a
dismissal for cause passes with chance `ε`; `ε = 1` is the employer judging its own cause. -/
noncomputable def causeErr (e₀ β ε : ℝ) : ℝ := e₀ + ε * β * (1 - e₀)

/-- **Cause judged by the employer itself is no protection** (clean): with `ε = 1` the rate is the dependent rate. -/
theorem causeErr_self (e₀ β : ℝ) : causeErr e₀ β 1 = e₀ + β * (1 - e₀) := by
  unfold causeErr
  ring

/-- **What an independent finding of cause saves** (clean): `(1 − ε) β (1 − e₀)`. -/
theorem cause_gap (e₀ β ε : ℝ) : causeErr e₀ β 1 - causeErr e₀ β ε = (1 - ε) * β * (1 - e₀) := by
  unfold causeErr
  ring

/-- **An independent finding of cause is superior where worth its cost** (every chooser weakly, the utilitarian
strictly): the move from dismissal for cause found by the employer to cause found by a body independent of it (peers
not under its control, reviewable by a court), erring at `ε ≤ 1`, progressively funded. -/
theorem independent_cause_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β ε : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (hε : ε ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = causeErr e₀ β 1 * case b ∧
      Courts.mass C R.wrong' b = causeErr e₀ β ε * case b)
    (hlt : R.burden < (1 - ε) * β * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have hg := cause_gap e₀ β ε
  have h0 : 0 ≤ (1 - ε) * β * (1 - e₀) := mul_nonneg (mul_nonneg (by linarith) hβ) (by linarith)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (by rw [hg]; exact hlt)

/-- **Without dependence the protection prevents nothing** (every chooser; the dependence premise is needed). If the
law with protection leaves the rate of wrong findings where it was (`β = 0`: nobody's post turns on its findings), a
protection with any positive cost is not superior. -/
theorem insulation_idle {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E * case b)
    (hpos : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [sub_self, zero_mul]; exact hpos)

end Freedom

/-! ## 3. Speech on campus -/

section Speech

variable {W : World} {C : Contract W}

/-! If lifting a restriction of `b`'s conduct costs the others only disapproval, no other being expects less
(`Disapproval.expWelfare_le_of_only`), and the speech harms nobody directly (`Speech.directHarmOnly_of_only`): both moved
out of this module, with the old names as aliases. -/

/-- **A restriction of speech for its viewpoint is beaten** (every chooser weakly, the utilitarian strictly). An
office (a university's administration, a school board, the polity) restricts a student's or scholar's speech, or
denies its group recognition or funds; under G it is bad in some state and then suppresses what the speaker would
say (`Speech.InterestedCensor`); and the speech costs others only disapproval (offence at the view, which the veil does not count). Then
lifting the restriction is superior (`Speech.censorship_superior`). -/
theorem viewpoint_superior (D : Disapproval C) {l l' : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C l l' k t)
    (hD : D.Only l l' t) : C.Superior l' l :=
  Speech.censorship_superior hc (Speech.directHarmOnly_of_only D hD)

/-- **A speech code against offence is not justified** (every chooser), where the unrestricted law is feasible. -/
theorem viewpoint_not_justified (D : Disapproval C) {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : D.Only l l' t) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc (Speech.directHarmOnly_of_only D hD)

/-- **A restriction for offence fails the ex ante weighing** (utilitarian, the weighing's own chooser). If the
restriction costs the speaker at least `v > 0` whenever the restricting office is bad (`Speech.HolderCost`) and
lifting it costs the others only disapproval, the law fails the weighing (`Speech.not_weighed_of_harmless`). -/
theorem viewpoint_not_weighed {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ} (D : Disapproval C)
    (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hc : Speech.HolderCost C l (lift l b x) b k err v)
    (hv : 0 < v) (hD : D.Only l (lift l b x) b) : ¬ C.WeighedFreedom compt lift l :=
  Speech.not_weighed_of_harmless hcur hf hc hv fun _ hc' => Disapproval.expWelfare_le_of_only D hD hc'

/-- **The cascade's freedom step never keeps a restriction for offence** (utilitarian; the strict form). -/
theorem viewpoint_not_weighedStrict {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being}
    {err : C.State → Prop} {v : ℝ} (D : Disapproval C) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : Speech.HolderCost C l (lift l b x) b k err v) (hv : 0 < v) (hD : D.Only l (lift l b x) b) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  fun hw => viewpoint_not_weighed D hcur hf hc hv hD hw.weighed

end Speech

/-! ## 4. Discipline: the standard of proof and the hearing as an error-cost choice -/

section Discipline

/-- The expected loss of sanctioning at posterior `π`: with chance `1 − π` the being is not responsible and loses `A`
(the sanction's harm to it, beyond any windfall, which is not counted). -/
def findLoss (A π : ℝ) : ℝ := (1 - π) * A

/-- The expected loss of clearing at posterior `π`: with chance `π` a responsible being goes unsanctioned, at the cost
`B` to the complainant and to others it may harm. -/
def clearLoss (B π : ℝ) : ℝ := π * B

/-- **The threshold of a sanction**: `A / (A + B)`. -/
noncomputable def discThr (A B : ℝ) : ℝ := A / (A + B)

/-- **Sanction exactly above the threshold** (clean, exact). With `A, B > 0`, sanctioning at posterior `π` has the
lower expected loss if and only if `π` exceeds `A / (A + B)`. -/
theorem find_better_iff {A B π : ℝ} (hA : 0 < A) (hB : 0 < B) :
    findLoss A π < clearLoss B π ↔ discThr A B < π := by
  unfold findLoss clearLoss discThr
  rw [div_lt_iff₀ (by linarith)]
  have e1 : (1 - π) * A = A - π * A := by ring
  have e2 : π * (A + B) = π * A + π * B := by ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- **The weak form** (clean, exact): sanctioning is no worse exactly at and above the threshold. -/
theorem find_le_iff {A B π : ℝ} (hA : 0 < A) (hB : 0 < B) :
    findLoss A π ≤ clearLoss B π ↔ discThr A B ≤ π := by
  unfold findLoss clearLoss discThr
  rw [div_le_iff₀ (by linarith)]
  have e1 : (1 - π) * A = A - π * A := by ring
  have e2 : π * (A + B) = π * A + π * B := by ring
  rw [e1, e2]
  constructor <;> intro h <;> linarith

/-- The expected loss of the rule "sanction when the posterior exceeds `t`". -/
noncomputable def ruleLoss (A B t π : ℝ) : ℝ := if t < π then findLoss A π else clearLoss B π

/-- **The threshold rule is best at every posterior** (clean): no threshold `t` has a lower expected loss at any `π`
than the threshold `A / (A + B)`. -/
theorem thr_rule_best {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t π : ℝ) :
    ruleLoss A B (discThr A B) π ≤ ruleLoss A B t π := by
  unfold ruleLoss
  by_cases h1 : discThr A B < π
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact ((find_better_iff hA hB).2 h1).le
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact not_lt.1 fun hlt => h1 ((find_better_iff hA hB).1 hlt)
    · exact le_rfl

/-- **The threshold rises strictly with the severity of the sanction** (clean). -/
theorem discThr_strictMono {A A' B : ℝ} (hA : 0 < A) (hB : 0 < B) (h : A < A') : discThr A B < discThr A' B := by
  unfold discThr
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right h hB]

/-- **Symmetric stakes give one half** (clean): where a wrong sanction costs what a wrong clearing costs, the
threshold is the preponderance of the evidence. -/
theorem discThr_self {A : ℝ} (hA : 0 < A) : discThr A A = 1 / 2 := by
  unfold discThr
  field_simp
  ring

/-- **One standard of proof for every sanction is strictly worse** (clean). Two sanctions of different severity
(`A₁ < A₂`, the same cost `B` of clearing a responsible being): whatever single threshold `t` is used for both, at some
posterior it has a strictly higher expected loss than the graded threshold for one of the two sanctions. -/
theorem single_standard_worse {A₁ A₂ B : ℝ} (hA₁ : 0 < A₁) (hB : 0 < B) (h : A₁ < A₂) (t : ℝ) :
    ∃ π, ruleLoss A₁ B (discThr A₁ B) π < ruleLoss A₁ B t π ∨
      ruleLoss A₂ B (discThr A₂ B) π < ruleLoss A₂ B t π := by
  have hA₂ : 0 < A₂ := by linarith
  have h12 := discThr_strictMono hA₁ hB h
  unfold ruleLoss
  rcases lt_or_ge t (discThr A₂ B) with ht | ht
  · refine ⟨(t + discThr A₂ B) / 2, Or.inr ?_⟩
    have c1 : ¬ discThr A₂ B < (t + discThr A₂ B) / 2 := by linarith
    have c2 : t < (t + discThr A₂ B) / 2 := by linarith
    simp only [c1, c2, ↓reduceIte]
    exact not_le.1 fun hle => by linarith [(find_le_iff hA₂ hB).1 hle]
  · refine ⟨(discThr A₁ B + discThr A₂ B) / 2, Or.inl ?_⟩
    have c1 : discThr A₁ B < (discThr A₁ B + discThr A₂ B) / 2 := by linarith
    have c2 : ¬ t < (discThr A₁ B + discThr A₂ B) / 2 := by linarith
    simp only [c1, c2, ↓reduceIte]
    exact (find_better_iff hA₁ hB).2 (by linarith)

variable {W : World} {C : Contract W}

/-- **Graded standards in the contract** (utilitarian; Lex.Evidence's `CivilTrial` read as a disciplinary proceeding,
the institution or the complainant as claimant, the accused as defendant). With the same chances of being either party
and the same loss from a wrong clearing, the utilitarian threshold (`CivilTrial.tOf id`) of the proceeding whose
sanction costs the wrongly sanctioned more is strictly higher. -/
theorem graded_tOf {E₁ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂] (T₁ : Evidence.CivilTrial C E₁)
    (T₂ : Evidence.CivilTrial C E₂) (hD : C.chance T₁.defendant = C.chance T₂.defendant)
    (hCl : C.chance T₁.claimant = C.chance T₂.claimant) (hL : T₁.lossC = T₂.lossC) (hlt : T₁.lossD < T₂.lossD) :
    T₁.tOf id < T₂.tOf id := by
  rw [T₁.tOf_id_eq, T₂.tOf_id_eq, hD, hCl, hL]
  have hd := C.chance_pos T₂.defendant
  have hc := C.chance_pos T₂.claimant
  exact discThr_strictMono (mul_pos hd T₁.lossD_pos) (mul_pos hc T₂.lossC_pos)
    (mul_lt_mul_of_pos_left hlt hd)

/-- The expected loss of a hearing with questioning that cuts the error rate from `e` by `δ` on an interest `L`, at
the cost `k` to the questioned being (distress, exposure). -/
def qLoss (e δ L k : ℝ) : ℝ := (e - δ) * L + k

/-- **Questions put through the decider against direct questioning** (clean, exact). Indirect questioning keeps the
share `θ` of the error reduction `δ` at the cost `k'` instead of `k`: it is better exactly when the accuracy it gives
up, `(1 − θ) δ L`, is below the cost it spares, `k − k'`. Neither form is owed in every case. -/
theorem indirect_better_iff (e δ θ L k k' : ℝ) :
    qLoss e (θ * δ) L k' < qLoss e δ L k ↔ (1 - θ) * δ * L < k - k' := by
  have hd : qLoss e δ L k - qLoss e (θ * δ) L k' = (k - k') - (1 - θ) * δ * L := by
    unfold qLoss
    ring
  constructor <;> intro h <;> linarith

end Discipline

/-! ## 5. Special education: who identifies the need -/

section Special

/-- **No payment gets identification right when the school that is paid also identifies** (clean; Cullen 2003).
The school identifies a needy child when the payment `m` plus its own benefit `α v` covers the adaptation's cost `c`,
and labels a child with no need when the payment exceeds the cost of the label `c₀`. If `c₀ < c − α v`, every payment
`m` either misses needy children (`m < c − α v`) or rewards labelling children with no need (`c₀ < m`). -/
theorem school_led_fails {α v c c₀ : ℝ} (h : c₀ < c - α * v) (m : ℝ) : m < c - α * v ∨ c₀ < m := by
  by_contra hn
  push Not at hn
  linarith [hn.1, hn.2]

/-- **The school that bears the cost under-identifies** (clean; the case `m = 0`, `Regulation.office_omits`): where its
own benefit `α v` is below the cost `c` and the child's whole gain `v` above it, the school loses by identifying a
child whose adaptation is worth its cost. -/
theorem school_bears_cost {α v c : ℝ} (hlo : α * v < c) (hhi : c < v) : α * v - c < 0 ∧ 0 < v - c :=
  Regulation.office_omits hlo hhi

end Special

/-! ## 6. Models -/

namespace Models

open ThreeActors.Courts3

/-- **Academic freedom, consistent with G3** (`ThreeActors.Courts3`'s court model: three individuals, one bad in
each state; cost `1/8`, progressively funded). A dependent scholar with base rate `1/4` and capture share `1/3` errs at
`1/2`; protected, at `1/4`: the protection is superior (`academicFreedom_superior`). -/
theorem freedom_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : (1 / 4 : ℝ) + 1 / 3 * (1 - 1 / 4) = 1 / 2 := by norm_num
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine academicFreedom_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 4) (β := 1 / 3)
    (by norm_num) (by norm_num) (fun b hb => by rw [e1]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

/-- **An independent finding of cause, consistent with G3** (the model of `freedom_model`): base rate `0`, capture
share `1/2`, the independent body passing a labelled content dismissal with chance `1/2`: the rate falls from
`causeErr 0 (1/2) 1 = 1/2` to `causeErr 0 (1/2) (1/2) = 1/4` (`independent_cause_superior`). -/
theorem cause_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : causeErr 0 (1 / 2) 1 = 1 / 2 := by norm_num [causeErr]
  have e2 : causeErr 0 (1 / 2) (1 / 2) = 1 / 4 := by norm_num [causeErr]
  refine independent_cause_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 0) (β := 1 / 2)
    (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1, e2]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

open Worlds.Small

/-- **The viewpoint world** (Worlds.Small: individuals 0 and 1, the AI 2, the child 3, the dolphin 4; G3). Law
`true`: the student 0 may speak (or its group is recognized); it gains 1. Law `false`: the administration (the
individual 1) restricts it. Nobody else's counted welfare changes. -/
noncomputable def vpW (l : Bool) (_ : S) (b : B) : ℝ := if b = 0 ∧ l = true then 1 else 0

/-- Under the restriction the student 0 lacks the liberty to speak. -/
def vpFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ 0

/-- The viewpoint world. -/
noncomputable abbrev vpM : Contract world := mk Bool Set.univ vpW vpFree

/-- The AI 2 disapproves of the view: by its own lights the speech costs it 1, all of it disapproval, which the veil
does not count (the rule on disapproval). -/
noncomputable def vpD : Disapproval vpM where
  felt l s c := vpW l s c - (if l = true ∧ c = 2 then 1 else 0)
  disapproval l _ c := if l = true ∧ c = 2 then 1 else 0
  disapproval_nonneg l _ c := by split_ifs <;> norm_num
  welfare_eq l s c := by show vpW l s c = _; ring

/-- Lifting the restriction costs the others only disapproval. -/
theorem vp_only : vpD.Only false true 0 := by
  intro s c hc
  show (vpW false s c - (if false = true ∧ c = 2 then 1 else 0)) -
      (vpW true s c - (if true = true ∧ c = 2 then 1 else 0)) ≤
    (if true = true ∧ c = 2 then 1 else 0) - (if false = true ∧ c = 2 then 1 else 0)
  by_cases h2 : c = 2 <;> simp [vpW, hc, h2]

/-- The administration (individual 1) is an interested censor of the student's speech. -/
theorem vp_interested : Speech.InterestedCensor vpM false true 1 0 where
  censor_actor := by decide
  never_worse s := by show vpW false s 0 ≤ vpW true s 0; simp [vpW]
  bad_suppresses s _ := by show vpW false s 0 < vpW true s 0; simp [vpW]

/-- The restriction costs the student 1 whenever the administration is bad. -/
theorem vp_holderCost : Speech.HolderCost vpM false true 0 1 (fun _ => False) 1 where
  holder_actor := by decide
  never_gains s := by show vpW false s 0 ≤ vpW true s 0; simp [vpW]
  bad_cost s _ := by show vpW false s 0 + 1 ≤ vpW true s 0; simp [vpW]
  err_cost _ h := h.elim

/-- G3 holds in the viewpoint world. -/
theorem vp_badMinority : BadMinority vpM := badMinority_mk

/-- Lifting the restriction is superior (every chooser weakly, the utilitarian strictly). -/
theorem vp_superior : vpM.Superior true false := viewpoint_superior vpD vp_interested vp_only

/-- The restriction is not justified. -/
theorem vp_not_justified : ¬ vpM.Justified false :=
  viewpoint_not_justified vpD (Set.mem_univ _) vp_interested vp_only

/-- Under the restriction the student lacks the liberty to speak. -/
theorem vp_cur : ¬ vpM.free false 0 () := by
  show ¬ vpFree false 0 ()
  simp [vpFree]

/-- The restriction fails the ex ante weighing. -/
theorem vp_not_weighed : ¬ vpM.WeighedFreedom (fun _ _ => True) (fun _ _ _ => true) false :=
  viewpoint_not_weighed (C := vpM) (compt := fun _ _ => True) (lift := fun _ _ _ => true) (l := false) (b := 0)
    (x := ()) (k := 1) (err := fun _ => False) (v := 1) vpD vp_cur (Set.mem_univ _) vp_holderCost one_pos vp_only

/-- **The harassment world**: the same, but the speech is aimed at the AI 2 and harms it directly by 3 (counted harm,
not disapproval). -/
noncomputable def hrW (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 1 else if b = 2 then -3 else 0) else 0

/-- The harassment world. -/
noncomputable abbrev hrM : Contract world := mk Bool Set.univ hrW vpFree

/-- **The disapproval premise is needed: harassment may be restricted** (G3). Where the speech harms a specific being
directly, the restriction is justified (the utilitarian prefers it) although it curtails the speaker's liberty:
campus speech is not unlimited. -/
theorem harassment_restriction : BadMinority hrM ∧ hrM.Justified false ∧ ¬ hrM.free false 0 () := by
  refine ⟨badMinority_mk, ⟨Set.mem_univ _, fun l' _ => ?_⟩, by show ¬ vpFree false 0 (); simp [vpFree]⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by simp [V, hrW]⟩

/-- **Carmichael, an instance** (clean): share `b = 1`, a post worth `w = 10` lost with chance `ρ = 1/2`; the
incumbent of quality 1 prefers a candidate of quality 1 to one of quality 3 without tenure, and the reverse with it. -/
theorem carmichael_example : payNo 1 10 (1 / 2) 1 3 < payNo 1 10 (1 / 2) 1 1 ∧ payTen 1 1 < payTen 1 3 := by
  refine ⟨carmichael_noTenure le_rfl (by norm_num) (by norm_num), carmichael_tenure one_pos (by norm_num)⟩

/-- **Thresholds, an instance** (clean): equal stakes give 1/2; a sanction three times as heavy as the harm of
clearing gives 3/4; one a third as heavy (an interim, mutual, reversible measure) gives 1/4. -/
theorem threshold_example : discThr 1 1 = 1 / 2 ∧ discThr 3 1 = 3 / 4 ∧ discThr (1 / 3) 1 = 1 / 4 := by
  refine ⟨discThr_self one_pos, ?_, ?_⟩ <;> norm_num [discThr]

/-- **Questioning, an instance** (clean): direct questioning cuts the error by `1/4` on an interest of 4 at a cost
of 1 to the questioned being; questions through the decider keep half of that at a cost of `1/4`. Indirect is better
(`1/2 < 3/4`); at an interest of 8 direct is better. -/
theorem questioning_example : qLoss (1 / 2) (1 / 2 * (1 / 4)) 4 (1 / 4) < qLoss (1 / 2) (1 / 4) 4 1 ∧
    ¬ qLoss (1 / 2) (1 / 2 * (1 / 4)) 8 (1 / 4) < qLoss (1 / 2) (1 / 4) 8 1 := by
  norm_num [qLoss]

/-- **Identification, an instance** (clean): adaptation cost 5, the school's own benefit 1, a label costing 2: every
payment misses needy children or rewards labels. -/
theorem school_example (m : ℝ) : m < 5 - 1 * 1 ∨ 2 < m := school_led_fails (by norm_num) m

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias expWelfare_le_of_only := Disapproval.expWelfare_le_of_only
@[deprecated (since := "2026-12-11")] alias directHarmOnly_of_only := Speech.directHarmOnly_of_only

end Lex.EducationII
