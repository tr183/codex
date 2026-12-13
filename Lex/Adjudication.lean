/-
Lex.Adjudication: judges and courts as institutions, derived from the veil. Moved to the core: the court-reform tools of section 0
(`burden_nonneg`, `stake_nonneg`, `superior_of_rates`, `not_superior_of_raises`, `not_justified_of_rates`) to
`Courts.Reform.*` (`Lex.Courts`); premise C, `ControlTogether` and `ControlTogether.lineageControl`, to
`Corporations.ControlTogether` (`Lex.Corporations`); `lot_panel_err` to `Majority.lot_panel_err` (`Lex.Majority`).
Deprecated aliases keep the old names.

Covers Articles 003.04 (term length), 003.05 (appointment of judges), 003.10 (lay participation), 003.11 (AI judges
and correlated error), 003.12 (publicity and reasons), 003.13 (precedent and overruling) and 003.14 (specialized
courts), and the open item of Chapter 2 Article K7 (elected judges against removal and review, compared in
the contract), with the open item of K9(2) and K11(4) on judges under the same controller as a party.

Imports `Lex.Evidence` (which brings `Lex.Courts`, `Lex.Majority`, `Lex.Criminal`), `Lex.Accountability`,
`Lex.Lineages` and `Lex.ThreeActors` for the
models under G3. `Lex.Checks` and `Lex.EqualRights` are cited, not used in a proof.

THE ENGINE. Every institutional choice below is a court reform in the sense of `Courts.Reform`: a law `l'` that takes
the parties' rate of wrong decisions from `E` to `E'`, paid for by progressive payers (general revenue; the payers stay
at or above every party). By `Courts.Reform.prefers_iff_rates` every chooser (every increasing concave valuation:
Rawls and Harsanyi at once) weakly prefers it iff its expected cost is at most `(E − E')` times the stake, and it is
superior when the cost is below (`Courts.Reform.superior_rates`); a change that raises the rate is never superior,
whoever pays (`Courts.Reform.not_superior_of_raises`). What this module adds is the rate of each institution, derived from premises
G (every actor, judges and appointers included, is bad with the same chance, unknown ex ante), G3 (bad actors are a
minority), I (self-interest) and the premises named below, and the comparison of rates that decides each question.

DERIVED (every chooser where a contract theorem is given; "clean" = a statement about rates).
1. Term length (003.04). `termErr e T` is the average rate over a term of `T` years when a judge in its `k`-th year
   errs at `e k`. A further year lowers the average iff that year errs less than the average so far
   (`termErr_succ_lt_iff`). Where error eventually rises above the average of a term `K` (premise D, decline: capacity,
   drift, entrenchment), every longer term is worse (`longer_term_worse`) and a best term exists among `1, …, K`
   (`exists_best_term`); life tenure is beaten by a finite term. Premise D is needed: with pure learning every longer
   term is better (`learning_longer_better`), and the veil would pick the longest. A renewable term, or a post-term
   career that depends on favour, makes the judge dependent for part of its term (`postTerm_gap`); a non-renewable
   term with a pension from its end removes that dependence (`pension_superior`, `nonrenewable_superior`, every
   chooser). The number of years is a DEFAULT in the band (see Choices made).
2. Appointment (003.05). (a) Concurrence: a judge chosen by one office is captured whenever that office is bad
   (chance `p`); by two independent offices only when both are (`p²`): the fall is `p(1 − p)` (`concurrence_gap`,
   `concurrence_superior`). Offices under one controller, or copies of one lineage, count as one: under premise C
   (`Corporations.ControlTogether`, beings under common control are bad together) their concurrence is captured with
   the chance of one office (`same_control_concur`). (b) Supermajority in an appointing body of `N` members, each bad with chance
   `p`: the chance that bad members alone carry an appointment falls with every vote added to the threshold
   (`capture_antitone`, strictly `capture_strict`), and the chance that good members cannot fill a seat rises
   (`stall_monotone`); the threshold's step is worth `point p N j · β − point (1−p) N j · δ` (`threshold_step`): a band.
   (c) Lot from a qualified pool against choice by a body: the lot is better iff the body's capture chance exceeds an
   individual candidate's by more than the pool's quality loss (`lot_better_iff`, `lot_superior`); against a body that
   is no more capturable than an individual the lot is worse (`lot_worse_of_no_capture`). A panel of three drawn by lot
   errs `3ρ² − 2ρ³` (`Majority.lot_panel_err`), below any body-appointed judge biased with chance at least `ρ`
   (`lot_panel_beats_body`; the same statement as `TradeII.lot_beats_party`, restated through `Majority.jury`).
3. Elected judges against removal and review (Maskin–Tirole; closes K7's open item). Under I a judge who must win
   re-election, for whom ruling for the side the electorate favours pays more than ruling on the merits, does not rule
   on the merits (`elected_panders`). In the share `σ` of cases the electorate notices, an elected judge errs exactly
   when the popular side is wrong (`1 − α`); an insulated judge under review and removal errs at `E`. Elections are
   worse iff `E < 1 − α` (`review_lowers_iff`): iff the reviewed court errs less than the electorate's favoured side
   is wrong. Under G3 with panel review, and an electorate that knows no more about a case it did not hear than a coin
   (`α ≤ 1/2`), they always are (`review_beats_election_of_badMinority`); in the contract, every chooser
   (`review_superior`). The premise is needed: where the electorate is better informed than the court, elections lower
   the rate (`election_better_of_informed`) and the reform is not superior (`review_not_superior_of_informed`).
4. Lay judges (003.10). Lay members drawn by lot who must concur are a check: a captured professional bench decides
   wrongly only if the lay members are captured too (`π`). Mixed benches err less iff the honest error they add is
   below `κ(1 − π)β` (`lay_lowers_iff`, `lay_superior`); on questions of law, where lay members add more honest error
   than they remove capture, they raise the rate (`lay_raises_of`). Placing each class of question with the better
   bench is never worse than either uniform rule (`placement_best`): lay judges on facts where capture risk is high,
   professionals on law, with de novo review on law.
5. AI judges and correlated error (003.11; Ladha). A bench whose members vote as one with chance `ρ` (copies of one
   model, models trained alike) is right with chance `ρq + (1 − ρ)·jury(q, m)` (`corrRight`); with `ρ = 1` it is one
   judge (`corrRight_one`); its gain over one judge is `(1 − ρ)` times the independent bench's (`corrRight_sub`);
   diversity strictly helps (`corrRight_strictAnti`, `diverse_beats_copies`). A copy reviewing a copy's systematic
   errors catches none, and review by it never lowers the rate (`copy_review_useless`). An AI judge is admitted, like
   any judge, by its rate (independence and insulation included), never by kind: a law barring every AI judge is not
   justified where an AI judge lowers the rate by more than its cost (`ai_bar_not_justified`); one with a higher rate
   is not admitted (`Courts.Reform.not_superior_of_raises`); without a disclosed error rate its verdict has no determinate weight
   (`undisclosed_any_weight`, from `Evidence.uncalibrated_any_posterior`). A model whose developer or controller is a
   party has the party's stake under premise C (`controlled_judge_rate`), so recusal applies
   (`Courts.recusal_superior`). This also closes K9(2)'s "same controller" item under premise C.
6. Publicity and reasons (003.12). A public hearing raises the chance `d` that a bad judge's wrong ruling is noticed
   (and corrected): the rate falls by `p(d' − d)` (`publicity_gap`, `publicity_superior`); under I a selfish bad judge
   whose expected loss from being noticed exceeds its malice does not rule wrongly (`publicity_deters`). Reasons raise
   the reviewer's catch rate `r` in `Courts.errAfter`: the rate falls by `e(r' − r)` (`reasons_gap`,
   `reasons_superior`). Publication lets actors learn the law: harm from unknowing violation falls by `(k' − k)v`
   (`publication_gap`).
7. Precedent (003.13). Two like cases decided independently differ with chance `2e(1 − e)` (`inconsistency_eq`),
   positive for every `0 < e < 1`, while precedent decides them alike at the same chance of error per case
   (`precedent_same_rate`): precedent is equal treatment at no cost in accuracy, and it is superior wherever it saves
   any cost (`precedent_superior`). Overruling gains `(2π − 1)·N·L − R` (`overrule_gain`): it requires the precedent
   to be more likely wrong than right (`overrule_needs_doubt`), and prospective overruling beats immediate overruling
   iff the reliance cost exceeds one case's gain (`prospective_better_iff`); in the contract, with reliance
   compensated from general revenue, every chooser (`overrule_superior`). A lower court's deviation from a higher
   court's precedent that the higher court restores on appeal changes no final outcome and costs the appeal
   (`deviation_final`, `deviation_pays_iff`).
8. Specialized courts (003.14). A specialized court errs less honestly (`eS < eG`) but is more easily captured by repeat
   players (`κS > κG`): it lowers the rate iff the honest-error saving exceeds the added capture (`special_lowers_iff`,
   `special_superior`); general review on law, catching capture with chance `r`, widens the set of fields where it does
   (`review_widens`).

PREMISES, each shown needed (a world or a rate where it fails and the verdict fails) and consistent.
- Progressive funding and "worth its cost": needed and consistent under G3 (`ThreeActors.Courts3.progressive_needed`,
  `ThreeActors.Courts3.worth_needed`, `ThreeActors.Courts3.model_public_reform`).
- D (decline): needed, `learning_longer_better`; consistent, `term_model`.
- Independent appointers: needed, `same_control_concur` (under C, one office); C consistent with a lineage of two
  copies, `controlTogether_model`; C needed, `Lineages.M.lineageControl_needed`.
- Body capture above an individual's (lot): needed, `lot_worse_of_no_capture`.
- Electorate less informed than the reviewed court: needed, `election_better_of_informed`,
  `review_not_superior_of_informed`.
- Lay capture below professional capture, honest error small: needed, `lay_raises_of`.
- Correlation below one: needed, `corrRight_one`.
- Overruling: doubt above one half needed, `overrule_needs_doubt`.
- Joint consistency of the rate hypotheses of the contract theorems, in a world of three individuals with G3:
  `consistent` (term, pension, concurrence, lot, review against elections, lay judges, publicity, reasons,
  specialized courts, and the bar on a better judge, each receiving its verdict in `ThreeActors.Courts3.CD`);
  overruling's condition, `overrule_model` (clean).

NOT DERIVABLE, and the rank suggested.
- The numbers: years of a term, the threshold of a supermajority, the size of the qualified pool, where "high capture
  risk" begins. The veil fixes the form of each rule and the condition; the numbers depend on rates it does not supply.
  Rank: below the veil, as DEFAULTs the legislature may change within the band (A10).
- Whether a jury is a right the accused may claim: not derived; lay participation is placed by rates, not by a
  party's choice. Peremptory challenges: not derived (recusal for cause is, `Courts.recusal_superior`).
- Publication of individual judges' votes (dissents): not derived (monitoring against pressure; no model here).
- No rule above the veil is added (the paternalism rules, the rule against torture and the rule against killing an
  innocent to save others remain the only ones).

CHOICES MADE (marked where an intuitive absolute falls).
- Judges hold one non-renewable term, DEFAULT 12 years, ending at the latest at a fixed age limit, with a pension from
  its end. Note: life tenure ("judges for life") is decided against, under premise D; the alternative is life tenure
  with an age limit, which is the same rule with the term set by the age limit.
- Appointment: nomination by an independent commission from a qualified pool, confirmation by a two-thirds majority
  of the legislature (or the concurrence of two chambers under different control), and, failing confirmation within a
  fixed period, a draw by lot from the commission's shortlist (DEFAULT). Arbitral and trade panels by lot.
- Judges are never elected (K7 confirmed in the contract) where `E < 1 − α`, which G3 with panel review and `α ≤ 1/2`
  guarantees. Note: the alternative, elected judges, wins only where the electorate knows the merits better than a
  reviewed court.
- AI judges admitted on the same terms as any judge, by error rate, independence and insulation; no bench of copies of
  one model, and no bench whose members are under one controller; a model whose developer or controller is a party is
  recused; its error rate disclosed. Note: "no AI judges" is decided against; the alternative (human judges only)
  is rejected wherever an AI judge lowers the rate by more than its cost.
- Lay judges drawn by lot sit with professionals on questions of fact in classes of case where capture of the
  professional bench is a real risk (criminal cases of weight, cases against the polity); questions of law go to
  professionals, with de novo review. Note: no general right to a jury.
-/
import Lex.Evidence
import Lex.Accountability
import Lex.Lineages
import Lex.ThreeActors

open Finset

namespace Lex.Adjudication

variable {W : World} {C : Contract W}

/-! ## 0. Tools: court reforms in rates

The tools of this section (`burden_nonneg`, `stake_nonneg`, `superior_of_rates`, `not_superior_of_raises`,
`not_justified_of_rates`) moved to the core: `Courts.Reform.*` in `Lex.Courts`. -/

/-! ## 1. Term length (003.04) -/

/-- **The average rate over a term.** A judge in the `k`-th year of its service (from 0) errs at `e k`; over a term
of `T` years the average rate of wrong decisions is `(e 0 + ⋯ + e (T−1)) / T`. Learning makes `e` fall early in a
term; decline (age, drift, entrenchment of an unsuited judge) makes it rise later. -/
noncomputable def termErr (e : ℕ → ℝ) (T : ℕ) : ℝ := (∑ k ∈ range T, e k) / T

variable {e : ℕ → ℝ}

/-- One more year: the new average is the old one weighted by the years served, plus the new year's rate. -/
theorem termErr_succ (e : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    termErr e (T + 1) = (T * termErr e T + e T) / (T + 1) := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  simp only [termErr, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp

/-- **A longer term helps exactly when the added year errs less than the average so far** (clean). -/
theorem termErr_succ_lt_iff {T : ℕ} (hT : 0 < T) : termErr e (T + 1) < termErr e T ↔ e T < termErr e T := by
  have hpos : (0 : ℝ) < T + 1 := by positivity
  rw [termErr_succ e hT, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- An average of `T` weights of values above `a` and one more value above `a` is above `a`. -/
theorem avg_gt {a x y : ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : a ≤ x) (hy : a < y) : a < (T * x + y) / (T + 1) := by
  rw [lt_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx hT
  linarith

/-- **Premise D makes every longer term worse** (clean). If from the year `K` on a judge errs more than the average of
a term of `K` years (decline), every term longer than `K` has a higher average rate: life tenure, the longest term,
is beaten by the term of `K` years. -/
theorem longer_term_worse {K : ℕ} (hK : 0 < K) (h : ∀ k, K ≤ k → termErr e K < e k) (n : ℕ) :
    termErr e K < termErr e (K + n + 1) := by
  induction n with
  | zero =>
    rw [add_zero, termErr_succ e hK]
    exact avg_gt (Nat.cast_nonneg K) le_rfl (h K le_rfl)
  | succ n ih =>
    show termErr e K < termErr e (K + n + 1 + 1)
    rw [termErr_succ e (by omega)]
    exact avg_gt (Nat.cast_nonneg _) ih.le (h _ (by omega))

/-- **A best term exists, and it is finite** (clean). Under premise D from the year `K`, some term of `1` to `K` years
has an average rate no higher than any term at all. -/
theorem exists_best_term {K : ℕ} (hK : 0 < K) (h : ∀ k, K ≤ k → termErr e K < e k) :
    ∃ T, 0 < T ∧ T ≤ K ∧ ∀ T', 0 < T' → termErr e T ≤ termErr e T' := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 K) (termErr e)
    ⟨K, Finset.mem_Icc.2 ⟨hK, le_rfl⟩⟩
  obtain ⟨hT1, hTK⟩ := Finset.mem_Icc.1 hT
  refine ⟨T, hT1, hTK, fun T' hT' => ?_⟩
  rcases le_or_gt T' K with hle | hlt
  · exact hmin T' (Finset.mem_Icc.2 ⟨hT', hle⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact (hmin K (Finset.mem_Icc.2 ⟨hK, le_rfl⟩)).trans (longer_term_worse hK h n).le

/-- **Premise D is needed** (clean). Where a judge only learns (its rate falls every year), every longer term has a
lower average rate: the veil would then pick the longest term, life tenure. -/
theorem learning_longer_better (he : StrictAnti e) {T : ℕ} (hT : 0 < T) : termErr e (T + 1) < termErr e T := by
  rw [termErr_succ_lt_iff hT]
  unfold termErr
  rw [lt_div_iff₀ (by exact_mod_cast hT)]
  have h : ∑ k ∈ range T, e T < ∑ k ∈ range T, e k :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hT.ne') fun k hk => he (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- **The choice of term in the contract** (every chooser): a law that moves from a term of `T` years to one of `T'`
years with a lower average rate (`termErr`), progressively funded at a cost below the fall in the rate times the
stake, is superior. -/
theorem term_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {T T' : ℕ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = termErr e T * case b ∧
      Courts.mass C R.wrong' b = termErr e T' * case b)
    (hE : termErr e T' ≤ termErr e T) (hlt : R.burden < (termErr e T - termErr e T') * R.stake case) :
    C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h hE hlt

/-- **Life tenure in the contract** (every chooser): under premise D from the year `K`, a law that lengthens the term
of `K` years to any longer term (life tenure included) is never superior, whoever pays, when something is at stake. -/
theorem longer_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {K : ℕ} (hK : 0 < K)
    (hD : ∀ k, K ≤ k → termErr e K < e k) (n : ℕ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = termErr e K * case b ∧
      Courts.mass C R.wrong' b = termErr e (K + n + 1) * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (longer_term_worse hK hD n) hs

/-- **Dependence at the end of a term** (clean, premise I). Over the last `d` of `T` years, a judge whose next post or
livelihood depends on the favour of a party (a renewal, a post the government or a litigant can give) errs, besides
the base rate `e₀`, in the share `β` of the remaining cases (`Courts.dependence_rate`); averaged over the term, the
rate is `e₀ + β (1 − e₀) d/T`. A pension from the end of the term, and a bar on renewal, remove the dependence: the
rate falls by `β (1 − e₀) d / T`. A renewable term is the case `d = T`. -/
theorem postTerm_gap (e₀ β d T : ℝ) : (e₀ + β * (1 - e₀) * (d / T)) - e₀ = β * (1 - e₀) * d / T := by
  ring

/-- **A non-renewable term with a pension from its end, for every chooser.** A progressively funded reform that
removes the end-of-term dependence of `postTerm_gap` is superior when its cost is below `β (1 − e₀) d / T` times the
stake. -/
theorem pension_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β d T : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀) * (d / T)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * d / T * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ β * (1 - e₀) * (d / T) := mul_nonneg (mul_nonneg hβ (by linarith)) (div_nonneg hd hT)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

/-- **No renewal, for every chooser** (`Courts.insulation_superior` with the whole term dependent): a renewable term
makes the judge dependent on whoever renews it throughout; the non-renewable term is superior when its cost is below
`β (1 − e₀)` times the stake. -/
theorem nonrenewable_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) : C.Superior l' l :=
  Courts.insulation_superior R hp hc hβ he₀ h hlt

/-! ## 2. Appointment of judges (003.05) -/

/-- **Concurrence** (clean). A judge appointed by one office is captured when that office is bad (chance `p`); by two
independent offices only when both are (`p²`). A captured judge errs, besides the base rate `e₀`, in the share `β` of
the remaining cases. Requiring the second office lowers the rate by `p (1 − p) β (1 − e₀)`: the check of
`Accountability.check_gain` applied to appointment. -/
theorem concurrence_gap (e₀ β p : ℝ) :
    (e₀ + p * β * (1 - e₀)) - (e₀ + p ^ 2 * β * (1 - e₀)) = p * (1 - p) * β * (1 - e₀) := by
  ring

/-- **Concurrence in appointment, for every chooser.** A progressively funded reform requiring the concurrence of two
independent offices (with different holders, under different control) for an appointment is superior when its cost is
below `p (1 − p) β (1 − e₀)` times the stake. -/
theorem concurrence_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β * (1 - e₀)) * case b)
    (hlt : R.burden < p * (1 - p) * β * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have h0 : 0 ≤ p * (1 - p) * β * (1 - e₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ) (by linarith)
  have hg := concurrence_gap e₀ β p
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [hg]))

open Classical in
/-- **Offices under one controller concur as one** (premise C). The chance that two appointing offices under common
control are both bad is the chance that one of them is: their concurrence adds no check. Concurrence counts only
offices under different control (Const. Art. 67(3), `Contract.CheckedC`). -/
theorem same_control_concur {K : Control C} (h : Corporations.ControlTogether C K) {a b : W.Being}
    (hab : K.Same a b) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s a ∧ C.bad s b then 1 else 0) = C.pBad a := by
  have key : ∀ s, (if C.bad s a ∧ C.bad s b then (1 : ℝ) else 0) = if C.bad s a then 1 else 0 := by
    intro s
    by_cases ha : C.bad s a
    · have hb := (h s a b hab).1 ha
      simp [ha, hb]
    · simp [ha]
  rw [Finset.sum_congr rfl fun s _ => by rw [key s], Contract.sum_ite_bad]
  ring

open Classical in
/-- Under premise C a being under the same control as a party has the party's chance of being bad. -/
theorem controlled_pBad {K : Control C} (h : Corporations.ControlTogether C K) {j p : W.Being}
    (hjp : K.Same j p) :
    C.pBad j = C.pBad p := by
  unfold Contract.pBad
  rw [Finset.filter_congr fun s _ => h s j p hjp]

open Classical in
/-- **(K9(2), 003.11(c)) A judge under the same control as a party has the party's stake** (premise C). If a bad
judge decides for its controller while any other errs at the base rate `e₀`, the rate is `p + (mass − p) e₀`, `p`
the party's chance of being bad: the rate of a judge with a stake in `Courts.assignment_rates`, so recusal
(`Courts.recusal_superior`) applies. This covers a model whose developer or operator is a party, and extends
`Lineages.copy_judge_rate` from copies to common control. -/
theorem controlled_judge_rate {K : Control C} (h : Corporations.ControlTogether C K) {j p : W.Being}
    (hjp : K.Same j p)
    (e₀ : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s j then 1 else e₀) =
      C.pBad p + (∑ s ∈ C.states, C.prob s - C.pBad p) * e₀ := by
  rw [Contract.sum_ite_bad, controlled_pBad h hjp, mul_one]

/-- The chance that exactly `j` of `N` members are bad is never negative. -/
theorem point_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N j : ℕ) : 0 ≤ Majority.point p N j := by
  unfold Majority.point
  have := sub_nonneg.2 hp1
  positivity

/-- **A higher threshold is harder for bad members to reach** (clean). In an appointing body of `N` members, each bad
independently with chance `p`, the chance that at least `j + 1` are bad is at most the chance that at least `j` are
(`Majority.tail`): raising the majority needed for an appointment never makes capture by bad members likelier. -/
theorem capture_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N j : ℕ) :
    Majority.tail p N (j + 1) ≤ Majority.tail p N j := by
  have h := Majority.tail_sub_succ p N j
  have := point_nonneg hp0 hp1 N j
  linarith

/-- **Strictly so**, for `0 < p < 1` and a threshold within the body. -/
theorem capture_strict {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N j : ℕ} (hj : j ≤ N) :
    Majority.tail p N (j + 1) < Majority.tail p N j := by
  have h := Majority.tail_sub_succ p N j
  have hc : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h1 : 0 < 1 - p := by linarith
  have : 0 < Majority.point p N j := by
    unfold Majority.point
    positivity
  linarith

/-- **The supermajority, any step** (clean): for thresholds `j ≤ j'`, capture at `j'` is no likelier than at `j`. -/
theorem supermajority_lowers {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) {j j' : ℕ} (hjj : j ≤ j') :
    Majority.tail p N j' ≤ Majority.tail p N j :=
  (antitone_nat_of_succ_le fun j => capture_antitone hp0 hp1 N j) hjj

/-- **The cost of a higher threshold: deadlock** (clean). A good candidate needs `j` good votes; each member is good
with chance `1 − p`. The chance that the good members cannot carry an appointment, `1 − tail (1 − p) N j`, never falls
as the threshold rises. -/
theorem stall_monotone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) {j j' : ℕ} (hjj : j ≤ j') :
    1 - Majority.tail (1 - p) N j ≤ 1 - Majority.tail (1 - p) N j' := by
  have := supermajority_lowers (p := 1 - p) (by linarith) (by linarith) N hjj
  linarith

/-- **The step of the threshold** (clean): with capture costing `β` and a stalled seat `δ`, raising the threshold
from `j` to `j + 1` lowers the expected cost by `point p N j · β − point (1 − p) N j · δ`. The veil's threshold is
the last step that still pays: a band between simple majority and unanimity, fixed by `p`, `β` and `δ`. -/
theorem threshold_step (p β δ : ℝ) (N j : ℕ) :
    (Majority.tail p N j * β + (1 - Majority.tail (1 - p) N j) * δ) -
      (Majority.tail p N (j + 1) * β + (1 - Majority.tail (1 - p) N (j + 1)) * δ) =
      Majority.point p N j * β - Majority.point (1 - p) N j * δ := by
  have h1 := Majority.tail_sub_succ p N j
  have h2 := Majority.tail_sub_succ (1 - p) N j
  linear_combination β * h1 - δ * h2

/-- **Lot against a body** (clean). A body chooses the best candidate unless it is captured (chance `κ`), when it
chooses a captured one; the lot draws a qualified candidate, captured with an individual's chance `p`, at a quality
loss `δ`. A captured judge errs in a further share `β`. The lot's advantage is `(κ − p) β − δ`. -/
theorem lot_gap (e₀ β κ p δ : ℝ) : (e₀ + κ * β) - (e₀ + δ + p * β) = (κ - p) * β - δ := by
  ring

/-- **The lot is better exactly when the body is more capturable than an individual by more than the pool's quality
loss** (clean). -/
theorem lot_better_iff {e₀ β κ p δ : ℝ} : e₀ + δ + p * β < e₀ + κ * β ↔ δ < (κ - p) * β := by
  constructor <;> intro h <;> linarith

/-- **Body capture is needed for the lot** (clean): where the body is no more capturable than an individual
(`κ ≤ p`, for instance one office under G, or concurrence, `κ = p²`), the lot with any quality loss is worse. -/
theorem lot_worse_of_no_capture {e₀ β κ p δ : ℝ} (hβ : 0 ≤ β) (hκ : κ ≤ p) (hδ : 0 < δ) :
    e₀ + κ * β < e₀ + δ + p * β := by
  have := mul_le_mul_of_nonneg_right hκ hβ
  linarith

/-- **The lot, for every chooser.** A progressively funded reform from choice by a body to a draw by lot from a
qualified pool is superior when its cost is below `((κ − p) β − δ)` times the stake (and that is positive). -/
theorem lot_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β κ p δ : ℝ} (hgap : δ ≤ (κ - p) * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + δ + p * β) * case b)
    (hlt : R.burden < ((κ - p) * β - δ) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

/-- **A panel drawn by lot beats a body-appointed judge** (clean; restates `TradeII.lot_beats_party` through
`Majority.jury`; the panel's error `Majority.panelErr` is `1 − jury (1 − ρ) 1` by `Majority.panelErr_eq_jury`): if the
appointed judge is biased with chance `κ` no lower than any member's `ρ`, `0 < ρ < 1/2`, the panel of three by lot errs
strictly less. -/
theorem lot_panel_beats_body {ρ κ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) (hκ : ρ ≤ κ) :
    1 - Majority.jury (1 - ρ) 1 < κ := by
  rw [Majority.lot_panel_err]
  exact (Lineages.three_independent_lt h0 h1).trans_le hκ

/-! ## 3. Elected judges against removal and review (K7; Maskin–Tirole) -/

/-- **An elected judge panders** (premise I; `Contract.act_ne_of_lt`). A selfish judge who must win re-election, for
whom ruling for the side the electorate favours pays more (re-election) than ruling on the merits, does not rule on the
merits. -/
theorem elected_panders {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {merits popular : C.Action} (h : C.payoffIf l s j merits < C.payoffIf l s j popular) :
    C.act l s j ≠ merits :=
  Contract.act_ne_of_lt hj hs h

/-- **The elected judge's rate.** In the share `σ` of cases the electorate notices, an elected judge rules for the
side the electorate favours, which is wrong with chance `1 − α` (the electorate sees outcomes, not the merits of a case
it did not hear); in the others it errs as the insulated judge does, `E`. -/
noncomputable def electedErr (σ α E : ℝ) : ℝ := σ * (1 - α) + (1 - σ) * E

/-- What elections change: `σ ((1 − α) − E)`. -/
theorem electedErr_sub (σ α E : ℝ) : electedErr σ α E - E = σ * ((1 - α) - E) := by
  unfold electedErr
  ring

/-- **Removal and review beat elections exactly when the reviewed court errs less than the electorate's favoured
side is wrong** (clean; Maskin–Tirole), for any positive share of noticed cases. -/
theorem review_lowers_iff {σ α E : ℝ} (hσ : 0 < σ) : E < electedErr σ α E ↔ E < 1 - α := by
  have h := electedErr_sub σ α E
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    have := mul_nonpos_of_nonneg_of_nonpos hσ.le (by linarith : (1 - α) - E ≤ 0)
    linarith
  · intro h1
    have := mul_pos hσ (by linarith : 0 < (1 - α) - E)
    linarith

/-- **An informed electorate is needed** (clean): where the electorate's favoured side is wrong less often than the
reviewed court errs, elections lower the rate. -/
theorem election_better_of_informed {σ α E : ℝ} (hσ : 0 < σ) (h : 1 - α < E) : electedErr σ α E < E := by
  have h1 := electedErr_sub σ α E
  have := mul_pos hσ (by linarith : 0 < E - (1 - α))
  linarith

/-- **Under G3 with panel review, judges are not elected** (clean). If an insulated court reviewed by a panel of three
errs as the panel's majority does, each judge right with chance `q > 1/2`, and the electorate knows no more of a case
it did not hear than a coin (`α ≤ 1/2`), elections raise the rate. -/
theorem review_beats_election {σ α q : ℝ} (hσ : 0 < σ) (hα : α ≤ 1 / 2) (hq : 1 / 2 < q) (hq1 : q ≤ 1) :
    1 - Majority.jury q 1 < electedErr σ α (1 - Majority.jury q 1) := by
  rw [review_lowers_iff hσ]
  have := Majority.jury_ge hq.le hq1 1
  linarith

/-- **The same from G3 itself**: with a judge's competence read as an actor's chance of being good
(`Majority.competence_gt_half`), under G3 the reviewed court errs less than an electorate no better than a coin. -/
theorem review_beats_election_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) {σ α : ℝ}
    (hσ : 0 < σ) (hα : α ≤ 1 / 2) :
    1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1 <
      electedErr σ α (1 - Majority.jury (1 - C.pBad j / ∑ s ∈ C.states, C.prob s) 1) :=
  review_beats_election hσ hα (Majority.competence_gt_half hG hj) (Majority.competence_lt_one hj).le

/-- **(K7) Removal and review rather than elections, for every chooser.** A progressively funded reform that replaces
elected judges by judges insulated and held to account by review and removal is superior when its cost is below
`σ ((1 − α) − E)` times the stake, which is positive whenever the reviewed court errs less than the electorate's
favoured side is wrong. -/
theorem review_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {σ α E : ℝ} (hσ : 0 ≤ σ) (hE : E ≤ 1 - α)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = electedErr σ α E * case b ∧
      Courts.mass C R.wrong' b = E * case b)
    (hlt : R.burden < σ * ((1 - α) - E) * R.stake case) : C.Superior l' l := by
  have h1 := electedErr_sub σ α E
  have h0 := mul_nonneg hσ (by linarith : 0 ≤ (1 - α) - E)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

/-- **Where the electorate is the better judge, the reform is not superior** (the premise is needed in the contract):
if the electorate's favoured side is wrong less often than the reviewed court errs, replacing elected judges is never
superior, whoever pays, when something is at stake. -/
theorem review_not_superior_of_informed {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {σ α E : ℝ} (hσ : 0 < σ) (hinf : 1 - α < E)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = electedErr σ α E * case b ∧
      Courts.mass C R.wrong' b = E * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (election_better_of_informed hσ hinf) hs

/-! ## 4. Lay judges (003.10) -/

/-- **A lay check** (clean). A professional bench alone errs honestly at `εP` and, when captured by a repeat player
(chance `κ`), in a further share `β`. With lay members drawn by lot whose concurrence a decision needs, capture decides
only if the lay members are captured too (chance `π`), and the bench errs honestly at `εM`. The change is
`κ (1 − π) β − (εM − εP)`. -/
theorem mixed_gap (εP εM κ π β : ℝ) :
    (εP + κ * β) - (εM + κ * π * β) = κ * (1 - π) * β - (εM - εP) := by
  ring

/-- **Lay judges lower the rate exactly when the honest error they add is below the capture they remove** (clean). -/
theorem lay_lowers_iff {εP εM κ π β : ℝ} : εM + κ * π * β < εP + κ * β ↔ εM - εP < κ * (1 - π) * β := by
  have := mixed_gap εP εM κ π β
  constructor <;> intro h <;> linarith

/-- **Where lay members add more honest error than they remove capture, they raise the rate** (clean): typically on
questions of law, or where professionals are hard to capture. The premise of `lay_superior` is needed. -/
theorem lay_raises_of {εP εM κ π β : ℝ} (h : κ * (1 - π) * β < εM - εP) : εP + κ * β < εM + κ * π * β := by
  have := mixed_gap εP εM κ π β
  linarith

/-- **Each class of question to the better bench** (clean): placing each class `i` (weight `w i`) with whichever bench
errs less on it is never worse than giving every class to the professionals, or every class to the mixed bench. -/
theorem placement_best {ι : Type*} (S : Finset ι) (EP EM w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EP i ∧
      ∑ i ∈ S, w i * min (EP i) (EM i) ≤ ∑ i ∈ S, w i * EM i :=
  ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi)⟩

/-- **Lay members drawn by lot are hard to capture together** (clean, G3): if each is bad independently with chance
`0 < ρ < 1/2`, a lay panel of three has a bad majority with chance `3ρ² − 2ρ³ < ρ`. -/
theorem lay_panel_capture {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) : 1 - Majority.jury (1 - ρ) 1 < ρ :=
  lot_panel_beats_body h0 h1 le_rfl

/-- **Lay judges, for every chooser.** A progressively funded reform seating lay members drawn by lot beside
professionals, for a class of cases where `εM − εP < κ (1 − π) β`, is superior when its cost is below
`κ (1 − π) β − (εM − εP)` times the stake. -/
theorem lay_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {εP εM κ π β : ℝ} (hgap : εM - εP ≤ κ * (1 - π) * β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (εP + κ * β) * case b ∧
      Courts.mass C R.wrong' b = (εM + κ * π * β) * case b)
    (hlt : R.burden < (κ * (1 - π) * β - (εM - εP)) * R.stake case) : C.Superior l' l := by
  have h1 := mixed_gap εP εM κ π β
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

/-! ## 5. AI judges and correlated error (003.11; Ladha) -/

/-- **A bench with correlated members.** With chance `ρ` the `2m + 1` members vote as one (copies of one model, or
models trained alike, meet a case in their common blind spot), each right with chance `q`; otherwise they vote
independently (`Majority.jury q m`). The chance the bench is right. -/
noncomputable def corrRight (ρ q : ℝ) (m : ℕ) : ℝ := ρ * q + (1 - ρ) * Majority.jury q m

/-- **Copies decide as one** (clean): a bench whose members always vote alike is exactly one judge. Benches and panels
count copies of one model as one judge (K11(4), K16). -/
theorem corrRight_one (q : ℝ) (m : ℕ) : corrRight 1 q m = Majority.jury q 0 := by
  simp [corrRight, Majority.jury_zero]

/-- With independent members the bench is Condorcet's. -/
theorem corrRight_zero (q : ℝ) (m : ℕ) : corrRight 0 q m = Majority.jury q m := by
  simp [corrRight]

/-- **Ladha's discount** (clean): the bench's gain over one judge is `(1 − ρ)` times an independent bench's. -/
theorem corrRight_sub (ρ q : ℝ) (m : ℕ) : corrRight ρ q m - q = (1 - ρ) * (Majority.jury q m - q) := by
  unfold corrRight
  ring

/-- **Diversity strictly helps** (clean): for competent judges (`1/2 < q < 1`) and a bench of three or more, the bench
is right strictly less often the more its members' errors are correlated. -/
theorem corrRight_strictAnti {q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    StrictAnti fun ρ => corrRight ρ q m := by
  intro ρ ρ' hρ
  have hj : q < Majority.jury q m := by
    have := Majority.jury_strictMono hq hq1 (show 0 < m by omega)
    rwa [Majority.jury_zero] at this
  show ρ' * q + (1 - ρ') * Majority.jury q m < ρ * q + (1 - ρ) * Majority.jury q m
  nlinarith

/-- **A bench of different judges beats a bench of copies** (clean): any correlation below one leaves the bench
strictly better than the single judge that copies amount to. -/
theorem diverse_beats_copies {q ρ : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) (hρ : ρ < 1) :
    corrRight 1 q m < corrRight ρ q m :=
  corrRight_strictAnti hq hq1 hm hρ

/-- **A copy reviewing a copy catches nothing** (clean): for errors the reviewing copy shares (catch chance `r = 0`),
review never lowers the rate, whatever its false-reversal chance `e' ≥ 0` (`Courts.appeal_lowers_iff`). -/
theorem copy_review_useless {e e' : ℝ} (he1 : e ≤ 1) (he' : 0 ≤ e') :
    ¬ Courts.errAfter e 0 e' 1 < Courts.errAfter e 0 e' 0 := by
  rw [Courts.appeal_lowers_iff]
  have := mul_nonneg (sub_nonneg.2 he1) he'
  intro h
  linarith

/-- **Review by a correlated reviewer** (clean): a reviewer that shares the reviewed judge's blind spot with chance `ρ`
catches an error with chance `(1 − ρ) r`; the first layer's value is `e (1 − ρ) r − (1 − e) e'`, falling with `ρ`. -/
theorem corr_review_value (e r e' ρ : ℝ) :
    Courts.drop (Courts.errAfter e ((1 - ρ) * r) e') 0 = e * (1 - ρ) * r - (1 - e) * e' := by
  rw [Courts.drop_errAfter_zero]
  ring

/-- **A bar on AI judges is not justified where an AI judge is the better judge** (every chooser). If a feasible law
admitting an AI judge, progressively funded, takes the rate from `E` to `E' ≤ E` at a cost below `(E − E')` times the
stake (its rate counting its independence from the other judges and its insulation), the law barring it is not
justified. The verdict turns on rates and cost only: the judge's kind does not enter (C-8; `Evidence.report_kind_blind`
for reports). -/
theorem ai_bar_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hlt : R.burden < (E - E') * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  Courts.Reform.not_justified_of_rates R hp hc h hE hlt hf

/-- **An AI judge without a disclosed error rate has no determinate weight** (`Evidence.uncalibrated_any_posterior`):
for every posterior strictly between 0 and 1 there are error rates under which its finding "guilty" yields exactly
that posterior. Its error rate is disclosed, or it does not decide. -/
theorem undisclosed_any_weight {PG PI π : ℝ} (hG : 0 < PG) (hI : 0 < PI) (h0 : 0 < π) (h1 : π < 1) :
    ∃ α β, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ Evidence.reportPost PG PI α β = π :=
  Evidence.uncalibrated_any_posterior hG hI h0 h1

/-! ## 6. Publicity and reasons (003.12) -/

/-- **A public hearing** (clean). A bad judge (chance `p`) rules wrongly; the ruling is noticed, and corrected by
review or reopening, with chance `d` in a closed hearing and `d' ≥ d` in a public one. The rate of uncorrected wrong
rulings falls by `p (d' − d)`. -/
theorem publicity_gap (p d d' : ℝ) : p * (1 - d) - p * (1 - d') = p * (d' - d) := by
  ring

/-- **Publicity deters** (premise I). A selfish bad judge for whom a wrong ruling yields malice `μ` but, if noticed
(chance `d`), costs its office (`V`), does not rule wrongly when `μ < d V`; publicity raises `d`. -/
theorem publicity_deters {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {wrong merits : C.Action} {b₀ μ d V : ℝ} (hw : C.payoffIf l s j wrong = b₀ + μ - d * V)
    (hm : C.payoffIf l s j merits = b₀) (hμ : μ < d * V) : C.act l s j ≠ wrong :=
  Contract.act_ne_of_lt (a := wrong) (a' := merits) hj hs (by rw [hw, hm]; linarith)

/-- **Public hearings, for every chooser.** A progressively funded reform making hearings public is superior when its
cost is below `p (d' − d)` times the stake. The exceptions are those of the privacy bar (Const. Art. 45(5)), case by
case: where a party's loss from publicity exceeds this gain. -/
theorem publicity_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p d d' : ℝ} (hp0 : 0 ≤ p) (hd : d ≤ d')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - d) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - d') * case b)
    (hlt : R.burden < p * (d' - d) * R.stake case) : C.Superior l' l := by
  have h0 := mul_nonneg hp0 (sub_nonneg.2 hd)
  have h1 := publicity_gap p d d'
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

/-- **Reasons** (clean): a reasoned judgment lets the reviewer catch an error with chance `r' ≥ r`; one layer of review
then lowers the rate by `e (r' − r)` more (`Courts.errAfter`). -/
theorem reasons_gap (e r r' e' : ℝ) :
    Courts.errAfter e r e' 1 - Courts.errAfter e r' e' 1 = e * (r' - r) := by
  simp only [Courts.errAfter]
  ring

/-- **Reasoned judgments, for every chooser.** A progressively funded reform requiring reasons is superior when its
cost is below `e (r' − r)` times the stake. -/
theorem reasons_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' e' : ℝ} (he : 0 ≤ e) (hr : r ≤ r')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 1 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r' e' 1 * case b)
    (hlt : R.burden < e * (r' - r) * R.stake case) : C.Superior l' l := by
  have h0 := mul_nonneg he (sub_nonneg.2 hr)
  have h1 := reasons_gap e r r' e'
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

/-- **Publication** (clean): an actor who knows a rule (chance `k`) keeps it; one who does not breaks it with chance
`v`. Publishing judgments raises `k` to `k'`; unknowing breaches fall by `(k' − k) v`. -/
theorem publication_gap (v k k' : ℝ) : (1 - k) * v - (1 - k') * v = (k' - k) * v := by
  ring

/-! ## 7. Precedent and overruling (003.13) -/

/-- **Like cases decided apart** (clean): two like cases decided independently, each wrongly with chance `e`, come out
differently with chance `2 e (1 − e)`. -/
theorem inconsistency_eq (e : ℝ) : e * (1 - e) + (1 - e) * e = 2 * e * (1 - e) := by
  ring

/-- For every rate strictly between 0 and 1, like cases decided independently are sometimes treated unlike. -/
theorem inconsistency_pos {e : ℝ} (h0 : 0 < e) (h1 : e < 1) : 0 < 2 * e * (1 - e) := by
  have := mul_pos h0 (by linarith : 0 < 1 - e)
  linarith

/-- **Precedent keeps the rate** (clean): under precedent the second like case is decided as the first, so it is wrong
exactly when the first is (chance `e`), the same rate as independent decision; the cases never come apart. -/
theorem precedent_same_rate (e : ℝ) : e * 1 + (1 - e) * 0 = e ∧ e * 0 + (1 - e) * 0 = 0 := by
  constructor <;> ring

/-- **Precedent, for every chooser.** Precedent changes no party's chance of a wrong decision (`precedent_same_rate`)
and treats like cases alike; where it also saves any cost (prediction, settlement, the court's work), so that no being
is worse off in any state and some being better off in some, it is superior (`Contract.superior_of_paretoBetter`). -/
theorem precedent_superior {l l' : C.Law} (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) : C.Superior l' l :=
  Contract.superior_of_paretoBetter ⟨hle, hlt⟩

/-- **The gain from overruling** (clean). A precedent is wrong with chance `π` (the court's posterior); overruling it
makes each of `N` future cases wrong with chance `1 − π` instead, each wrong decision costing `L`, at a reliance cost
`R`. The gain is `(2π − 1) N L − R`. -/
theorem overrule_gain (π N L R : ℝ) : N * L * π - (N * L * (1 - π) + R) = (2 * π - 1) * N * L - R := by
  ring

/-- **Overruling needs doubt** (clean): if overruling gains (`R < (2π − 1) N L` with `N L ≥ 0`, `R ≥ 0`), the
precedent is more likely wrong than right. The bare belief that a precedent may be wrong is never enough. -/
theorem overrule_needs_doubt {π N L R : ℝ} (hNL : 0 ≤ N * L) (hR : 0 ≤ R) (h : R < (2 * π - 1) * N * L) :
    1 / 2 < π := by
  by_contra hπ
  push Not at hπ
  have : (2 * π - 1) * (N * L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hNL
  nlinarith

/-- **Prospective overruling** (clean): applying the new rule only from the next case on saves the reliance cost `R`
and gives up one case's gain; it beats immediate overruling exactly when `R > (2π − 1) L`. -/
theorem prospective_better_iff (π N L R : ℝ) :
    (2 * π - 1) * N * L - R < (2 * π - 1) * (N - 1) * L ↔ (2 * π - 1) * L < R := by
  constructor <;> intro h <;> nlinarith

/-- **Overruling, for every chooser.** With reliance compensated from general revenue (the transition result of
002.73), a progressively funded overruling of a precedent wrong with chance `π ≥ 1/2` takes each future case's rate
from `π` to `1 − π`, and is superior when its cost is below `(2π − 1)` times the stake. -/
theorem overrule_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {π : ℝ} (hπ : 1 / 2 ≤ π)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = π * case b ∧ Courts.mass C R.wrong' b = (1 - π) * case b)
    (hlt : R.burden < (2 * π - 1) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by ring))

/-- **Vertical precedent: the final outcome** (clean). A lower court deviates from a higher court's precedent; on
appeal the higher court restores its rule with chance `a`. The final rate is `a Eprec + (1 − a) Edev`: with `a = 1`,
exactly the precedent's, so deviating changes nothing but adds the appeal's cost. -/
theorem deviation_final (Eprec Edev : ℝ) : 1 * Eprec + (1 - 1) * Edev = Eprec := by
  ring

/-- **When deviating pays** (clean): deviation lowers the expected cost exactly when `(1 − a)(Eprec − Edev) L` exceeds
the appeal's cost `cA`; a lower court that expects to be reversed (`a = 1`) gains nothing by deviating. -/
theorem deviation_pays_iff (a Eprec Edev L cA : ℝ) :
    (a * Eprec + (1 - a) * Edev) * L + cA < Eprec * L ↔ cA < (1 - a) * (Eprec - Edev) * L := by
  constructor <;> intro h <;> nlinarith

/-! ## 8. Specialized courts (003.14) -/

/-- **A specialized court** (clean). A general court errs honestly at `eG` and is captured with chance `κG`; a
specialized court errs honestly at `eS` but, facing the same repeat players, is captured with chance `κS`; general
review on questions of law catches a captured ruling with chance `r`. A capture costs a share `β`. -/
theorem special_gap (eG eS κG κS β r : ℝ) :
    (eG + κG * β) - (eS + κS * β * (1 - r)) = (eG - eS) - (κS * (1 - r) - κG) * β := by
  ring

/-- **Specialization pays exactly when its honest-error saving exceeds the added capture** (clean). -/
theorem special_lowers_iff {eG eS κG κS β r : ℝ} :
    eS + κS * β * (1 - r) < eG + κG * β ↔ (κS * (1 - r) - κG) * β < eG - eS := by
  have := special_gap eG eS κG κS β r
  constructor <;> intro h <;> linarith

/-- **General review on law widens the field of specialization** (clean): a higher catch rate never raises the
specialized court's rate. -/
theorem review_widens {eS κS β r r' : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κS) (hr : r ≤ r') :
    eS + κS * β * (1 - r') ≤ eS + κS * β * (1 - r) := by
  have := mul_nonneg hκ hβ
  nlinarith

/-- **Specialized courts, for every chooser.** A progressively funded reform giving a class of cases to a specialized
court under general review on law is superior when its cost is below
`(eG − eS) − (κS (1 − r) − κG) β` times the stake. -/
theorem special_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eG eS κG κS β r : ℝ} (hgap : (κS * (1 - r) - κG) * β ≤ eG - eS)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eG + κG * β) * case b ∧
      Courts.mass C R.wrong' b = (eS + κS * β * (1 - r)) * case b)
    (hlt : R.burden < ((eG - eS) - (κS * (1 - r) - κG) * β) * R.stake case) : C.Superior l' l := by
  have h1 := special_gap eG eS κG κS β r
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (hlt.trans_eq (by rw [h1]))

/-! ## 9. Models: every premise consistent, in worlds where every axiom holds and G3 holds -/

section Models

open ThreeActors.Courts3

/-- The court model with three individuals (`ThreeActors.Courts3.CD`), the reform costing `1/8`, all three laws
feasible: G3 holds. -/
noncomputable abbrev CM : Contract (Worlds.humans 3) := CD (1 / 8) (by norm_num) Set.univ

/-- The publicly funded reform of the model (`ThreeActors.Courts3.RD`): the litigant's rate goes from `1/2` to `1/4`. -/
noncomputable abbrev RM : Courts.Reform CM 0 1 := RD (1 / 8) (by norm_num) Set.univ

/-- **Bad actors are a minority in the model** (G3). -/
theorem model_badMinority : BadMinority CM :=
  court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num))

/-- The model's reform is progressively funded. -/
theorem RM_progressive : RM.Progressive := RD_progressive (by norm_num) (by norm_num) Set.univ

/-- The model's rates, burden and stake. -/
theorem RM_facts : (∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = 1 / 2 * 1 ∧
      Courts.mass CM RM.wrong' b = 1 / 4 * 1) ∧ RM.burden = 1 / 8 ∧ RM.stake (fun _ => 1) = 1 :=
  ⟨RD_rates (by norm_num) Set.univ, RD_burden _ _, RD_stake _ _⟩

/-- Every party's weight of cases in the model is 1. -/
theorem RM_case : ∀ b ∈ RM.parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b := fun _ _ => zero_le_one

/-- Rewrite the model's rates to any pair of expressions equal to `1/2` and `1/4`. -/
theorem RM_rates {E E' : ℝ} (hE : E = 1 / 2) (hE' : E' = 1 / 4) :
    ∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = E * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = E' * (fun _ => (1 : ℝ)) b := by
  intro b hb
  rw [(RM_facts.1 b hb).1, (RM_facts.1 b hb).2, hE, hE']
  constructor <;> norm_num

/-- The model's burden is below a gain of `1/4` times its stake. -/
theorem RM_worth {g : ℝ} (hg : g = 1 / 4) : RM.burden < g * RM.stake (fun _ => 1) := by
  rw [RM_facts.2.1, RM_facts.2.2, hg]
  norm_num

/-- A term model: a judge errs at `1/2` in its first year and not at all after (learning), then at `1` from its third
year (decline). -/
noncomputable def eM : ℕ → ℝ := fun k => if k = 0 then 1 / 2 else if k = 1 then 0 else 1

/-- **Premise D is consistent** (clean): in the term model the two-year term has the lowest average rate, `1/4`; the
one-year term errs at `1/2`; every longer term is worse than the two-year term (decline from the year 2). -/
theorem term_model : termErr eM 1 = 1 / 2 ∧ termErr eM 2 = 1 / 4 ∧
    ∀ n, termErr eM 2 < termErr eM (2 + n + 1) := by
  have h1 : termErr eM 1 = 1 / 2 := by simp [termErr, eM]
  have h2 : termErr eM 2 = 1 / 4 := by simp [termErr, eM, Finset.sum_range_succ]; norm_num
  refine ⟨h1, h2, longer_term_worse (by norm_num) (fun k hk => ?_)⟩
  rw [h2]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have : eM k = 1 := by simp [eM, hk0, hk1]
  rw [this]
  norm_num

/-- **The rate hypotheses of every contract theorem of this module are consistent, together with G3.** In the court
model with three individuals (G3 holding), the publicly funded reform (rate `1/2 → 1/4`, cost `1/8`) receives the
verdict of: the term (`term_superior`, the one-year term against the two-year term of `term_model`), the pension
(`pension_superior`), concurrence (`concurrence_superior`, `p = 1/2`), the lot (`lot_superior`), removal and review
against elections (`review_superior`, `α = 1/2`, `E = 1/4`), lay judges (`lay_superior`), publicity
(`publicity_superior`), reasons (`reasons_superior`), specialized courts (`special_superior`); and the law without
the reform is not justified (`ai_bar_not_justified`, read as the bar on a better judge). -/
theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      ¬ CM.Justified 0 := by
  have hp := RM_progressive
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- term: one year against two years
    exact term_superior RM hp RM_case (RM_rates term_model.1 term_model.2.1)
      (by rw [term_model.1, term_model.2.1]; norm_num) (RM_worth (by rw [term_model.1, term_model.2.1]; norm_num))
  · -- pension: e₀ = 1/4, β = 1/3, d = T = 1
    exact pension_superior (e₀ := 1 / 4) (β := 1 / 3) (d := 1) (T := 1) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) rfl) (RM_worth (by norm_num))
  · -- concurrence: e₀ = 0, β = 1, p = 1/2
    exact concurrence_superior (e₀ := 0) (β := 1) (p := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- lot: e₀ = 0, β = 1, κ = 1/2, p = 1/8, δ = 1/8
    exact lot_superior (e₀ := 0) (β := 1) (κ := 1 / 2) (p := 1 / 8) (δ := 1 / 8) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- elections: σ = 1, α = 1/2, E = 1/4
    exact review_superior (σ := 1) (α := 1 / 2) (E := 1 / 4) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num [electedErr]) rfl) (RM_worth (by norm_num))
  · -- lay: εP = εM = 0, κ = 1/2, π = 1/2, β = 1
    exact lay_superior (εP := 0) (εM := 0) (κ := 1 / 2) (π := 1 / 2) (β := 1) RM hp RM_case (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- publicity: p = 3/4, d = 1/3, d' = 2/3
    exact publicity_superior (p := 3 / 4) (d := 1 / 3) (d' := 2 / 3) RM hp RM_case (by norm_num) (by norm_num)
      (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- reasons: e = 1/2, r = 0, r' = 1/2, e' = 0
    exact reasons_superior (e := 1 / 2) (r := 0) (r' := 1 / 2) (e' := 0) RM hp RM_case (by norm_num)
      (by norm_num) (RM_rates (by norm_num [Courts.errAfter]) (by norm_num [Courts.errAfter]))
      (RM_worth (by norm_num))
  · -- specialized: eG = 1/2, κG = 0, eS = 0, κS = 1/2, β = 1, r = 1/2
    exact special_superior (eG := 1 / 2) (eS := 0) (κG := 0) (κS := 1 / 2) (β := 1) (r := 1 / 2) RM hp RM_case
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · -- the law without the reform (e.g. one barring the better judge) is not justified
    exact ai_bar_not_justified RM hp RM_case (RM_rates rfl rfl) (by norm_num) (RM_worth (by norm_num)) trivial

/-- **Overruling's hypotheses are consistent** (clean): a precedent wrong with chance `π = 3/4` gains `(2π − 1) = 1/2`
per unit of stake on overruling, above a cost of `1/8`, and `π ≥ 1/2`. (The court model's rates, `1/2 → 1/4`, are not of
the form `π → 1 − π`, so overruling is not instantiated in `consistent`.) -/
theorem overrule_model : (1 : ℝ) / 8 < (2 * (3 / 4) - 1) * 1 ∧ (1 : ℝ) / 2 ≤ 3 / 4 := by
  norm_num

/-- **Premise C is consistent** with a lineage of two copies: in every contract built on `Lineages.M` (G holding,
every axiom), with each being its own controller, beings under common control are bad together. -/
theorem controlTogether_model (L : Type) (σ : L → Fin 4 → Lineages.M.B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (free : L → Lineages.M.B → Prop) :
    Corporations.ControlTogether (Lineages.M.con L σ hσ free)
      ⟨fun h => Sum.elim id (fun e => e.elim) h, fun e => e.elim⟩ := by
  rintro s b b' (h | h)
  · exact (Lineages.M.lineageControl L σ hσ free).together s b b' h
  · simp only [Sum.elim_inl, id] at h
    rw [h]

open Classical in
/-- **In that model, two appointing copies concur as one**: their joint capture has the chance of one copy's
(`same_control_concur`), which is 1 (every being is bad in exactly one of the four states of weight 1). -/
theorem copies_concur_model (L : Type) (σ : L → Fin 4 → Lineages.M.B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (free : L → Lineages.M.B → Prop) :
    ∑ s ∈ (Lineages.M.con L σ hσ free).states, (Lineages.M.con L σ hσ free).prob s *
      (if (Lineages.M.con L σ hσ free).bad s 3 ∧ (Lineages.M.con L σ hσ free).bad s 4 then 1 else 0) = 1 := by
  rw [same_control_concur (a := 3) (b := 4) (controlTogether_model L σ hσ free) (Or.inl rfl)]
  exact Lineages.M.pBad_one L σ hσ free 3

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias stake_nonneg := Courts.Reform.stake_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_rates := Courts.Reform.superior_of_rates
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias not_justified_of_rates := Courts.Reform.not_justified_of_rates
@[deprecated (since := "2026-12-11")] alias ControlTogether := Corporations.ControlTogether
@[deprecated (since := "2026-12-11")] alias ControlTogether.lineageControl :=
  Corporations.ControlTogether.lineageControl
@[deprecated (since := "2026-12-11")] alias lot_panel_err := Majority.lot_panel_err

end Lex.Adjudication
