/-
Lex.OrgansII: clemency and pardon; legislative inquiry. Moved to the core: §0's tools to `Courts.Reform`
(`superior_of_gap`, `not_justified_of_gap`; the restated `burden_nonneg`, `stake_nonneg`, `not_superior_of_raises` are
the core's) and `together_mass` to `Courts`. Articles 002.77 and 002.78.

IMPORTS: `Lex.ThreeActors`
(the court model with three individuals under G3, `ThreeActors.Courts3.CD`/`RD`; it brings `Lex.Courts`,
whose `Courts.Reform` is the engine here, and `Lex.Criminal`), `Lex.Transitions` (the amnesty results,
`Transitions.discretion_unravels`, the bar on general amnesties). Lex.Checks, Lex.Organs, Lex.Sanctions, Lex.CriminalProcedure,
Lex.Evidence, Lex.Adjudication, Lex.NationalSecurity and Lex.Interpretation are cited, not imported: what is needed
of Adjudication (`superior_of_rates`, `stake_nonneg`) was restated in §0 and is in the core (`Courts.Reform`).

THE ENGINE. Every institutional choice below is a court reform in the sense of `Courts.Reform`: a law `l'` that takes
the parties' rate of wrong outcomes from `E` to `E'`, paid for by progressive payers (general revenue). By
`Courts.Reform.superior_rates` every chooser (every increasing concave valuation: Rawls and Harsanyi at once) weakly
prefers it, and it is superior, when its expected cost is below `(E − E')` times the stake. What this module adds is
the rate of each design of clemency and of inquiry, derived from premises G (every actor, office-holders included,
is bad with the same chance `p`, unknown ex ante), G3 (`p < 1/2`), I (self-interest: `Contract.act_ne_of_lt`), and the
premises named below.

PREMISES INTRODUCED (as hypotheses of the theorems; each shown consistent in §3 and needed where marked).
- ERROR: a share `e` of final sentences is wrong (Courts: no court is infallible); an honest clemency office corrects
  a wrong sentence it sees with chance `c`; a bad one corrects nothing and remits deserved sentences for favour in a
  share `β` of cases (capture, the M2 test of Lex.Organs).
- REOPENING (needed for the dominance result): a court reopening on new evidence (CriminalProcedure 003.16, Courts K11b)
  corrects a wrong sentence with chance `r ≥ (1 − p) c`, at least as often as an honest single pardon office would in
  expectation. Needed: without it a board under concurrence corrects less (`board_alone_gap`, `board_alone_worse`).
- INDEPENDENCE: the offices that concur are bad independently. Needed: holders bad together (common control, an
  associate, the beneficiary itself) concur as one (`Courts.together_mass`).
- FUSION (for the minority right): in a parliamentary system the majority is under common control with the executive
  it supports, so an inquiry the majority alone may open is opened in no state in which the executive is bad
  (`caught_zero`).

WHAT IS DERIVED
(1) Clemency as a second error-correction channel (002.77). A single pardon office errs at
  `rate1 = e (1 − (1 − p) c) + p β`; reopening plus a clemency board under the concurrence of two independent offices
  errs at `rate2 = e (1 − r)(1 − (1 − p)² c) + p² β`. Under REOPENING, `rate2 ≤ rate1` and the fall is at least
  `p (1 − p) β` (`rate_gap_ge`): the board removes abuse, reopening keeps correction. In the contract, every chooser
  (`clemency_superior`); the single, unreviewable pardon power is not justified where the reformed law is feasible and
  worth its cost (`single_pardon_not_justified`). REOPENING is needed (`board_alone_gap`): a board alone trades
  correction for abuse, worse iff `β < e c`.
(2) No clemency at all is NOT derived (`board_vs_none`): the board plus reopening beats reopening alone iff
  `p² β < e (1 − r)(1 − p)² c`. Under G3 and with honest correction worth anything, typically it does; it is a
  weighing, not an absolute.
(3) Self-pardon and pardons of associates. A self-interested holder for whom pardoning pays more does not refuse,
  whatever the merits (`self_pardon`; Art. 30e(2) recusal); an associate's concurrence (bad together) leaves the
  capture chance at one office's (`Courts.together_mass`): it prevents nothing.
(4) General amnesties. An expected amnesty of share `θ` with chance `q` cuts the expected sanction to
  `ρ S (1 − q θ)` (`amnesty_lowers`), un-deters every offence with gain between the two (`amnesty_undeters`), and under
  discretion with full remission removes deterrence (`discretion_full`); the tax form is
  `Transitions.discretion_unravels` (`general_amnesty_unravels`). A clemency board that remits only on error keeps the
  guilty's expected sanction at `ρ S (1 − p² β)` against `ρ S (1 − p β)` for a single office (`board_keeps_deterrence`).
(5) Publication and reasons. Abuse with gain `g`, detected with chance `d` once a decision is published with reasons,
  is deterred iff `g < d P`; publishing widens the deterred set (`published_deters`).
(6) Legislative inquiry (002.78). A bad executive volunteers nothing that pays it less (`no_voluntary_disclosure`, I):
  only compulsion finds it, and the compulsory power is superior when its cost is below `p q δ` times the stake
  (`subpoena_superior`). Each further independent opener adds `p · pᵏ (1 − p) δ` (`opener_gap`); under FUSION the
  majority catches nothing (`caught_zero`) and a minority right to open an inquiry adds `p (1 − p) δ`
  (`minority_right_superior`, every chooser). The threshold is a DEFAULT.
(7) Limits by the rights of the questioned. Compelled answers usable against the witness raise its expected sanction
  above silence (`compelled_use_raises`); use immunity sets `ρ' = ρ`, leaving the witness where silence would.
  The weighing for silence itself is `Evidence.Verdicts.silence_superior` (cited).
(8) Contempt only through a court. Enforcement by the inquiring legislature alone is captured with chance `p`, with a
  court's concurrence `p²` (`contempt_gap`, `court_contempt_superior`); the legislature judging its own demand is the
  same holder and prevents nothing (`Courts.together_mass`).

NOT DERIVABLE, AND THE SUGGESTED RANK (no rule above the veil is added)
1. Whether any clemency channel beyond reopening exists: a weighing (`board_vs_none`). DEFAULT: a board.
2. The minority threshold for opening an inquiry, and the size of the clemency board: weighings. DEFAULT: one quarter
   of the members; a board of three under concurrence with the head of state's signature as a check of form only.

CHOICES MADE: OR1 no single-office pardon power; reopening plus a
clemency board under concurrence; OR2 no self-pardon, no pardon of the holder's associates or agents (recusal); OR3
general amnesties barred (extending the bar on general tax amnesties), clemency only case by case on stated grounds of error or hardship;
OR4 every clemency decision published with reasons and reviewable for abuse (not on the merits); OR5 inquiry with
compulsory power, a minority right to open (DEFAULT one quarter), use immunity for compelled answers, privileges
kept; OR6 contempt of the legislature only by a court.
-/
import Lex.ThreeActors
import Lex.Transitions

open Finset

namespace Lex.OrgansII

variable {W : World} {C : Contract W}

/-! ## 0. Tools: reforms in rates. They are in the core:
`Courts.Reform.superior_of_gap` and `Courts.Reform.not_justified_of_gap` (moved from here), `Courts.Reform.burden_nonneg`,
`Courts.Reform.stake_nonneg`, `Courts.Reform.not_superior_of_raises` (the same statements as this module's
restatements), and `Courts.together_mass` (moved from here; premise C, `Corporations.ControlTogether`, gives its
hypothesis for holders under one controller). -/

/-! ## 1. Clemency and pardon (002.77) -/

section Clemency

/-- The rate of wrong outcomes under a **single pardon office**: a wrong sentence (share `e`) stays uncorrected unless
the office is honest (chance `1 − p`) and corrects it (`c`); a bad office remits deserved sentences in a share `β`. -/
def rate1 (e p c β : ℝ) : ℝ := e * (1 - (1 - p) * c) + p * β

/-- The rate under **reopening plus a clemency board under concurrence**: a wrong sentence stays uncorrected only if
the reopening court misses it (`1 − r`) and the board does (it corrects only when both independent offices are honest,
`(1 − p)²`); abuse needs both offices bad (`p²`). -/
def rate2 (e r p c β : ℝ) : ℝ := e * ((1 - r) * (1 - (1 - p) ^ 2 * c)) + p ^ 2 * β

/-- The rate with **no clemency at all**, reopening only. -/
def rate0 (e r : ℝ) : ℝ := e * (1 - r)

/-- **Correction is kept (clean).** If the reopening court corrects at least as often as an honest single office would
in expectation (`(1 − p) c ≤ r`), a wrong sentence is left uncorrected by reopening plus the board no more often than by
the single office. -/
theorem uncorr_two_le {p c r : ℝ} (hc0 : 0 ≤ c) (hr : (1 - p) * c ≤ r)
    (hr1 : r ≤ 1) : (1 - r) * (1 - (1 - p) ^ 2 * c) ≤ 1 - (1 - p) * c := by
  have hq : 0 ≤ (1 - p) ^ 2 * c := mul_nonneg (sq_nonneg _) hc0
  have h1 : (1 - r) * (1 - (1 - p) ^ 2 * c) ≤ 1 - r := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hq]
  linarith

/-- **The dominance of reopening plus a board (clean).** Under REOPENING, the rate under reopening plus a board under
concurrence is below the single office's by at least `p (1 − p) β`: the abuse the second office's concurrence stops. -/
theorem rate_gap_ge {e r p c β : ℝ} (he : 0 ≤ e) (hc0 : 0 ≤ c)
    (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1) : p * (1 - p) * β ≤ rate1 e p c β - rate2 e r p c β := by
  have hu := uncorr_two_le hc0 hr hr1
  unfold rate1 rate2
  nlinarith [mul_nonneg he (sub_nonneg.2 hu)]

/-- **REOPENING is needed (clean).** Without a reopening court (`r = 0`), a board under concurrence differs from the
single office by `p (1 − p)(e c − β)`: it stops abuse but corrects fewer wrong sentences. -/
theorem board_alone_gap (e p c β : ℝ) : rate2 e 0 p c β - rate1 e p c β = p * (1 - p) * (e * c - β) := by
  unfold rate2 rate1; ring

/-- **A board alone is worse where abuse is rarer than correction (clean).** With `0 < p < 1` and `β < e c`, the
board without reopening errs more than the single office: the premise REOPENING cannot be dropped. -/
theorem board_alone_worse {e p c β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : β < e * c) :
    rate1 e p c β < rate2 e 0 p c β := by
  have := board_alone_gap e p c β
  have : 0 < p * (1 - p) * (e * c - β) := mul_pos (mul_pos hp0 (by linarith)) (by linarith)
  linarith

/-- **No clemency at all is a weighing, not an absolute (clean).** Reopening alone errs more than reopening plus the
board by `e (1 − r)(1 − p)² c − p² β`: the board pays iff the wrong sentences it corrects outweigh its abuse. -/
theorem board_vs_none (e r p c β : ℝ) :
    rate0 e r - rate2 e r p c β = e * (1 - r) * (1 - p) ^ 2 * c - p ^ 2 * β := by
  unfold rate0 rate2; ring

/-- **Reopening plus a board under concurrence, for every chooser.** A progressively funded reform replacing a single
pardon office by reopening and a board under the concurrence of two independent offices is superior when its cost is
below `p (1 − p) β` times the stake, under ERROR and REOPENING. -/
theorem clemency_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r p c β : ℝ} (he : 0 ≤ e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c)
    (hβ : 0 ≤ β) (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ)
    (rate_gap_ge he hc0 hr hr1) hlt

/-- **The single, unreviewable pardon power is not justified** (every chooser) wherever reopening plus a board is
feasible and worth its cost. -/
theorem single_pardon_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r p c β : ℝ} (he : 0 ≤ e) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hβ : 0 ≤ β) (hr : (1 - p) * c ≤ r) (hr1 : r ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (clemency_superior R hp hc he hp0 hp1 hc0 hβ hr hr1 h hlt)

/-- **A board without reopening is not superior where it corrects less than it prevents** (whoever pays): when
`β < e c`, replacing the single office by a board alone raises the rate. -/
theorem board_alone_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ}
    {e p c β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : β < e * c)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rate1 e p c β * case b ∧
      Courts.mass C R.wrong' b = rate2 e 0 p c β * case b)
    (hs : 0 < R.stake case) : ¬ C.Superior l' l :=
  Courts.Reform.not_superior_of_raises R h (board_alone_worse hp0 hp1 hβ) hs

/-- **Self-pardon fails recusal (I).** A self-interested holder for whom pardoning (itself, an associate, an agent)
pays more than refusing does not refuse, whatever the merits: its decision follows its interest, not the case. Hence
Art. 30e(2): no being decides on a check of its own acts. -/
theorem self_pardon {l : C.Law} {s : C.State} {h : W.Being} (hh : W.actor h) (hs : C.selfish s h)
    {refuse pardon : C.Action} (hlt : C.payoffIf l s h refuse < C.payoffIf l s h pardon) :
    C.act l s h ≠ refuse :=
  Contract.act_ne_of_lt hh hs hlt

/-- The guilty's expected sanction `ρ S` when an amnesty remitting a share `θ` is expected with chance `q`. -/
def expSanction (q θ ρ S : ℝ) : ℝ := ρ * S * (1 - q * θ)

/-- **An expected amnesty lowers the expected sanction (clean).** -/
theorem amnesty_lowers {q θ ρ S : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hρS : 0 < ρ * S) :
    expSanction q θ ρ S < ρ * S := by
  unfold expSanction
  nlinarith [mul_pos hρS (mul_pos hq hθ)]

/-- **It un-deters (clean).** An offence with gain `g` between the expected sanction under the amnesty and the
sanction without it is committed under the amnesty and deterred without it. -/
theorem amnesty_undeters {q θ ρ S g : ℝ} (h1 : expSanction q θ ρ S < g) (h2 : g < ρ * S) :
    expSanction q θ ρ S < g ∧ g < ρ * S := ⟨h1, h2⟩

/-- **Discretion with full remission removes deterrence (clean).** An amnesty granted whenever it pays ex post is
expected for sure (`q = 1`); with full remission (`θ = 1`) the expected sanction is zero. -/
theorem discretion_full (ρ S : ℝ) : expSanction 1 1 ρ S = 0 := by
  unfold expSanction; ring

/-- **The tax form** (`Transitions.discretion_unravels`, Kydland and Prescott): without a bar, with any concession,
evading costs less than complying. The bar on general amnesties extends to criminal sanctions. -/
theorem general_amnesty_unravels {θ ρ t f : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    Transitions.evadeCost 1 θ ρ t f < t :=
  Transitions.discretion_unravels hθ ht

/-- **A board that remits only on error keeps deterrence (clean).** A guilty offender escapes its sentence only through
abuse: with chance `p² β` under a board under concurrence, `p β` under a single office. -/
theorem board_keeps_deterrence {p β ρ S : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β) (hρS : 0 ≤ ρ * S) :
    expSanction 1 (p * β) ρ S ≤ expSanction 1 (p ^ 2 * β) ρ S := by
  unfold expSanction
  have : p ^ 2 * β ≤ p * β := by nlinarith [mul_nonneg (mul_nonneg hp0 (sub_nonneg.2 hp1)) hβ]
  nlinarith [mul_nonneg hρS (sub_nonneg.2 this)]

/-- **Publication with reasons deters abuse (clean).** Abuse with gain `g` is deterred when `g < d P`, `d` the chance
of detection and `P` the sanction; publishing every decision with reasons raises `d` to `d'` and keeps every
deterred abuse deterred. -/
theorem published_deters {g d d' P : ℝ} (hP : 0 ≤ P) (hd : d ≤ d') (h : g < d * P) : g < d' * P :=
  lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hd hP)

end Clemency

/-! ## 2. Legislative inquiry (002.78) -/

section Inquiry

/-- **A bad executive volunteers nothing (I).** A self-interested office-holder for whom disclosing pays less than
withholding does not disclose: oversight by request finds nothing a bad holder hides. -/
theorem no_voluntary_disclosure {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {disclose withhold : C.Action} (hlt : C.payoffIf l s x disclose < C.payoffIf l s x withhold) :
    C.act l s x ≠ disclose :=
  Contract.act_ne_of_lt hx hs hlt

/-- The abuse caught by inquiry: the executive is bad (`p`), some opener among `k` independent ones is honest
(`1 − pᵏ`), and the compulsory power finds the abuse (`δ`). -/
def caught (p δ : ℝ) (k : ℕ) : ℝ := p * (1 - p ^ k) * δ

/-- **Under FUSION the majority catches nothing (clean).** With no opener independent of the executive (`k = 0`),
inquiry catches no abuse. -/
theorem caught_zero (p δ : ℝ) : caught p δ 0 = 0 := by
  unfold caught; ring

/-- **Each further independent opener adds `p · pᵏ (1 − p) δ` (clean).** -/
theorem opener_gap (p δ : ℝ) (k : ℕ) : caught p δ (k + 1) - caught p δ k = p * p ^ k * (1 - p) * δ := by
  unfold caught; ring

/-- **The compulsory power, for every chooser.** If an inquiry is opened with chance `q` when the executive is bad,
voluntary requests find nothing (`no_voluntary_disclosure`) and compulsion finds the abuse with chance `δ`, the power
to compel documents and testimony is superior when its cost is below `p q δ` times the stake. -/
theorem subpoena_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p q δ : ℝ} (hp0 : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * case b ∧
      Courts.mass C R.wrong' b = (p - p * q * δ) * case b)
    (hlt : R.burden < p * q * δ * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 hq) hδ) (by linarith) hlt

/-- **A minority right to open an inquiry, for every chooser.** Adding an opener independent of the executive (the
opposition minority) to `k` existing ones lowers the rate of unchecked abuse by `p · pᵏ (1 − p) δ`; under FUSION
(`k = 0`) by `p (1 − p) δ`. The right is superior when its cost (frivolous inquiries included) is below that times
the stake. -/
theorem minority_right_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p δ : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : 0 ≤ δ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (p - caught p δ k) * case b ∧
      Courts.mass C R.wrong' b = (p - caught p δ (k + 1)) * case b)
    (hlt : R.burden < p * p ^ k * (1 - p) * δ * R.stake case) : C.Superior l' l := by
  have hg := opener_gap p δ k
  exact Courts.Reform.superior_of_gap R hp hc h
    (mul_nonneg (mul_nonneg (mul_nonneg hp0 (pow_nonneg hp0 k)) (by linarith)) hδ) (by linarith) hlt

/-- **Compelled answers usable against the witness raise its expected sanction (clean).** If an answer raises the
chance of conviction from `ρ` (silence) to `ρ'`, compulsion without immunity costs the witness `(ρ' − ρ) S`: the
inquiry would obtain what the prosecution could not compel (Chapter 2, K15c). -/
theorem compelled_use_raises {ρ ρ' S : ℝ} (hS : 0 < S) (h : ρ < ρ') : ρ * S < ρ' * S :=
  mul_lt_mul_of_pos_right h hS

/-- **Contempt through a court (clean).** Enforcement by the inquiring legislature alone wrongs the questioned when it
is bad (`p`, wrong in a share `β`); with a court's concurrence only when both are (`p²`). The fall is `p (1 − p) β`. -/
theorem contempt_gap (e₀ p β : ℝ) : (e₀ + p * β) - (e₀ + p ^ 2 * β) = p * (1 - p) * β := by ring

/-- **Contempt only through a court, for every chooser.** A progressively funded reform requiring a court's
concurrence for every sanction for contempt of the legislature is superior when its cost is below `p (1 − p) β`
times the stake. -/
theorem court_contempt_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ p β : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + p * β) * case b ∧
      Courts.mass C R.wrong' b = (e₀ + p ^ 2 * β) * case b)
    (hlt : R.burden < p * (1 - p) * β * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg hp0 (by linarith)) hβ)
    (le_of_eq (contempt_gap e₀ p β).symm) hlt

end Inquiry

/-! ## 3. Models: every premise consistent, in a world where every axiom holds and G3 holds -/

section Models

open ThreeActors.Courts3

/-- The court model with three individuals (`ThreeActors.Courts3.CD`), the reform costing `1/8`, all three laws
feasible: G3 holds. -/
noncomputable abbrev CM : Contract (Worlds.humans 3) := CD (1 / 8) (by norm_num) Set.univ

/-- The publicly funded reform of the model: the party's rate goes from `1/2` to `1/4`. -/
noncomputable abbrev RM : Courts.Reform CM 0 1 := RD (1 / 8) (by norm_num) Set.univ

/-- **Bad actors are a minority in the model** (G3). -/
theorem model_badMinority : BadMinority CM :=
  court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num))

/-- The model's reform is progressively funded. -/
theorem RM_progressive : RM.Progressive := RD_progressive (by norm_num) (by norm_num) Set.univ

/-- Every party's weight of cases in the model is 1. -/
theorem RM_case : ∀ b ∈ RM.parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b := fun _ _ => zero_le_one

/-- Rewrite the model's rates to any pair of expressions equal to `1/2` and `1/4`. -/
theorem RM_rates {E E' : ℝ} (hE : E = 1 / 2) (hE' : E' = 1 / 4) :
    ∀ b ∈ RM.parties, Courts.mass CM RM.wrong b = E * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = E' * (fun _ => (1 : ℝ)) b := by
  intro b hb
  rw [((RD_rates (by norm_num) Set.univ) b hb).1, ((RD_rates (by norm_num) Set.univ) b hb).2, hE, hE']
  constructor <;> norm_num

/-- The model's burden is below `g` times its stake for any `g > 1/8`. -/
theorem RM_worth {g : ℝ} (hg : 1 / 8 < g) : RM.burden < g * RM.stake (fun _ => 1) := by
  rw [RD_burden, RD_stake]
  linarith

/-- **Every premise of the contract theorems is consistent, together with G3.** In the court model with three
individuals: the clemency reform (`e = 1/3`, `p = 1/2`, `c = 1`, `β = 2/3`, `r = 2/3`: REOPENING holds, rates
`1/2 → 1/4`, gap at least `1/6`) is superior and the single pardon office is not justified; the compulsory power
(`p = 1/2`, `q = 1`, `δ = 1/2`), the minority right under FUSION (`p = 1/2`, `δ = 1`, `k = 0`) and contempt through a
court (`e₀ = 0`, `p = 1/2`, `β = 1`) are superior. -/
theorem consistent :
    BadMinority CM ∧ CM.Superior 1 0 ∧ ¬ CM.Justified 0 ∧ CM.Superior 1 0 ∧ CM.Superior 1 0 ∧
      CM.Superior 1 0 := by
  have hp := RM_progressive
  have hcl : ∀ b ∈ RM.parties,
      Courts.mass CM RM.wrong b = rate1 (1 / 3) (1 / 2) 1 (2 / 3) * (fun _ => (1 : ℝ)) b ∧
      Courts.mass CM RM.wrong' b = rate2 (1 / 3) (2 / 3) (1 / 2) 1 (2 / 3) * (fun _ => (1 : ℝ)) b :=
    RM_rates (by norm_num [rate1]) (by norm_num [rate2])
  refine ⟨model_badMinority, ?_, ?_, ?_, ?_, ?_⟩
  · exact clemency_superior RM hp RM_case (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hcl (RM_worth (by norm_num))
  · exact single_pardon_not_justified RM hp RM_case (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcl (RM_worth (by norm_num)) trivial
  · exact subpoena_superior (p := 1 / 2) (q := 1) (δ := 1 / 2) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))
  · exact minority_right_superior (p := 1 / 2) (δ := 1) RM hp RM_case 0 (by norm_num) (by norm_num) (by norm_num)
      (RM_rates (by norm_num [caught]) (by norm_num [caught])) (RM_worth (by norm_num))
  · exact court_contempt_superior (e₀ := 0) (p := 1 / 2) (β := 1) RM hp RM_case (by norm_num) (by norm_num)
      (by norm_num) (RM_rates (by norm_num) (by norm_num)) (RM_worth (by norm_num))

/-- **REOPENING is needed (clean instance).** With `p = 1/2`, `c = 1`, `e = 1/2`, `β = 1/4` (abuse rarer than
correction), a board without reopening errs more than the single office: `rate1 = 3/8 < 7/16 = rate2`. -/
theorem reopening_needed : rate1 (1 / 2) (1 / 2) 1 (1 / 4) < rate2 (1 / 2) 0 (1 / 2) 1 (1 / 4) :=
  board_alone_worse (by norm_num) (by norm_num) (by norm_num)

/-- **No clemency beyond reopening can be right (clean instance): the weighing cuts both ways.** With `r = 2/3`,
`p = 1/2`, `c = 1`: if `e = 1/3` and `β = 1/18` the board pays (reopening alone errs more: `8/72` against `7/72`);
if `e = 0` (no wrong sentence) and `β = 1/18` it does not. -/
theorem none_split :
    rate2 (1 / 3) (2 / 3) (1 / 2) 1 (1 / 18) < rate0 (1 / 3) (2 / 3) ∧
      rate0 0 (2 / 3) < rate2 0 (2 / 3) (1 / 2) 1 (1 / 18) := by
  constructor <;> norm_num [rate0, rate2]

/-- **INDEPENDENCE is needed, and FUSION is consistent (clean instance).** With no independent opener inquiry catches
nothing; one independent opener catches `p (1 − p) δ = 1/4` at `p = 1/2`, `δ = 1`. -/
theorem fusion_instance : caught (1 / 2) 1 0 = 0 ∧ caught (1 / 2) 1 1 = 1 / 4 := by
  constructor <;> norm_num [caught]

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias burden_nonneg := Courts.Reform.burden_nonneg
@[deprecated (since := "2026-12-11")] alias stake_nonneg := Courts.Reform.stake_nonneg
@[deprecated (since := "2026-12-11")] alias superior_of_gap := Courts.Reform.superior_of_gap
@[deprecated (since := "2026-12-11")] alias not_justified_of_gap := Courts.Reform.not_justified_of_gap
@[deprecated (since := "2026-12-11")] alias not_superior_of_raises := Courts.Reform.not_superior_of_raises
@[deprecated (since := "2026-12-11")] alias together_mass := Courts.together_mass

end Lex.OrgansII
