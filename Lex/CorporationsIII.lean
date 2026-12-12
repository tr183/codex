/-
Lex.CorporationsIII: directors' duty of care and the business judgment rule; voting, proxy contests and derivative
suits; controlling shareholders, freeze-outs and executive pay; competition among polities' corporate laws. `Alloc`, `gated`
(Lex.Securities), `Sorting` (Lex.CorporationsII) and `Waste` (Lex.Insolvency) are the core's `Contract.*`,
`Securities.InsiderTrades` is `Contract.RegressiveTransfer`, and this module's `disinterested_adopts_iff` moved to `Corporations.disinterested_adopts_iff`; it also imports the core
module `Lex.Courts` (`reviewGain_eq_errAfter`). Articles 004.85, 004.86, 004.87
and 004.88.

Imports `Lex.CorporationsII` (`Sorting`, `Menu`, `Stripping`), which brings in
`Lex.Securities` (`Alloc`, `gated`, `InsiderTrades`, the fair-exit rule, NOT re-derived
here), `Lex.Insolvency` (`Waste`, the model builders `mk3u`, `mkT`), `Lex.Corporations` (core: `divert`,
`divert_deterred_iff`, `owner_ranks_by_residual`, `Agency`) and `Lex.Lineages`; and `Lex.Litigation` (`nuisance_pays_iff`, `approval_bound`, `agency_gap`).
Cited and restated where needed, not imported: `Lex.Obligations` (fiduciary duty), `Lex.Administration` (the
value of review, `errAfter_one`), `Lex.ConflictOfLaws` (`LossyShift`, `third_party_choice_rejected`),
`Lex.Elections`.

Premises: the veil (`Contract.Justified`, the one normative axiom); W2; G and G3 (every model has three actors and
one bad actor per state); I (I1, I2); the core's one transfers premise (`Contract.Transfers`), read here as prices,
pay, side payments and buy-outs among owners, managers, controllers and creditors. Every result holds for every
chooser (every increasing concave `φ`: Rawls and Harsanyi at once) unless it says otherwise.

**Derived.**
* (a) **Duty of care; the business judgment rule** (004.85). A manager who holds a share `α > 0` of the residual (pay
  in equity, or reputation tied to value) and answers for honest losses with an expected liability `κ` per unit of
  expected loss gains `α E − κ Lx` from a decision of expected value `E` and expected loss `Lx` (`mgrGain`). It takes
  exactly the decisions of positive value iff `κ = 0` (`care_aligned_iff`): any liability for honest losses makes it
  reject some decision the diversified owners want (`liability_overcautious`); with none it is aligned
  (`bjr_aligned`): Easterbrook and Fischel's argument. A court reviewing outcomes errs against honest decisions that
  turned out badly (hindsight); review helps exactly when the errors it catches outweigh the right decisions it
  reverses (`reviewGain_pos_iff`, Lex.Administration's formula): review of the PROCESS (was the decision informed at
  all; is there an oversight system) reverses no right decision (`process_review_gain`), review of the OUTCOME can
  only harm where hindsight errors dominate (`hindsight_review_harms`). A conflicted manager (private gain `b > 0`)
  approves losses (`conflicted_approves_loss`), and is aligned iff `b = 0` (`conflict_aligned_iff`): deference is for
  disinterested decisions only. Insurance of loyalty liability undoes its deterrence (`insured_diversion_iff`,
  `fully_insured_undeterred`). In the contract: liability for honest losses (`outcomeLiability_not_justified`) and
  deference to conflicted decisions (`deferConflicted_not_justified`) are both rejected (every chooser, given
  transfers; the utilitarian without them, `outcomeLiability_not_superior`).
* (b) **Voting, proxy contests, derivative suits** (004.86). Holders whose only stake is their share of the residual
  are unanimous, so ANY quota among disinterested holders adopts exactly the changes that raise value
  (`Corporations.disinterested_adopts_iff`): the majority of the disinterested (the "majority of the minority") is a sorting test.
  A holder with votes but no economic stake follows its outside interest (`empty_voter_supports`), a hedged holder
  gains from the entity's loss (`hedged_gains_from_loss`): votes follow the economic stake. A contest costs its
  sponsor `c` and returns it only its share `θ` of the gain (`contest_run_iff`), so valuable contests are not run
  (`contest_underprovided`); reimbursing a successful sponsor's costs, where the disinterested holders decide, makes a
  sponsor run exactly the contests that raise value (`reimbursed_run_iff`). A derivative suit is the same public good
  (`holder_sues_iff`, `derivative_underprovided`); a fee covering the cost on success restores it
  (`fee_restores_suit`); a board whose members are defendants drops the entity's claim (I1, `selfish_board_drops`);
  suits without merit extract settlements where defence costs exceed filing costs (`Litigation.nuisance_pays_iff`).
  In the contract: deferring always to the board (`boardAlways_not_justified`) and letting any holder sue unscreened
  (`anyHolder_not_justified`) are both rejected against the demand rule (the board decides unless a majority of it is
  interested; then the court screens the claim).
* (c) **Controllers, freeze-outs, pay** (004.87). A controller with cash-flow stake `c` gains from diverting iff
  `c < 1 − λ` (`controller_diverts_iff`); the sanction deters iff `1 − λ − c ≤ q (1 + f)`
  (`controller_deterred_iff`), and a lower cash-flow stake (dual class, pyramids) needs more enforcement
  (`wedge_needs_more`). A freeze-out at no less than the minority's value before it goes ahead only when it adds value
  (`fairPrice_only_efficient`) and lets every such freeze-out go ahead (`fairPrice_allows_efficient`); at a lower
  price a value-destroying freeze-out pays the controller (`unfair_price_waste`). Informed disinterested holders
  approve exactly the fair prices (`minority_freezeout_iff`); a court's valuation that errs either admits an unfair
  price or blocks an efficient freeze-out (`court_under_values`, `court_over_values`). Pay: effort is induced iff
  `k ≤ (p₁ − p₀) B` (`bonus_ic_iff`), the cheapest bonus is `k / (p₁ − p₀)` (`min_bonus`), a cap below it induces
  none (`cap_blocks_effort`), disinterested owners approve a bonus iff `p₁ B ≤ (p₁ − p₀) Y` (`owners_approve_iff`).
  In the contract: an unfair freeze-out (`unfairFreezeout_not_justified`) and a ban on freeze-outs
  (`freezeoutBan_not_justified`) are both rejected; a cap on pay is rejected where it blocks valuable incentives
  (`payCap_not_justified`); pay approved by the owners is superior to pay set by managers where the vote costs less
  than the diversion through pay (`sayOnPay_superior`, Lex.Corporations' premise M).
* (d) **Charter competition** (004.88). Insiders' choice of the law of incorporation is a term they price: a law
  that forbids it (the real-seat rule) is rejected where the menu harms no one (`realSeat_not_justified`, premise MN
  of CorporationsII); a choice that moves a loss onto outsiders no better off than the insiders (tort victims,
  involuntary creditors) is rejected (`outsiderShift_not_justified`): the internal affairs rule governs internal
  affairs only, with floors for outsiders. A manager deciding the reincorporation alone picks a law that lowers value
  wherever its private gain exceeds its share of the loss (`manager_picks_bottom`); disinterested owners pick only
  value-raising laws (`Corporations.disinterested_adopts_iff`): reincorporation by a vote of the owners
  (`managerReincorporation_not_justified`). Polities then compete for the owners' choice.

**Premises introduced**, each consistent (section 6) and needed where shown:
* the readings of `Alloc` and `Sorting` (decisions, contests, suits, freeze-outs, reincorporations as items): the
  clean theorems of each section establish which law lets which items through; consistent with G3 and transfers in
  `CorporationsII.Models.sorting_lets_through`, `sorting_stops`; the error is needed
  (`Securities.Models.alloc_needed`), transfers are needed for the every-chooser form
  (`Insolvency.Models.transfers_needed`);
* TU `Tunneling` (an unfair freeze-out or diversion by a controller as a regressive transfer from the minority):
  consistent (`Models.tunnel_consistent`, G3), the zero-sum clause needed (`Models.tunnel_needed`: with a net gain
  the choosers split);
* MN (CorporationsII's `Menu`) read for the choice of law: `CorporationsII.Models.menu_consistent`, `menu_needed`;
* M (Corporations' `Agency`) read for pay: `Corporations.Models.agency_consistent`;
* the clean hypotheses (`0 < α`, `0 ≤ κ`, `0 < θ < 1`, `p₀ < p₁`): each "iff" theorem shows the hypothesis it turns on
  is needed (`care_aligned_iff`, `conflict_aligned_iff`, `reviewGain_pos_iff`, `reimbursed_run_iff`).

**Not derivable, and the rank suggested** (all below the veil; no rule above the veil is added).
1. Without transfers, every Alloc/Sorting verdict holds for the utilitarian only (`outcomeLiability_not_superior`,
   `CorporationsII.Sorting.not_superior`).
2. Where a freeze-out at an unfair price also creates value (the controller gains more than the minority loses), the
   choosers split (`Models.tunnel_needed`); DEFAULT: the fair price (the minority's value before), by the fair-exit rule.
3. The line between gross negligence (a process failure a court can verify) and ordinary negligence; the vote quota
   among disinterested holders (any quota below one works, `Corporations.disinterested_adopts_iff`); the fee scale; who counts as
   interested (the Zuckerberg-type test); the reimbursement cap: DEFAULTs within the derived rules.
4. Relative performance pay (Holmström's informativeness principle) is not formalized; DEFAULT: pay may be tied to
   any measure the owners approve.

**Choices made**: no liability for honest decisions
without a conflict, bad faith or a failure of process (gross negligence), the burden on the claimant; loyalty
liability not waivable and not insurable, care liability waivable in the articles; the demand rule with excusal when
a majority of the board is interested; fees from the benefit on success; freeze-outs at any stake, at no less than
the minority's value before, conclusive if approved by an informed majority of the disinterested holders, otherwise
reviewed by a court with appraisal; no caps on pay, a binding vote of the owners on the pay policy; free choice of the
law of incorporation for internal affairs, reincorporation by a vote of the owners, outsiders protected by the law
that would apply without the choice. Departures from existing law: AktG § 93 (burden of proof on directors) and
C. com. L225-251 (liability for simple fault) are not followed; nor AktG § 327a's 95 % threshold; nor the real-seat
rule and the action ut singuli without demand.
-/

import Lex.CorporationsII
import Lex.Litigation
import Lex.Courts

open Finset Filter

namespace Lex.CorporationsIII

open Contract (Waste Alloc gated Sorting)
open CorporationsII (Menu)

/-! ## 1. (004.85) The duty of care and the business judgment rule

A manager decides on projects for the entity. A project has expected value `E` to the entity (its owners, the other
claims being fixed: `Corporations.owner_control_efficient`) and an expected loss `Lx ≥ 0` (the probability-weighted
loss in the states in which it goes badly). The manager holds a share `α > 0` of the residual (equity pay, a
reputation tied to the entity's value). A rule of liability for honest decisions makes it pay, in expectation, `κ`
per unit of expected loss: `κ = ρ λ`, with `ρ` the chance that a court reviewing with hindsight calls an honest loss
negligent and `λ` the liability per unit. The owners are diversified (Corporations (a), `diversified_sure`): they
want every project of positive value. -/

section CareClean

/-- **The manager's gain from going ahead** with a project of expected value `E` and expected loss `Lx`: its share
`α` of the value, less its expected liability `κ Lx`. -/
def mgrGain (α κ E Lx : ℝ) : ℝ := α * E - κ * Lx

/-- **The business judgment rule aligns the manager (Easterbrook and Fischel).** With no liability for honest losses
(`κ = 0`) and a positive share of the residual, the manager gains from a project exactly when it has positive value. -/
theorem bjr_aligned {α : ℝ} (hα : 0 < α) (E Lx : ℝ) : 0 < mgrGain α 0 E Lx ↔ 0 < E := by
  unfold mgrGain
  rw [zero_mul, sub_zero]
  constructor
  · intro h
    by_contra hE
    rw [not_lt] at hE
    nlinarith
  · intro h
    positivity

/-- **Liability for honest losses makes the manager too cautious.** With any liability `κ > 0` and a project that can
lose (`Lx > 0`), some project of positive value costs the manager more than it gains it: the manager rejects it,
against the diversified owners' interest. -/
theorem liability_overcautious {α κ Lx : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hL : 0 < Lx) :
    ∃ E, 0 < E ∧ mgrGain α κ E Lx < 0 := by
  refine ⟨κ * Lx / (2 * α), by positivity, ?_⟩
  have h : α * (κ * Lx / (2 * α)) = κ * Lx / 2 := by
    field_simp
  unfold mgrGain
  rw [h]
  nlinarith [mul_pos hκ hL]

/-- **Only the absence of liability for honest losses aligns the manager on every project.** For a manager with a
positive share of the residual, the decisions it takes are exactly those of positive value, for every project, iff
the liability for honest losses is nil. -/
theorem care_aligned_iff {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (∀ E Lx, 0 ≤ Lx → (0 < mgrGain α κ E Lx ↔ 0 < E)) ↔ κ = 0 := by
  constructor
  · intro h
    by_contra hne
    have hκp : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := liability_overcautious hα hκp one_pos
    exact absurd ((h E 1 zero_le_one).2 hE) (not_lt.2 hg.le)
  · rintro rfl E Lx _
    exact bjr_aligned hα E Lx

/-- **The value of review** (Lex.Administration's `errAfter_one`, restated): of the decisions reviewed, a share `e`
was wrong when made; review corrects a share `r` of those and reverses a share `e'` of the right ones. Its value is
the errors caught less the right decisions reversed. -/
def reviewGain (e r e' : ℝ) : ℝ := e * r - (1 - e) * e'

/-- **The value of review is the fall in the error rate after one layer** (one statement of the value of
review with Lex.Administration's `errAfter_one` and Lex.Courts' appeal ladder): `reviewGain e r e'` is the first-instance
rate `e` less the rate `Courts.errAfter e r e' 1` after one independent review. -/
theorem reviewGain_eq_errAfter (e r e' : ℝ) : reviewGain e r e' = e - Courts.errAfter e r e' 1 := by
  simp only [reviewGain, Courts.errAfter]
  ring

/-- **Review helps exactly when the errors it catches outweigh the right decisions it reverses.** -/
theorem reviewGain_pos_iff {e r e' : ℝ} : 0 < reviewGain e r e' ↔ (1 - e) * e' < e * r := sub_pos

/-- **Review of the process never hurts.** A court that asks only whether the decision was informed at all, or
whether an oversight system existed (facts it can verify without hindsight), reverses no right decision
(`e' = 0`), so its review is worth at least nothing (gross negligence; Caremark's oversight duty). -/
theorem process_review_gain {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) : 0 ≤ reviewGain e r 0 := by
  unfold reviewGain
  rw [mul_zero, sub_zero]
  exact mul_nonneg he hr

/-- **Review of the outcome harms where hindsight errors dominate.** Honest decisions that turned out badly look
negligent after the fact; where the right decisions reversed (`(1 − e) e'`) outnumber the errors caught (`e r`),
outcome review lowers the quality of decisions. -/
theorem hindsight_review_harms {e r e' : ℝ} (h : e * r < (1 - e) * e') : reviewGain e r e' < 0 := by
  unfold reviewGain
  linarith

/-- **The gain of a conflicted manager** from a transaction of value `E` to the entity: its share `α E` plus a
private benefit `b` (it is the counterparty, or a party's agent). -/
def conflictGain (α b E : ℝ) : ℝ := α * E + b

/-- **A conflicted manager approves losses.** With a private benefit `b > 0`, some transaction that lowers the
entity's value pays the manager. -/
theorem conflicted_approves_loss {α b : ℝ} (hα : 0 < α) (hb : 0 < b) : ∃ E, E < 0 ∧ 0 < conflictGain α b E := by
  have hpos : 0 < b / (2 * α) := by positivity
  refine ⟨-(b / (2 * α)), by linarith, ?_⟩
  have h : α * (-(b / (2 * α))) = -(b / 2) := by
    field_simp
  unfold conflictGain
  rw [h]
  linarith

/-- **Deference fits only the disinterested.** A manager with a positive share of the residual takes exactly the
transactions of positive value, for every transaction, iff its private benefit is nil. -/
theorem conflict_aligned_iff {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    (∀ E, 0 < conflictGain α b E ↔ 0 < E) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hne
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := conflicted_approves_loss hα hbp
    exact absurd ((h E).1 hg) (not_lt.2 hE.le)
  · rintro rfl E
    unfold conflictGain
    rw [add_zero]
    constructor
    · intro h
      by_contra hE
      rw [not_lt] at hE
      nlinarith
    · intro h
      positivity

/-- **Insurance of loyalty liability.** If insurance or indemnification pays a share `ι` of the sanction for
diversion, the manager is deterred iff `g ≤ q (1 − ι) (1 + f)` (`Corporations.divert_deterred_iff` with the chance of
paying cut to `q (1 − ι)`). -/
theorem insured_diversion_iff {g q f ι D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - ι)) f d ≤ Corporations.divert g (q * (1 - ι)) f 0) ↔
      g ≤ q * (1 - ι) * (1 + f) :=
  Corporations.divert_deterred_iff hD

/-- **Fully insured loyalty liability deters nothing.** With the whole sanction insured (`ι = 1`) and a positive gain,
the manager is not deterred: diversion must be uninsurable. -/
theorem fully_insured_undeterred {g q f D : ℝ} (hg : 0 < g) (hD : 0 < D) :
    ¬ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - 1)) f d ≤ Corporations.divert g (q * (1 - 1)) f 0 := by
  rw [insured_diversion_iff hD]
  simp only [sub_self, mul_zero, zero_mul]
  linarith

end CareClean

section CareVeil

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

/-- **Liability for honest losses is rejected (every chooser, given transfers).** The items are the entity's
decisions; `v s i` is the value of decision `i`. Under the business judgment rule the manager takes a decision exactly
when it has positive value (`bjr_aligned`): that law allocates efficiently. Under liability for honest losses the
manager rejects some decision of positive value (`liability_overcautious`); where that happens somewhere and nothing
else changes for beings outside the group, the liability law is not justified. -/
theorem outcomeLiability_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_justified hX hE hout ⟨s, i, hi, Or.inr ⟨h1, h2⟩⟩ hT hf

/-- **Without transfers the utilitarian still rejects liability for honest losses (utilitarian only)**, with equal
chances in the group: it is never superior to the business judgment rule. -/
theorem outcomeLiability_not_superior (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hgo : ∀ s, ∀ i ∈ I, go s i → 0 < v s i) (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_superior_of hX hE hout (fun s i hi h1 h2 => absurd (hgo s i hi h1) h2)
    (fun s i _ h _ => h.le) ⟨s, i, hi, Or.inr ⟨h2, h1, h2⟩⟩ hch

/-- **Deference to a conflicted decision is rejected (every chooser, given transfers).** Where conflicted managers'
decisions get the same deference as disinterested ones, some transaction of negative value goes ahead
(`conflicted_approves_loss`); the law that reviews conflicted transactions for fairness, and defers otherwise,
allocates efficiently. -/
theorem deferConflicted_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Alloc.not_justified hX hE hout ⟨s, i, hi, Or.inl ⟨h1, h2⟩⟩ hT hf

end CareVeil

/-! ## 2. (004.86) Voting, proxy contests and derivative suits

**Voting.** A holder whose only stake in a proposal is its share `θ > 0` of the change `Δ` in the residual ranks
proposals by `Δ` (`Corporations.owner_ranks_by_residual`). So among such holders every quota rule adopts the same
proposals: those that raise value. A holder with outside interests (the counterparty, a hedge, a stake in the other
side of a merger) may not. -/

section VotingClean

/-! `disinterested_adopts_iff` (disinterested holders adopt exactly the value-raising proposals, under any quota)
moved to the core: `Corporations.disinterested_adopts_iff`. -/

/-- **A holder with votes but no economic stake follows its outside interest** ("empty voting"): with `θ = 0` and an
outside gain `o > 0` from the proposal, it gains from the proposal whatever its effect on value. -/
theorem empty_voter_supports {θ o Δ : ℝ} (hθ : θ = 0) (ho : 0 < o) : 0 < θ * Δ + o := by
  rw [hθ, zero_mul, zero_add]
  exact ho

/-- **A hedged holder gains from the entity's loss.** With a negative economic stake (`θ < 0`: it holds more short
than long), a proposal that lowers value (`Δ < 0`) gains it something. -/
theorem hedged_gains_from_loss {θ Δ : ℝ} (hθ : θ < 0) (hΔ : Δ < 0) : 0 < θ * Δ :=
  mul_pos_of_neg_of_neg hθ hΔ

/-- **A proxy contest pays its sponsor** (share `θ` of the gain `Δ`, cost `c`) exactly when `c < θ Δ`. -/
theorem contest_run_iff {θ Δ c : ℝ} : 0 < θ * Δ - c ↔ c < θ * Δ := sub_pos

/-- **Contests are under-provided.** A sponsor with a share `θ ∈ (0, 1)` does not run a contest whose gain `Δ = c / θ`
exceeds its cost: the other holders free-ride. -/
theorem contest_underprovided {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ Δ, c < Δ ∧ θ * Δ - c ≤ 0 := by
  refine ⟨c / θ, ?_, ?_⟩
  · rw [lt_div_iff₀ hθ0]
    nlinarith
  · rw [mul_div_cancel₀ c hθ0.ne', sub_self]

open Classical in
/-- **The sponsor's payoff when the entity reimburses a successful contest**: a contest succeeds exactly when the
disinterested holders adopt it, that is, when `Δ > 0` (`Corporations.disinterested_adopts_iff`); then the sponsor's costs are
reimbursed and it keeps `θ Δ`; a failed contest costs it `c`. -/
noncomputable def reimbursedPay (θ Δ c : ℝ) : ℝ := if 0 < Δ then θ * Δ else -c

/-- **Reimbursing successful contests aligns sponsors.** With `θ > 0` and `c > 0`, a sponsor gains from a contest
exactly when it raises value: valuable contests are run and the others are not. -/
theorem reimbursed_run_iff {θ Δ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) : 0 < reimbursedPay θ Δ c ↔ 0 < Δ := by
  unfold reimbursedPay
  by_cases h : 0 < Δ
  · simp only [h, ite_true, iff_true]
    exact mul_pos hθ h
  · simp only [h, ite_false, iff_false, not_lt]
    linarith

/-- **A holder brings a derivative suit** (share `θ` of the expected recovery `q R` to the entity, cost `c`) exactly
when `c < θ q R`. -/
theorem holder_sues_iff {θ q R c : ℝ} : 0 < θ * (q * R) - c ↔ c < θ * (q * R) := sub_pos

/-- **Derivative suits are under-provided**: as proxy contests, a suit whose expected recovery `q R` exceeds its cost
is not brought by a holder with a share below one. -/
theorem derivative_underprovided {θ c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ qR, c < qR ∧ θ * qR - c ≤ 0 :=
  contest_underprovided hθ0 hθ1 hc

/-- **A fee covering the cost on success restores the suit.** If the court awards the successful plaintiff a fee `F`
with `q F = c` (its expected cost), the plaintiff gains from suing exactly when the expected recovery is positive. -/
theorem fee_restores_suit {θ q R c F : ℝ} (hθ : 0 < θ) (hF : q * F = c) :
    0 < θ * (q * R) + q * F - c ↔ 0 < q * R := by
  rw [hF, add_sub_cancel_right]
  constructor
  · intro h
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro h
    positivity

end VotingClean

section VotingVeil

variable {W : World} {C : Contract W}

/-- **I1 at work: a board whose members are defendants drops the entity's claim.** If pursuing the claim pays a
self-interested director `x − L` (its liability `L > 0` net of its share of the recovery) and dropping it pays `x`,
it does not pursue it, whatever the claim is worth to the entity. -/
theorem selfish_board_drops {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {sue drop : C.Action} {x L : ℝ} (hsue : C.payoffIf l s b sue = x - L) (hdrop : C.payoffIf l s b drop = x)
    (hL : 0 < L) : C.act l s b ≠ sue :=
  Contract.act_ne_of_lt hb hs (a := sue) (a' := drop) (by rw [hsue, hdrop]; linarith)

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go ok : C.State → ι → Prop}

/-- **Deferring always to the board is rejected (every chooser, given transfers).** The items are the entity's
claims; `v s i` is the value of pursuing claim `i` (deterrence and recovery, less the costs), and `ok s i` is the
demand rule's verdict (the board decides if a majority of it is disinterested, the court screens otherwise), which
sorts. Where a board of defendants drops a claim of positive value that the demand rule pursues
(`selfish_board_drops`), the law of unconditional deference is not justified. -/
theorem boardAlways_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

/-- **Letting any holder sue unscreened is rejected (every chooser, given transfers).** Where a holder brings a
claim the demand rule would stop and whose value is negative (a suit without merit that extracts a settlement,
`Litigation.nuisance_pays_iff`, or one that costs the entity more than it returns), the law without the demand rule
is not justified. -/
theorem anyHolder_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inl h⟩ hT hf

end VotingVeil

/-! ## 3. (004.87) Controlling shareholders, freeze-outs and executive pay

**Controllers.** A controller with cash-flow stake `c` who diverts `d` from the entity keeps `(1 − λ) d` (`λ` the
share wasted) and bears `c d` of the entity's loss. Fair exit and board neutrality on a transfer of control are the fair-exit rule
(`Securities.fx_iff`, `Securities.defence_not_justified`) and are not re-derived; this section covers the existing
controller: its diversion, its freeze-out of the minority, and pay. -/

section ControlClean

/-- **What a controller gains from diverting `d`**: what it keeps, less its share of the entity's loss. -/
def controllerGain (c lam d : ℝ) : ℝ := (1 - lam) * d - c * d

/-- **A controller gains from diverting iff its cash-flow stake is below what it keeps per unit.** -/
theorem controller_diverts_iff {c lam : ℝ} : (∃ d, 0 < d ∧ 0 < controllerGain c lam d) ↔ c < 1 - lam := by
  unfold controllerGain
  constructor
  · rintro ⟨d, hd, h⟩
    by_contra h'
    rw [not_lt] at h'
    nlinarith
  · intro h
    exact ⟨1, one_pos, by linarith⟩

/-- **The sanction deters a controller iff it covers the net gain per unit** (`Corporations.divert_deterred_iff`
with `g = 1 − λ − c`). -/
theorem controller_deterred_iff {c lam q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert (1 - lam - c) q f d ≤ Corporations.divert (1 - lam - c) q f 0) ↔
      1 - lam - c ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

/-- **A wedge between control and cash flow needs more enforcement** (dual-class shares, pyramids; Bebchuk,
Kraakman and Triantis). Enforcement that deters a controller with cash-flow stake `c` deters one with any larger
stake, not one with a smaller. -/
theorem wedge_needs_more {c c' lam q f : ℝ} (hc : c ≤ c') (h : 1 - lam - c ≤ q * (1 + f)) :
    1 - lam - c' ≤ q * (1 + f) := by
  linarith

/-- **A freeze-out at no less than the minority's value goes ahead only when it adds value.** The controller holds
`θ` of an entity worth `V`; after buying out the minority at the total price `P` the entity is worth `V'` to it. If
`P ≥ (1 − θ) V` and the freeze-out pays the controller (`θ V < V' − P`), then `V < V'`. -/
theorem fairPrice_only_efficient {θ V V' P : ℝ} (hP : (1 - θ) * V ≤ P) (h : θ * V < V' - P) : V < V' := by
  linarith

/-- **At the minority's value, every freeze-out that adds value pays the controller.** -/
theorem fairPrice_allows_efficient {θ V V' : ℝ} (h : V < V') : θ * V < V' - (1 - θ) * V := by
  linarith

/-- **Below the minority's value, a freeze-out that destroys value pays the controller.** For any price below
`(1 − θ) V` there is a value `V' < V` after the freeze-out at which the controller still gains: the minority pays for
it. -/
theorem unfair_price_waste {θ V P : ℝ} (hP : P < (1 - θ) * V) : ∃ V', V' < V ∧ θ * V < V' - P :=
  ⟨(θ * V + P + V) / 2, by linarith, by linarith⟩

/-- **Informed disinterested holders approve exactly the fair prices.** Each minority holder with a fraction `σ i > 0`
of the minority gains `σ i (P − m)` from a freeze-out at price `P`, `m = (1 − θ) V` being the minority's value; under
any quota `q ∈ [0, 1)` of their votes, the freeze-out is approved iff `P > m` (`Corporations.disinterested_adopts_iff`). -/
theorem minority_freezeout_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x σ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hσ : ∀ i ∈ J, 0 < σ i) {q P m : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < σ i * (P - m)), x i ↔ m < P := by
  rw [Corporations.disinterested_adopts_iff hJ hx hσ hq0 hq1, sub_pos]

/-- **A court that values the minority too low admits an unfair price.** If the court accepts any price at least its
valuation `(1 − θ) V + ε` with `ε < 0`, it accepts a price below the minority's value. -/
theorem court_under_values {θ V ε : ℝ} (hε : ε < 0) :
    ∃ P, (1 - θ) * V + ε ≤ P ∧ P < (1 - θ) * V :=
  ⟨(1 - θ) * V + ε, le_rfl, by linarith⟩

/-- **A court that values the minority too high blocks efficient freeze-outs.** With `ε > 0`, a freeze-out that adds
less than `ε` does not pay the controller at the lowest price the court accepts. -/
theorem court_over_values {θ V V' ε : ℝ} (h2 : V' - V < ε) : ¬ θ * V < V' - ((1 - θ) * V + ε) := by
  intro h
  linarith

/-- **Effort is induced exactly when the bonus covers its cost.** Effort costing `k` raises the chance of success from
`p₀` to `p₁`; a bonus `B` on success makes effort pay iff `k ≤ (p₁ − p₀) B` (Holmström's incentive constraint). -/
theorem bonus_ic_iff {p0 p1 B k : ℝ} : p0 * B ≤ p1 * B - k ↔ k ≤ (p1 - p0) * B := by
  constructor <;> intro h <;> nlinarith

/-- **The cheapest bonus that induces effort is `k / (p₁ − p₀)`**: it induces effort, and every bonus that does is at
least it. -/
theorem min_bonus {p0 p1 k : ℝ} (hp : p0 < p1) :
    k ≤ (p1 - p0) * (k / (p1 - p0)) ∧ ∀ B, k ≤ (p1 - p0) * B → k / (p1 - p0) ≤ B := by
  have hd : 0 < p1 - p0 := sub_pos.2 hp
  refine ⟨by rw [mul_div_cancel₀ k hd.ne'], fun B hB => ?_⟩
  rw [div_le_iff₀ hd]
  linarith

/-- **A cap below the cheapest bonus induces no effort.** -/
theorem cap_blocks_effort {p0 p1 k cap : ℝ} (hp : p0 < p1) (hcap : cap < k / (p1 - p0)) : (p1 - p0) * cap < k := by
  have hd : 0 < p1 - p0 := sub_pos.2 hp
  rw [lt_div_iff₀ hd] at hcap
  linarith

/-- **Disinterested owners approve a bonus iff it leaves them at least what they get without effort**: with output `Y`
on success, `p₀ Y ≤ p₁ (Y − B)` iff `p₁ B ≤ (p₁ − p₀) Y`. Pay set above that bound by a board under the manager's
influence (Bebchuk and Fried) is a diversion. -/
theorem owners_approve_iff {p0 p1 Y B : ℝ} : p0 * Y ≤ p1 * (Y - B) ↔ p1 * B ≤ (p1 - p0) * Y := by
  constructor <;> intro h <;> nlinarith

end ControlClean

section ControlVeil

variable {W : World} {C : Contract W}

/-- **Premise TU: an unfair freeze-out, or a controller's diversion, as a regressive transfer** (the core shape
`Contract.RegressiveTransfer`, Lex.Securities' `InsiderTrades`, as CorporationsII's `Stripping`). Moving from the fair-price law `lB` to the law that lets
the controller set the price `lA` changes only the beings of `G` (controller and minority), takes only from positions
at or below `m` (minority holders who are no better off than the controller) and gives only to positions at or above
it, gains at most what it takes (`unfair_price_waste`: it can take more), and someone loses somewhere. -/
abbrev Tunneling (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop :=
  Contract.RegressiveTransfer C G lA lB m

/-- **The fair price is superior to an unfair freeze-out (every chooser; the cautious chooser strictly).** -/
theorem Tunneling.superior {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m) :
    C.Superior lB lA :=
  Contract.RegressiveTransfer.superior h

/-- **An unfair freeze-out is not justified** where the fair-price law is feasible (every chooser, no transfers
needed). -/
theorem unfairFreezeout_not_justified {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  Contract.RegressiveTransfer.not_justified h hB

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

/-- **A ban on freeze-outs is rejected (every chooser, given transfers).** The items are freeze-outs; `ok s i` is the
fair-price test (approved by the informed disinterested holders, or found fair by a court), which sorts
(`fairPrice_only_efficient`, `fairPrice_allows_efficient`). Where some freeze-out passes and adds value, the ban is
not justified. -/
theorem freezeoutBan_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  hS.none_not_justified hX hE hout herr hT hf

/-- **A cap on pay is rejected where it blocks valuable incentives (every chooser, given transfers).** The items are
incentive contracts; `v s i` is the value of the effort the contract induces less its cost, and `ok s i` is the
owners' approval (`owners_approve_iff`), which sorts. Where the cap stops a contract the owners approve and of
positive value (`cap_blocks_effort`), the cap is not justified. -/
theorem payCap_not_justified {go : C.State → ι → Prop} (hS : Sorting v ok) (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr h⟩ hT hf

/-- **Pay approved by the owners is superior to pay set by the managers** (every chooser weakly, the utilitarian
strictly), under Lex.Corporations' premise M: pay set by managers lets them divert `D` through it, wasting the share
`λ` in camouflage (Bebchuk and Fried); disclosure with a binding owners' vote costs `κ`; with `κ < λ D` the law with
the vote is superior (`Corporations.Agency.superior`). -/
theorem sayOnPay_superior {O : Finset W.Being} {M : W.Being} {lN lG : C.Law} {base : W.Being → ℝ}
    {u0 V lam D κ sN sG : ℝ} (hA : Corporations.Agency C O M lN lG base u0 V lam D κ sN sG) (hκ : κ < lam * D)
    (hO : O.Nonempty) (hst : Nonempty C.State) : C.Superior lG lN :=
  hA.superior hκ hO hst

end ControlVeil

/-! ## 4. (004.88) Competition among polities' corporate laws

Which polity's law governs an entity's internal affairs (the law of incorporation, chosen by the founders, against
the real seat), and whether polities' competition for incorporations improves the law (Cary 1974; Winter 1977;
Romano 1985; Bebchuk 1992). The choice is a term the insiders price (premise MN); a choice that moves a loss onto
outsiders is not (premise TU read for outsiders); who decides a reincorporation decides which way the competition
runs. -/

section CharterVeil

variable {W : World} {C : Contract W}

/-- **The real-seat rule is rejected where the choice harms no one (every chooser; the utilitarian strictly).** Under
`lM` the founders may choose the law of incorporation; under `lA` the law of the real seat applies. Where the menu
leaves no being worse off (premise MN: insiders price the choice, outsiders keep their protection) and some founders
do better with the chosen law, the real-seat rule is not justified. -/
theorem realSeat_not_justified {lA lB lM : C.Law} (h : Menu C lA lB lM)
    (hlt : ∃ s b, C.welfare lA s b < C.welfare lM s b) (hf : lM ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified_left hlt hf

/-- **A choice of law that moves a loss onto outsiders is rejected (every chooser).** Where letting the charter's law
govern outsiders' claims (tort victims, involuntary creditors, beings who never read the charter) is a regressive
transfer from them to the insiders, gaining at most what it takes, the law that keeps outsiders under the law that
would apply without the choice is superior: the internal affairs rule reaches internal affairs only
(Lex.ConflictOfLaws, `third_party_choice_rejected`). -/
theorem outsiderShift_not_justified {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Tunneling C G lA lB m)
    (hB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  unfairFreezeout_not_justified h hB

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {go : C.State → ι → Prop}

/-- **Reincorporation decided by the managers alone is rejected (every chooser, given transfers).** The items are
reincorporations; `v s i` is the change in the entity's value. Managers who decide alone move to a law that lowers
value wherever their private gain exceeds their share of the loss (`manager_picks_bottom`); a vote of the
disinterested owners moves exactly when value rises (`Corporations.disinterested_adopts_iff`). Where the managers' rule lets a
value-lowering move through, it is not justified. -/
theorem managerReincorporation_not_justified (hX : Alloc C G lX I base v go)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  deferConflicted_not_justified hX hE hout herr hT hf

end CharterVeil

/-- **Managers who choose the law alone race to the bottom where it pays them** (Bebchuk 1992). A manager with a share
`θ > 0` of the value and a private gain `b > 0` from a laxer law gains from some move that lowers value
(`conflicted_approves_loss`). -/
theorem manager_picks_bottom {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) : ∃ Δ, Δ < 0 ∧ 0 < θ * Δ + b :=
  conflicted_approves_loss hθ hb

/-! ## 5. Models: the premises are consistent with every axiom, G3 included, and needed

Every model is a contract of `Lex.Insolvency`'s builder `mk3u` over `Finance.Models.world` (three individuals, three
equally likely states, one bad actor in each: G3). The Alloc and Sorting readings are consistent by
`CorporationsII.Models.sorting_lets_through` (an erring rule that lets a negative item through, rejected: conflicted
deference, unscreened suits, managers' reincorporation) and `CorporationsII.Models.sorting_stops` (an erring rule
that stops a positive item, rejected: liability for honest losses, unconditional deference to the board, a ban on
freeze-outs, a cap on pay); the menu by `CorporationsII.Models.menu_consistent` and `menu_needed`; premise M by
`Corporations.Models.agency_consistent`. -/

namespace Models

open Insolvency.Models (B mk3u mk3u_badMinority)

/-! ### Model FO: an unfair freeze-out as a regressive transfer -/

/-- Welfare in model FO. Being `0` is the controller, being `1` a minority holder, being `2` an outsider. Under the
fair-price law (`true`) they get `7`, `4` and `5` in every state. Under the law that lets the controller set the price
(`false`), in state `0` the controller freezes out the minority at a price `3` below its value, and the deal loses `1`
of value (`unfair_price_waste`): the controller gains `2`, the minority loses `3`. -/
noncomputable def wFO : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 7 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 9 else if b = 1 then 1 else 5)
      else (if b = 0 then 7 else if b = 1 then 4 else 5)

/-- **Model FO.** -/
noncomputable abbrev cFO : Contract Finance.Models.world := mk3u Bool Set.univ wFO

/-- **Premise TU is consistent, with G3; the unfair freeze-out is rejected and the fair-price law justified.** -/
theorem tunnel_consistent : Tunneling cFO Finset.univ false true 5 ∧ ¬ cFO.Justified false ∧
    cFO.Justified true ∧ BadMinority cFO := by
  have hT : Tunneling cFO Finset.univ false true 5 := by
    refine ⟨fun s b => ?_, fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, 1, ?_⟩⟩
    · show Contract.Sorted 5 (wFO false s b) (wFO true s b)
      unfold Contract.Sorted
      fin_cases s <;> fin_cases b <;> norm_num [wFO]
    · show ∑ b, (1 : ℝ) * (wFO false s b - wFO true s b) ≤ 0
      fin_cases s <;> norm_num [wFO, Fin.sum_univ_three]
    · show wFO false 0 1 < wFO true 0 1
      norm_num [wFO]
  refine ⟨hT, unfairFreezeout_not_justified hT (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hT.superior
  · exact Contract.superior_irrefl _

/-- Welfare in model FO₀: as model FO, but the freeze-out creates value (synergies): in state `0` the controller
gains `3` while the minority loses `2` at the price it is paid. -/
noncomputable def wFO0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 7 else if b = 1 then 4 else 5
  | false, s, b => if s = 0 then (if b = 0 then 10 else if b = 1 then 2 else 5)
      else (if b = 0 then 7 else if b = 1 then 4 else 5)

/-- **Model FO₀.** -/
noncomputable abbrev cFO0 : Contract Finance.Models.world := mk3u Bool Set.univ wFO0

/-- **The zero-sum clause of TU is needed: with a net gain the choosers split.** In model FO₀ the move is regressive at
`5` and G3 holds, but it adds value; then both laws are justified: the utilitarian prefers the controller's price,
the cautious chooser the fair price. The fair price is then a DEFAULT below the veil (the fair-exit rule), not a theorem. -/
theorem tunnel_needed : Contract.Regressive cFO0 false true 5 ∧ cFO0.Justified false ∧ cFO0.Justified true ∧
    BadMinority cFO0 := by
  have hW : Waste cFO0 Finset.univ true false := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, wFO0 true s b ≤ ∑ b, wFO0 false s b
      fin_cases s <;> norm_num [wFO0, Fin.sum_univ_three]
    · show ∑ b, wFO0 true 0 b < ∑ b, wFO0 false 0 b
      simp [wFO0, Fin.sum_univ_three]
      norm_num
  refine ⟨fun s b => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · show Contract.Sorted 5 (wFO0 false s b) (wFO0 true s b)
    unfold Contract.Sorted
    fin_cases s <;> fin_cases b <;> norm_num [wFO0]
  · cases l'
    · exact Contract.superior_irrefl _
    · exact hW.not_superior (w0 := 1) fun _ _ => rfl
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wFO0 true s b
        fin_cases b <;> norm_num [wFO0]
      · show wFO0 false 0 1 < 4
        norm_num [wFO0]
    · exact Contract.superior_irrefl _

/-! ### The clean results at numbers -/

/-- **Liability for honest losses at numbers.** A manager with a tenth of the residual (`α = 1/10`), facing a court
that calls one honest loss in five negligent with full liability (`κ = 1/5`), rejects a project of expected value `1`
with an expected loss `1`: it gains `1/10 − 1/5 < 0`. Under the business judgment rule it takes it. -/
theorem care_example : mgrGain (1 / 10) (1 / 5) 1 1 < 0 ∧ 0 < mgrGain (1 / 10) 0 1 1 := by
  unfold mgrGain
  constructor <;> norm_num

/-- **A freeze-out at numbers.** Controller with half of an entity worth `10`: at the price `3` (below the minority's
value `5`) a freeze-out that leaves the entity worth `9` pays it (`5 < 9 − 3`); at the fair price `5` it does not
(`¬ 5 < 9 − 5`), while one that leaves it worth `11` does (`5 < 11 − 5`). -/
theorem freezeout_example : (1 / 2 : ℝ) * 10 < 9 - 3 ∧ ¬ (1 / 2 : ℝ) * 10 < 9 - 5 ∧ (1 / 2 : ℝ) * 10 < 11 - 5 := by
  norm_num

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias disinterested_adopts_iff := Corporations.disinterested_adopts_iff

end Lex.CorporationsIII
