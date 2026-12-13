/-
Lex.ContractsII: the rest of the law of contract. Its tools, the transfer builders and the risk-bearer lemmas moved to the core, `Lex.Worlds`,
`Lex.Lineages` and `Lex.Torts` (section 0).

Formation, mistake and disclosure, inalienability, agreed remedies, impossibility, default rules and the
foreseeability limit, modification and hold-up, gratuitous promises, sale, credit, services, payments, advertising and
manipulative design, consumer credit. Articles 004.06, 004.07, 004.12, 004.14–004.19, 004.21, 004.22, 004.75, 006.34,
006.35. Builds on `Lex.Contracts` (enforcement, remedies, consent defects, standard terms, surrender), `Lex.Freedom`
(the restated P7, competence), `Lex.Insolvency` (waste, the sure total, the cut, I1 choices, the break-even rate,
discharge), `Lex.Insurance` (a curtailment that protects others stands under the rule against hard paternalism), `Lex.Family` (pairs, transfers,
voidability for incapacity, harmless unions) and `Lex.Lineages` (premise P0: a curtailment that protects no one).

**What is derived** (every chooser unless marked; "given transfers" means under the core's one transfers premise,
`Contract.Transfers`, read as the price and terms of the contract moving value between the parties).

0. Tools. `superior_of_pair_rest`: a transfer within a pair that gains nothing, plus a strict loss to a third being, is
   rejected (every chooser weakly, the utilitarian strictly). `not_justified_of_insurable`: a law that gives a group a
   sure total at least the mean total of another law, under which some member bears risk, beats that law given
   transfers (every chooser weakly, the cautious chooser strictly): insurance through prices. `JointCost`: two laws
   that differ for a pair only by a joint cost; the cheaper is chosen given transfers (`JointCost.not_justified`,
   `JointCost.not_justified_of_mean`), by the utilitarian without (`JointCost.not_superior`). `stands_of_harm`,
   `exAnteFreedomStrict_of_harm`: a curtailment whose lift harms another being, or the holder while it cannot judge
   its own good, stands under the rule against hard paternalism. `ban_fails`, `ban_not_in_order`: a curtailment that
   protects no one (premise P0) fails the cascade's freedom step and the rule against hard paternalism, and the order of decision never admits
   it. `bearerCost`, `bearerCost_le`, `bearerCost_lt`, `by_control`: the least-cost avoider and the superior risk
   bearer (Posner and Rosenfield), the clean core of most default rules below. These tools moved to
   the core (`Contract.superior_of_pair_rest`, `Contract.not_justified_of_insurable`, `Contract.JointCost`,
   `Contract.stands_of_harm`, `Contract.exAnteFreedomStrict_of_harm`), to `Lex.Lineages` (`Lineages.ban_fails`,
   `Lineages.ban_not_in_order`) and to `Lex.Torts` (`Torts.bearerCost` and its lemmas); the names here are deprecated
   aliases. `LossyTransfer` (section 2) stays here: it is not `Contracts.ConsentDefect` (it asks a strict loss in the
   states of `when` and that such a state occurs, where `ConsentDefect` asks no gain and none), so the two are not one
   structure.
1. Formation (004.06). `mailbox_le_iff`, `mailbox_lt_iff`, `receipt_sub_mailbox`, `mailbox_far`: the mailbox rule saves
   the offeree's wait for confirmation, `2ρd`, against the risk of a lost acceptance, `qK`; beyond the delay
   `qK/(2ρ)` it is strictly cheaper, so between Earth and a colony at light-minutes it is the default. Form
   requirements: `JointCost.not_justified_of_mean` (a sure cost of form below the mean cost of disputes and hasty
   commitments it prevents) and `not_justified_of_insurable` (at equal mean). Contracts made by AIs: the enforcement
   results of `Lex.Contracts` carry no hypothesis on kind.
2. Mistake and disclosure (004.07). `infoNet`, `infoNet_efficient_iff` (Shavell's criterion: decisions to acquire
   information are efficient for every cost exactly when the private return equals the social value); `kronman` (a
   duty to disclose destroys the incentive to acquire productive information); `redistributive_waste` (without a
   duty, information of no social value is bought at any cost below the price advantage it gives);
   `seller_noDuty_inefficient` (Shavell 1994: without a duty a seller also earns a concealment rent and over-acquires;
   with the duty its private return is the social value). `KnownMistake.superior`, `.not_justified`: enforcing a contract against a
   party whose mistake the other knew is rejected where the mistaken party is not the better off (every chooser
   weakly, the cautious chooser strictly). `LossyTransfer.superior`, `.not_justified`: a mutual mistake about a basic
   assumption makes enforcement a transfer with a misallocation, rejected (every chooser weakly, the utilitarian
   strictly).
3. Inalienability (004.12). `vote_market_externality` (I1: a vote market passes measures that cost the voters more
   than they gain the buyer, whenever a majority short of unanimity suffices); `ThirdPartyHarm.superior`,
   `.not_justified`: a trade whose only effect beyond a transfer is a harm to a third being when the buyer is bad (G2)
   is void: votes (the third being is the voter outside the trade) and beings with standing (the third being is the
   being sold). Organs and plural choices: `ban_fails`, `ban_not_in_order` with P0 (the soft measures make P0 hold):
   a ban is hard paternalism, outside the paternalism rules. Copies sold into servitude: `Contracts.Surrender.not_justified`,
   `.breaks_rule`. Usury: `breakEven_lt_of_lt` (the break-even rate rises with the default chance),
   `cap_refuses_riskier` (a cap refuses the riskiest borrowers first), `CapRations.not_justified` (a cap that rations
   is beaten by free pricing for every chooser), and with P0 the cap breaks the rule against hard paternalism.
4. Agreed remedies (004.14). `penalty_signals` (Goetz and Scott: a stipulated sum above expectation separates reliable
   from unreliable promisors at some premium); `expectation_blocks_none`, `penalty_blocks` (Aghion and Bolton:
   damages up to the incumbent's lost margin block no efficient entrant, damages above it block some); liquidated
   damages at expectation give efficient breach and only they do (`Contracts.expectation_unique`).
5. Impossibility (004.15). `superiorRiskBearer`: the loss falls on the party that prevents or pools it, given
   transfers (every chooser weakly, the cautious chooser strictly); `bearerCost_le`, `bearerCost_lt`.
6. Defaults and foreseeability (004.16). `majoritarian`; `pooling_loss` and `hadley_le_of_free` (Bebchuk and Shavell:
   pooled care costs at least the average of the efficient costs, so the foreseeability limit, which makes high-loss
   buyers disclose, is cheaper where disclosure is cheap); `unlimited_hides`, `hadley_tells` (I1, Ayres and Gertner's
   penalty default at work).
7. Modification and hold-up (004.17). `relSurplus`, `holdup_underinvests`, `duress_test_best`, `duress_test_strict`:
   enforcing modifications unless extracted by a threat of breach beats enforcing all of them (hold-up) and none of
   them (no adaptation). The extracted modification is a consent defect (`Contracts.ConsentDefect.not_justified`).
8. Gratuitous promises (004.18). `form_option` (Posner 1977: a binding form is an option that never lowers the
   promisor's best payoff), `reliance_minimal` (reliance damages are the least remedy that leaves the promisee unharmed
   by the promise). Refusing to enforce a promise in the prescribed form protects no one: `ban_fails`.
9. Sale (004.19), services (004.22), payments (004.75): `by_control` (each risk to the party that controls it: risk of
   loss passes with control of the goods; the contractor bears the work until acceptance, the client its own
   specifications; the payment provider bears forgeries and system failures, the user its gross negligence);
   `finality_cheaper_iff`; warranty disclaimers in unread terms: `Contracts.ExploitativeTerm.not_justified`; the
   consumer's cap on unauthorized payments is a cut (`Insolvency.Cut.superior`).
10. Credit and consumer credit (004.21, 006.35): no interest caps (item 3); disclosure of the true cost
   (`Contracts.terms_unravel`, `ExploitativeTerm`); cooling-off as a soft measure; lending to a being without capacity
   voidable (`Family.voidable_not_void_not_binding`); discharge after a period (`Insolvency.discharge_required`).
11. Advertising and manipulative design (006.34). `LossyTransfer.superior` read for manipulation: design that exploits
   a predictable error is a transfer that loses, rejected; restricting it curtails only the manipulator and stands
   under the rule against hard paternalism (`exAnteFreedomStrict_of_harm`); a ban on truthful advertising protects no one (`ban_fails`).

**Premises introduced**, each shown consistent (a model in which every axiom of `Lex.Axioms` and G3 hold) and, where
it has a clause that could be doubted, needed:
- `JointCost` (consistent and with transfers: `Models.hadley_model`, and for the sure cost of a form
  `Models.form_model`; transfers needed: `Models.hadley_no_transfers`).
- The sure total with risk (hypotheses of `not_justified_of_insurable`, `superiorRiskBearer`): `Models.risk_model`.
- `KnownMistake` (consistent: `Models.mistake_model`; the clause that the mistaken party is not the better off is
  needed: `Models.mistake_richer`).
- `LossyTransfer` (consistent: `Models.manipulation_model`; the loss needed: `Models.manipulation_informs`).
- `ThirdPartyHarm` (consistent: `Models.votes_model`; the harm needed: `Models.votes_no_harm`).
- `CapRations` (consistent: `Models.usury_model`).
- The harm of `stands_of_harm` (consistent: `Models.votes_model`, `Models.organs_soft_needed`); P0 with the soft
  measures (`Lineages.ProtectsNoOne`: consistent, `Models.organs_rules_override_veil`; the soft measures needed,
  `Models.organs_soft_needed`).
- Clean models (`infoNet`, `bearerCost`, `relSurplus`, the mailbox costs, Hadley's care) are stated as hypotheses on
  real numbers and functions.

**Not derivable, and the suggested rank** (no rule is added above the veil):
- Organ sales: the veil alone may justify a ban (where a competent seller's own later regret counts,
  `Models.organs_rules_override_veil`); the paternalism rule, already above the veil, removes the ban. This is a
  conflict with all three jurisdictions.
- Votes and the sale of beings are derived only under their harm premise (`Models.votes_no_harm`: without an external
  harm the veil rejects the ban). Not stated as absolute.
- A buyer's duty to disclose: efficient for merely redistributive information, inefficient for productive information
  acquired at a cost; the veil alone does not tell them apart in a code. DEFAULT: no duty for information acquired at
  a cost; disclosure (voidability) where the other party knew the mistake and acquired the knowledge at no cost.
- Without transfers the choosers split on every default rule (`Models.hadley_no_transfers`): DEFAULT the cheaper rule
  (the utilitarian's choice), as `Lex.Contracts` and `Lex.Insolvency` do.
- The mailbox rule where `2ρd < qK` (short delays, unreliable channels): the receipt rule is cheaper; DEFAULT the
  mailbox rule with the offeror free to require receipt.
- The level of the consumer's cap on unauthorized payments, the cooling-off period and the form for gratuitous
  promises: within the derived ranges, the legislature's (step 6).

**Choices made**: C1 vote sales void; C2 organ and substrate sales
by competent beings after the soft measures free, exploitation voidable; C3 no sale of beings with standing;
C4 no interest caps; C5 disclosure duties (sellers: known material facts; buyers: none for costly information;
voidability for known mistakes); C6 penalties enforced between informed parties, reduced to expectation against
entrants and in unread terms; C7 mailbox rule as default; C8 superior risk bearer for impossibility; C9 Hadley as the
default; C10 modifications enforced unless extracted; C11 gratuitous promises binding in form, reliance otherwise;
C12 sale, services and payments defaults by control; C13 manipulative design restricted on the manipulator, truthful
advertising free.
-/
import Lex.Insurance
import Lex.Family
import Lex.Lineages
import Lex.Insolvency

open Finset Filter

namespace Lex.ContractsII

open Contract (PairNoBetter prefers_of_pair superior_of_pair sum_pair_le eventually_mem_pair total mass Transfers
  Redistributable not_justified_of_superior superior_of_paretoBetter exists_bad expect_le_of_floor superior_of_expect'
  expect_eq_lot cut_lt_min superior_asymm superior_irrefl not_justified_of_better sum_pair_lt_rest superior_of_pair_rest
  not_justified_of_insurable JointCost stands_of_harm exAnteFreedomStrict_of_harm)
open Lineages (ban_fails ban_not_in_order)
open Torts (bearerCost bearerCost_le bearerCost_lt by_control)

/-! ## 0. Tools (moved)

The tools of this section are shared and moved to the core and to the modules they belong with (deprecated
aliases at the end of this file): `Contract.sum_pair_lt_rest`, `Contract.superior_of_pair_rest` (a transfer within a
pair that gains nothing, plus a strict loss to a third being), `Contract.not_justified_of_insurable` (insurance through
prices), `Contract.JointCost` with `not_justified`, `not_superior`, `not_justified_of_mean` (a default rule's joint
cost: `Contract.Waste` for a pair), `Contract.stands_of_harm` and `Contract.exAnteFreedomStrict_of_harm` (a curtailment
that harms another being when lifted stands under the rule against hard paternalism; `Contract.mandate_stands` is the case of another being),
`Lineages.ban_fails` and `Lineages.ban_not_in_order` (one home with `Lineages.ProtectsNoOne` and `Lex.Defences`'
`consent_ban_fails`), and the least-cost avoider and superior risk bearer, `Torts.bearerCost`, `Torts.bearerCost_le`,
`Torts.bearerCost_lt`, `Torts.by_control` (beside Lex.Torts' care results). -/

/-! ## 1. Formation: the mailbox rule under delay; form (004.06)

An offer is accepted by a message that takes the time `d` to arrive (light-minutes between Earth and a colony). Each
party loses `ρ` per unit of time it waits before it can rely on the contract. Under the mailbox rule the contract is
made on dispatch: the offeree relies at once, the offeror once the acceptance arrives (`d`); if the acceptance is lost
(chance `q`), the offeror is bound without knowing it, at a cost `K`. Under the receipt rule the contract is made on
receipt: the offeror relies at `d`, the offeree only when it learns of the receipt (`2d`). -/

section Formation

/-- The parties' expected loss from waiting under the mailbox rule. -/
def mailboxCost (ρ d q K : ℝ) : ℝ := ρ * d + q * K

/-- The parties' loss from waiting under the receipt rule. -/
def receiptCost (ρ d : ℝ) : ℝ := ρ * d + ρ * (2 * d)

/-- **What the mailbox rule saves**: the offeree's wait for confirmation, less the risk of a lost acceptance. -/
theorem receipt_sub_mailbox (ρ d q K : ℝ) : receiptCost ρ d - mailboxCost ρ d q K = 2 * ρ * d - q * K := by
  unfold receiptCost mailboxCost; ring

/-- **The mailbox rule costs no more exactly when the risk of a lost acceptance is at most the offeree's saved
wait** (clean). -/
theorem mailbox_le_iff {ρ d q K : ℝ} : mailboxCost ρ d q K ≤ receiptCost ρ d ↔ q * K ≤ 2 * ρ * d := by
  have h := receipt_sub_mailbox ρ d q K
  constructor <;> intro h' <;> linarith

/-- The strict form. -/
theorem mailbox_lt_iff {ρ d q K : ℝ} : mailboxCost ρ d q K < receiptCost ρ d ↔ q * K < 2 * ρ * d := by
  have h := receipt_sub_mailbox ρ d q K
  constructor <;> intro h' <;> linarith

/-- **Light delay favours the mailbox rule** (clean). For every chance and cost of a lost acceptance and every positive
value of time, beyond the delay `q K / (2 ρ)` the mailbox rule is strictly cheaper: between Earth and a colony, at
light-minutes, it is the default that minimizes the cost of reliance. -/
theorem mailbox_far {ρ q K : ℝ} (hρ : 0 < ρ) :
    ∃ d₀, ∀ d, d₀ < d → mailboxCost ρ d q K < receiptCost ρ d := by
  refine ⟨q * K / (2 * ρ), fun d hd => mailbox_lt_iff.2 ?_⟩
  rw [div_lt_iff₀ (by linarith)] at hd
  nlinarith

end Formation

/-! ## 2. Mistake and disclosure (004.07)

Information costs `k ≥ 0` to acquire. It adds `V ≥ 0` to the surplus (it is productive: it moves a good to a better
use, or reveals a defect in time) and gives its holder a private return `R`. A self-interested party acquires it
exactly when `k < R` (I1). -/

section Disclosure

/-- **What the decision to acquire information adds to the surplus** (clean): `V - k` if acquired, else nothing. -/
noncomputable def infoNet (R V k : ℝ) : ℝ := if k < R then V - k else 0

/-- **Shavell's criterion** (clean). With nonnegative returns, decisions to acquire information are efficient for
every cost exactly when the private return equals the social value. -/
theorem infoNet_efficient_iff {R V : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V) :
    (∀ k, 0 ≤ k → infoNet R V k = infoNet V V k) ↔ R = V := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e := h R hR
      unfold infoNet at e
      rw [ite_eq_right (lt_irrefl R), ite_eq_left hlt] at e
      linarith
    · have e := h ((V + R) / 2) (by linarith)
      unfold infoNet at e
      rw [ite_eq_left (by linarith : (V + R) / 2 < R), ite_eq_right (not_lt.2 (by linarith))] at e
      linarith
  · rintro rfl _ _
    rfl

/-- **Kronman (1978): a duty to disclose destroys the incentive to acquire productive information** (clean). Under a
duty the acquirer's private return is nil; information worth more than it costs (`0 < k < V`) is not acquired, and the
surplus `V - k` is lost. Casually acquired information (`k = 0`) involves no decision, so a duty to disclose it costs
nothing in incentives. -/
theorem kronman {V k : ℝ} (hk : 0 < k) (hkV : k < V) : infoNet 0 V k < infoNet V V k := by
  unfold infoNet
  rw [ite_eq_right (not_lt.2 hk.le), ite_eq_left hkV]
  linarith

/-- **Without a duty, merely redistributive information is over-acquired** (clean; Hirshleifer 1971). Information of
no social value that gives its holder a price advantage `T` is bought at any cost below `T`: a pure waste. -/
theorem redistributive_waste {T k : ℝ} (hk : 0 < k) (hkT : k < T) : infoNet T 0 k < infoNet 0 0 k := by
  unfold infoNet
  rw [ite_eq_left hkT, ite_eq_right (not_lt.2 hk.le)]
  linarith

/-- **Shavell (1994): without a duty a seller over-acquires; with it, it does not** (clean). A seller under a duty to
disclose what it knows gains from information exactly its social value `V` (good news raises the price by what it
adds; bad news earns no concealment rent), so its decisions are efficient (`infoNet_efficient_iff` with `R = V`).
Without the duty it also earns the concealment rent `T > 0`, and acquires some information worth less than it costs. -/
theorem seller_noDuty_inefficient {V T : ℝ} (hV : 0 ≤ V) (hT : 0 < T) :
    ∃ k, 0 ≤ k ∧ infoNet (V + T) V k < infoNet V V k := by
  refine ⟨V + T / 2, by linarith, ?_⟩
  unfold infoNet
  rw [ite_eq_left (by linarith : V + T / 2 < V + T), ite_eq_right (not_lt.2 (by linarith))]
  linarith

variable {W : World} {C : Contract W} {x y : W.Being}

/-- **Premise: a known unilateral mistake.** Under `lE` the law enforces a contract in which `x` knew that `y` was
mistaken (knowledge acquired at no cost, so no incentive is at stake: `kronman`); under `lV` the mistaken party may
avoid it, or `x` must disclose. Enforcement moves `t s ≥ 0` from `y` to `x` in each state, never so much that `y`,
under enforcement, ends better off than `x` after returning the gain (`means`: the mistaken party is not the better
off), and in some state a positive amount that leaves `x` at least at `y`'s level. Every other being is no better off
under `lE`. -/
structure KnownMistake (C : Contract W) (x y : W.Being) (lE lV : C.Law) (t : C.State → ℝ) : Prop where
  knower : ∀ s, C.welfare lV s x = C.welfare lE s x - t s
  mistaken : ∀ s, C.welfare lV s y = C.welfare lE s y + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lE s y ≤ C.welfare lE s x - t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b
  occurs : ∃ s, 0 < t s ∧ C.welfare lE s y + t s ≤ C.welfare lE s x - t s

/-- **Voidability for a mistake the other party knew (every chooser weakly, the cautious chooser strictly).** The
enforcement of a known mistake is a regressive transfer that gains nothing, so the law that lets the mistaken party
avoid the contract is superior (`Contract.transfer_superior`). The utilitarian is indifferent: the strictness comes from
the cautious choosers. -/
theorem KnownMistake.superior {lE lV : C.Law} {t : C.State → ℝ} (h : KnownMistake C x y lE lV t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) : C.Superior lV lE :=
  Contract.transfer_superior hxy hch h.knower h.mistaken h.nonneg h.means h.rest h.occurs

/-- **The contract under the veil rejects enforcing a known mistake** where voidability is feasible. -/
theorem KnownMistake.not_justified {lE lV : C.Law} {t : C.State → ℝ} (h : KnownMistake C x y lE lV t)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  not_justified_of_superior hf (h.superior hxy hch)

/-- **Premise: a transfer that loses.** In the states `when s` the law `lE` makes the pair `x`, `y` worse off in total
than `lV` does, and leaves `y` no better off than either party is under `lV` (a transfer from `y` to `x` with a
misallocation); in the other states it gives each no more; every other being is no better off; and such a state
occurs. Read for a mutual mistake about a basic assumption (`when s`: the assumption is false, and enforcement gives
the good to the party that values it less), for manipulative design (`when s`: the design exploits a predictable error
of `y` and induces a choice `y` would not make with the information), and for a hidden cost of credit. -/
structure LossyTransfer (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) : Prop where
  loser : ∀ s, when s → C.welfare lE s y ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  loss : ∀ s, when s → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y
  other : ∀ s, ¬ when s → C.welfare lE s x ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b
  occurs : ∃ s, when s

/-- **A transfer that loses is rejected (every chooser weakly, the utilitarian strictly).** Mutual mistake: the
contract is voidable. Manipulative design: the restriction is superior. -/
theorem LossyTransfer.superior {lE lV : C.Law} {when : C.State → Prop} (h : LossyTransfer C x y lE lV when)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) : C.Superior lV lE := by
  classical
  refine superior_of_pair hxy hch (fun s => ?_) h.rest ?_
  · by_cases hs : when s
    · exact Or.inr ⟨Or.inl (h.loser s hs), (h.loss s hs).le⟩
    · exact Or.inl (h.other s hs)
  · obtain ⟨s, hs⟩ := h.occurs
    exact ⟨s, h.loss s hs⟩

/-- **The contract under the veil rejects the transfer that loses** where the alternative is feasible. -/
theorem LossyTransfer.not_justified {lE lV : C.Law} {when : C.State → Prop} (h : LossyTransfer C x y lE lV when)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  not_justified_of_superior hf (h.superior hxy hch)

end Disclosure

/-! ## 3. Inalienability (004.12): votes, organs, beings, copies, usury -/

section Inalienability

/-- **A vote market imposes the buyer's choice on the others (clean, I1).** A measure gains its buyer `g` and costs
each of `n` other voters `h > 0`; the buyer needs the votes of `m < n` of them (a majority short of unanimity). A
self-interested voter sells for a price `p ≥ h`, and the buyer buys if `m p ≤ g`. Then some measure is bought and
passed although it costs the voters more than it gains the buyer: the voters outside the trade bear a harm no one
pays for. -/
theorem vote_market_externality {m n : ℕ} {h : ℝ} (hmn : m < n) (hh : 0 < h) :
    ∃ g p : ℝ, h ≤ p ∧ (m : ℝ) * p ≤ g ∧ g - n * h < 0 := by
  refine ⟨m * h, h, le_rfl, le_rfl, ?_⟩
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

/-- **The lender's break-even rate rises with the borrower's chance of default** (clean; `Insolvency.breakEven`, the
rate at which a loan of `1` repays `1` on average when the borrower defaults with chance `p` and the lender then
recovers `ρ < 1`). -/
theorem breakEven_lt_of_lt {p p' ρ : ℝ} (hρ : ρ < 1) (hpp : p < p') (hp' : p' < 1) :
    Insolvency.breakEven p ρ < Insolvency.breakEven p' ρ := by
  unfold Insolvency.breakEven
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - p' := by linarith
  have h3 : (1 - p * ρ) / (1 - p) < (1 - p' * ρ) / (1 - p') := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos (sub_pos.2 hpp) (sub_pos.2 hρ)]
  linarith

/-- **An interest cap refuses the riskiest borrowers first** (clean, I1). A lender lends at a capped rate `r̄` only to
borrowers whose break-even rate is at most `r̄`. If the cap refuses a borrower of default chance `p`, it refuses every
riskier one: a cap rations credit away from the borrowers who are the poorest risks. -/
theorem cap_refuses_riskier {p p' ρ r : ℝ} (hρ : ρ < 1) (hpp : p < p') (hp' : p' < 1)
    (href : r < Insolvency.breakEven p ρ) : r < Insolvency.breakEven p' ρ :=
  href.trans (breakEven_lt_of_lt hρ hpp hp')

variable {W : World} {C : Contract W}

/-- **Premise: a trade whose only effect, beyond a transfer, is a harm to a third being when the buyer is bad.** Under
`lT` the law enforces a trade between `x` and `y`; under `lV` it is void. In every state the pair is no better off
under `lT` (the price is a transfer between them, and what the buyer gets for it when it is bad, its malice, the veil
does not count: `PairNoBetter`); every other being is no better off; and whenever the actor `k` (the buyer) is bad, the
being `z` outside the trade is strictly worse off. Read for votes (`x` the buyer `k`, `y` the seller, `z` a voter
outside the trade, on whom the bought vote imposes the buyer's choice) and for the sale of a being with standing (`x`
the seller, `y` the buyer `k`, `z` the being sold, whom a bad buyer abuses: a being with standing is never property). -/
structure ThirdPartyHarm (C : Contract W) (x y z k : W.Being) (lT lV : C.Law) : Prop where
  pair : ∀ s, PairNoBetter C lT lV x y s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lT s b ≤ C.welfare lV s b
  harm : ∀ s, C.bad s k → C.welfare lT s z < C.welfare lV s z

variable {x y z k : W.Being} {lT lV : C.Law}

/-- **Such a trade is void (every chooser weakly, the utilitarian strictly; G).** G2 gives a state in which the buyer
is bad, and there the third being is harmed. Vote sales, and sales of beings with standing, are void. -/
theorem ThirdPartyHarm.superior (h : ThirdPartyHarm C x y z k lT lV) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hch : C.chance x = C.chance y) (hk : W.actor k) : C.Superior lV lT := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hk
  exact superior_of_pair_rest hxy hzx hzy hch h.pair h.rest (h.harm s hs)

/-- **The contract under the veil rejects enforcing such a trade** where voidness is feasible. -/
theorem ThirdPartyHarm.not_justified (h : ThirdPartyHarm C x y z k lT lV) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) (hch : C.chance x = C.chance y) (hk : W.actor k) (hf : lV ∈ C.feasible) : ¬ C.Justified lT :=
  not_justified_of_superior hf (h.superior hxy hzx hzy hch hk)

/-- **Premise: an interest cap that rations.** Under the cap `lC` the borrower `b` is refused (`cap_refuses_riskier`)
and gets its outside option; under free pricing `lF` it borrows at its break-even rate, gaining in some state and
losing in none; the lender, at its break-even rate under either, and every other being are no worse off. -/
structure CapRations (C : Contract W) (b : W.Being) (lC lF : C.Law) : Prop where
  le : ∀ s c, C.welfare lC s c ≤ C.welfare lF s c
  gain : ∃ s, C.welfare lC s b < C.welfare lF s b

/-- **No interest caps (every chooser).** A cap that rations is beaten by free pricing: better for the refused borrower
and worse for no one. Exploitation of incapacity is met by voidability (Const. Art. 13(6),
`Family.voidable_not_void_not_binding`), haste by cooling-off, a hidden cost by disclosure; with those soft measures
the cap protects no one, and `ban_fails` puts it outside the paternalism rules too. -/
theorem CapRations.not_justified {b : W.Being} {lC lF : C.Law} (h : CapRations C b lC lF) (hf : lF ∈ C.feasible) :
    ¬ C.Justified lC := by
  obtain ⟨s, hs⟩ := h.gain
  exact not_justified_of_better hf h.le ⟨s, b, hs⟩

end Inalienability

/-! ## 4. Agreed remedies (004.14) -/

section Remedies

/-- **Goetz and Scott (1977): a stipulated sum above expectation signals reliability** (clean, I1). A promisor that
breaches with chance `q` pays, beyond the expectation `v`, the extra `q (S - v)` in expectation for a stipulated sum
`S > v`. For every reliable (`qL`) and unreliable (`qH > qL`) promisor there is a price premium `Δ` for the
penalty-backed promise that the reliable one gains from offering (`qL (S - v) < Δ`) and the unreliable one does not
(`Δ < qH (S - v)`): the penalty separates them. Informed parties who agree on it are better off; the veil does not
reject enforcing it (`Contracts.efficientTerm_paretoBetter`). -/
theorem penalty_signals {qL qH S v : ℝ} (hq : qL < qH) (hS : v < S) :
    ∃ Δ, qL * (S - v) < Δ ∧ Δ < qH * (S - v) := by
  refine ⟨(qL + qH) / 2 * (S - v), ?_, ?_⟩ <;> nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hS)]

/-- **Aghion and Bolton (1987): damages at expectation block no efficient entrant** (clean, I1). A buyer bound to an
incumbent at the price `P` pays the stipulated damages `d` to switch; an entrant of cost `cE` wins it only by asking at
most `P - d`, which it does only if `cE ≤ P - d`. If `d` is at most the incumbent's lost margin `P - cI` (its
expectation), every entrant cheaper than the incumbent enters. -/
theorem expectation_blocks_none {P d cI cE : ℝ} (hd : d ≤ P - cI) (hE : cE < cI) : cE ≤ P - d := by linarith

/-- **... and damages above expectation block some efficient entrant** (clean): every entrant with cost in
`(P - d, cI)`, cheaper than the incumbent, stays out. The incumbent and the buyer gain from the penalty only by
extracting the entrant's surplus, and the blocked entry is lost to all: an external harm, so the penalty is reduced to
expectation as against entrants (`Insolvency.Waste.not_justified`, given transfers). -/
theorem penalty_blocks {P d cI : ℝ} (hd : P - cI < d) : ∃ cE, cE < cI ∧ P - d < cE :=
  ⟨(P - d + cI) / 2, by linarith, by linarith⟩

end Remedies

/-! ## 5. Impossibility and frustration (004.15) -/

section Impossibility

variable {W : World} {C : Contract W}

/-- **Posner and Rosenfield behind the veil: the loss on the superior risk bearer (every chooser weakly, the cautious
chooser strictly, given transfers).** Where the contract is silent about an unforeseen event: under `lY` the loss falls
on `y`, whose welfare then varies with the state; under `lX` it falls on `x`, who prevents it or pools it over many
contracts, so the group's total is a sure `τ`, at least the mean total under `lY` (prevention or pooling costs `x` no
more than the expected loss: `bearerCost_le`). Where the price can move value within the group, `lY` is not justified.
A force majeure clause the parties agree on overrides the default (`Contracts.informed_agree`). -/
theorem superiorRiskBearer {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being} (hT : Transfers C G)
    (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, total C G lX s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lY s ≤ mass C * τ)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  not_justified_of_insurable (hT lX hf) hout hsure hmean hy hrisk

end Impossibility

/-! ## 6. Default rules and the foreseeability limit (004.16) -/

section Defaults

/-- **A majoritarian default minimizes the cost of contracting around it** (clean). If a share `μ ≥ 1/2` of pairs
prefer the term `A` and contracting around a default costs a pair `k ≥ 0`, the default `A` costs `(1 - μ) k` and the
default `B` costs `μ k`: `A` costs no more. Hence the implied warranty of conformity, which most buyers want. -/
theorem majoritarian {μ k : ℝ} (hk : 0 ≤ k) (hμ : 1 / 2 ≤ μ) : (1 - μ) * k ≤ μ * k := by nlinarith

/-- **Pooled care costs at least the average of the efficient costs** (clean; Bebchuk and Shavell 1991). A carrier
takes care `a` at cost `a`, and breach then happens with chance `p a`. A share `θ` of buyers lose `Lh` from breach, the
rest `Ll`; `eh` and `el` are the least costs `a + p a L` for each type. A carrier that cannot tell them apart takes one
care level for all, costing at least `θ eh + (1 - θ) el` whatever it is. -/
theorem pooling_loss {θ Lh Ll eh el : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {p : ℝ → ℝ}
    (heh : ∀ a, eh ≤ a + p a * Lh) (hel : ∀ a, el ≤ a + p a * Ll) (a : ℝ) :
    θ * eh + (1 - θ) * el ≤ a + p a * (θ * Lh + (1 - θ) * Ll) := by
  have e : a + p a * (θ * Lh + (1 - θ) * Ll) = θ * (a + p a * Lh) + (1 - θ) * (a + p a * Ll) := by ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left (heh a) h0
  have h3 := mul_le_mul_of_nonneg_left (hel a) (by linarith : (0 : ℝ) ≤ 1 - θ)
  linarith

/-- **Hadley v Baxendale as a penalty default (Bebchuk and Shavell; Ayres and Gertner)** (clean). Under the
foreseeability limit the high-loss buyers disclose (at a cost `cd` each) and each type gets its efficient care: the
joint cost is `θ eh + (1 - θ) el + θ cd`. Under unlimited liability the carrier pools. The limit costs no more than
pooled care at any level, as soon as the disclosure cost is at most the waste of pooling; with free disclosure it
always does. -/
theorem hadley_le_of_free {θ Lh Ll eh el : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {p : ℝ → ℝ}
    (heh : ∀ a, eh ≤ a + p a * Lh) (hel : ∀ a, el ≤ a + p a * Ll) (a : ℝ) {cd : ℝ}
    (hcd : θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll) - (θ * eh + (1 - θ) * el)) :
    θ * eh + (1 - θ) * el + θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll) ∧
      θ * eh + (1 - θ) * el + θ * 0 ≤ a + p a * (θ * Lh + (1 - θ) * Ll) := by
  have := pooling_loss h0 h1 heh hel a
  constructor <;> linarith

variable {W : World} {C : Contract W}

/-- **Under unlimited liability a high-loss buyer does not disclose** (I1): disclosure costs it `cd > 0` and gains it
nothing, since it is covered anyway. The carrier cannot tell it apart and pools. -/
theorem unlimited_hides {l : C.Law} {s : C.State} {b : W.Being} {tell hide : C.Action} {p cd : ℝ}
    (h : Contract.Choice C l s b tell hide p (-cd)) (hb : W.actor b) (hs : C.selfish s b) (hcd : 0 < cd) :
    C.act l s b ≠ tell :=
  h.declines hb hs (by linarith)

/-- **Under the foreseeability limit it discloses** (I1) whenever what disclosure secures it (cover for its larger
loss and the care that goes with it, `G`) exceeds the cost `cd`: the penalty default induces disclosure. -/
theorem hadley_tells {l : C.Law} {s : C.State} {b : W.Being} {tell hide : C.Action} {p cd G : ℝ}
    (h : Contract.Choice C l s b tell hide p (G - cd)) (hb : W.actor b) (hs : C.selfish s b) (hG : cd < G) :
    C.act l s b ≠ hide :=
  h.takes hb hs (by linarith)

end Defaults

/-! ## 7. Modification and hold-up (004.17)

A party may make an investment specific to the relationship, at cost `k`, gaining `G` within it. Circumstances may
change, and an adaptation then adds `A ≥ 0` in expectation if modifications are enforced. If every modification is
enforced, the other party can also extract, by threatening breach, a share `β` of the quasi-rent `G`. -/

section Modification

/-- **The relationship's surplus under a rule of modification** (clean, I1): the adaptation gain, plus the investment's
net gain if the investor's share of `G` covers its cost. -/
noncomputable def relSurplus (adapt share G k : ℝ) : ℝ := adapt + if k ≤ share * G then G - k else 0

/-- **Hold-up: enforcing every modification under-provides specific investment** (clean; Williamson, Hart and Moore).
If the share left to the investor does not cover the cost (`(1 - β) G < k`) although the investment pays (`k < G`), it
is not made. -/
theorem holdup_underinvests {β G k A : ℝ} (hk : (1 - β) * G < k) (hkG : k < G) :
    relSurplus A (1 - β) G k < relSurplus A 1 G k := by
  unfold relSurplus
  rw [ite_eq_right (not_le.2 hk), ite_eq_left (by linarith : k ≤ 1 * G)]
  linarith

/-- **The duress test is best** (clean). Enforcing modifications except those extracted by a threat of breach
(`relSurplus A 1`) is at least as good as enforcing all (`relSurplus A (1 - β)`: adaptation, but hold-up) and as
enforcing none (`relSurplus 0 1`: no hold-up, but no adaptation). -/
theorem duress_test_best {β G k A : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hA : 0 ≤ A) :
    relSurplus A (1 - β) G k ≤ relSurplus A 1 G k ∧ relSurplus 0 1 G k ≤ relSurplus A 1 G k := by
  constructor
  · unfold relSurplus
    have hle : (1 - β) * G ≤ 1 * G := by nlinarith [mul_nonneg hβ hG]
    split_ifs <;> linarith
  · unfold relSurplus
    linarith

/-- **... strictly**, against enforcing all where hold-up deters an investment that pays, and against enforcing none
where adaptation adds something. -/
theorem duress_test_strict {β G k A : ℝ} (hk : (1 - β) * G < k) (hkG : k < G) (hA : 0 < A) :
    relSurplus A (1 - β) G k < relSurplus A 1 G k ∧ relSurplus 0 1 G k < relSurplus A 1 G k := by
  refine ⟨holdup_underinvests hk hkG, ?_⟩
  unfold relSurplus
  linarith

end Modification

/-! ## 8. Gratuitous promises (004.18) -/

section Gifts

/-- **Posner (1977): a binding form is an option that never hurts the promisor** (clean, I1). An altruistic promisor
values the promisee's reliance on a binding promise at `α R`, bears the expected cost `e h` of being held to it when
it would rather withdraw, and pays `f` for the form. It binds itself exactly when that pays, so offering the form
never lowers its best payoff `u0`, and raises it whenever `f < α R - e h`. -/
theorem form_option {u0 α R e h f : ℝ} :
    u0 ≤ max u0 (u0 + α * R - e * h - f) ∧ (f < α * R - e * h → u0 < max u0 (u0 + α * R - e * h - f)) :=
  ⟨le_max_left _ _, fun hlt => lt_max_of_lt_right (by linarith)⟩

/-- **Reliance damages are the least remedy that leaves the promisee unharmed by the promise** (clean). A promisee at
`w0` relied on a gift of `g` by spending `r ≤ g`. Withdrawal without remedy leaves it below `w0`; reliance damages
restore exactly `w0`; expectation damages give more. -/
theorem reliance_minimal {w0 r g : ℝ} (hr : 0 < r) (hrg : r ≤ g) :
    w0 - r < w0 ∧ w0 - r + r = w0 ∧ w0 - r + r ≤ w0 - r + g :=
  ⟨by linarith, by ring, by linarith⟩

end Gifts

/-! ## 9. Payments (004.75) -/

section Payments

/-- **Finality of executed payments** (clean). Reversing executed payments on request corrects honest errors (chance
`ε`, worth `e` each) but invites false claims (chance `φ`, a loss `F` to the payee each) and costs `r` per reversal.
Finality costs no more exactly when `ε e ≤ φ F + (ε + φ) r`; unauthorized payments are handled by the allocation of
their loss (`by_control`), not by reversal. -/
theorem finality_cheaper_iff {ε e φ F r : ℝ} :
    -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0 ↔ ε * e ≤ φ * F + (ε + φ) * r := by
  constructor <;> intro h <;> linarith

end Payments

/-! ## 10. Models: every axiom of `Lex.Axioms` holds, and G3

Three beings, one of each kind that makes the contract: an individual (`0`, in a body), an AI (`1`, in a robot) and a
merged being (`2`, in cyberspace), all actors and parties; three equally likely states, the being of the same index
bad in each (G1, G2, G3: `Worlds.Kinds.worldK`, `Worlds.Kinds.mk`). The builder `Worlds.Kinds.mkF` adds liberties, and
`Worlds.Kinds.mkP` adds transfers within the pair `{0, 1}` (both moved to `Lex.Worlds`). -/

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkF_expect mkF_valueP mkF_value PLaw pW mkP mkP_transfers)

/-! ### Model V: votes (`ThirdPartyHarm` consistent; its harm needed) -/

/-- Welfare in model V1. The law `true` enforces vote sales, `false` voids them. In the state `0` the buyer `0` is bad:
it pays the seller `1` the price `2` for its vote (the seller loses `1` from the measure and nets `1`) and passes a
measure that harms the third voter `2` by `1`; its malice is not counted. In the other states no vote is sold. -/
noncomputable def vW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 then (if b = 0 then -2 else if b = 1 then 1 else -1) else 0

/-- Liberties in the models of votes, usury and organs: under the law `false` the being `who` lacks the liberty. -/
def freeBut (who : B) (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ who

/-- **Model V1.** -/
noncomputable abbrev cV : Contract worldK := mkF Bool Set.univ vW (freeBut 1)

/-- A being that lacks a liberty under `false` in these models is `who`. -/
theorem eq_of_not_freeBut {who b : B} (h : ¬ freeBut who false b ()) : b = who := by
  by_contra hb
  exact h (Or.inr hb)

/-- **Model V1's verdicts.** `ThirdPartyHarm` holds (the bad buyer's vote purchase harms the third voter); the void law
is superior to the market in votes and justified, the market is not; the void law meets the rule against hard
paternalism (its curtailment of the seller protects the third voter: `exAnteFreedomStrict_of_harm`); G3 holds. -/
theorem votes_model :
    ThirdPartyHarm cV 0 1 2 0 true false ∧ cV.Superior false true ∧ ¬ cV.Justified true ∧ cV.Justified false ∧
      cV.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧ BadMinority cV := by
  have hT : ThirdPartyHarm cV 0 1 2 0 true false := by
    refine ⟨fun s => ?_, fun s b hb0 hb1 => ?_, fun s hs => ?_⟩
    · show (vW true s 0 ≤ vW false s 0 ∧ vW true s 1 ≤ vW false s 1) ∨
        ((vW true s 1 ≤ vW false s 0 ∧ vW true s 1 ≤ vW false s 1 ∨
          vW true s 0 ≤ vW false s 0 ∧ vW true s 0 ≤ vW false s 1) ∧
          vW true s 0 + vW true s 1 ≤ vW false s 0 + vW false s 1)
      fin_cases s <;> norm_num [vW]
    · show vW true s b ≤ vW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [vW]
    · have hs0 : s = 0 := hs
      subst hs0
      show vW true 0 2 < vW false 0 2
      norm_num [vW]
  have hsup : cV.Superior false true := hT.superior (by decide) (by decide) (by decide) rfl trivial
  refine ⟨hT, hsup, not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm hsup
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ vW false s c
      simp [vW]
    · have hb : b = 1 := eq_of_not_freeBut hu
      subst hb
      exact ⟨0, 2, Or.inl (by decide), by show vW true 0 2 < 0; norm_num [vW]⟩

/-- Welfare in model V2: a vote sale with no harm outside the trade. In the state `0` the buyer gains `1` net of the
price and the seller `1` net of its loss; the third voter is untouched. -/
noncomputable def vW2 : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 ∧ b ≠ 2 then 1 else 0

/-- **Model V2.** -/
noncomputable abbrev cV2 : Contract worldK := mkF Bool Set.univ vW2 (freeBut 1)

/-- **The harm of `ThirdPartyHarm` is needed.** In model V2 (G3) the vote sale harms no one outside the trade: the
premise fails, and the veil rejects the void law (the market is better for some and worse for none). Inalienability
of votes rests on the external harm. -/
theorem votes_no_harm : ¬ ThirdPartyHarm cV2 0 1 2 0 true false ∧ ¬ cV2.Justified false ∧ BadMinority cV2 := by
  refine ⟨fun h => ?_, not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩,
    mkF_badMinority⟩
  · have := h.harm 0 rfl
    revert this
    show ¬ vW2 true 0 2 < vW2 false 0 2
    norm_num [vW2]
  · show vW2 false s b ≤ vW2 true s b
    simp only [vW2]
    split_ifs <;> norm_num
  · show vW2 false 0 0 < vW2 true 0 0
    norm_num [vW2]

/-! ### Model O: organs (P0 with the soft measures; the paternalism rule overrides the veil; the soft measures needed) -/

/-- Welfare in model O. Under `true` (sales allowed after the soft measures) the seller `0` sells an organ: by the
veil's count it gains `1` in the states `0` and `2` and loses `3` in the state `1` (later regret); the buyer pays what
the organ is worth to it; nobody else is touched. Under `false` (a ban) nobody trades. -/
noncomputable def oW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if b = 0 then (if s = 1 then -3 else 1) else 0

/-- **Model O.** -/
noncomputable abbrev cO : Contract worldK := mkF Bool Set.univ oW (freeBut 0)

/-- The liberties of model O: the lift of the ban is the law allowing sales; `compt` says who can judge its own good. -/
def oLib (compt : Fin 3 → B → Prop) : Liberties cO where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent := compt

/-- No agreement surrenders a liberty irreversibly in models O. -/
def noSur : Bool → B → Unit → Prop := fun _ _ _ => False

/-- **The veil alone prefers the ban in model O** (every chooser weakly, the utilitarian strictly): the seller's mean
gain is negative. -/
theorem organs_veil : cO.Superior false true := by
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨0, ?_⟩
  · by_cases hb : b = 0
    · subst hb
      refine expect_le_of_floor (x := 0) (fun s => ?_) ?_ hφ
      · show (0 : ℝ) ≤ oW false s 0
        simp [oW]
      · show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * oW true s 0 ≤
          (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 0
        norm_num [oW, Fin.sum_univ_three]
    · rw [mkF_expect, mkF_expect]
      apply le_of_eq
      simp [oW, hb]
  · rw [mkF_expect, mkF_expect]
    norm_num [oW, Fin.sum_univ_three]

/-- **Model O, with the soft measures: the paternalism rule overrides the veil.** The seller can judge its own good in every
state (capacity checked, informed, after cooling-off, without pressure), so P0 holds; the veil alone justifies the ban
and rejects sales (`organs_veil`); the ban is outside the paternalism rules (`ban_fails`), the law allowing sales is within them and
is the law the rules choose (`JustifiedWithin`); G3 holds. The conflict with the veil's verdict is the paternalism rule, already
above the veil: no new rule is added. -/
theorem organs_rules_override_veil :
    Lineages.ProtectsNoOne cO (fun _ _ => True) false true 0 ∧ cO.Justified false ∧ ¬ cO.Justified true ∧
      false ∉ Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur ∧
      cO.JustifiedWithin (Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur) true ∧
      BadMinority cO := by
  have hP0 : Lineages.ProtectsNoOne cO (fun _ _ => True) false true 0 := by
    refine ⟨fun s c hc => ?_, fun s hs => absurd trivial hs⟩
    show oW false s c ≤ oW true s c
    simp [oW, hc]
  have hout : false ∉ Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur :=
    Lineages.not_mem_paternalismRules (oLib fun _ _ => True) (l := false) (b := 0) (x := ())
      (fun h => by rcases h with h | h <;> simp_all) (Set.mem_univ _) hP0
  refine ⟨hP0, ⟨Set.mem_univ _, fun l' _ => ?_⟩, not_justified_of_superior (Set.mem_univ _) organs_veil, hout,
    ⟨Set.mem_univ _, Contract.mem_paternalismRules_of_free _ (fun _ _ => Or.inl rfl), fun l' _ hl' => ?_⟩,
    mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm organs_veil
  · cases l'
    · exact absurd hl' hout
    · exact superior_irrefl _

/-- The competence of model O without the soft measures: in the state `1` the seller cannot judge its own good (a
passing crisis, or pressure by others), and it is then that it sells and loses. -/
def noSoft : Fin 3 → B → Prop := fun s b => ¬ (b = 0 ∧ s = 1)

/-- **The soft measures are needed.** Without them the seller sells in a state in which it cannot judge its own good:
P0 fails, and the ban is within the paternalism rules (it is guardianship while capacity is lost: `exAnteFreedomStrict_of_harm`).
So the paternalism rule removes a ban on organ sales only where the soft measures are met. -/
theorem organs_soft_needed :
    ¬ Lineages.ProtectsNoOne cO noSoft false true 0 ∧
      false ∈ Contract.PaternalismRules cO (oLib noSoft) noSur noSur := by
  refine ⟨fun h => ?_, ⟨?_, fun _ _ _ h => h.elim⟩⟩
  · have h1 := h.2 1 (by simp [noSoft])
    revert h1
    show ¬ oW false 1 0 ≤ oW true 1 0
    norm_num [oW]
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ oW false s c
      simp [oW]
    · have hb : b = 0 := eq_of_not_freeBut hu
      subst hb
      exact ⟨1, 0, Or.inr (by show ¬ noSoft 1 0; simp [noSoft]), by show oW true 1 0 < 0; norm_num [oW]⟩

/-! ### Model U: an interest cap that rations -/

/-- Welfare in model U: under free pricing (`true`) the borrower `0` borrows and gains `1` in every state; under the
cap (`false`) it is refused; the lender, at its break-even rate, and the third being get `0` either way. -/
noncomputable def uW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, _, b => if b = 0 then 1 else 0

/-- **Model U.** -/
noncomputable abbrev cU : Contract worldK := mkF Bool Set.univ uW (freeBut 0)

/-- **Model U's verdicts.** `CapRations` holds; the cap is not justified; with the borrower able to judge its own good
the cap protects no one, so it fails the freedom step and the paternalism rule (`ban_fails`); G3 holds. -/
theorem usury_model :
    CapRations cU 0 false true ∧ ¬ cU.Justified false ∧
      (¬ cU.WeighedFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧
        ¬ cU.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false) ∧ BadMinority cU := by
  have hC : CapRations cU 0 false true := by
    refine ⟨fun s c => ?_, ⟨0, ?_⟩⟩
    · show uW false s c ≤ uW true s c
      simp only [uW]
      split_ifs <;> norm_num
    · show uW false 0 0 < uW true 0 0
      norm_num [uW]
  refine ⟨hC, hC.not_justified (Set.mem_univ _),
    ban_fails (b := 0) (z := ()) (fun h => by rcases h with h | h <;> simp_all) (Set.mem_univ _)
      ⟨fun s c _ => hC.le s c, fun s hs => absurd trivial hs⟩, mkF_badMinority⟩

/-! ### Model M: manipulative design (`LossyTransfer` consistent; the loss needed) -/

/-- Welfare in model M1. Under `true` (manipulative design allowed) the designer `0`, in the state `1`, induces the
target `1` to pay `2` for what is worth nothing to it, gaining `1` net of its cost; under `false` (restricted) nothing
happens. -/
noncomputable def mW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 1 then (if b = 0 then 1 else if b = 1 then -2 else 0) else 0

/-- **Model M1** (the restriction curtails the designer `0`). -/
noncomputable abbrev cM : Contract worldK := mkF Bool Set.univ mW (freeBut 0)

/-- **Model M1's verdicts.** `LossyTransfer` holds (impaired in the state `1`); the restriction is superior and
justified, the manipulative design not; the restriction meets the paternalism rule (it curtails the designer, and its lift harms
the target: protection, not paternalism); G3 holds. -/
theorem manipulation_model :
    LossyTransfer cM 0 1 true false (fun s => s = 1) ∧ cM.Superior false true ∧ ¬ cM.Justified true ∧
      cM.Justified false ∧ cM.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧
      BadMinority cM := by
  have hL : LossyTransfer cM 0 1 true false (fun s => s = 1) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b hb0 hb1 => ?_, ⟨1, rfl⟩⟩
    · subst hs
      show mW true 1 1 ≤ mW false 1 0 ∧ mW true 1 1 ≤ mW false 1 1
      norm_num [mW]
    · subst hs
      show mW true 1 0 + mW true 1 1 < mW false 1 0 + mW false 1 1
      norm_num [mW]
    · show mW true s 0 ≤ mW false s 0 ∧ mW true s 1 ≤ mW false s 1
      simp [mW, hs]
    · show mW true s b ≤ mW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [mW]
  have hsup : cM.Superior false true := hL.superior (by decide) rfl
  refine ⟨hL, hsup, not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm hsup
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ mW false s c
      simp [mW]
    · have hb : b = 0 := eq_of_not_freeBut hu
      subst hb
      exact ⟨1, 1, Or.inl (by decide), by show mW true 1 1 < 0; norm_num [mW]⟩

/-- Welfare in model M2: a design that informs. In the state `1` the target buys what is worth more to it than the
price: designer and target gain `1` each. -/
noncomputable def mW2 : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 1 ∧ b ≠ 2 then 1 else 0

/-- **Model M2.** -/
noncomputable abbrev cM2 : Contract worldK := mkF Bool Set.univ mW2 (freeBut 0)

/-- **The loss of `LossyTransfer` is needed.** In model M2 (G3) the design informs rather than manipulates: the
premise fails and the veil rejects the restriction. Only design that induces choices against the target's interest is
restricted; truthful advertising is free. -/
theorem manipulation_informs :
    ¬ LossyTransfer cM2 0 1 true false (fun s => s = 1) ∧ ¬ cM2.Justified false ∧ BadMinority cM2 := by
  refine ⟨fun h => ?_, not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨1, 0, ?_⟩,
    mkF_badMinority⟩
  · have h1 := h.loss 1 rfl
    revert h1
    show ¬ mW2 true 1 0 + mW2 true 1 1 < mW2 false 1 0 + mW2 false 1 1
    norm_num [mW2]
  · show mW2 false s b ≤ mW2 true s b
    simp only [mW2]
    split_ifs <;> norm_num
  · show mW2 false 1 0 < mW2 true 1 0
    norm_num [mW2]

/-! ### Model K: a known mistake (`KnownMistake` consistent; its condition on means needed) -/

/-- Welfare in model K1. Under `true` (enforcement) the knower `0`, in the state `0`, gains `1` from the mistaken
`1`; under `false` (voidable) no transfer. -/
noncomputable def kW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 then (if b = 0 then 1 else if b = 1 then -1 else 0) else 0

/-- The transfer in model K1. -/
noncomputable def kt : Fin 3 → ℝ := fun s => if s = 0 then 1 else 0

/-- **Model K1.** -/
noncomputable abbrev cK : Contract worldK := mkF Bool Set.univ kW fun _ _ _ => True

/-- **Model K1's verdicts.** `KnownMistake` holds; voidability is superior and enforcement not justified; G3. -/
theorem mistake_model :
    KnownMistake cK 0 1 true false kt ∧ cK.Superior false true ∧ ¬ cK.Justified true ∧ BadMinority cK := by
  have hK : KnownMistake cK 0 1 true false kt := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, ?_, ?_⟩⟩
    · show kW false s 0 = kW true s 0 - kt s
      fin_cases s <;> norm_num [kW, kt]
    · show kW false s 1 = kW true s 1 + kt s
      fin_cases s <;> norm_num [kW, kt]
    · show (0 : ℝ) ≤ if s = 0 then 1 else 0
      split_ifs <;> norm_num
    · show kW true s 1 ≤ kW true s 0 - kt s
      fin_cases s <;> norm_num [kW, kt]
    · show kW true s b ≤ kW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [kW]
    · show (0 : ℝ) < kt 0
      norm_num [kt]
    · show kW true 0 1 + kt 0 ≤ kW true 0 0 - kt 0
      norm_num [kW, kt]
  have hsup : cK.Superior false true := hK.superior (by decide) rfl
  exact ⟨hK, hsup, not_justified_of_superior (Set.mem_univ _) hsup, mkF_badMinority⟩

/-- Welfare in model K2: the mistaken party `1` is the better off. In every state the knower has `-2` and the mistaken
party `5` without the transfer; enforcement moves `1` to the knower in the state `0`. -/
noncomputable def kW2 : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then -2 else if b = 1 then 5 else 0
  | true, s, b => if b = 0 then (if s = 0 then -1 else -2) else if b = 1 then (if s = 0 then 4 else 5) else 0

/-- **Model K2.** -/
noncomputable abbrev cK2 : Contract worldK := mkF Bool Set.univ kW2 fun _ _ _ => True

/-- **The condition on means is needed.** In model K2 (G3) the mistaken party is the better off: `KnownMistake`
fails, and voidability is not superior to enforcement: the cautious chooser `min (·, -1)` prefers enforcement, a
transfer to the worse off. The derivation of voidability for known mistakes covers parties of comparable means;
redistribution between parties of unequal means is for the tax and transfer system (`Lex.DoubleDistortion`). -/
theorem mistake_richer :
    ¬ KnownMistake cK2 0 1 true false kt ∧ ¬ cK2.Superior false true ∧ BadMinority cK2 := by
  refine ⟨fun h => ?_, ?_, mkF_badMinority⟩
  · have h1 := h.means 0
    revert h1
    show ¬ kW2 true 0 1 ≤ kW2 true 0 0 - kt 0
    norm_num [kW2, kt]
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Filter.Eventually.of_forall fun T => ?_)
    rw [mkF_value, mkF_value]
    norm_num [Fin.sum_univ_three, kW2, min_def]

/-! ### Model T: transfers within the pair `{0, 1}` (`JointCost` and the sure total consistent, with transfers) -/

/-- The base of model H (Hadley): under unlimited liability (`false`) the pair's joint cost is `3`, under the
foreseeability limit (`true`) it is `2`; the common amount is `10`. -/
noncomputable def hBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else if b = 1 then 3 else 0
  | true, _, b => if b = 0 then 4 else if b = 1 then 4 else 0

/-- **Model H: `JointCost` with transfers is consistent, and the costlier default is rejected** (G3). -/
theorem hadley_model :
    JointCost (mkP hBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 2) ∧
      ¬ (mkP hBase).Justified (false, 0) ∧ BadMinority (mkP hBase) := by
  have hJ : JointCost (mkP hBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW hBase (false, 0) s 0 + pW hBase (false, 0) s 1 = 10 - 3
      norm_num [pW, hBase]
    · show pW hBase (true, 0) s 0 + pW hBase (true, 0) s 1 = 10 - 2
      norm_num [pW, hBase]
    · show pW hBase (false, 0) s b ≤ pW hBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, hBase]
  exact ⟨hJ, hJ.not_justified (by decide) (mkP_transfers hBase) (Set.mem_univ _) (fun _ => by norm_num)
    ⟨0, by norm_num⟩, Worlds.Kinds.mk_badMinority⟩

/-- Welfare in model HN (no transfers): the costlier default (`false`) gives the parties `7/2` each, the cheaper
(`true`) gives `8` and `0`. -/
noncomputable def hnW : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 2 then 0 else 7 / 2
  | true, _, b => if b = 0 then 8 else 0

/-- **Model HN.** -/
noncomputable abbrev cHN : Contract worldK := mkF Bool Set.univ hnW fun _ _ _ => True

/-- **Transfers are needed for the every-chooser form of `JointCost.not_justified`.** In model HN (G3) the cheaper
default leaves one party with nothing; without transfers both defaults are justified: the utilitarian prefers the
cheaper (`JointCost.not_superior`), the cautious chooser `min (·, 7/2)` the costlier. -/
theorem hadley_no_transfers :
    JointCost cHN 0 1 false true (fun _ => 10) (fun _ => 3) (fun _ => 2) ∧ cHN.Justified false ∧
      cHN.Justified true ∧ BadMinority cHN := by
  have hJ : JointCost cHN 0 1 false true (fun _ => 10) (fun _ => 3) (fun _ => 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show hnW false s 0 + hnW false s 1 = 10 - 3
      norm_num [hnW]
    · show hnW true s 0 + hnW true s 1 = 10 - 2
      norm_num [hnW]
    · show hnW false s b ≤ hnW true s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [hnW]
  refine ⟨hJ, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_floorOn (G := {0, 1}) (t := 7 / 2) (fun s b hb => ?_) (fun s b hb => ?_)
        ⟨0, 1, by simp, ?_⟩
      · have hb2 : b = 2 := by
          fin_cases b <;> simp_all
        subst hb2
        show hnW true s 2 = hnW false s 2
        norm_num [hnW]
      · show (7 / 2 : ℝ) ≤ hnW false s b
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> norm_num [hnW]
      · show hnW true 0 1 < 7 / 2
        norm_num [hnW]
  · cases l'
    · exact hJ.not_superior (by decide) rfl (fun _ => by norm_num) ⟨0, by norm_num⟩
    · exact superior_irrefl _

/-- The base of model F (form): without a form (`false`) the parties dispute in the state `0`, at a joint cost `6`
(a hasty commitment, or the cost of proving what was agreed); with a form (`true`) they pay `1` each time, in every
state, and never dispute. -/
noncomputable def fBase : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 2 then 0 else if s = 0 then 2 else 5
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

/-- The joint cost of disputes without a form in model F. -/
noncomputable def fCost (s : Fin 3) : ℝ := if s = 0 then 6 else 0

/-- **Model F: the hypotheses of `JointCost.not_justified_of_mean` are consistent, and the law without the form is
rejected** (a sure cost `1` of form against a mean cost `2` of disputes; G3). -/
theorem form_model :
    JointCost (mkP fBase) 0 1 (false, 0) (true, 0) (fun _ => 10) fCost (fun _ => 1) ∧
      ¬ (mkP fBase).Justified (false, 0) ∧ BadMinority (mkP fBase) := by
  have hJ : JointCost (mkP fBase) 0 1 (false, 0) (true, 0) (fun _ => 10) fCost
      (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW fBase (false, 0) s 0 + pW fBase (false, 0) s 1 = 10 - fCost s
      fin_cases s <;> norm_num [pW, fBase, fCost]
    · show pW fBase (true, 0) s 0 + pW fBase (true, 0) s 1 = 10 - 1
      norm_num [pW, fBase]
    · show pW fBase (false, 0) s b ≤ pW fBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, fBase]
  refine ⟨hJ, hJ.not_justified_of_mean (by decide) (mkP_transfers fBase) (Set.mem_univ _) (k := 10)
    (fun _ => rfl) (fun _ => rfl) ?_, Worlds.Kinds.mk_badMinority⟩
  show (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 1 <
    ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * fCost s
  norm_num [Fin.sum_univ_three, fCost]

/-- The base of model R (the superior risk bearer): under `true` the loss falls on `0`, who pools it: `0` and `1` get
`5` each in every state; under `false` it falls on `1`, who gets `3` in the state `0` (the loss) and `6` otherwise. -/
noncomputable def rBase : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 2 then 0 else 5
  | false, s, b => if b = 0 then 5 else if b = 1 then (if s = 0 then 3 else 6) else 0

/-- **Model R: the hypotheses of `superiorRiskBearer` are consistent, and the default that leaves the loss on the
party that cannot pool it is rejected** (equal means: the gain is the removal of risk; G3). -/
theorem risk_model : ¬ (mkP rBase).Justified (false, 0) ∧ BadMinority (mkP rBase) := by
  refine ⟨superiorRiskBearer (G := {0, 1}) (τ := 10) (y := 1) (s₁ := 0) (s₂ := 1) (mkP_transfers rBase)
    (lX := (true, 0)) (Set.mem_univ _) (fun s b hb => ?_) (fun s => ?_) ?_ (by simp) ?_,
    Worlds.Kinds.mk_badMinority⟩
  · have hb2 : b = 2 := by
      fin_cases b <;> simp_all
    subst hb2
    show pW rBase (false, 0) s 2 ≤ pW rBase (true, 0) s 2
    norm_num [pW, rBase]
  · show ∑ b ∈ ({0, 1} : Finset B), pW rBase (true, 0) s b = 10
    rw [Finset.sum_pair (by decide : (0 : B) ≠ 1)]
    norm_num [pW, rBase]
  · show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * ∑ b ∈ ({0, 1} : Finset B), pW rBase (false, 0) s b ≤
      (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 10
    simp only [Finset.sum_pair (by decide : (0 : B) ≠ 1), Fin.sum_univ_three]
    norm_num [pW, rBase]
  · show pW rBase (false, 0) 0 1 ≠ pW rBase (false, 0) 1 1
    norm_num [pW, rBase]

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mkF := Worlds.Kinds.mkF
@[deprecated (since := "2026-12-11")] alias mkF_badMinority := Worlds.Kinds.mkF_badMinority
@[deprecated (since := "2026-12-11")] alias mkF_expect := Worlds.Kinds.mkF_expect
@[deprecated (since := "2026-12-11")] alias mkF_valueP := Worlds.Kinds.mkF_valueP
@[deprecated (since := "2026-12-11")] alias mkF_value := Worlds.Kinds.mkF_value
@[deprecated (since := "2026-12-11")] alias PLaw := Worlds.Kinds.PLaw
@[deprecated (since := "2026-12-11")] alias pW := Worlds.Kinds.pW
@[deprecated (since := "2026-12-11")] alias mkP := Worlds.Kinds.mkP
@[deprecated (since := "2026-12-11")] alias mkP_transfers := Worlds.Kinds.mkP_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias sum_pair_lt_rest := Contract.sum_pair_lt_rest
@[deprecated (since := "2026-12-11")] alias superior_of_pair_rest := Contract.superior_of_pair_rest
@[deprecated (since := "2026-12-11")] alias not_justified_of_insurable := Contract.not_justified_of_insurable
@[deprecated (since := "2026-12-11")] alias JointCost := Contract.JointCost
@[deprecated (since := "2026-12-11")] alias JointCost.not_justified := Contract.JointCost.not_justified
@[deprecated (since := "2026-12-11")] alias JointCost.not_superior := Contract.JointCost.not_superior
@[deprecated (since := "2026-12-11")] alias JointCost.not_justified_of_mean := Contract.JointCost.not_justified_of_mean
@[deprecated (since := "2026-12-11")] alias stands_of_harm := Contract.stands_of_harm
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_harm := Contract.exAnteFreedomStrict_of_harm
@[deprecated (since := "2026-12-11")] alias ban_fails := Lineages.ban_fails
@[deprecated (since := "2026-12-11")] alias ban_not_in_order := Lineages.ban_not_in_order
@[deprecated (since := "2026-12-11")] alias bearerCost := Torts.bearerCost
@[deprecated (since := "2026-12-11")] alias bearerCost_le := Torts.bearerCost_le
@[deprecated (since := "2026-12-11")] alias bearerCost_lt := Torts.bearerCost_lt
@[deprecated (since := "2026-12-11")] alias by_control := Torts.by_control

end Lex.ContractsII
