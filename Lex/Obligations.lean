/-
Lex.Obligations: agency, unjust enrichment, rescue. The names it uses resolve at their core homes: `Torts.bearerCost`,
`Contract.JointCost`, `Contract.transfer_superior`, `Lineages.ban_fails`, `Worlds.Kinds` (the models' world), and
`Contract.paretoBetter_of_pair` (which now proves `MistakenPayment.paretoBetter` and `RewardedRescue.paretoBetter`).

Topic IDs 004.09 (agency and representation, AI agents included), 004.27 (unjust enrichment), 004.28 (management
without mandate, rescue rewards, the duty of easy rescue: the duty half is `Lex.CriminalGeneral`'s, restated here for
the civil side). Builds on `Lex.Torts` (the least-cost avoider and superior risk bearer `bearerCost`), the core's
`Contract.JointCost` (the pair's joint cost) and `Contract.transfer_superior`, `Lineages.ban_fails`,
`Lex.Corporations` (`divert`,
`divert_deterred_iff`: fiduciary duty at `q·(1 + f)`; premise L `LineageControl`, `LineageControl.same_bad`),
`Lex.Lineages` (the world with a lineage of two copies, `Lineages.M`; `ProtectsNoOne`), `Lex.CriminalGeneral`
(`EasyRescue`, `Rescues`, `least_rescue_mono`, `costly_duty_not_strict`) and the core's `Windfalls` (the adopted rule on
unentitled gains).

**What is derived** (every chooser unless marked; "given transfers" means under the core's one transfers premise,
`Contract.Transfers`, read as the price and terms between the parties moving value between them).

1. Agency (004.09).
   - (a) Apparent authority by the least-cost avoider. `cheaper_avoider` (clean): putting the risk of a mistaken
     reliance on the party that avoids it more cheaply costs no more than either assignment.
     `cheaper_bearer_not_justified` (given transfers): the rule that puts the risk on the costlier avoider is not
     justified. Read: a principal that created the appearance of authority, or that controls an instrument, is bound;
     a third party that knew or should have known of the lack of authority is not protected.
   - (b) The agent beyond its authority. `agent_avoids_free` (clean): the agent knows its own authority, so it avoids
     the risk at no cost: it is the cheapest bearer. `expectation_whole`, `reliance_short`, `check_pays_iff`,
     `no_check_under_expectation` (clean): liability for the expectation leaves the third party whole whatever the
     agent's authority, so it wastes nothing on checks; liability for reliance alone leaves it short and makes it check
     whenever a check costs less than the shortfall.
   - (c) Fiduciary duty at `q·(1 + f)`. `fiduciary_deterred_iff` (`Corporations.divert_deterred_iff` for an agent):
     an agent is deterred from diverting exactly when `g ≤ q (1 + f)`; `disgorgement_only_iff`: disgorgement of the
     gain alone (`f = 0`) deters only when `g ≤ q`, so never where detection is unsure and the gain is the whole sum
     diverted; `least_fine_iff`: the least deterring fine is `g / q − 1`. A bad agent needs `g + μ`
     (`Corporations.bad_manager_threshold`). The veil chooses enforced duties where they cost less than the agency
     cost (`Corporations.Agency.superior`).
   - (d) AI agents. An AI that is not a being with standing holds no position: it is its controller's instrument, and
     the controller, as the cheaper avoider (it sets and controls the instrument's authority), is bound by its acts
     (`cheaper_bearer_not_justified` read with the principal as bearer; strict liability of the controller,
     `Lex.Torts` V60). An AI that is a being with standing is an agent like any other: no theorem of this module has a
     hypothesis on kind, and model G puts an AI in the agent's place (`Models.ai_agent_model`).
   - (e) Copies acting for opposed principals. Premise `BothSides`: a transfer between the principals that needs both
     agents (collusion: a good agent offers and accepts no side deal against its principal) and bites when both are
     bad. `BothSides.superior_of_together`: when the two agents are bad together, the rule that treats them as one
     agent for both sides (disclosure and both principals' consent, otherwise voidable) is superior (every chooser
     weakly, the cautious chooser strictly). `copies_superior`: copies of one lineage are bad together (premise L);
     `control_superior`: so are beings under common control in the core's sense (`Control.Same`). `no_transfer`: where
     the agents are never bad together (independent agents), the premise forces no transfer, so the rule protects
     nothing: it is common control that makes it bite (`Models.independent_agents_never_together`). Consistent with
     `Lex.Antitrust`'s rule (copies of one pricing AI under one controller are one seller) and core P3 with common
     control (`Contract.CheckedC`): a concurrence between holders under common control is no check.
2. Unjust enrichment (004.27).
   - (a) Mistaken payments. Premise `MistakenPayment` (the payee's receipt is unentitled: a windfall the veil does not
     count, `Windfalls`). `MistakenPayment.paretoBetter`, `.superior`, `.not_justified`: restitution is better for the
     payer and worse for no being: every chooser, with no hypothesis on chances. `change_of_position` (clean): a payee
     who in good faith disposed of part of the receipt keeps its entitled position only if restitution is limited to
     what remains.
   - (b) Unrequested benefits. `claim_le_contract`, `claim_forces_loss` (clean, Coase): a claim for a benefit conferred
     without request forces exchanges the recipient would refuse; where the parties could contract, no claim attains
     the contract outcome and a claim loses whenever the benefit is worth less to the recipient than it cost.
     `unrequested_not_justified` (given transfers): the law with the claim is not justified.
   - (c) Emergencies. `emergency_claim_gains`, `emergency_needs_interest`, `interest_ge_claim`, `interest_efficient`
     (clean): where no contract can be made, a claim for the cost induces interventions worth more than they cost; it
     must be limited to interventions in the principal's (presumed) interest, and so limited it attains the contract
     outcome.
3. Rescue (004.28).
   - (a) The duty of easy rescue: `easy_rescue` (`CriminalGeneral.EasyRescue`, every chooser). A duty beyond easy
     rescue fails the freedom step (`CriminalGeneral.costly_duty_not_strict`). A rescue forced on a competent being
     that refuses it protects no one (premise P0) and breaks the rule against hard paternalism: `forced_rescue_fails`.
   - (b) Salvage (Landes and Posner 1978). `attempts_iff`, `value_reward_efficient`, `reward_both_gain`,
     `least_reward_within_cap` (clean): a reward induces exactly the rescues whose expected cost it covers; the least
     such reward is `c / π`, below the value saved whenever the rescue is efficient; any reward between the two leaves
     rescuer and rescued no worse off. Premise `RewardedRescue`; `RewardedRescue.superior`, `.not_justified`: every
     chooser, with no hypothesis on chances, so it covers the rescue of an animal (paid by its keeper or trustee),
     which `EasyRescue` does not.
   - (c) Reimbursement (BGB 683, C. civ. 1301-2). Premise `Reimbursement`; `Reimbursement.superior`: reimbursing the
     rescuer's reasonable expenses by the rescued is superior (every chooser weakly, the cautious chooser strictly).
     `reimbursed_sanction`, `fully_reimbursed` (clean): reimbursement lowers the least sanction that makes rescue pay
     from `c / p` to `(c − e) / p`.

**Premises introduced**, each shown consistent in a model in which every axiom of `Lex.Axioms` and G3 hold:
- `JointCost` (`Contract.JointCost`) for authority: `Models.authority_model`, `Models.ai_agent_model`; transfers needed:
  `ContractsII.Models.hadley_no_transfers`.
- `BothSides`: `Models.double_agency_model` (a lineage of two AI copies on both sides, premise L); common control
  needed: `BothSides.no_transfer` with `Models.independent_agents_never_together`.
- `MistakenPayment`: `Models.restitution_model`; the windfall reading needed: `Models.windfall_needed` (if the payee's
  receipt counts, the veil rejects restitution from a poorer payee).
- The claim's `JointCost`: `Models.unrequested_model`.
- `RewardedRescue`: `Models.salvage_model`. `Reimbursement`: `Models.reimbursement_model`.

**Not derivable, and the suggested rank** (no rule is added above the veil):
- Without transfers the choosers split on the authority and claim rules (`ContractsII.Models.hadley_no_transfers`):
  DEFAULT the cheaper rule (the utilitarian's), as in `Lex.ContractsII`.
- Tort damages for a mere failure of easy rescue (beyond the fine of CriminalGeneral R8): not derived; DEFAULT none.
- The good copy acting for both sides without collusion: the veil is silent (a transfer between equals); the rule of
  disclosure and consent is chosen for the bad case (`BothSides`) and is costless otherwise.
- The level of a salvage reward inside `[c / π, H]`: the legislature's or the court's (step 6).

**Choices made.** O1 apparent authority by the least-cost avoider;
O2 the agent without authority liable for the expectation, strictly, unless the third party knew or should have known;
O3 fiduciary breach answered by disgorgement plus a fine making `q (1 + f) ≥ g`; O4 an AI without standing is its
controller's instrument, an AI with standing an agent like any other; O5 copies, and beings under one controller,
acting on both sides count as one agent for both: only with disclosure and both principals' consent, otherwise
voidable; O6 restitution of mistaken payments, the receipt read as an unentitled windfall (an extension of the
adopted windfall rule), limited by good-faith change of position; O7 no claim for unrequested
benefits where contracting was possible; in emergencies reimbursement for interventions in the presumed interest;
O8 the duty of easy rescue (it decides against the common law's "no duty to rescue"), never against a competent
refusal; O9 a salvage reward for costly rescue between the expected cost and the value saved; O10 reasonable expenses
reimbursed.
-/
import Lex.ContractsII
import Lex.CriminalGeneral

open Finset Filter

namespace Lex.Obligations

open Contract (not_justified_of_superior superior_of_paretoBetter not_justified_of_better exists_bad superior_irrefl
  superior_asymm Transfers JointCost paretoBetter_of_pair)
open Torts (bearerCost bearerCost_le)

/-! ## 1. Agency (004.09) -/

/-! ### (a, b) Authority and the least-cost avoider (clean) -/

section AgencyClean

/-- **(a) The risk of a mistaken reliance on the cheaper avoider (clean, Posner and Rosenfield).** A third party may
rely on an appearance of authority that is false, losing `L` with chance `q`. The principal can avoid it at the cost
`kP` (not creating the appearance, revoking it publicly, controlling its instrument); the third party at the cost `kT`
(asking, checking a register). Each bearer either prevents the loss or insures it (`bearerCost`, I1). Putting the risk
on the cheaper avoider costs no more than putting it on either party. Read: apparent authority binds the principal
where the principal is the cheaper avoider, and not where the third party knew or should have known. -/
theorem cheaper_avoider {kP kT q L η : ℝ} (hqL : 0 ≤ q * L) :
    bearerCost (min kP kT) q L η ≤ bearerCost kP q L η ∧ bearerCost (min kP kT) q L η ≤ bearerCost kT q L η :=
  ⟨bearerCost_le (min_le_left _ _) le_rfl hqL, bearerCost_le (min_le_right _ _) le_rfl hqL⟩

/-- **(b) The agent knows its own authority, so it bears the risk at no cost (clean).** If insuring the loss costs a
nonnegative amount, a bearer that prevents it for nothing (the agent, who need only not claim authority it lacks) has
cost `0`, no more than any third party with a nonnegative cost of checking. -/
theorem agent_avoids_free {kT q L η : ℝ} (hkT : 0 ≤ kT) (hq : 0 ≤ q * L * (1 + η)) :
    bearerCost 0 q L η = 0 ∧ bearerCost 0 q L η ≤ bearerCost kT q L η := by
  unfold bearerCost
  rw [min_eq_left hq]
  exact ⟨rfl, le_min hkT hq⟩

/-- What a third party can expect from a deal worth `E` to it, made with a being that claims authority, when the
claim is false with chance `m` and a false claim leaves it the damages `D` from the agent. -/
def tpExpect (m E D : ℝ) : ℝ := (1 - m) * E + m * D

/-- **(b) Liability for the expectation leaves the third party whole** whatever the chance of a false claim. -/
theorem expectation_whole (m E : ℝ) : tpExpect m E E = E := by
  unfold tpExpect
  ring

/-- **(b) Liability for reliance alone leaves it short** wherever false claims occur and reliance falls below the
expectation. -/
theorem reliance_short {m E D : ℝ} (hm : 0 < m) (hD : D < E) : tpExpect m E D < E := by
  unfold tpExpect
  nlinarith

/-- **(b) A third party checks the agent's authority exactly when the check costs less than its expected
shortfall** (I1): a check at cost `k` secures `E`. -/
theorem check_pays_iff {m E D k : ℝ} : tpExpect m E D < E - k ↔ k < m * (E - D) := by
  unfold tpExpect
  constructor <;> intro h <;> nlinarith

/-- **(b) Under liability for the expectation no check pays**: the third party spends nothing on checks the agent,
the cheapest bearer, makes unnecessary. -/
theorem no_check_under_expectation {m E k : ℝ} (hk : 0 ≤ k) : ¬ tpExpect m E E < E - k := by
  rw [expectation_whole]
  linarith

end AgencyClean

/-! ### (c) Fiduciary duty at `q·(1 + f)` (clean, from `Lex.Corporations`) -/

section Fiduciary

/-- **(c) An agent's fiduciary duty deters diversion exactly when the expected sanction covers its gain.** An agent
that can divert up to `D > 0` from its principal gains `g` per unit; with the chance `q` that the diversion is found
and proven, it returns what it took and pays a fine, `(1 + f)` per unit. Diverting nothing is its best choice iff
`g ≤ q (1 + f)` (`Corporations.divert_deterred_iff`, read for any agent of any kind). -/
theorem fiduciary_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Corporations.divert_deterred_iff hD

/-- **(c) Disgorgement alone deters only where detection outruns the gain.** With no fine (`f = 0`) the agent is
deterred iff `g ≤ q`: an agent that keeps the whole sum it diverts (`g = 1`) is deterred only if it is found out for
sure. Restitution of the gain is not enough. -/
theorem disgorgement_only_iff {g q D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q 0 d ≤ Corporations.divert g q 0 0) ↔ g ≤ q := by
  rw [Corporations.divert_deterred_iff hD]
  simp

/-- **(c) The least deterring fine is `g / q − 1`** per unit diverted (for a detection chance `q > 0`). -/
theorem least_fine_iff {g q f : ℝ} (hq : 0 < q) : g ≤ q * (1 + f) ↔ g / q - 1 ≤ f := by
  have e : g / q - 1 ≤ f ↔ g / q ≤ 1 + f := by constructor <;> intro h <;> linarith
  rw [e, div_le_iff₀ hq, mul_comm]

end Fiduciary

/-! ### (a, b, d) The veil: the cheaper bearer, given transfers -/

section AgencyVeil

variable {W : World} {C : Contract W}

/-- **The rule that puts a risk on the costlier avoider is not justified, given transfers (every chooser).** Two
parties `x`, `y` (principal and third party; or agent and third party) get together a common amount less a joint
cost: `cE` under the rule `lE` that puts the risk on the costlier avoider, `cB < cE` under the rule `lB` that puts it
on the cheaper (`Contract.JointCost`); every other being is no worse off under `lB`; the terms between them can
move value (`Transfers C {x, y}`). Then `lE` is not justified (`JointCost.not_justified`). Readings: (a) apparent
authority binds the principal that is the cheaper avoider; (b) the agent beyond its authority is liable to the third
party (`agent_avoids_free`); (d) the controller of an AI instrument is bound by its acts. -/
theorem cheaper_bearer_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law} {κ : C.State → ℝ}
    {cE cB : ℝ} (h : JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB)) (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : lB ∈ C.feasible) (hlt : cB < cE) (s₀ : C.State) : ¬ C.Justified lE :=
  h.not_justified hxy hT hf (fun _ => hlt.le) ⟨s₀, hlt⟩

end AgencyVeil

/-! ### (e) Copies acting for opposed principals: common control -/

section BothSides

variable {W : World} {C : Contract W}

/-- **Premise: a collusive transfer between opposed principals.** The agents `a₁` (for the principal `y`) and `a₂`
(for the principal `x`) negotiate a deal. Under the law `lI` they may act although they are under common control;
under `lC` they count as one agent for both sides and may act only with disclosure and both principals' consent
(otherwise the deal is voidable), which in effect gives each principal its own independent agent. Under `lI` the deal
moves `t s ≥ 0` from `y` to `x` without crossing (`means`); `lC` undoes it; no other being is better off under `lI`.
The transfer needs both agents (`collusion`: a good agent neither offers nor accepts a side deal against its
principal; harm by one bad agent alone is the fiduciary case, section (c)), and bites when both are bad (`bites`). -/
structure BothSides (C : Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ) : Prop where
  winner : ∀ s, C.welfare lC s x = C.welfare lI s x - t s
  loser : ∀ s, C.welfare lC s y = C.welfare lI s y + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lI s y ≤ C.welfare lI s x - t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lI s b ≤ C.welfare lC s b
  collusion : ∀ s, 0 < t s → C.bad s a₁ ∧ C.bad s a₂
  bites : ∀ s, C.bad s a₁ → C.bad s a₂ → 0 < t s ∧ C.welfare lI s y + t s ≤ C.welfare lI s x - t s

variable {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}

/-- **(e) Agents bad together: one agent for both sides (every chooser weakly, the cautious chooser strictly).** If
`a₂` is bad whenever `a₁` is, G2 gives a state in which both are, and there the transfer bites; so the rule of
disclosure and consent is superior (`Contract.transfer_superior`). The utilitarian is indifferent: the strictness comes
from the cautious choosers. -/
theorem BothSides.superior_of_together (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (ha : W.actor a₁) (htog : ∀ s, C.bad s a₁ → C.bad s a₂) : C.Superior lC lI := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) ha
  exact Contract.transfer_superior hxy hch h.winner h.loser h.nonneg h.means h.rest ⟨s, h.bites s hs (htog s hs)⟩

/-- **(e) Copies of one lineage on both sides count as one agent** (premise L, `Corporations.LineageControl`: the
copies are bad together). -/
theorem BothSides.copies_superior (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hL : Corporations.LineageControl C) (hlin : W.lineage a₁ = W.lineage a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun s hs => (hL.together s a₁ a₂ hlin).1 hs

/-- **(e) So do any two beings under common control** in the core's sense (`Control.Same`: copies of one lineage, or
one controller), where each being is bad exactly when its controller is (`Corporations.LineageControl.same_bad`).
The hypothesis `hown` (each being bad exactly when its controller is) is a reading of the core's premise C,
`Corporations.ControlTogether` (beings under common control are bad together); the statement is unchanged. -/
theorem BothSides.control_superior (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hL : Corporations.LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) (hS : K.Same a₁ a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun s hs => (Corporations.LineageControl.same_bad hL K hown hS s).1 hs

/-- **(e) The contract under the veil rejects letting copies act for both sides without disclosure and consent**,
where the rule is feasible. -/
theorem BothSides.copies_not_justified (h : BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hL : Corporations.LineageControl C) (hlin : W.lineage a₁ = W.lineage a₂)
    (ha : W.actor a₁) (hf : lC ∈ C.feasible) : ¬ C.Justified lI :=
  not_justified_of_superior hf (h.copies_superior hxy hch hL hlin ha)

/-- **(e) Independent agents: the rule protects nothing.** Where the two agents are never bad together (independent
agents, at most one bad actor in a state), the premise forces no transfer: both principals fare alike under either
law. The rule bites through common control, and only through it. -/
theorem BothSides.no_transfer (h : BothSides C a₁ a₂ x y lI lC t) (hno : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂))
    (s : C.State) : C.welfare lC s x = C.welfare lI s x ∧ C.welfare lC s y = C.welfare lI s y := by
  have ht : t s = 0 := by
    rcases (h.nonneg s).lt_or_eq with hp | he
    · exact absurd (h.collusion s hp) (hno s)
    · exact he.symm
  exact ⟨by rw [h.winner, ht, sub_zero], by rw [h.loser, ht, add_zero]⟩

end BothSides

/-! ## 2. Unjust enrichment (004.27) -/

section Enrichment

variable {W : World} {C : Contract W}

/-- **Premise: a mistaken payment.** By mistake the payer `x` paid `t s ≥ 0` to the payee `y`. Under `lR` it is
restored, under `lN` not: the payer gets `t s` more under `lR`; the payee gets `t s` more under `lN` by its own lights
(`gets`), and that amount is unentitled (`unentitled`: a windfall the veil does not count, `Windfalls`, extending the
adopted rule on gains from a court's error to gains from another's mistake); no other being is better off under `lN`;
and some payment is made. -/
structure MistakenPayment (C : Contract W) (F : Windfalls C) (x y : W.Being) (lN lR : C.Law) (t : C.State → ℝ) :
    Prop where
  payer : ∀ s, C.welfare lR s x = C.welfare lN s x + t s
  nonneg : ∀ s, 0 ≤ t s
  gets : ∀ s, F.gets lN s y = F.gets lR s y + t s
  unentitled : ∀ s, F.windfall lN s y = F.windfall lR s y + t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lR s b
  occurs : ∃ s, 0 < t s

variable {F : Windfalls C} {x y : W.Being} {lN lR : C.Law} {t : C.State → ℝ}

/-- The payee's counted welfare is the same under either law: what restitution takes from it was never counted. -/
theorem MistakenPayment.payee_eq (h : MistakenPayment C F x y lN lR t) (s : C.State) :
    C.welfare lN s y = C.welfare lR s y := by
  rw [F.welfare_eq, F.welfare_eq, h.gets, h.unentitled]
  ring

/-- **(a) Restitution of a mistaken payment is better for some being and worse for none** (by the core's
`Contract.paretoBetter_of_pair`: the payer gains, the payee's counted welfare is unchanged). -/
theorem MistakenPayment.paretoBetter (h : MistakenPayment C F x y lN lR t) : C.ParetoBetter lR lN :=
  paretoBetter_of_pair (fun s => by rw [h.payer]; linarith [h.nonneg s]) (fun s => (h.payee_eq s).le) h.rest
    (h.occurs.imp fun s hs => Or.inl (by rw [h.payer]; linarith))

/-- **(a) Restitution is superior (every chooser, strictly; no hypothesis on chances).** -/
theorem MistakenPayment.superior (h : MistakenPayment C F x y lN lR t) : C.Superior lR lN :=
  superior_of_paretoBetter h.paretoBetter

/-- **(a) The contract under the veil rejects leaving a mistaken payment with the payee**, where restitution is
feasible. -/
theorem MistakenPayment.not_justified (h : MistakenPayment C F x y lN lR t) (hf : lR ∈ C.feasible) :
    ¬ C.Justified lN :=
  not_justified_of_superior hf h.superior

/-- **(a) Change of position (clean).** A payee that received `t` and in good faith disposed of `d > 0` of it, with no
value left to it, keeps its entitled position `base` if restitution is limited to what remains, `t − d`, and falls
below it if the whole `t` is restored. The rest of the loss, `d`, stays with the payer, who could avoid the mistake
(`cheaper_avoider`). -/
theorem change_of_position {base t d : ℝ} (hd : 0 < d) :
    base + t - d - (t - d) = base ∧ base + t - d - t < base :=
  ⟨by ring, by linarith⟩

end Enrichment

/-! ### (b, c) Unrequested benefits and emergencies (clean, Coase) -/

section Unrequested

/-- **The joint surplus under a claim for unrequested benefits.** A being can confer on another a benefit worth `v` to
the recipient at the cost `c`; a court would award the conferrer `m` (the benefit's market value, which cannot see
`v`). A self-interested conferrer confers when `c ≤ m` (I1), whatever `v`. -/
noncomputable def claimSurplus (v c m : ℝ) : ℝ := if c ≤ m then v - c else 0

/-- **The joint surplus without a claim, where the parties can contract**: a benefit is conferred by agreement exactly
when it is worth its cost to the recipient (Coase). -/
noncomputable def contractSurplus (v c : ℝ) : ℝ := max (v - c) 0

/-- **(b) No claim does at least as well as a claim, where contracting is possible.** -/
theorem claim_le_contract (v c m : ℝ) : claimSurplus v c m ≤ contractSurplus v c := by
  unfold claimSurplus contractSurplus
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **(b) A claim forces exchanges the recipient would refuse.** Where the benefit is worth less to the recipient than
it costs, and the court's award covers the cost, the claim induces the conferral and loses `c − v`. -/
theorem claim_forces_loss {v c m : ℝ} (hvc : v < c) (hcm : c ≤ m) : claimSurplus v c m < contractSurplus v c := by
  unfold claimSurplus contractSurplus
  rw [ite_eq_left hcm, max_eq_right (by linarith)]
  linarith

/-- **(c) In an emergency no contract can be made.** Without a claim a self-interested being confers nothing at a cost
(joint surplus `0`); a claim for the cost induces every intervention worth more than it costs. -/
theorem emergency_claim_gains {v c m : ℝ} (hcm : c ≤ m) (hcv : c < v) : 0 < claimSurplus v c m := by
  unfold claimSurplus
  rw [ite_eq_left hcm]
  linarith

/-- **(c) ... but an unlimited claim also induces interventions worth less than they cost.** -/
theorem emergency_needs_interest {v c m : ℝ} (hcm : c ≤ m) (hvc : v < c) : claimSurplus v c m < 0 := by
  unfold claimSurplus
  rw [ite_eq_left hcm]
  linarith

/-- **The joint surplus under a claim limited to interventions in the principal's (presumed) interest** (BGB 683,
C. civ. 1301-2): the intervener is reimbursed only where the intervention is worth its cost to the principal. -/
noncomputable def interestSurplus (v c m : ℝ) : ℝ := if c ≤ m ∧ c ≤ v then v - c else 0

/-- **(c) The limited claim never loses, and does at least as well as the unlimited one.** -/
theorem interest_ge_claim (v c m : ℝ) : 0 ≤ interestSurplus v c m ∧ claimSurplus v c m ≤ interestSurplus v c m := by
  unfold interestSurplus claimSurplus
  constructor
  · split_ifs with h
    · linarith [h.2]
    · exact le_rfl
  · by_cases h1 : c ≤ m
    · by_cases h2 : c ≤ v
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2]
        linarith
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]

/-- **(c) Where the award covers the cost, the limited claim attains the contract outcome** that an emergency made
impossible. -/
theorem interest_efficient {v c m : ℝ} (hcm : c ≤ m) : interestSurplus v c m = contractSurplus v c := by
  unfold interestSurplus contractSurplus
  by_cases h : c ≤ v
  · rw [ite_eq_left ⟨hcm, h⟩, max_eq_left (by linarith)]
  · rw [ite_eq_right fun h' => h h'.2, max_eq_right (by linarith)]

variable {W : World} {C : Contract W}

/-- **(b) The contract under the veil rejects a claim for unrequested benefits where the parties could contract
(every chooser, given transfers).** If the claim law `lC` and the law without it `lN` differ for the conferrer `x` and
the recipient `y` only by their joint surplus (`JointCost` with common amount `0` and costs the negated surpluses),
and some conferral is worth less to the recipient than it costs while the award covers the cost, `lC` is not
justified. -/
theorem unrequested_not_justified [DecidableEq W.Being] {x y : W.Being} {lC lN : C.Law} {v c m : ℝ}
    (h : JointCost C x y lC lN (fun _ => 0) (fun _ => - claimSurplus v c m) (fun _ => - contractSurplus v c))
    (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lN ∈ C.feasible) (hvc : v < c) (hcm : c ≤ m) (s₀ : C.State) :
    ¬ C.Justified lC :=
  h.not_justified hxy hT hf (fun _ => neg_le_neg (claim_le_contract v c m))
    ⟨s₀, neg_lt_neg (claim_forces_loss hvc hcm)⟩

end Unrequested

/-! ## 3. Rescue (004.28) -/

section Rescue

variable {W : World} {C : Contract W}

/-- **(a) The duty of easy rescue (every chooser weakly, the utilitarian strictly)**, `Lex.CriminalGeneral`'s premise
R read for the civil side: behind the veil one may be the being in peril or the bystander; a rescue that costs the
rescuer no more than it saves the victim, who unrescued is no better off than the rescuer, is chosen, and no duty is
not justified. -/
theorem easy_rescue {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.noDuty_not_justified hD⟩

/-- **(a) No rescue forced on a competent being that refuses it.** If the law `l` curtails the liberty `z` of the
being `b` in peril to refuse rescue, and lifting the curtailment leaves every other being no worse off and `b` no
worse off wherever it cannot judge its own good (premise P0, `Lineages.ProtectsNoOne`: a refusal after the soft
measures), the curtailment fails the cascade's freedom step and the rule against hard paternalism
(`Lineages.ban_fails`). The duty of easy rescue stops at a competent refusal. -/
theorem forced_rescue_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : lift l b z ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C compt l (lift l b z) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  Lineages.ban_fails hz hf hp

end Rescue

/-! ### (b) Salvage: Landes and Posner (1978) (clean) -/

section Salvage

/-- A self-interested being attempts a rescue that costs it `c` and succeeds with chance `π` when the reward on
success, `R`, covers the cost in expectation (I1; ties go to the rescue). -/
def Attempts (π R c : ℝ) : Prop := c ≤ π * R

/-- **(b) The least reward that induces a rescue is its expected cost `c / π`.** -/
theorem attempts_iff {π R c : ℝ} (hπ : 0 < π) : Attempts π R c ↔ c / π ≤ R := by
  unfold Attempts
  rw [div_le_iff₀ hπ, mul_comm]

/-- **(b) A reward equal to the value saved induces exactly the efficient rescues**: those whose expected saving
`π H` covers their cost. -/
theorem value_reward_efficient {π H c : ℝ} : Attempts π H c ↔ c ≤ π * H := Iff.rfl

/-- **(b) A reward between the expected cost and the value saved leaves both no worse off**: the rescuer expects
`π R − c ≥ 0`, the rescued `π (H − R) ≥ 0` against no rescue. -/
theorem reward_both_gain {π R c H : ℝ} (hπ : 0 ≤ π) (hatt : Attempts π R c) (hRH : R ≤ H) :
    0 ≤ π * R - c ∧ 0 ≤ π * (H - R) :=
  ⟨by unfold Attempts at hatt; linarith, mul_nonneg hπ (by linarith)⟩

/-- **(b) The least reward lies within the cap whenever the rescue is efficient**: `c / π ≤ H`. So a reward that never
exceeds the value saved can induce every efficient rescue. -/
theorem least_reward_within_cap {π c H : ℝ} (hπ : 0 < π) (heff : c ≤ π * H) : c / π ≤ H :=
  (attempts_iff hπ).1 heff

end Salvage

section SalvageVeil

variable {W : World} {C : Contract W}

/-- **Premise: a rewarded rescue.** Under `lR` a rescuer `r` that saves `v` is paid a reward between its cost and the
value saved; under `lN` no reward is paid and, the rescue being too costly for a duty (`CriminalGeneral.costly_duty_not_strict`),
none is made. The rescuer attempts only where the reward covers its cost (I1), so it is never worse off; the rescued
pays no more than it is saved, so neither is it; nobody else is worse off; and some rescue saves. -/
structure RewardedRescue (C : Contract W) (r v : W.Being) (lN lR : C.Law) : Prop where
  rescuer : ∀ s, C.welfare lN s r ≤ C.welfare lR s r
  victim : ∀ s, C.welfare lN s v ≤ C.welfare lR s v
  rest : ∀ s b, b ≠ r → b ≠ v → C.welfare lN s b ≤ C.welfare lR s b
  saves : ∃ s, C.welfare lN s v < C.welfare lR s v

variable {r v : W.Being} {lN lR : C.Law}

/-- **(b) A salvage reward is better for some being and worse for none** (by the core's
`Contract.paretoBetter_of_pair` for the pair rescuer and rescued). -/
theorem RewardedRescue.paretoBetter (h : RewardedRescue C r v lN lR) : C.ParetoBetter lR lN :=
  paretoBetter_of_pair h.rescuer h.victim h.rest (h.saves.imp fun _ hs => Or.inr hs)

/-- **(b) The salvage reward is superior (every chooser, strictly).** No hypothesis on the beings' chances: it holds
for the rescue of an animal (the reward paid by its keeper or trustee), which the duty of easy rescue does not
cover. -/
theorem RewardedRescue.superior (h : RewardedRescue C r v lN lR) : C.Superior lR lN :=
  superior_of_paretoBetter h.paretoBetter

/-- **(b) The contract under the veil rejects leaving costly rescue unrewarded**, where the reward is feasible. -/
theorem RewardedRescue.not_justified (h : RewardedRescue C r v lN lR) (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf h.superior

/-- **Premise: reimbursement of the rescuer's expenses.** A rescue is made under either law; under `lE` the rescued
`v` reimburses the rescuer `r` its reasonable expenses `e s ≥ 0`, under `lN` not. The rescuer, having borne the
expenses, is no better off than the rescued after reimbursing them (`means`: the rescue saved the victim more than it
cost), nobody else is worse off, and some expense is reimbursed without the rescuer overtaking the rescued. -/
structure Reimbursement (C : Contract W) (r v : W.Being) (lN lE : C.Law) (e : C.State → ℝ) : Prop where
  rescuer : ∀ s, C.welfare lE s r = C.welfare lN s r + e s
  victim : ∀ s, C.welfare lE s v = C.welfare lN s v - e s
  nonneg : ∀ s, 0 ≤ e s
  means : ∀ s, C.welfare lN s r ≤ C.welfare lN s v - e s
  rest : ∀ s b, b ≠ v → b ≠ r → C.welfare lN s b ≤ C.welfare lE s b
  occurs : ∃ s, 0 < e s ∧ C.welfare lN s r + e s ≤ C.welfare lN s v - e s

/-- **(c) Reimbursement is superior (every chooser weakly, the cautious chooser strictly).** It moves the expense from
the rescuer, who bore it, to the rescued, who was saved more (`Contract.transfer_superior`). -/
theorem Reimbursement.superior {lE : C.Law} {e : C.State → ℝ} (h : Reimbursement C r v lN lE e) (hvr : v ≠ r)
    (hch : C.chance v = C.chance r) : C.Superior lE lN :=
  Contract.transfer_superior hvr hch h.victim h.rescuer h.nonneg h.means h.rest h.occurs

/-- **(c) ... and the contract under the veil rejects leaving the expenses with the rescuer**, where reimbursement
is feasible. -/
theorem Reimbursement.not_justified {lE : C.Law} {e : C.State → ℝ} (h : Reimbursement C r v lN lE e) (hvr : v ≠ r)
    (hch : C.chance v = C.chance r) (hf : lE ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (h.superior hvr hch)

/-- **(c) Reimbursement lowers the least sanction that makes rescue pay** from `c / p` to `(c − e) / p`
(`CriminalGeneral.least_rescue_mono`). -/
theorem reimbursed_sanction {c e p : ℝ} (hp : 0 < p) (he : 0 ≤ e) : (c - e) / p ≤ c / p :=
  CriminalGeneral.least_rescue_mono hp (by linarith)

/-- **(c) A rescuer reimbursed in full rescues without any sanction** (any nonnegative sanction suffices). -/
theorem fully_reimbursed {c p S : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) : CriminalGeneral.Rescues (c - c) p S := by
  show c - c ≤ p * S
  rw [sub_self]
  exact mul_nonneg hp hS

end SalvageVeil

/-! ## 4. Models: every axiom of `Lex.Axioms` holds, and G3

Models A, G, R, R2, U, S, E: three beings, an individual (`0`), an AI (`1`, in a robot) and a merged being (`2`, in
cyberspace), three equally likely states, the being of the same index bad in each (`Worlds.Kinds.worldK`,
`Worlds.Kinds.mkF`, `mkP` with transfers in the pair `{0, 1}`). Model D: `Lineages.M`'s world, three individuals
and an AI with two copies (`3`, `4`), four states, one lineage bad in each (premise L and G3). -/

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkP mkP_transfers pW mk_badMinority)

/-! ### Model A: apparent authority -/

/-- The base of model A. Without apparent authority (`false`) the third party `1` (an AI) bears the risk of a false
appearance of authority, at a joint cost `3`; with it (`true`) the principal `0`, who created the appearance, bears it
at `1`. The common amount is `10`. -/
noncomputable def aBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else if b = 1 then 3 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

/-- **Model A: apparent authority binds the cheaper avoider** (`JointCost` with transfers consistent; the rule
without apparent authority is not justified; G3). -/
theorem authority_model :
    JointCost (mkP aBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) ∧
      ¬ (mkP aBase).Justified (false, 0) ∧ BadMinority (mkP aBase) := by
  have hJ : JointCost (mkP aBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW aBase (false, 0) s 0 + pW aBase (false, 0) s 1 = 10 - 3
      norm_num [pW, aBase]
    · show pW aBase (true, 0) s 0 + pW aBase (true, 0) s 1 = 10 - 1
      norm_num [pW, aBase]
    · show pW aBase (false, 0) s b ≤ pW aBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, aBase]
  exact ⟨hJ, cheaper_bearer_not_justified hJ (by decide) (mkP_transfers aBase) (Set.mem_univ _) (by norm_num) 0,
    mk_badMinority⟩

/-! ### Model G: an AI agent beyond its authority -/

/-- The base of model G. The agent `1` is an AI. Without its liability (`false`) the third party `0`, an individual,
bears the risk that the agent lacks authority, at a joint cost `2` (checking); with it (`true`) the agent, who knows
its authority, bears it at no cost. The common amount is `10`. -/
noncomputable def gBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 3 else if b = 1 then 5 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 5 else 0

/-- **Model G: an AI agent is an agent like any other.** The agent is an AI (`kind 1 = ai`); its liability to the
third party is chosen, the rule without it is not justified; G3. -/
theorem ai_agent_model :
    worldK.kind 1 = .ai ∧
      JointCost (mkP gBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 2) (fun _ => 0) ∧
      ¬ (mkP gBase).Justified (false, 0) ∧ BadMinority (mkP gBase) := by
  have hJ : JointCost (mkP gBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 2) (fun _ => 0) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW gBase (false, 0) s 0 + pW gBase (false, 0) s 1 = 10 - 2
      norm_num [pW, gBase]
    · show pW gBase (true, 0) s 0 + pW gBase (true, 0) s 1 = 10 - 0
      norm_num [pW, gBase]
    · show pW gBase (false, 0) s b ≤ pW gBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, gBase]
  exact ⟨rfl, hJ, cheaper_bearer_not_justified hJ (by decide) (mkP_transfers gBase) (Set.mem_univ _)
    (by norm_num) 0, mk_badMinority⟩

/-! ### Model R: restitution of a mistaken payment -/

/-- Counted welfare in model R. In the state `0` the payer `0` pays `1` to the payee `1` by mistake: without
restitution (`false`) the payer has `3`, otherwise `4`; the payee's receipt is not counted. -/
noncomputable def rW (l : Bool) (s : Fin 3) (b : B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 3 else 4) else 0

/-- The payee's unentitled receipt in model R. -/
noncomputable def rWf (l : Bool) (s : Fin 3) (b : B) : ℝ := if l = false ∧ s = 0 ∧ b = 1 then 1 else 0

/-- The mistaken payment of model R. -/
noncomputable def rt (s : Fin 3) : ℝ := if s = 0 then 1 else 0

/-- **Model R.** -/
noncomputable abbrev cR : Contract worldK := mkF Bool Set.univ rW fun _ _ _ => True

/-- The windfalls of model R: the payee gets its counted welfare plus the unentitled receipt. -/
noncomputable def rF : Windfalls cR where
  gets l s b := rW l s b + rWf l s b
  windfall := rWf
  windfall_nonneg l s b := by unfold rWf; split_ifs <;> norm_num
  welfare_eq l s b := by
    show rW l s b = rW l s b + rWf l s b - rWf l s b
    ring

/-- **Model R: `MistakenPayment` is consistent**; restitution is justified, no restitution is not; G3. -/
theorem restitution_model :
    MistakenPayment cR rF 0 1 false true rt ∧ ¬ cR.Justified false ∧ cR.Justified true ∧ BadMinority cR := by
  have hM : MistakenPayment cR rF 0 1 false true rt := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, by norm_num [rt]⟩⟩
    · show rW true s 0 = rW false s 0 + rt s
      fin_cases s <;> norm_num [rW, rt]
    · unfold rt; split_ifs <;> norm_num
    · show rW false s 1 + rWf false s 1 = rW true s 1 + rWf true s 1 + rt s
      fin_cases s <;> norm_num [rW, rWf, rt]
    · show rWf false s 1 = rWf true s 1 + rt s
      fin_cases s <;> norm_num [rWf, rt]
    · show rW false s b ≤ rW true s b
      simp [rW, hb0]
  refine ⟨hM, hM.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hM.paretoBetter.1 s b
  · exact superior_irrefl _

/-- Welfare in model R2: the same payment, the payee's receipt counted. -/
noncomputable def rW2 (l : Bool) (s : Fin 3) (b : B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 3 else 4) else if b = 1 ∧ l = false ∧ s = 0 then 1 else 0

/-- **Model R2.** -/
noncomputable abbrev cR2 : Contract worldK := mkF Bool Set.univ rW2 fun _ _ _ => True

/-- **The windfall reading is needed.** If the payee's receipt counts (model R2, G3), restitution from a payee poorer
than the payer is a regressive transfer, and the veil rejects it (`Contract.transfer_superior`): no restitution is
superior, restitution is not justified. Restitution of mistaken payments rests on reading the receipt as unentitled,
an extension of the adopted windfall rule. -/
theorem windfall_needed : cR2.Superior false true ∧ ¬ cR2.Justified true ∧ BadMinority cR2 := by
  have hs : cR2.Superior false true := by
    refine Contract.transfer_superior (x := 0) (y := 1) (t := rt) (by decide) rfl (fun s => ?_) (fun s => ?_)
      (fun s => ?_) (fun s => ?_) (fun s b hb0 hb1 => ?_) ⟨0, ?_⟩
    · show rW2 false s 0 = rW2 true s 0 - rt s
      fin_cases s <;> norm_num [rW2, rt]
    · show rW2 false s 1 = rW2 true s 1 + rt s
      fin_cases s <;> norm_num [rW2, rt]
    · unfold rt; split_ifs <;> norm_num
    · show rW2 true s 1 ≤ rW2 true s 0 - rt s
      fin_cases s <;> norm_num [rW2, rt]
    · show rW2 true s b ≤ rW2 false s b
      simp [rW2, hb0, hb1]
    · show 0 < rt 0 ∧ rW2 true 0 1 + rt 0 ≤ rW2 true 0 0 - rt 0
      norm_num [rW2, rt]
  exact ⟨hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

/-! ### Model U: a claim for an unrequested benefit -/

/-- The base of model U. Under the claim (`false`) the conferrer `0` confers a benefit worth `1` to the recipient `1`
at the cost `2` and is awarded `2`: it nets `0`, the recipient `−1`. Without the claim (`true`) no contract is made,
since the benefit is worth less than its cost: both `0`. -/
noncomputable def uBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 1 then -1 else 0
  | true, _, _ => 0

/-- **Model U: the claim's `JointCost` is consistent, and the claim is not justified** (given transfers; G3). -/
theorem unrequested_model :
    JointCost (mkP uBase) 0 1 (false, 0) (true, 0) (fun _ => 0) (fun _ => - claimSurplus 1 2 2)
        (fun _ => - contractSurplus 1 2) ∧
      ¬ (mkP uBase).Justified (false, 0) ∧ BadMinority (mkP uBase) := by
  have hc : claimSurplus 1 2 2 = -1 := by norm_num [claimSurplus]
  have hk : contractSurplus 1 2 = 0 := by norm_num [contractSurplus]
  have hJ : JointCost (mkP uBase) 0 1 (false, 0) (true, 0) (fun _ => 0) (fun _ => - claimSurplus 1 2 2)
      (fun _ => - contractSurplus 1 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW uBase (false, 0) s 0 + pW uBase (false, 0) s 1 = 0 - - claimSurplus 1 2 2
      rw [hc]
      norm_num [pW, uBase]
    · show pW uBase (true, 0) s 0 + pW uBase (true, 0) s 1 = 0 - - contractSurplus 1 2
      rw [hk]
      norm_num [pW, uBase]
    · show pW uBase (false, 0) s b ≤ pW uBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, uBase]
  exact ⟨hJ, unrequested_not_justified hJ (by decide) (mkP_transfers uBase) (Set.mem_univ _) (by norm_num)
    (by norm_num) 0, mk_badMinority⟩

/-! ### Model S: a salvage reward -/

/-- Welfare in model S. In the state `0` the being `1` is in peril, losing `3`. Without a reward (`false`) no one
attempts the costly rescue. With it (`true`) the rescuer `0` rescues at the cost `1` and is paid `2`; the rescued
nets `−2`. -/
noncomputable def sW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 ∧ b = 1 then -3 else 0
  | true, s, b => if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then -2 else 0

/-- **Model S.** -/
noncomputable abbrev cS : Contract worldK := mkF Bool Set.univ sW fun _ _ _ => True

/-- **Model S: `RewardedRescue` is consistent**; the reward is justified, its absence is not; G3. -/
theorem salvage_model :
    RewardedRescue cS 0 1 false true ∧ ¬ cS.Justified false ∧ cS.Justified true ∧ BadMinority cS := by
  have hR : RewardedRescue cS 0 1 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, ?_⟩⟩
    · show sW false s 0 ≤ sW true s 0
      fin_cases s <;> norm_num [sW]
    · show sW false s 1 ≤ sW true s 1
      fin_cases s <;> norm_num [sW]
    · show sW false s b ≤ sW true s b
      simp [sW, hb0, hb1]
    · show sW false 0 1 < sW true 0 1
      norm_num [sW]
  refine ⟨hR, hR.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hR.paretoBetter.1 s b
  · exact superior_irrefl _

/-! ### Model E: reimbursement of a rescuer's expenses -/

/-- Welfare in model E. In the state `0` the rescuer `0` saves the being `1` at an expense `2`. Without reimbursement
(`false`) the rescuer ends at `−2` and the rescued at `2`; with it (`true`) both at `0`. -/
noncomputable def eW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 0 ∧ b = 0 then -2 else if s = 0 ∧ b = 1 then 2 else 0
  | true, _, _ => 0

/-- The expense reimbursed in model E. -/
noncomputable def eT (s : Fin 3) : ℝ := if s = 0 then 2 else 0

/-- **Model E.** -/
noncomputable abbrev cE : Contract worldK := mkF Bool Set.univ eW fun _ _ _ => True

/-- **Model E: `Reimbursement` is consistent**; reimbursement is superior, its absence not justified; G3. -/
theorem reimbursement_model :
    Reimbursement cE 0 1 false true eT ∧ cE.Superior true false ∧ ¬ cE.Justified false ∧ BadMinority cE := by
  have hR : Reimbursement cE 0 1 false true eT := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, ⟨0, ?_⟩⟩
    · show eW true s 0 = eW false s 0 + eT s
      fin_cases s <;> norm_num [eW, eT]
    · show eW true s 1 = eW false s 1 - eT s
      fin_cases s <;> norm_num [eW, eT]
    · unfold eT; split_ifs <;> norm_num
    · show eW false s 0 ≤ eW false s 1 - eT s
      fin_cases s <;> norm_num [eW, eT]
    · show eW false s b ≤ eW true s b
      simp [eW, hb0, hb1]
    · show 0 < eT 0 ∧ eW false 0 0 + eT 0 ≤ eW false 0 1 - eT 0
      norm_num [eW, eT]
  have hs : cE.Superior true false := hR.superior (by decide) rfl
  exact ⟨hR, hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

/-! ### Model D: copies of one AI acting for opposed principals -/

namespace D

open Lineages.M (world con badM linM chanceM)

/-- Suffering in model D. The principals are the individuals `0` and `1`; their agents the two copies `3` and `4` of
one AI. Each principal fares `−1` under a fair deal. Where the copies may act for both sides (`false`) and the lineage
is bad (the state `3`), the deal moves `1` from `0` to `1`. -/
def σD (l : Bool) (s : Fin 4) (b : Lineages.M.B) : ℝ :=
  if b = 0 then (if l = false ∧ s = 3 then 2 else 1) else if b = 1 then (if l = false ∧ s = 3 then 0 else 1) else 0

theorem σD_nonneg (l : Bool) (s : Fin 4) (b : Lineages.M.B) : 0 ≤ σD l s b := by
  unfold σD; split_ifs <;> norm_num

/-- **Model D.** -/
noncomputable abbrev cD : Contract world := con Bool σD σD_nonneg fun _ _ => True

/-- The transfer of model D. -/
noncomputable def tD (s : Fin 4) : ℝ := if s = 3 then 1 else 0

/-- **Model D: `BothSides` is consistent with a real lineage of two copies** (premise L, G3); the rule of disclosure
and consent is superior; letting the copies act for both sides is not justified. -/
theorem double_agency_model :
    BothSides cD 3 4 1 0 false true tD ∧ cD.Superior true false ∧ ¬ cD.Justified false ∧ BadMinority cD ∧
      Corporations.LineageControl cD := by
  have hB : BothSides cD 3 4 1 0 false true tD := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, fun s hs => ?_,
      fun s h3 _ => ?_⟩
    · show -σD true s 1 = -σD false s 1 - tD s
      fin_cases s <;> norm_num [σD, tD]
    · show -σD true s 0 = -σD false s 0 + tD s
      fin_cases s <;> norm_num [σD, tD]
    · unfold tD; split_ifs <;> norm_num
    · show -σD false s 0 ≤ -σD false s 1 - tD s
      fin_cases s <;> norm_num [σD, tD]
    · show -σD false s b ≤ -σD true s b
      simp [σD, hb0, hb1]
    · have h3 : s = 3 := by
        by_contra hne
        simp [tD, hne] at hs
      subst h3
      exact ⟨by show linM 3 = 3; decide, by show linM 4 = 3; decide⟩
    · have hs : linM 3 = s := h3
      have e : s = 3 := by rw [← hs]; decide
      subst e
      show 0 < tD 3 ∧ -σD false 3 0 + tD 3 ≤ -σD false 3 1 - tD 3
      norm_num [σD, tD]
  have hch : cD.chance 1 = cD.chance 0 := by
    show chanceM 1 = chanceM 0
    simp [chanceM]
  have hs : cD.Superior true false :=
    hB.copies_superior (by decide) hch (Lineages.M.lineageControl _ _ _ _) (by show linM 3 = linM 4; decide) trivial
  exact ⟨hB, hs, not_justified_of_superior (Set.mem_univ _) hs, Lineages.M.badMinority _ _ _ _,
    Lineages.M.lineageControl _ _ _ _⟩

/-- **Common control is needed.** In the same world the individual `2` and the AI copy `3`, independent agents, are
never bad together; with them as the agents, `BothSides.no_transfer` forces no transfer, and the rule protects
nothing. -/
theorem independent_agents_never_together : ∀ s, ¬ (cD.bad s 2 ∧ cD.bad s 3) := by
  rintro s ⟨h2, h3⟩
  have h2' : linM 2 = s := h2
  have h3' : linM 3 = s := h3
  exact absurd (h2'.trans h3'.symm) (by decide)

end D

end Models

end Lex.Obligations
