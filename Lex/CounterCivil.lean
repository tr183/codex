/-
Lex.CounterCivil: counterexamples to readings of Chapter 3 (civil law).

Each model below is a contract over three individuals (`Worlds.pers 3`, all of them human, one bad actor in each of
three equally likely states, so G3 holds: `Worlds.mkPersOneBad_badMinority`). A law is a base rule (`false` or `true`)
with a budget-balanced transfer between the individuals `0` and `1` in each state, so the one transfers premise holds
for that pair (`pair_transfers`). In each model the premises an article cites hold, and the rule the article states
is rejected, or is not the veil's choice.

1. `riskBearer_model` (Article V38(1)). The text puts the loss on the party that could prevent the event more cheaply,
   and on the cheaper insurer only if neither could prevent it. The theorem it cites (`Torts.bearerCost`) puts it on the
   party for which the cheaper of preventing and insuring costs less. A party that can prevent at 3 (and insure only
   at 5) against one that cannot prevent but pools at 1: the text's rule is rejected (every chooser, given transfers).
2. `penalty_model` (Article V36(1)). A sum agreed for breach above the loss makes the promisor perform where its cost
   exceeds the value of performance. Under Article V35(3)'s own premises (the gain can be shared) the law enforcing it
   is rejected by `Contracts.remedy_not_justified`. The lemma cited for (1), `ContractsII.penalty_signals`, holds there
   too: it is arithmetic and says nothing about the veil.
3. `rentCeiling_model` (Article V23(1)). A landlord with market power over a tenant whose value it cannot see asks the
   monopoly rent; a ceiling within Article M6's band raises the pair's total in some state and lowers it in none. The
   law with no ceiling is rejected (every chooser, given transfers). `PropertyII.rentControl_not_justified` assumes a
   deadweight loss of the ceiling, which here is negative.
4. `mailbox_model` (Article V28(2)). With `qK < 2ρd`, the premise of V28(1), the dispatch rule with the risk of loss
   on the offeror is rejected in favour of the dispatch rule with the risk on the offeree, who can avoid the loss more
   cheaply by a reliable channel. The menu of `ContractsII.mailbox_lt_iff` (dispatch against receipt) does not hold
   that law.
5. `union_model` (Article V158(2)). Compensation at the expectation measure induces a specific investment that does not
   pay once the chance of an efficient exit is counted (`Family.cohen` counts the return as if the union lasted). With
   transfers, the utilitarian strictly prefers no compensation to expectation compensation with any transfers, so the
   latter is not superior to it; the hypothesis `htot` of `Family.compensation_required` fails.
-/
import Lex.Contracts
import Lex.ContractsII
import Lex.PropertyII
import Lex.Family
import Lex.Torts

open Finset Filter

namespace Lex.CounterCivil

/-- Every being of the models is an individual. -/
abbrev kd : Fin 3 → Kind := fun _ => .human

/-- No being of the models is an animal. -/
theorem kd_ne (b : Fin 3) : kd b ≠ .animal := by simp [kd]

/-- A law: a base rule and a transfer from `1` to `0` in each state. -/
abbrev PL := Bool × (Fin 3 → ℝ)

/-- Welfare: the base, with the transfer added for `0` and taken from `1`. -/
noncomputable def pw (base : Bool → Fin 3 → Fin 3 → ℝ) (l : PL) (s : Fin 3) (b : Fin 3) : ℝ :=
  base l.1 s b + if b = 0 then l.2 s else if b = 1 then -l.2 s else 0

/-- The contract of a model over three individuals. -/
noncomputable abbrev M (base : Bool → Fin 3 → Fin 3 → ℝ) : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) PL Unit (pw base) (fun _ _ _ => ()) (fun _ _ => True)

/-- G3 holds in every model. -/
theorem M_badMinority (base : Bool → Fin 3 → Fin 3 → ℝ) : BadMinority (M base) :=
  Worlds.mkPersOneBad_badMinority (by norm_num) (by norm_num) _ _ _

/-- **The one transfers premise holds for the pair `{0, 1}` in every model.** -/
theorem pair_transfers (base : Bool → Fin 3 → Fin 3 → ℝ) : Contract.Transfers (M base) {0, 1} := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
  have h01 : τ s 0 + τ s 1 = 0 := by
    have h := hτ s
    rwa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h
  show pw base _ s b = pw base l' s b + _
  fin_cases b <;> simp [pw] <;> linarith

/-- The welfare of a law with no transfer is its base. -/
theorem pw_zero (base : Bool → Fin 3 → Fin 3 → ℝ) (r : Bool) (s b : Fin 3) :
    (M base).welfare (r, 0) s b = base r s b := by
  show pw base (r, 0) s b = base r s b
  fin_cases b <;> simp [pw]

/-! ## 1. Article V38(1): the superior risk bearer is not the cheaper preventer -/

section RiskBearer

/-- Party `0` can prevent the event at 3, and insure it only at 5 (loading 4 on an expected loss of 1); party `1`
cannot prevent it (at any cost below 100) and pools it at 1. Under `false` (the text: the loss on the party that could
prevent the event more cheaply) `0` bears it and prevents; under `true` (the superior risk bearer) `1` bears it and
pools it. -/
noncomputable def rbBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, _, b => if b = 0 then 2 else if b = 1 then 5 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

/-- **The text's rule and the theorem's differ** (clean, `Torts.bearerCost`): `0` prevents more cheaply than `1`, so
the text puts the loss on `0`; but the cheaper of preventing and insuring costs `0` 3 and `1` 1. -/
theorem riskBearer_clean :
    (3 : ℝ) < 100 ∧ Torts.bearerCost 3 (1 / 2) 2 4 = 3 ∧ Torts.bearerCost 100 (1 / 2) 2 0 = 1 ∧
      Torts.bearerCost 100 (1 / 2) 2 0 < Torts.bearerCost 3 (1 / 2) 2 4 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> norm_num [Torts.bearerCost]

/-- **Model 1: Article V38(1) as written is rejected** (every chooser, given transfers). The pair's joint cost is 3 in
every state under the text's rule and 1 under the superior bearer's (`Contract.JointCost.not_justified`). -/
theorem riskBearer_model :
    Contract.JointCost (M rbBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) ∧
      ¬ (M rbBase).Justified (false, 0) ∧ BadMinority (M rbBase) := by
  have hJ : Contract.JointCost (M rbBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · rw [pw_zero, pw_zero]; norm_num [rbBase]
    · rw [pw_zero, pw_zero]; norm_num [rbBase]
    · rw [pw_zero, pw_zero]
      fin_cases b
      · exact absurd rfl hb0
      · exact absurd rfl hb1
      · norm_num [rbBase]
  exact ⟨hJ, hJ.not_justified (by decide) (pair_transfers rbBase) (Set.mem_univ _) (fun _ => by norm_num)
    ⟨0, by norm_num⟩, M_badMinority rbBase⟩

end RiskBearer

/-! ## 2. Article V36(1): a sum above the loss, enforced as agreed -/

section Penalty

/-- The seller's cost of performing: 1, 5 or 8, in the three states. The buyer values performance at 6 and pays 4. -/
noncomputable def pCost (s : Fin 3) : ℝ := if s = 0 then 1 else if s = 1 then 5 else 8

/-- Under `false` the agreed sum 9 is enforced; under `true` expectation damages 6. The seller performs exactly when
its cost is at most what breach would cost it (`Contracts.performs_iff`). -/
noncomputable def penBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then Contracts.buyerPay 6 4 9 true (decide (pCost s ≤ 9))
      else if b = 1 then Contracts.sellerWelfare 4 (pCost s) 9 true (decide (pCost s ≤ 9)) else 0
  | true, s, b => if b = 0 then Contracts.buyerPay 6 4 6 true (decide (pCost s ≤ 6))
      else if b = 1 then Contracts.sellerWelfare 4 (pCost s) 6 true (decide (pCost s ≤ 6)) else 0

/-- Under the agreed sum the pair plays its contract with damages 9 (`Contracts.Plays`). -/
theorem pen_plays : Contracts.Plays (M penBase) 0 1 6 4 pCost (false, 0) 9 true
    (fun s => decide (pCost s ≤ 9)) :=
  fun s => ⟨by rw [pw_zero]; rfl, by rw [pw_zero]; rfl⟩

/-- Under expectation damages the pair plays as `Contracts.ExpectationPlays` says. -/
theorem pen_expectation : Contracts.ExpectationPlays (M penBase) 0 1 6 4 pCost (true, 0) :=
  fun s => ⟨by rw [pw_zero]; rfl, by rw [pw_zero]; rfl⟩

/-- **Model 2: enforcing a sum above the loss as agreed is rejected** (every chooser, given transfers). In the state
`2` the seller's cost 8 exceeds the buyer's value 6, yet it performs, since breach would cost it 9; under expectation
damages it breaks and pays 6 (`Contracts.damages_misallocate`). The gain can be shared (`pair_transfers`), so the law
of Article V36(1) is not justified (`Contracts.remedy_not_justified`, Article V35(3)'s theorem). The lemma cited for
V36(1) holds in the model's numbers, which shows it carries no verdict. -/
theorem penalty_model :
    (∃ Δ : ℝ, 1 / 3 * (9 - 6) < Δ ∧ Δ < 2 / 3 * (9 - 6)) ∧
      ¬ (M penBase).Justified (false, 0) ∧ BadMinority (M penBase) := by
  refine ⟨ContractsII.penalty_signals (by norm_num) (by norm_num), ?_, M_badMinority penBase⟩
  obtain ⟨lC, hC⟩ := Contracts.compensable_of_transfers (C := M penBase) (lX := ((false, 0) : PL))
    (lE := ((true, 0) : PL)) (by convert pair_transfers penBase) (by decide : (0 : Fin 3) ≠ 1) (Set.mem_univ _)
  refine Contracts.remedy_not_justified pen_plays pen_expectation
    (Contracts.damages_misallocate pen_plays pen_expectation ⟨2, Or.inr ⟨?_, ?_⟩⟩) (fun s b hb0 hb1 => ?_) hC
  · norm_num [pCost]
  · norm_num [pCost]
  · rw [pw_zero, pw_zero]
    fin_cases b
    · exact absurd rfl hb0
    · exact absurd rfl hb1
    · norm_num [penBase]

end Penalty

/-! ## 3. Article V23(1): a rent ceiling on a landlord with market power -/

section RentCeiling

/-- The tenant's value of the home: 3, 3 or 9, which the landlord cannot see; the landlord's cost is 1. -/
noncomputable def tValue (s : Fin 3) : ℝ := if s = 2 then 9 else 3

/-- The landlord's profit at the rent `p`, summed over the three equally likely states: the tenant rents exactly when
its value is at least `p`. -/
noncomputable def profit (p : ℝ) : ℝ := ∑ s : Fin 3, if p ≤ tValue s then p - 1 else 0

/-- **The landlord asks the monopoly rent** (clean, I1): 9 earns it 8, the competitive-level rent 3 only 6. -/
theorem monopoly_rent : profit 3 < profit 9 ∧ profit 9 = 8 ∧ profit 3 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [profit, tValue, Fin.sum_univ_three]

/-- Under `true` (Article V23(1): no ceiling) the landlord `1` asks 9 and the tenant `0` rents only in the state `2`;
under `false` a ceiling of 3 (between the landlord's cost 1 and the unregulated rent 9: Article M6's band) makes it ask
3, and the tenant rents in every state. -/
noncomputable def rcBase : Bool → Fin 3 → Fin 3 → ℝ
  | true, s, b => if b = 1 then (if s = 2 then 8 else 0) else 0
  | false, s, b => if b = 0 then (if s = 2 then 6 else 0) else if b = 1 then 2 else 0

/-- **Model 3: the law with no rent ceiling is rejected** (every chooser, given transfers). The ceiling gives the pair
2, 2, 8 against 0, 0, 8 without it, and no other being is affected (`Contract.not_justified_of_pairTotal`). The
deadweight loss that `PropertyII.rentControl_not_justified` assumes of a ceiling is negative here. -/
theorem rentCeiling_model :
    (1 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 9 ∧
      (∃ s, (M rcBase).welfare (true, 0) s 0 + (M rcBase).welfare (true, 0) s 1 <
        (M rcBase).welfare (false, 0) s 0 + (M rcBase).welfare (false, 0) s 1) ∧
      ¬ (M rcBase).Justified (true, 0) ∧ BadMinority (M rcBase) := by
  refine ⟨by norm_num, by norm_num, ⟨0, ?_⟩, ?_, M_badMinority rcBase⟩
  · rw [pw_zero, pw_zero, pw_zero, pw_zero]; norm_num [rcBase]
  · refine Contract.not_justified_of_pairTotal (by decide : (0 : Fin 3) ≠ 1) (pair_transfers rcBase)
      (Set.mem_univ (false, 0)) (fun s b hb0 hb1 => ?_) (fun s => ?_) ⟨0, ?_⟩
    · rw [pw_zero, pw_zero]
      fin_cases b
      · exact absurd rfl hb0
      · exact absurd rfl hb1
      · norm_num [rcBase]
    · rw [pw_zero, pw_zero, pw_zero, pw_zero]
      fin_cases s <;> norm_num [rcBase]
    · rw [pw_zero, pw_zero, pw_zero, pw_zero]; norm_num [rcBase]

end RentCeiling

/-! ## 4. Article V28(2): the risk of a lost acceptance -/

section Mailbox

/-- Under `false` (Article V28: dispatch, the risk on the offeror `0`) the offeree `1` waits nothing (it pays the
one-way wait `ρd = 1`) and has no reason to use a reliable channel; in the state `2` the acceptance is lost, at a cost 3
to the pair (q = 1/3, K = 3). Under `true` (dispatch, the risk on the offeree) the offeree sends by a reliable channel
at 1/2, and nothing is lost. -/
noncomputable def mbBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then (if s = 2 then 2 else 5) else if b = 1 then 4 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 7 / 2 else 0

/-- The joint cost under the text's rule: the wait, and the lost acceptance in the state `2`. -/
noncomputable def mbCost (s : Fin 3) : ℝ := if s = 2 then 4 else 1

/-- **Model 4: Article V28(2) is rejected where the offeree avoids the loss more cheaply** (every chooser, given
transfers). The premise of V28(1) holds (`qK = 1 < 2ρd = 2`, `ContractsII.mailbox_lt_iff`), and the dispatch rule
with the risk on the offeree costs 3/2 for sure against a mean of 2 (`Contract.JointCost.not_justified_of_mean`). -/
theorem mailbox_model :
    ContractsII.mailboxCost 1 1 (1 / 3) 3 < ContractsII.receiptCost 1 1 ∧
      (1 : ℝ) * 1 + 1 / 2 < ContractsII.mailboxCost 1 1 (1 / 3) 3 ∧
      Contract.JointCost (M mbBase) 0 1 (false, 0) (true, 0) (fun _ => 10) mbCost (fun _ => 3 / 2) ∧
      ¬ (M mbBase).Justified (false, 0) ∧ BadMinority (M mbBase) := by
  have hJ : Contract.JointCost (M mbBase) 0 1 (false, 0) (true, 0) (fun _ => 10) mbCost (fun _ => 3 / 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · rw [pw_zero, pw_zero]; fin_cases s <;> norm_num [mbBase, mbCost]
    · rw [pw_zero, pw_zero]; norm_num [mbBase]
    · rw [pw_zero, pw_zero]
      fin_cases b
      · exact absurd rfl hb0
      · exact absurd rfl hb1
      · norm_num [mbBase]
  refine ⟨ContractsII.mailbox_lt_iff.2 (by norm_num), by norm_num [ContractsII.mailboxCost], hJ,
    hJ.not_justified_of_mean (by decide) (pair_transfers mbBase) (Set.mem_univ _) (k := 10) (f := 3 / 2)
      (fun _ => rfl) (fun _ => rfl) ?_, M_badMinority mbBase⟩
  show (∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * (3 / 2) <
    ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * mbCost s
  norm_num [Fin.sum_univ_three, mbCost]

end Mailbox

/-! ## 5. Article V158(2): the expectation measure and an investment that does not pay -/

section Union

/-- Member `0` may make a specific investment `k = 3` that returns `R = 4` while the union lasts. In the state `2`
member `1` has an outside option worth 10, above the union's whole value with the investment (3), so its exit is
efficient whatever the measure (q = 1/3). Under `false` (Article V158: compensation at the expectation measure,
what `0` would have had had the union gone on, 5) `0` invests, since `R - k > 0`; under `true` (no compensation)
it does not, since `(1 - q) R - k < 0`. -/
noncomputable def unBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then 2 else if b = 1 then (if s = 2 then 5 else 1) else 0
  | true, s, b => if b = 0 then (if s = 2 then 0 else 1) else if b = 1 then (if s = 2 then 10 else 1) else 0

/-- **The hypotheses of `Family.cohen` hold, and the investment it calls efficient does not pay** (clean): with
`q = 1/3` and `R = 4`, the investment `k = 3` is below `R` but above `(1 - q) R`; the exit in the state `2` is
efficient after the investment (10 > 3). -/
theorem union_clean :
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) ≤ 1 ∧ (0 : ℝ) < 4 ∧ (3 : ℝ) < 4 ∧ (1 - 1 / 3 : ℝ) * 4 - 3 < 0 ∧
      (0 : ℝ) < 4 - 3 ∧ (2 + 1 : ℝ) < 0 + 10 := by
  norm_num

/-- **Model 5: the expectation measure is not the veil's choice here** (the utilitarian; transfers hold). For every
transfer scheme, the utilitarian strictly prefers no compensation to compensation at the expectation measure, so the
latter is never superior to it; and the hypothesis `htot` of `Family.compensation_required` fails, since in the state
`2` the pair has less under compensation. -/
theorem union_model :
    Contract.Transfers (M unBase) {0, 1} ∧
      (∀ τ : Fin 3 → ℝ, ¬ (M unBase).Superior (false, τ) (true, 0)) ∧
      (M unBase).welfare (false, 0) 2 0 + (M unBase).welfare (false, 0) 2 1 <
        (M unBase).welfare (true, 0) 2 0 + (M unBase).welfare (true, 0) 2 1 ∧
      BadMinority (M unBase) := by
  refine ⟨pair_transfers unBase, fun τ => ?_, ?_, M_badMinority unBase⟩
  · refine Contract.not_superior_of_lt chooser_id (Eventually.of_forall fun T => ?_)
    rw [Worlds.mkPersOneBad_value, Worlds.mkPersOneBad_value]
    simp only [id, Fin.sum_univ_three, pw, unBase]
    norm_num
    linarith
  · rw [pw_zero, pw_zero, pw_zero, pw_zero]; norm_num [unBase]

end Union

end Lex.CounterCivil
