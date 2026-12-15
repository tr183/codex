import Lex.Contracts
import Lex.ContractsII
import Lex.PropertyII
import Lex.Family
import Lex.Torts

open Finset Filter

namespace Lex.CounterCivil

abbrev kd : Fin 3 → Kind := fun _ => .human

theorem kd_ne (b : Fin 3) : kd b ≠ .animal := by simp [kd]

abbrev PL := Bool × (Fin 3 → ℝ)

noncomputable def pw (base : Bool → Fin 3 → Fin 3 → ℝ) (l : PL) (s : Fin 3) (b : Fin 3) : ℝ :=
  base l.1 s b + if b = 0 then l.2 s else if b = 1 then -l.2 s else 0

noncomputable abbrev M (base : Bool → Fin 3 → Fin 3 → ℝ) : Contract (Worlds.pers 3 kd kd_ne) :=
  Worlds.mkPersOneBad (by norm_num) PL Unit (pw base) (fun _ _ _ => ()) (fun _ _ => True)

theorem M_badMinority (base : Bool → Fin 3 → Fin 3 → ℝ) : BadMinority (M base) :=
  Worlds.mkPersOneBad_badMinority (by norm_num) (by norm_num) _ _ _

theorem pair_transfers (base : Bool → Fin 3 → Fin 3 → ℝ) : Contract.Transfers (M base) {0, 1} := by
  intro l' _ τ hτ
  refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
  have h01 : τ s 0 + τ s 1 = 0 := by
    have h := hτ s
    rwa [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h
  show pw base _ s b = pw base l' s b + _
  fin_cases b <;> simp [pw] <;> linarith

theorem pw_zero (base : Bool → Fin 3 → Fin 3 → ℝ) (r : Bool) (s b : Fin 3) :
    (M base).welfare (r, 0) s b = base r s b := by
  show pw base (r, 0) s b = base r s b
  fin_cases b <;> simp [pw]

section RiskBearer

noncomputable def rbBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, _, b => if b = 0 then 2 else if b = 1 then 5 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

theorem riskBearer_clean :
    (3 : ℝ) < 100 ∧ Torts.bearerCost 3 (1 / 2) 2 4 = 3 ∧ Torts.bearerCost 100 (1 / 2) 2 0 = 1 ∧
      Torts.bearerCost 100 (1 / 2) 2 0 < Torts.bearerCost 3 (1 / 2) 2 4 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> norm_num [Torts.bearerCost]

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

section Penalty

noncomputable def pCost (s : Fin 3) : ℝ := if s = 0 then 1 else if s = 1 then 5 else 8

noncomputable def penBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then Contracts.buyerPay 6 4 9 true (decide (pCost s ≤ 9))
      else if b = 1 then Contracts.sellerWelfare 4 (pCost s) 9 true (decide (pCost s ≤ 9)) else 0
  | true, s, b => if b = 0 then Contracts.buyerPay 6 4 6 true (decide (pCost s ≤ 6))
      else if b = 1 then Contracts.sellerWelfare 4 (pCost s) 6 true (decide (pCost s ≤ 6)) else 0

theorem pen_plays : Contracts.Plays (M penBase) 0 1 6 4 pCost (false, 0) 9 true
    (fun s => decide (pCost s ≤ 9)) :=
  fun s => ⟨by rw [pw_zero]; rfl, by rw [pw_zero]; rfl⟩

theorem pen_expectation : Contracts.ExpectationPlays (M penBase) 0 1 6 4 pCost (true, 0) :=
  fun s => ⟨by rw [pw_zero]; rfl, by rw [pw_zero]; rfl⟩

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

section RentCeiling

noncomputable def tValue (s : Fin 3) : ℝ := if s = 2 then 9 else 3

noncomputable def profit (p : ℝ) : ℝ := ∑ s : Fin 3, if p ≤ tValue s then p - 1 else 0

theorem monopoly_rent : profit 3 < profit 9 ∧ profit 9 = 8 ∧ profit 3 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [profit, tValue, Fin.sum_univ_three]

noncomputable def rcBase : Bool → Fin 3 → Fin 3 → ℝ
  | true, s, b => if b = 1 then (if s = 2 then 8 else 0) else 0
  | false, s, b => if b = 0 then (if s = 2 then 6 else 0) else if b = 1 then 2 else 0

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

section Mailbox

noncomputable def mbBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then (if s = 2 then 2 else 5) else if b = 1 then 4 else 0
  | true, _, b => if b = 0 then 5 else if b = 1 then 7 / 2 else 0

noncomputable def mbCost (s : Fin 3) : ℝ := if s = 2 then 4 else 1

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

section Union

noncomputable def unBase : Bool → Fin 3 → Fin 3 → ℝ
  | false, s, b => if b = 0 then 2 else if b = 1 then (if s = 2 then 5 else 1) else 0
  | true, s, b => if b = 0 then (if s = 2 then 0 else 1) else if b = 1 then (if s = 2 then 10 else 1) else 0

theorem union_clean :
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) ≤ 1 ∧ (0 : ℝ) < 4 ∧ (3 : ℝ) < 4 ∧ (1 - 1 / 3 : ℝ) * 4 - 3 < 0 ∧
      (0 : ℝ) < 4 - 3 ∧ (2 + 1 : ℝ) < 0 + 10 := by
  norm_num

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
