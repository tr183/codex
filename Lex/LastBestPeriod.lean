import Lex.BandsPeriods
import Lex.LongRun

namespace Lex.LastBestPeriod

open Finset BandsPeriods

theorem end_is_best {f : ℕ → ℝ} {T : ℕ} (hT : ∀ M, T ≤ M → ∑ t ∈ Ico T M, f t ≤ 0)
    (hmin : ∀ M < T, ∃ N, M ≤ N ∧ 0 < ∑ t ∈ Ico M N, f t) : (∀ M, V f M ≤ V f T) ∧ ∀ M < T, V f M < V f T := by
  have hup : ∀ M, T ≤ M → V f M ≤ V f T := fun M hM => by rw [V_add hM]; linarith [hT M hM]
  have hlt : ∀ d M, T - M = d → M < T → V f M < V f T := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro M hd hM
      obtain ⟨N, hMN, hN⟩ := hmin M hM
      have h1 : V f M < V f N := by rw [V_add hMN]; linarith
      have hne : M ≠ N := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      rcases le_or_gt T N with h2 | h2
      · exact h1.trans_le (hup N h2)
      · exact h1.trans (ih (T - N) (by omega) N rfl h2)
  exact ⟨fun M => (le_or_gt T M).elim (hup M) fun h => (hlt _ M rfl h).le, fun M hM => hlt _ M rfl hM⟩

theorem last_best_period {f : ℕ → ℝ} (h : ∃ T, ∀ M, T ≤ M → V f M ≤ V f T) :
    ∃ T, (∀ M, V f M ≤ V f T) ∧ ∀ M < T, V f M < V f T := by
  classical
  refine ⟨Nat.find h, end_is_best (fun M hM => ?_) fun M hM => ?_⟩
  · have := Nat.find_spec h M hM
    rw [V_add hM] at this; linarith
  · have h1 := Nat.find_min h hM
    push Not at h1
    obtain ⟨N, hMN, hN⟩ := h1
    rw [V_add hMN] at hN
    exact ⟨N, hMN, by linarith⟩

theorem end_now_iff {f : ℕ → ℝ} : (∀ M, V f M ≤ V f 0) ↔ ∀ n, ∑ t ∈ range n, f t ≤ 0 := by
  simp only [V, range_zero, sum_empty]

theorem first_shortfall_too_short : let f : ℕ → ℝ := fun t => (if t = 0 then 4 else if t = 2 then 10 else 0) - 2
    (0 < f 0 ∧ f 1 < 0) ∧ V f 1 = 2 ∧ V f 3 = 8 ∧ (∀ M, V f M ≤ V f 3) ∧ ∀ M < 3, V f M < V f 3 := by
  intro f
  have hf : ∀ t, 3 ≤ t → f t = -2 := fun t ht => by
    simp only [f, ite_eq_right (by omega : ¬ t = 0), ite_eq_right (by omega : ¬ t = 2)]; norm_num
  refine ⟨by norm_num [f], by norm_num [V, f], by norm_num [V, f, sum_range_succ], end_is_best (fun M _ => ?_) fun M hM => ?_⟩
  · refine sum_nonpos fun t ht => ?_
    rw [hf t (mem_Ico.1 ht).1]; norm_num
  · refine ⟨3, hM.le, ?_⟩
    interval_cases M <;> norm_num [f, sum_Ico_succ_top, sum_range_succ]

theorem union_bound {S : Type*} [Fintype S] {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s) (A : ℕ → Set S)
    [∀ t, DecidablePred (· ∈ A t)] (n : ℕ) [DecidablePred fun s => ∃ t < n, s ∈ A t] :
    ∑ s with ∃ t < n, s ∈ A t, π s ≤ ∑ t ∈ range n, ∑ s with s ∈ A t, π s := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  have h0 : ∀ t ∈ range n, 0 ≤ if s ∈ A t then π s else 0 := fun t _ => by split_ifs; exacts [hπ s, le_rfl]
  split_ifs with h
  · obtain ⟨t, ht, hs⟩ := h
    have := Finset.single_le_sum h0 (mem_range.2 ht)
    rwa [ite_eq_left hs] at this
  · exact Finset.sum_nonneg h0

theorem leakBound_of_events {W : World} {C : Contract W} (Z : Catastrophe.Hazard C) {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (A : ℕ → Set S) [∀ t, DecidablePred (· ∈ A t)]
    [∀ n, DecidablePred fun s => ∃ t < n, s ∈ A t]
    (hZ : ∀ n, Z.q n ≤ ∑ s with (∃ t < n + 1, s ∈ A t), π s) :
    LongRun.LeakBound Z fun k => ∑ s with s ∈ A k, π s :=
  ⟨fun _ => Finset.sum_nonneg fun s _ => hπ s, fun n => (hZ n).trans (union_bound hπ A (n + 1))⟩

section Numbers

open LongRun.Models

example : (3 / 4 : ℝ) ≤ 1 / 2 + 1 / 2 := by
  classical
  have h := union_bound (S := Fin 4) (π := fun _ => 1 / 4) (fun _ => by norm_num)
    (fun t => if t = 0 then {0, 1} else {1, 2}) 2
  have e1 : (Finset.univ.filter fun s : Fin 4 => ∃ t < 2, s ∈ (if t = 0 then {0, 1} else {1, 2} : Set (Fin 4))) =
      {0, 1, 2} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Nat.lt_succ_iff, Nat.le_one_iff_eq_zero_or_eq_one, exists_eq_or_imp,
      exists_eq_left]
    fin_cases s <;> simp
  rw [e1] at h
  norm_num [sum_range_succ, sum_filter, Fin.sum_univ_four] at h ⊢

example : LongRun.LeakBound (hazard ℕ id finN 0 zero_le_one aftD (fun _ => 1 / 2) (fun _ => by norm_num) huniD)
    fun _ => ∑ s with s ∈ {s : Fin 2 × Fin 2 | s.2 = 1}, (1 / 4 : ℝ) := by
  classical
  refine leakBound_of_events _ (π := fun _ => 1 / 4) (fun _ => by norm_num)
    (fun _ => {s : Fin 2 × Fin 2 | s.2 = 1}) fun n => le_of_eq ?_
  have e : (Finset.univ.filter fun s : Fin 2 × Fin 2 => ∃ t < n + 1, s ∈ {s : Fin 2 × Fin 2 | s.2 = 1}) =
      Finset.univ.filter fun s => aftD s n := by
    ext s
    simp only [mem_filter, mem_univ, true_and, aftD, decide_eq_true_eq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, Nat.succ_pos n, h⟩⟩
  show (1 / 2 : ℝ) = _
  rw [e]; exact (huniD n).symm

example : ∃ T, (∀ M, V (fun t => (if t = 0 then 4 else if t = 2 then 10 else 0) - 2) M ≤
      V (fun t => (if t = 0 then 4 else if t = 2 then 10 else 0) - 2) T) ∧
    ∀ M < T, V (fun t => (if t = 0 then 4 else if t = 2 then 10 else 0) - 2) M <
      V (fun t => (if t = 0 then 4 else if t = 2 then 10 else 0) - 2) T :=
  last_best_period ⟨3, fun M _ => first_shortfall_too_short.2.2.2.1 M⟩

end Numbers

end Lex.LastBestPeriod
