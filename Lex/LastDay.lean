import Mathlib

namespace Lex.LastDay

open Finset

variable {J : Type*} {P : Finset J} {w stake v : J → ℝ} {away : J → ℕ} {cost : J → ℕ → ℝ} {T : ℕ}

def Waits (stake : J → ℝ) (away : J → ℕ) (cost : J → ℕ → ℝ) (T : ℕ) (j : J) : Prop := away j ≤ T ∧ cost j (T + 1 - away j) < stake j

theorem waits_iff_window {κ : J → ℝ} {j : J} (hκ : 0 < κ j) :
    Waits stake away (fun j n => κ j * n) T j ↔ away j ≤ T ∧ (T : ℝ) + 1 - stake j / κ j < away j := by
  unfold Waits
  refine and_congr_right fun h => ?_
  show κ j * ((T + 1 - away j : ℕ) : ℝ) < stake j ↔ _
  rw [Nat.cast_sub (by omega), sub_lt_comm, lt_div_iff₀ hκ, mul_comm]
  push_cast
  exact Iff.rfl

theorem all_wait_of_free {j : J} (h : ∀ n, cost j n = 0) (hs : 0 < stake j) : Waits stake away cost T j ↔ away j ≤ T := by
  unfold Waits; rw [h]; exact and_iff_left hs

theorem none_wait {j : J} (hm : Monotone (cost j)) (h : stake j ≤ cost j 1) : ¬ Waits stake away cost T j :=
  fun ⟨h1, h2⟩ => absurd h2 (not_lt.2 (h.trans (hm (by omega))))

theorem suspension_no_gain {j : J} (h : ∀ n, 0 ≤ cost j n) (n : ℕ) : -(stake j + cost j n) ≤ -stake j := by linarith [h n]

open Classical in

noncomputable def total (P : Finset J) (w stake v : J → ℝ) (away : J → ℕ) (cost : J → ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ j ∈ P, w j * (if Waits stake away cost T j then -cost j (T + 1 - away j) else if away j ≤ T then v j else 0)

noncomputable def totalS (P : Finset J) (w v : J → ℝ) : ℝ := ∑ j ∈ P, w j * v j

open Classical in

theorem last_day_gain : total P w stake v away cost T - totalS P w v =
    ∑ j ∈ P.filter (fun j => T < away j), w j * -v j - ∑ j ∈ P.filter (fun j => Waits stake away cost T j), w j * (v j + cost j (T + 1 - away j)) := by
  unfold total totalS
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : Waits stake away cost T j
  · have h2 : ¬ T < away j := not_lt.2 h1.1
    simp only [h1, h2, ↓reduceIte]; ring
  · by_cases h2 : away j ≤ T
    · have h3 : ¬ T < away j := not_lt.2 h2
      simp only [h1, h2, h3, ↓reduceIte]; ring
    · have h3 : T < away j := not_le.1 h2
      simp only [h1, h2, h3, ↓reduceIte]; ring

open Classical in

theorem last_day_better_iff : totalS P w v < total P w stake v away cost T ↔
    ∑ j ∈ P.filter (fun j => Waits stake away cost T j), w j * (v j + cost j (T + 1 - away j)) < ∑ j ∈ P.filter (fun j => T < away j), w j * -v j := by
  have := last_day_gain (P := P) (w := w) (stake := stake) (v := v) (away := away) (cost := cost) (T := T)
  constructor <;> intro h <;> linarith

theorem better_of_none_wait (hw : ∀ j ∈ P, 0 ≤ w j) (hn : ∀ j ∈ P, ¬ Waits stake away cost T j) (hv : ∀ j ∈ P, T < away j → v j ≤ 0) :
    totalS P w v ≤ total P w stake v away cost T := by
  classical
  have h := last_day_gain (P := P) (w := w) (stake := stake) (v := v) (away := away) (cost := cost) (T := T)
  rw [filter_eq_empty_iff.2 (fun j hj => hn j hj), sum_empty, sub_zero] at h
  have : 0 ≤ ∑ j ∈ P.filter (fun j => T < away j), w j * -v j :=
    sum_nonneg fun j hj => mul_nonneg (hw j (mem_filter.1 hj).1) (by linarith [hv j (mem_filter.1 hj).1 (mem_filter.1 hj).2])
  linarith

theorem worse_of_free (hc : ∀ j ∈ P, ∀ n, cost j n = 0) (hs : ∀ j ∈ P, 0 < stake j)
    (h : ∑ j ∈ P.filter (fun j => T < away j), w j * -v j < ∑ j ∈ P.filter (fun j => away j ≤ T), w j * v j) : total P w stake v away cost T < totalS P w v := by
  classical
  have h1 := last_day_gain (P := P) (w := w) (stake := stake) (v := v) (away := away) (cost := cost) (T := T)
  have h2 : ∑ j ∈ P.filter (fun j => Waits stake away cost T j), w j * (v j + cost j (T + 1 - away j)) = ∑ j ∈ P.filter (fun j => away j ≤ T), w j * v j := by
    rw [filter_congr fun j hj => all_wait_of_free (T := T) (away := away) (hc j hj) (hs j hj)]
    exact sum_congr rfl fun j hj => by rw [hc j (mem_filter.1 hj).1, add_zero]
  linarith

theorem numbers : (8 : ℝ) / 2 ^ 3 - 1 = 0 ∧ (8 : ℝ) / 2 ^ 4 - 1 = -(1 / 2) ∧
    total univ (fun _ : Fin 2 => 1) (fun _ => 5) ![3, -(1 / 2)] ![1, 4] (fun _ n => 2 * n) 2 < totalS univ (fun _ : Fin 2 => 1) ![3, -(1 / 2)] ∧
    totalS univ (fun _ : Fin 2 => 1) ![3, -(1 / 2)] < total univ (fun _ : Fin 2 => 1) (fun _ => 5) ![3, -(1 / 2)] ![1, 4] (fun _ n => 6 * n) 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> unfold total totalS Waits <;> rw [Fin.sum_univ_two, Fin.sum_univ_two] <;> norm_num

end Lex.LastDay
