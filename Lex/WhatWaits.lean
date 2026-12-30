import Lex.ExchangeMoves

namespace Lex.WhatWaits

open Finset Contract FiniteLots

section Dates

variable {D R : ℕ → ℝ} {K : ℝ}

theorem paid_on_time_iff (hD : ∀ t, 0 ≤ D t) :
    (∃ p : ℕ → ℝ, (∀ t, 0 ≤ p t) ∧ (∀ t, ∑ i ∈ range (t + 1), p i ≤ K + ∑ i ∈ range (t + 1), R i) ∧
        ∀ t, ∑ i ∈ range (t + 1), D i ≤ ∑ i ∈ range (t + 1), p i) ↔
      ∀ t, ∑ i ∈ range (t + 1), D i ≤ K + ∑ i ∈ range (t + 1), R i :=
  ⟨fun ⟨_, _, h1, h2⟩ t => (h2 t).trans (h1 t), fun h => ⟨D, hD, h, fun _ => le_rfl⟩⟩

theorem total_is_not_enough : ∃ D R : ℕ → ℝ, (∀ t, 0 ≤ D t) ∧ (∀ t, 0 ≤ R t) ∧
    (∀ t, 1 ≤ t → ∑ i ∈ range (t + 1), D i = ∑ i ∈ range (t + 1), R i) ∧
    (¬ ∀ t, ∑ i ∈ range (t + 1), D i ≤ 0 + ∑ i ∈ range (t + 1), R i) ∧
    ∀ t, ∑ i ∈ range (t + 1), D i ≤ 10 + ∑ i ∈ range (t + 1), R i := by
  have h : ∀ (k t : ℕ), ∑ i ∈ range (t + 1), (if i = k then (10 : ℝ) else 0) = if k ≤ t then 10 else 0 := fun k t => by
    rw [Finset.sum_ite_eq']
    by_cases h : k ≤ t
    · rw [ite_eq_left (mem_range.2 (by omega)), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (by have := mem_range.1 h'; omega)), ite_eq_right h]
  refine ⟨fun i => if i = 0 then 10 else 0, fun i => if i = 1 then 10 else 0, fun t => ?_, fun t => ?_, fun t ht => ?_, fun H => ?_,
    fun t => ?_⟩
  · show (0 : ℝ) ≤ if t = 0 then 10 else 0
    split_ifs <;> norm_num
  · show (0 : ℝ) ≤ if t = 1 then 10 else 0
    split_ifs <;> norm_num
  · rw [h 0 t, h 1 t, ite_eq_left (Nat.zero_le t), ite_eq_left ht]
  · have := H 0
    rw [h 0 0, h 1 0] at this
    norm_num at this
  · rw [h 0 t, h 1 t]
    split_ifs <;> norm_num

theorem hours_on_time {ι : Type*} {I : Finset ι} {w : ι → ℝ} {r d : ι → ℕ} {h : ℕ → ℝ} {x : ι → ℕ → ℝ} (hx : ∀ i t, 0 ≤ x i t)
    (hdone : ∀ i ∈ I, ∑ t ∈ Icc (r i) (d i), x i t = w i) (hh : ∀ t, ∑ i ∈ I, x i t ≤ h t) (a b : ℕ) :
    ∑ i ∈ I.filter (fun i => a ≤ r i ∧ d i ≤ b), w i ≤ ∑ t ∈ Icc a b, h t := by
  calc ∑ i ∈ I.filter (fun i => a ≤ r i ∧ d i ≤ b), w i
      ≤ ∑ i ∈ I.filter (fun i => a ≤ r i ∧ d i ≤ b), ∑ t ∈ Icc a b, x i t := Finset.sum_le_sum fun i hi => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hi
        rw [← hdone i h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc h2 h3) fun t _ _ => hx i t
    _ ≤ ∑ i ∈ I, ∑ t ∈ Icc a b, x i t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => Finset.sum_nonneg fun t _ => hx i t
    _ = ∑ t ∈ Icc a b, ∑ i ∈ I, x i t := Finset.sum_comm
    _ ≤ ∑ t ∈ Icc a b, h t := Finset.sum_le_sum fun t _ => hh t

end Dates

section Delays

variable {ι : Type*} {P : Finset ι} {w u a b : ι → ℝ}

theorem delay_iff (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, a i < b i → b j < a j → u i - b i ≤ u j - a j ∧ u i - a i ≤ u j - b j) :
    Weak P w (fun i => u i - a i) (fun i => u i - b i) ↔ ∑ i ∈ P, w i * a i ≤ ∑ i ∈ P, w i * b i := by
  have e : ∀ c : ι → ℝ, ∑ i ∈ P, w i * (u i - c i) = ∑ i ∈ P, w i * u i - ∑ i ∈ P, w i * c i := fun c => by
    simp only [mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro h
    have := h.mean
    rw [e, e] at this; linarith
  · intro h
    refine ExchangeMoves.exchange_weak hw (fun i hi j hj h1 h2 => ?_) (by rw [e, e]; linarith)
    exact hx i hi j hj (by linarith) (by linarith)

theorem delay_iff_apart (hw : ∀ i ∈ P, 0 ≤ w i) (ha : ∀ i ∈ P, 0 ≤ a i) (hb : ∀ i ∈ P, 0 ≤ b i) (hab : ∀ i ∈ P, a i = 0 ∨ b i = 0)
    (hx : ∀ i ∈ P, ∀ j ∈ P, 0 < b i → 0 < a j → u i ≤ u j ∧ u i - b i ≤ u j - a j) :
    Weak P w (fun i => u i - a i) (fun i => u i - b i) ↔ ∑ i ∈ P, w i * a i ≤ ∑ i ∈ P, w i * b i := by
  refine delay_iff hw fun i hi j hj h1 h2 => ?_
  have hi' : 0 < b i := (ha i hi).trans_lt h1
  have hj' : 0 < a j := (hb j hj).trans_lt h2
  have h3 : a i = 0 := (hab i hi).resolve_right hi'.ne'
  have h4 : b j = 0 := (hab j hj).resolve_left hj'.ne'
  obtain ⟨h5, h6⟩ := hx i hi j hj hi' hj'
  exact ⟨h6, by rw [h3, h4]; linarith⟩

variable {W : World} {C : Contract W} {l m : C.Law}

theorem delay_prefers_iff (h : OnLots C (C.welfare l) (C.welfare m) P w (fun i => u i - a i) (fun i => u i - b i))
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, a i < b i → b j < a j → u i - b i ≤ u j - a j ∧ u i - a i ≤ u j - b j) :
    C.Prefers l m ↔ ∑ i ∈ P, w i * a i ≤ ∑ i ∈ P, w i * b i := (prefersP_iff h).trans (delay_iff hw hx)

theorem delay_superior (h : OnLots C (C.welfare l) (C.welfare m) P w (fun i => u i - a i) (fun i => u i - b i))
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (hx : ∀ i ∈ P, ∀ j ∈ P, a i < b i → b j < a j → u i - b i ≤ u j - a j ∧ u i - a i ≤ u j - b j)
    (ht : ∑ i ∈ P, w i * a i < ∑ i ∈ P, w i * b i) (hl : l ∈ C.feasible) : C.Superior l m ∧ ¬ C.Justified m := by
  have hs : C.Superior l m := (superior_iff h).2 ⟨(delay_iff hw hx).2 ht.le, id, chooser_id, by
    simp only [id, mul_sub, Finset.sum_sub_distrib]; linarith⟩
  exact ⟨hs, not_justified_of_superior hl hs⟩

end Delays

theorem can_split : ¬ Weak univ (fun _ => 1) ![10 - 3, 4] ![10, 4 - 2] ∧ ¬ Weak univ (fun _ => 1) ![10, 4 - 2] ![10 - 3, 4] := by
  constructor
  · intro h
    have := h id chooser_id
    simp [Fin.sum_univ_two] at this
    norm_num at this
  · intro h
    have := weak_iff_caps.1 h 4
    simp [Fin.sum_univ_two] at this
    norm_num at this

theorem averages_are_not_enough :
    (20 + 1) / 2 ≥ (5 : ℝ) ∧ (19 + 0) / 2 ≥ (4 : ℝ) ∧ ∑ i, ![19, 0, 5, 5] i = ∑ i, (![20, 1, 4, 4] : Fin 4 → ℝ) i ∧
      ¬ Weak univ (fun _ => 1) ![19, 0, 5, 5] ![20, 1, 4, 4] := by
  refine ⟨by norm_num, by norm_num, by simp [Fin.sum_univ_four]; norm_num, fun h => ?_⟩
  have := weak_iff_caps.1 h 1
  simp [Fin.sum_univ_four] at this
  norm_num at this

theorem least_lost {ι : Type*} {I : Finset ι} {h c x y : ι → ℝ} {H r : ℝ} (hr : 0 ≤ r) (hx1 : ∀ i ∈ I, r * h i < c i → x i = 1)
    (hx0 : ∀ i ∈ I, c i < r * h i → x i = 0) (hH : r = 0 ∨ ∑ i ∈ I, h i * x i = H) (hy0 : ∀ i ∈ I, 0 ≤ y i)
    (hy1 : ∀ i ∈ I, y i ≤ 1) (hy : ∑ i ∈ I, h i * y i ≤ H) :
    ∑ i ∈ I, c i * (1 - x i) ≤ ∑ i ∈ I, c i * (1 - y i) := by
  have h1 : 0 ≤ ∑ i ∈ I, (c i - r * h i) * (x i - y i) := Finset.sum_nonneg fun i hi => by
    rcases lt_trichotomy (c i) (r * h i) with h | h | h
    · rw [hx0 i hi h]; nlinarith [hy0 i hi]
    · rw [h]; simp
    · rw [hx1 i hi h]; nlinarith [hy1 i hi]
  have h2 : 0 ≤ r * (∑ i ∈ I, h i * x i - ∑ i ∈ I, h i * y i) := by
    rcases hH with h | h
    · rw [h]; simp
    · rw [h]; exact mul_nonneg hr (by linarith)
  have e : ∑ i ∈ I, c i * (1 - y i) - ∑ i ∈ I, c i * (1 - x i) =
      ∑ i ∈ I, (c i - r * h i) * (x i - y i) + r * (∑ i ∈ I, h i * x i - ∑ i ∈ I, h i * y i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

namespace Example

theorem day (y : Fin 8 ⊕ Fin 24 → ℝ) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hy : ∑ i, Sum.elim (fun _ : Fin 8 => (1 : ℝ)) (fun _ : Fin 24 => 1 / 3) i * y i ≤ 8) :
    24 ≤ ∑ i, Sum.elim (fun _ : Fin 8 => (5 : ℝ)) (fun _ : Fin 24 => 1) i * (1 - y i) := by
  have := least_lost (I := (univ : Finset (Fin 8 ⊕ Fin 24))) (h := Sum.elim (fun _ => 1) fun _ => 1 / 3)
    (c := Sum.elim (fun _ => 5) fun _ => 1) (x := Sum.elim (fun _ => 1) fun _ => 0) (y := y) (H := 8) (r := 4) (by norm_num)
    (fun i _ h => ?_) (fun i _ h => ?_) (Or.inr (by simp [Fintype.sum_sum_type])) (fun i _ => hy0 i) (fun i _ => hy1 i) hy
  · refine le_trans (le_of_eq ?_) this
    simp [Fintype.sum_sum_type]
  · rcases i with i | i
    · rfl
    · simp at h; norm_num at h
  · rcases i with i | i
    · simp at h; norm_num at h
    · rfl

example : Weak univ ![8, 24] (fun i => ![10, 20] i - ![0, 1] i) (fun i => ![10, 20] i - ![5, 0] i) := by
  refine (delay_iff_apart (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) fun i _ j _ => ?_).2 ?_
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num

example (x : Fin 3 → ℕ → ℝ) (hx : ∀ i t, 0 ≤ x i t) (hh : ∀ t, ∑ i, x i t ≤ 1) :
    ¬ ∀ i ∈ (univ : Finset (Fin 3)), ∑ t ∈ Icc 0 0, x i t = 1 := fun hd => by
  have := hours_on_time (I := univ) (w := fun _ => 1) (r := fun _ => 0) (d := fun _ => 0) (h := fun _ => 1) hx hd hh 0 0
  simp at this

noncomputable def tabD (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 20 - 1 else 20) else if b = 1 then (if l then 10 else 10 - 5) else 15

example : (SmallTable.mk tabD).Superior true false ∧ ¬ (SmallTable.mk tabD).Justified false := by
  have h := ExchangeMoves.table_onLots tabD true false
  have e : ∀ l : Bool, (fun i : Fin 3 × Fin 5 => tabD l i.1 i.2) = fun i =>
      (if i.2 = 0 then 20 else if i.2 = 1 then 10 else 15 : ℝ) -
        (if l then (if i.2 = 0 then 1 else 0) else if i.2 = 1 then 5 else 0) := fun l => by
    funext ⟨s, b⟩
    cases l <;> fin_cases b <;> norm_num [tabD]
  rw [e true, e false] at h
  refine delay_superior h (fun _ _ => zero_le_one) (fun i _ j _ => ?_) ?_ (Set.mem_univ _)
  · obtain ⟨s, b⟩ := i; obtain ⟨s', b'⟩ := j
    fin_cases b <;> fin_cases b' <;> norm_num
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five]; norm_num [Fin.ext_iff]

end Example

end Lex.WhatWaits
