import Lex.UnequalPayers

namespace Lex.SideAgainstSide

open Finset Contract FiniteLots

variable {κ ι : Type*} {P : Finset ι} {l d w x y : ι → ℝ} {f : ℝ → ℝ}

private theorem over_levels (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t) (D : ℝ → ℝ) (T : Finset ℝ) (H : ∀ t ∈ T, 0 ≤ ∑ s ∈ T with s ≤ t, D s) :
    0 ≤ ∑ s ∈ T, D s * f s := by
  have key : (∀ t ∈ T, 0 ≤ ∑ s ∈ T with s ≤ t, D s) → ∀ m, (∀ t ∈ T, t ≤ m) → f m * ∑ s ∈ T, D s ≤ ∑ s ∈ T, D s * f s := by
    induction T using Finset.induction_on_max with
    | empty => simp
    | insert a T ha ih =>
      intro H m hm
      have hna : a ∉ T := fun h => lt_irrefl _ (ha a h)
      have hall : 0 ≤ ∑ s ∈ insert a T, D s := by
        have := H a (mem_insert_self _ _)
        rwa [filter_true_of_mem fun s hs => (mem_insert.1 hs).elim (fun h => h.le) fun h => (ha s h).le] at this
      have hT : ∀ t ∈ T, 0 ≤ ∑ s ∈ T with s ≤ t, D s := fun t ht => by
        have := H t (mem_insert_of_mem ht)
        rwa [filter_insert, ite_eq_right (not_le.2 (ha t ht))] at this
      have h1 := ih hT hT a fun t ht => (ha t ht).le
      · rw [sum_insert hna] at hall ⊢
        rw [sum_insert hna]
        have h2 := mul_le_mul_of_nonneg_right (hf (hm a (mem_insert_self _ _))) hall
        nlinarith
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · obtain ⟨m, hm, hmax⟩ : ∃ m ∈ T, ∀ t ∈ T, t ≤ m := exists_max_image T id hT
    refine le_trans (mul_nonneg (h0 m) ?_) (key H m hmax)
    have := H m hm
    rwa [filter_true_of_mem hmax] at this

theorem count_sum_nonneg (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t) (H : ∀ t, 0 ≤ ∑ i ∈ P with l i ≤ t, d i) : 0 ≤ ∑ i ∈ P, d i * f (l i) := by
  classical
  have h1 := over_levels hf h0 (fun s => ∑ i ∈ P with l i = s, d i) (P.image l) fun t _ => by
    refine (H t).trans_eq ?_
    rw [← sum_fiberwise_of_maps_to (s := P.filter fun i => l i ≤ t) (t := (P.image l).filter fun s => s ≤ t) (g := l) fun i hi =>
      mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hi).1, (mem_filter.1 hi).2⟩]
    refine sum_congr rfl fun s hs => ?_
    rw [filter_filter]
    exact sum_congr (filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hs).2, h⟩⟩) fun _ _ => rfl
  refine h1.trans_eq ?_
  rw [← sum_fiberwise_of_maps_to (s := P) (t := P.image l) (g := l) fun i hi => mem_image_of_mem _ hi]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

section Sides

variable {O : Finset κ} {V : Finset ι} {u : κ → ℝ} {v : ι → ℝ} {p : κ → ℝ} {q : ι → ℝ} {a b : ℝ}

theorem count_sum_le (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t) (H : ∀ t, ∑ i ∈ O with p i ≤ t, u i ≤ ∑ j ∈ V with q j ≤ t, v j) :
    ∑ i ∈ O, u i * f (p i) ≤ ∑ j ∈ V, v j * f (q j) := by
  have := count_sum_nonneg (P := V.disjSum O) (l := Sum.elim q p) (d := Sum.elim v fun i => -u i) hf h0 fun t => by
    have h := H t
    rw [sum_filter, sum_filter] at h
    rw [sum_filter, sum_disjSum]
    refine (sub_nonneg.2 h).trans_eq ?_
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    refine congrArg₂ _ (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun i _ => ?_)
    · by_cases hq : q j ≤ t <;> simp [hq]
    · by_cases hq : p i ≤ t <;> simp [hq]
  rw [sum_disjSum] at this
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib] at this
  linarith

theorem loss_antitone {φ : ℝ → ℝ} (hφ : Chooser φ) (hb : 0 ≤ b) : Antitone fun t => φ t - φ (t - b) := by
  intro s t hst
  rcases hb.eq_or_lt with h | h
  · simp [← h]
  · have := DueProcess.chord_le hφ (a := s) (c := b) (v := t) (h := b) h h (by linarith) hst
    dsimp only
    exact le_of_mul_le_mul_left this h

theorem smaller_side_prefers (hv : ∀ j ∈ V, 0 ≤ v j) (hb : 0 ≤ b) (hab : b ≤ a) (H : ∀ t, ∑ i ∈ O with p i ≤ t, u i ≤ ∑ j ∈ V with q j ≤ t, v j) :
    ∀ φ, Chooser φ → ∑ i ∈ O, u i * φ (p i) + ∑ j ∈ V, v j * φ (q j - a) ≤ ∑ i ∈ O, u i * φ (p i - b) + ∑ j ∈ V, v j * φ (q j) := by
  intro φ hφ
  have h1 := count_sum_le (loss_antitone hφ hb) (fun t => sub_nonneg.2 (hφ.1 (by linarith))) H
  have h2 : ∑ j ∈ V, v j * (φ (q j) - φ (q j - b)) ≤ ∑ j ∈ V, v j * (φ (q j) - φ (q j - a)) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (sub_le_sub_left (hφ.1 (by linarith)) _) (hv j hj)
  have h3 := h1.trans h2
  simp only [mul_sub, sum_sub_distrib] at h3
  linarith

theorem share_prefers (hu : ∀ i ∈ O, 0 ≤ u i) (hv : ∀ j ∈ V, 0 ≤ v j) (hb : 0 ≤ b) (hab : b ≤ a) (total : ∑ i ∈ O, u i ≤ ∑ j ∈ V, v j)
    (share : ∀ t, (∑ i ∈ O with p i ≤ t, u i) * ∑ j ∈ V, v j ≤ (∑ j ∈ V with q j ≤ t, v j) * ∑ i ∈ O, u i) :
    ∀ φ, Chooser φ → ∑ i ∈ O, u i * φ (p i) + ∑ j ∈ V, v j * φ (q j - a) ≤ ∑ i ∈ O, u i * φ (p i - b) + ∑ j ∈ V, v j * φ (q j) := by
  refine smaller_side_prefers hv hb hab fun t => ?_
  have h0 : 0 ≤ ∑ j ∈ V with q j ≤ t, v j := sum_nonneg fun j hj => hv j (mem_filter.1 hj).1
  have h1 := (share t).trans (mul_le_mul_of_nonneg_left total h0)
  rcases (sum_nonneg hv).eq_or_lt with h | h
  · have : ∑ i ∈ O with p i ≤ t, u i ≤ ∑ i ∈ O, u i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hu i hi
    linarith
  · exact le_of_mul_le_mul_right h1 h

theorem spread_prefers (hu : ∀ i ∈ O, 0 ≤ u i) (hv : ∀ j ∈ V, 0 ≤ v j) (hV : 0 < ∑ j ∈ V, v j) (hb : 0 < b) (same : a * ∑ j ∈ V, v j = b * (∑ i ∈ O, u i + ∑ j ∈ V, v j))
    (share : ∀ t, (∑ i ∈ O with p i ≤ t, u i) * ∑ j ∈ V, v j ≤ (∑ j ∈ V with q j ≤ t, v j) * ∑ i ∈ O, u i) :
    ∀ φ, Chooser φ → ∑ i ∈ O, u i * φ (p i) + ∑ j ∈ V, v j * φ (q j - a) ≤ ∑ i ∈ O, u i * φ (p i - b) + ∑ j ∈ V, v j * φ (q j - b) := by
  intro φ hφ
  set mO := ∑ i ∈ O, u i
  set mV := ∑ j ∈ V, v j
  have hO : 0 ≤ mO := sum_nonneg hu
  have hab : b ≤ a := le_of_mul_le_mul_right (by rw [same]; nlinarith [mul_nonneg hb.le hO]) hV
  have h1 : ∑ i ∈ O, u i * mV * (φ (p i) - φ (p i - b)) ≤ ∑ j ∈ V, v j * mO * (φ (q j) - φ (q j - b)) :=
    count_sum_le (O := O) (V := V) (u := fun i => u i * mV) (v := fun j => v j * mO) (p := p) (q := q) (f := fun t => φ t - φ (t - b)) (loss_antitone hφ hb.le) (fun t => sub_nonneg.2 (hφ.1 (by linarith))) fun t => by
      simp only [← sum_mul]; exact share t
  have h2 : a * ∑ j ∈ V, v j * (φ (q j) - φ (q j - b)) ≤ b * ∑ j ∈ V, v j * (φ (q j) - φ (q j - a)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := DueProcess.chord_le hφ (a := q j) (c := a) (v := q j) (h := b) (hb.trans_le hab) hb (by linarith) le_rfl
    nlinarith [mul_le_mul_of_nonneg_left this (hv j hj)]
  have e1 : ∑ i ∈ O, u i * mV * (φ (p i) - φ (p i - b)) = mV * ∑ i ∈ O, u i * (φ (p i) - φ (p i - b)) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ j ∈ V, v j * mO * (φ (q j) - φ (q j - b)) = mO * ∑ j ∈ V, v j * (φ (q j) - φ (q j - b)) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2] at h1
  set A := ∑ j ∈ V, v j * (φ (q j) - φ (q j - a)) with hA
  set S := ∑ j ∈ V, v j * (φ (q j) - φ (q j - b)) with hS
  set Q := ∑ i ∈ O, u i * (φ (p i) - φ (p i - b)) with hQ
  have h3 : Q + S ≤ A := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hb hV)
    have k1 := mul_le_mul_of_nonneg_left h1 hb.le
    have k2 := mul_le_mul_of_nonneg_right h2 hV.le
    have k3 : a * S * mV = b * (mO + mV) * S := by rw [mul_right_comm, same]
    linarith [show b * mV * (Q + S) = b * (mV * Q) + b * mV * S by ring, show b * (mO + mV) * S = b * (mO * S) + b * mV * S by ring, show b * mV * A = b * A * mV by ring]
  simp only [hA, hS, hQ, mul_sub, sum_sub_distrib] at h3
  linarith

end Sides

theorem mean_not_enough : ∃ φ, Chooser φ ∧ (φ (1 - 1) + φ (9 - 1) + (φ 5 + φ 5) : ℝ) < φ 1 + φ 9 + (φ (5 - 1) + φ (5 - 1)) :=
  ⟨_, chooser_min 1, by norm_num [min_def]⟩

theorem useful_not_enough :
    (∃ φ, Chooser φ ∧ (φ 10 / 2 + φ 0 / 2 + (3 / 4 * φ 10 + 1 / 4 * φ 0) : ℝ) < φ (10 + 3) / 2 + φ (0 + 3) / 2 + (φ 10 / 2 + φ 0 / 2)) ∧
      ∃ φ, Chooser φ ∧ (φ (10 + 3) / 2 + φ (0 + 3) / 2 + (φ 10 / 2 + φ 0 / 2) : ℝ) < φ 10 / 2 + φ 0 / 2 + (3 / 4 * φ 10 + 1 / 4 * φ 0) :=
  ⟨⟨id, chooser_id, by norm_num⟩, _, chooser_min 10, by norm_num [min_def]⟩

theorem dominance_weak (H : ∀ t, ∑ i ∈ P with x i ≤ t, w i ≤ ∑ i ∈ P with y i ≤ t, w i) {φ : ℝ → ℝ} (hφ : Monotone φ) : ∑ i ∈ P, w i * φ (y i) ≤ ∑ i ∈ P, w i * φ (x i) := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  obtain ⟨m, -, hm⟩ := exists_max_image P (fun i => max (x i) (y i)) hP
  set M := max (x m) (y m)
  have h1 := count_sum_le (O := P) (V := P) (u := w) (v := w) (p := x) (q := y) (f := fun t => max (φ M - φ t) 0)
    (fun s t hst => max_le_max (sub_le_sub_left (hφ hst) _) le_rfl) (fun t => le_max_right _ _) H
  have e : ∀ z : ι → ℝ, (∀ i ∈ P, z i ≤ M) → ∑ i ∈ P, w i * max (φ M - φ (z i)) 0 = φ M * ∑ i ∈ P, w i - ∑ i ∈ P, w i * φ (z i) := fun z hz => by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [max_eq_left (sub_nonneg.2 (hφ (hz i hi)))]; ring
  rw [e x fun i hi => (le_max_left _ _).trans (hm i hi), e y fun i hi => (le_max_right _ _).trans (hm i hi)] at h1
  linarith

section Funded

variable {J : Finset κ} {v p c : κ → ℝ} {m : ℝ}

theorem funded_iff (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j) (hx : ∀ i ∈ P, x i ≤ m) (hy : ∀ i ∈ P, y i ≤ m) (pay : ∀ j ∈ J, m ≤ p j - c j) (free_of_cost : Weak P w x y) :
    (∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (y i) + ∑ j ∈ J, v j * φ (p j) ≤ ∑ i ∈ P, w i * φ (x i) + ∑ j ∈ J, v j * φ (p j - c j)) ↔
      ∑ j ∈ J, v j * c j ≤ ∑ i ∈ P, w i * (x i - y i) := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id, mul_sub, sum_sub_distrib] at this ⊢
    linarith
  · intro H
    have table : Weak (P.disjSum J) (Sum.elim w v) (Sum.elim x fun j => p j - c j) (Sum.elim y p) := by
      rw [weak_iff_caps]
      intro k
      rw [sum_disjSum, sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases le_total k m with hk | hk
      · have h1 := weak_iff_caps.1 free_of_cost k
        have h2 : ∑ j ∈ J, v j * min (p j) k = ∑ j ∈ J, v j * min (p j - c j) k := sum_congr rfl fun j hj => by
          rw [min_eq_right (hk.trans (pay j hj)), min_eq_right (by linarith [pay j hj, hc j hj])]
        rw [h2]; linarith
      · have h1 : ∀ z : ι → ℝ, (∀ i ∈ P, z i ≤ m) → ∑ i ∈ P, w i * min (z i) k = ∑ i ∈ P, w i * z i := fun z hz =>
          sum_congr rfl fun i hi => by rw [min_eq_left ((hz i hi).trans hk)]
        have h2 : ∑ j ∈ J, v j * min (p j) k ≤ ∑ j ∈ J, v j * min (p j - c j) k + ∑ j ∈ J, v j * c j := by
          rw [← sum_add_distrib]
          refine sum_le_sum fun j hj => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hv j hj)
          rcases le_total (p j - c j) k with h | h
          · rw [min_eq_left h]; linarith [min_le_left (p j) k]
          · rw [min_eq_right h]; linarith [min_le_right (p j) k, hc j hj]
        rw [h1 x hx, h1 y hy]
        simp only [mul_sub, sum_sub_distrib] at H
        linarith
    intro φ hφ
    have := table φ hφ
    rw [sum_disjSum, sum_disjSum] at this
    exact this

theorem funded_superior (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j) (hx : ∀ i ∈ P, x i ≤ m) (hy : ∀ i ∈ P, y i ≤ m) (pay : ∀ j ∈ J, m ≤ p j - c j) (free_of_cost : Weak P w x y)
    (more : ∑ j ∈ J, v j * c j < ∑ i ∈ P, w i * (x i - y i)) :
    (∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (y i) + ∑ j ∈ J, v j * φ (p j) ≤ ∑ i ∈ P, w i * φ (x i) + ∑ j ∈ J, v j * φ (p j - c j)) ∧
      ∑ i ∈ P, w i * y i + ∑ j ∈ J, v j * p j < ∑ i ∈ P, w i * x i + ∑ j ∈ J, v j * (p j - c j) := by
  refine ⟨(funded_iff hv hc hx hy pay free_of_cost).2 more.le, ?_⟩
  simp only [mul_sub, sum_sub_distrib] at more ⊢
  linarith

end Funded

theorem perm_weak [Fintype ι] (hw : ∀ i, 0 ≤ w i) (σ : Equiv.Perm ι) (alike : ∀ i, w (σ i) = w i) (better : ∀ i, y i ≤ x (σ i)) : Weak univ w x y := fun φ hφ => by
  rw [← Equiv.sum_comp σ fun i => w i * φ (x i)]
  exact sum_le_sum fun i _ => by rw [alike i]; exact mul_le_mul_of_nonneg_left (hφ.1 (better i)) (hw i)

theorem perm_superior [Fintype ι] (hw : ∀ i, 0 ≤ w i) (σ : Equiv.Perm ι) (alike : ∀ i, w (σ i) = w i) (better : ∀ i, y i ≤ x (σ i)) {i : ι} (hi : 0 < w i) (more : y i < x (σ i)) : Sup univ w x y := by
  refine ⟨perm_weak hw σ alike better, id, chooser_id, ?_⟩
  rw [← Equiv.sum_comp σ fun i => w i * id (x i)]
  exact sum_lt_sum (fun i _ => by rw [alike i]; exact mul_le_mul_of_nonneg_left (better i) (hw i)) ⟨i, mem_univ _, by rw [alike i]; exact mul_lt_mul_of_pos_left more hi⟩

section Example

example : ∀ φ, Chooser φ → ∑ i : Fin 2, (1 : ℝ) * φ (![5, 9] i) + ∑ _j : Fin 1, (1 : ℝ) * φ (5 - 3) ≤ ∑ i : Fin 2, (1 : ℝ) * φ (![5, 9] i - 1) + ∑ _j : Fin 1, (1 : ℝ) * φ (5 - 1) := by
  refine spread_prefers (O := (univ : Finset (Fin 2))) (V := (univ : Finset (Fin 1))) (u := fun _ => 1) (v := fun _ => 1) (p := ![5, 9]) (q := fun _ => 5) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (by simp) one_pos (by norm_num) fun t => ?_
  rw [sum_filter, sum_filter, Fin.sum_univ_two]
  by_cases h5 : (5 : ℝ) ≤ t <;> by_cases h9 : (9 : ℝ) ≤ t <;> simp [h5, h9] <;> linarith

example : ∀ φ, Chooser φ → ∑ i : Fin 2, (1 : ℝ) * φ (![3, 8] i) + ∑ j : Fin 3, (1 : ℝ) * φ (![2, 3, 7] j - 2) ≤ ∑ i : Fin 2, (1 : ℝ) * φ (![3, 8] i - 1) + ∑ j : Fin 3, (1 : ℝ) * φ (![2, 3, 7] j) :=
  smaller_side_prefers (O := (univ : Finset (Fin 2))) (V := (univ : Finset (Fin 3))) (u := fun _ => 1) (v := fun _ => 1) (p := ![3, 8]) (q := ![2, 3, 7]) (fun _ _ => zero_le_one) (by norm_num) (by norm_num) fun t => by
    simp only [sum_filter, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases a2 : (2 : ℝ) ≤ t <;> by_cases a3 : (3 : ℝ) ≤ t <;> by_cases a7 : (7 : ℝ) ≤ t <;> by_cases a8 : (8 : ℝ) ≤ t <;>
      simp only [a2, a3, a7, a8, ↓reduceIte] <;> first | (norm_num; done) | (exfalso; linarith)

example : (∀ φ, Chooser φ → ∑ i : Fin 4, (1 : ℝ) * φ (![2, 10, 10, 10] i) + ∑ _j : Fin 2, (1 : ℝ) * φ 20 ≤ ∑ i : Fin 4, (1 : ℝ) * φ (![10, 10, 10, 9] i) + ∑ _j : Fin 2, (1 : ℝ) * φ (20 - 3)) := by
  refine (funded_iff (P := (univ : Finset (Fin 4))) (J := (univ : Finset (Fin 2))) (w := fun _ => 1) (v := fun _ => 1) (x := ![10, 10, 10, 9]) (y := ![2, 10, 10, 10]) (p := fun _ => 20) (c := fun _ => 3) (m := 10) (fun _ _ => zero_le_one) (fun _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num) (fun _ _ => by norm_num) ?_).2 (by norm_num [Fin.sum_univ_four, Fin.sum_univ_two])
  refine (OneHarm.weak_iff_levels fun _ _ => one_pos).2 fun j _ => ?_
  fin_cases j <;> norm_num [Fin.sum_univ_four, min_def]

example : Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![7, 4] ![3, 7] :=
  perm_superior (fun _ => zero_le_one) (Equiv.swap 0 1) (fun _ => rfl) (fun i => by fin_cases i <;> norm_num) (i := 0) one_pos (by norm_num)

example {φ : ℝ → ℝ} (hφ : Monotone φ) : ∑ i : Fin 2, (1 : ℝ) * φ (![7, 3] i) ≤ ∑ i : Fin 2, (1 : ℝ) * φ (![4, 9] i) :=
  dominance_weak (P := (univ : Finset (Fin 2))) (w := fun _ => 1) (x := ![4, 9]) (y := ![7, 3]) (fun t => by
    simp only [sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases a3 : (3 : ℝ) ≤ t <;> by_cases a4 : (4 : ℝ) ≤ t <;> by_cases a7 : (7 : ℝ) ≤ t <;> by_cases a9 : (9 : ℝ) ≤ t <;>
      simp only [a3, a4, a7, a9, ↓reduceIte] <;> first | (norm_num; done) | (exfalso; linarith)) hφ

end Example

end Lex.SideAgainstSide
