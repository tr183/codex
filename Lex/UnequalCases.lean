import Lex.RepeatedChecks

namespace Lex.UnequalCases

open Finset Contract RepeatedChecks DrawRanges

section One

variable {ι : Type*} {I : Finset ι} {a n : ι → ℝ} {b m D H N : ℝ}

theorem bound_anti {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) (hD : 0 < D) (hM : 0 < m * H) :
    bound l m D H < bound k m D H := by
  unfold bound
  have := mul_nonneg hk hD.le
  exact div_lt_div_of_pos_left hM (by linarith) (by linarith [mul_lt_mul_of_pos_right hkl hD])

theorem most_met_bound_iff (ha : ∀ i ∈ I, 0 ≤ a i) (hn : ∀ i ∈ I, 0 ≤ n i) (hN : ∀ i ∈ I, n i ≤ N) (hN0 : 0 < N)
    (hD : 0 < D) (hb : 0 < b) (hM : 0 < m * H) (below : b * (m * H) < ∑ i ∈ I, a i * (n i * D)) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Permitted (checkVal I a (fun _ => 0) (fun i => n i * D) b (-(m * H)) (m * H)) t →
        t ≤ bound N m D H) ↔
      b * (m * H) ≤ ∑ i ∈ I.filter (fun i => n i = N), a i * (N * D) := by
  classical
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hN1 : bound N m D H < 1 := by
      unfold bound; rw [div_lt_one (by linarith [mul_pos hN0 hD])]; linarith [mul_pos hN0 hD]
    set T := insert (1 : ℝ) ((I.filter fun i => n i < N).image fun i => bound (n i) m D H) with hT
    have hTne : T.Nonempty := ⟨1, mem_insert_self _ _⟩
    set t := T.min' hTne with ht
    have ht1 : t ≤ 1 := T.min'_le _ (mem_insert_self _ _)
    have hbt : bound N m D H < t := by
      refine (lt_min'_iff _ _).2 fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact hN1
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        rw [mem_filter] at hi
        exact bound_anti (hn i hi.1) hi.2 hD hM
    have ht0 : 0 ≤ t := (bound_mem hN0.le hD.le hM).1.trans hbt.le
    refine absurd (h t ⟨ht0, ht1⟩ ((unequal_checks_iff ha hn hD.le hb hM below ⟨ht0, ht1⟩).2 ?_)) (not_le.2 hbt)
    refine lt_of_eq_of_lt ?_ hlt
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases e : n i = N
    · rw [ite_eq_left e, e, ite_eq_left hbt]
    · rw [ite_eq_right e, ite_eq_right]
      exact not_lt.2 (T.min'_le _ (mem_insert_of_mem (mem_image.2 ⟨i, mem_filter.2 ⟨hi, lt_of_le_of_ne (hN i hi) e⟩,
          rfl⟩)))
  · intro h t ht hP
    by_contra hlt
    rw [not_le] at hlt
    refine absurd ((unequal_checks_iff ha hn hD.le hb hM below ht).1 hP) (not_lt.2 (h.trans ?_))
    rw [sum_filter]
    refine sum_le_sum fun i hi => ?_
    by_cases e : n i = N
    · rw [ite_eq_left e, e, ite_eq_left hlt]
    · rw [ite_eq_right e]
      split_ifs
      · exact mul_nonneg (ha i hi) (mul_nonneg (hn i hi) hD.le)
      · exact le_rfl

end One

section Same

variable {K : (ℝ → ℝ) → ℝ} {a b D H t u : ℝ} {k : ℕ}

def sameVal (K : (ℝ → ℝ) → ℝ) (a b D H : ℝ) (k : ℕ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  K φ + (a * φ (-(t * (k * D))) + b * φ (-(H * (1 - t) ^ k)))

theorem pow_sub_pow_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) (k : ℕ) : x ^ k - y ^ k ≤ k * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x * (x ^ k - y ^ k) ≤ 1 * (x ^ k - y ^ k) :=
      mul_le_mul_of_nonneg_right hx (sub_nonneg.2 (pow_le_pow_left₀ hy hyx k))
    have h2 : y ^ k * (x - y) ≤ 1 * (x - y) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hy (hyx.trans hx)) (sub_nonneg.2 hyx)
    have e : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by ring
    rw [e]; push_cast; linarith

theorem same_harm_iff (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hH : 0 < H) (hk : k ≠ 0) (below : b * H < a * D)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (sameVal K a b D H k) t ↔ t * (k * D) ≤ H * (1 - t) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hkD : 0 < k * D := mul_pos hk0 hD

  have cost : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      b * (H * (1 - u) ^ k - H * (1 - v) ^ k) < a * (v * (k * D) - u * (k * D)) := by
    intro u v h0 huv h1
    have h2 := pow_sub_pow_le (x := 1 - u) (y := 1 - v) (by linarith) (by linarith) (by linarith) k
    have h3 : b * (H * (1 - u) ^ k - H * (1 - v) ^ k) ≤ b * H * (k * (v - u)) := by
      have e : b * (H * (1 - u) ^ k - H * (1 - v) ^ k) = b * H * ((1 - u) ^ k - (1 - v) ^ k) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (h2.trans (by rw [show 1 - u - (1 - v) = v - u by ring])) (mul_pos hb hH).le
    have h4 : b * H * (k * (v - u)) < a * D * (k * (v - u)) :=
      mul_lt_mul_of_pos_right below (mul_pos hk0 (sub_pos.2 huv))
    calc _ ≤ _ := h3
      _ < _ := h4
      _ = _ := by ring
  constructor
  · intro hP
    by_contra hlt
    rw [not_le] at hlt

    have hcont : Continuous fun x : ℝ => x * (k * D) - H * (1 - x) ^ k := by fun_prop
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := t) ht.1 hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simp [hH.le], by simpa using hlt.le⟩)
    have hu0 : u * (k * D) = H * (1 - u) ^ k := sub_eq_zero.1 hu0
    have hut : u < t := lt_of_le_of_ne hu.2 fun e => by rw [e] at hu0; linarith
    refine hP.2 u ⟨hu.1, hu.2.trans ht.2⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have hc := cost hu.1 hut ht.2
      have hpow : (1 - t) ^ k ≤ (1 - u) ^ k := pow_le_pow_left₀ (by linarith [ht.2]) (by linarith) k
      set P := H * (1 - u) ^ k - H * (1 - t) ^ k with hPd
      set Q := t * (k * D) - u * (k * D) with hQd
      have hQ : 0 < Q := by rw [hQd, ← sub_mul]; exact mul_pos (sub_pos.2 hut) hkD
      have hP0 : 0 ≤ P := by rw [hPd, ← mul_sub]; exact mul_nonneg hH.le (sub_nonneg.2 hpow)
      unfold sameVal
      have e1 : -(t * (k * D)) = -(u * (k * D)) - Q := by rw [hQd]; ring
      have e2 : -(H * (1 - u) ^ k) = -(u * (k * D)) := by rw [hu0]
      have e3 : -(H * (1 - t) ^ k) = -(u * (k * D)) + P := by rw [hPd, hu0]; ring
      rw [e1, e2, e3]
      have hgain : 0 ≤ φ (-(u * (k * D))) - φ (-(u * (k * D)) - Q) := sub_nonneg.2 (hφ.1 (by linarith))
      rcases hP0.eq_or_lt with h0 | h0
      · rw [← h0, add_zero]
        linarith [mul_nonneg ha.le hgain]
      · have hch := DueProcess.chord_le hφ (a := -(u * (k * D))) (c := Q) (v := -(u * (k * D)) + P) (h := P) hQ h0
          (by linarith) (by linarith)
        rw [add_sub_cancel_right] at hch
        have h5 : Q * (b * (φ (-(u * (k * D)) + P) - φ (-(u * (k * D))))) ≤
            Q * (a * (φ (-(u * (k * D))) - φ (-(u * (k * D)) - Q))) :=
          calc _ = b * (Q * (φ (-(u * (k * D)) + P) - φ (-(u * (k * D))))) := by ring
            _ ≤ b * (P * (φ (-(u * (k * D))) - φ (-(u * (k * D)) - Q))) := mul_le_mul_of_nonneg_left hch hb.le
            _ = b * P * (φ (-(u * (k * D))) - φ (-(u * (k * D)) - Q)) := by ring
            _ ≤ a * Q * (φ (-(u * (k * D))) - φ (-(u * (k * D)) - Q)) := mul_le_mul_of_nonneg_right hc.le hgain
            _ = _ := by ring
        linarith [le_of_mul_le_mul_left h5 hQ]
    · have hc := cost hu.1 hut ht.2
      unfold sameVal
      simp only [id]
      linarith
  · intro hle
    refine ⟨ht, fun u hu hB => ?_⟩
    rcases lt_trichotomy u t with hut | rfl | hut
    ·
      have h1 := hB.1 _ (chooser_min (-(H * (1 - t) ^ k)))
      have hpow : (1 - t) ^ k < (1 - u) ^ k := pow_lt_pow_left₀ (by linarith) (by linarith [ht.2]) hk
      have h2 : -(H * (1 - u) ^ k) < -(H * (1 - t) ^ k) := neg_lt_neg (mul_lt_mul_of_pos_left hpow hH)
      unfold sameVal at h1
      simp only [min_self, min_eq_left h2.le, min_eq_right (neg_le_neg hle)] at h1
      have h3 := mul_lt_mul_of_pos_left h2 hb
      have h4 := mul_le_mul_of_nonneg_left (min_le_right (-(u * (k * D))) (-(H * (1 - t) ^ k))) ha.le
      linarith
    · obtain ⟨φ, -, h⟩ := hB.2; exact lt_irrefl _ h
    · have h1 := hB.1 id chooser_id
      have hc := cost ht.1 hut hu.2
      unfold sameVal at h1
      simp only [id] at h1
      linarith

theorem same_harm_lower (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hH : 0 < H) (hk : k ≠ 0) (below : b * H < a * D)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hP : Permitted (sameVal K a b D H k) t) : t ≤ bound k 1 D H := by
  have h := (same_harm_iff ha hb hD hH hk below ht).1 hP
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h1 : (1 - t) ^ k ≤ 1 - t := pow_le_of_le_one (by linarith [ht.2]) (by linarith [ht.1]) hk
  have h2 := mul_le_mul_of_nonneg_left h1 hH.le
  unfold bound
  rw [le_div_iff₀ (by linarith [mul_pos hk0 hD])]
  linarith

end Same

example : (∀ t ∈ Set.Icc (0 : ℝ) 1, Permitted (checkVal (univ : Finset Bool) (fun i => if i then 2 / 5 else 8 / 5)
    (fun _ => 0)
      (fun i => (if i then 4 else 1) * 1) 1 (-(1 * 1)) (1 * 1)) t → t ≤ bound 4 1 1 1) ∧ bound 4 1 1 1 = 1 / 5 := by
  refine ⟨(most_met_bound_iff (N := 4) (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)
    (fun i _ => by split_ifs <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp; norm_num)).2 ?_, by norm_num [bound]⟩
  have : (univ.filter fun i : Bool => (if i then (4 : ℝ) else 1) = 4) = {true} := by
    ext i; cases i <;> simp
  rw [this]; norm_num

example : ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, Permitted (checkVal (univ : Finset Bool) (fun i => if i then 1 / 5 else 9 / 5)
    (fun _ => 0)
      (fun i => (if i then 4 else 1) * 1) 1 (-(1 * 1)) (1 * 1)) t → t ≤ bound 4 1 1 1 := by
  rw [most_met_bound_iff (N := 4) (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)
    (fun i _ => by split_ifs <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)]
  have : (univ.filter fun i : Bool => (if i then (4 : ℝ) else 1) = 4) = {true} := by
    ext i; cases i <;> simp
  rw [this]; norm_num

example : Permitted (sameVal (fun _ => 0) 2 1 1 1 4) (13 / 100) ∧ ¬ Permitted (sameVal (fun _ => 0) 2 1 1 1 4)
    (14 / 100) :=
  ⟨(same_harm_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num),
    fun h => absurd ((same_harm_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 h) (by norm_num)⟩

example : (13 / 100 : ℝ) ≤ bound 4 1 1 1 := by
  have h := (same_harm_iff (K := fun _ => 0) (a := 2) (b := 1) (D := 1) (H := 1) (k := 4) (t :=
      13 / 100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).2 (by norm_num)
  have := same_harm_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ h
  exact_mod_cast this

end Lex.UnequalCases
