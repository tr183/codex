import Lex.FiniteLots

namespace Lex.LevelBetween

open Finset FiniteLots Contract

section Level

variable {κ : Type*} {P : Finset κ} {v x y : κ → ℝ} {K : ℝ}

private theorem caps_of_level (hv : ∀ i ∈ P, 0 ≤ v i) (h : ∀ i ∈ P, y i ≤ x i ∧ x i ≤ K ∨ K ≤ x i ∧ x i ≤ y i)
    (tot : ∑ i ∈ P, v i * y i ≤ ∑ i ∈ P, v i * x i) (k : ℝ) : ∑ i ∈ P, v i * min (y i) k ≤ ∑ i ∈ P, v i * min (x i) k := by
  rcases le_total k K with hk | hk
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
    rcases h i hi with h | h
    · exact min_le_min_right k h.1
    · rw [min_eq_right (hk.trans h.1)]; exact min_le_right _ _
  · have : ∑ i ∈ P, v i * (x i - y i) ≤ ∑ i ∈ P, v i * (min (x i) k - min (y i) k) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
      rcases h i hi with h | h
      · rw [min_eq_left (h.2.trans hk), min_eq_left (h.1.trans (h.2.trans hk))]
      · rcases le_total (x i) k with h1 | h1
        · rw [min_eq_left h1]; linarith [min_le_left (y i) k]
        · rw [min_eq_right h1, min_eq_right (h1.trans h.2)]; linarith [h.2]
    simp only [mul_sub, sum_sub_distrib] at this
    linarith

theorem weak_of_level (hv : ∀ i ∈ P, 0 ≤ v i) (h : ∀ i ∈ P, y i ≤ x i ∧ x i ≤ K ∨ K ≤ x i ∧ x i ≤ y i)
    (tot : ∑ i ∈ P, v i * y i ≤ ∑ i ∈ P, v i * x i) : Weak P v x y := weak_iff_caps.2 (caps_of_level hv h tot)

theorem sup_of_level (hv : ∀ i ∈ P, 0 ≤ v i) (h : ∀ i ∈ P, y i ≤ x i ∧ x i ≤ K ∨ K ≤ x i ∧ x i ≤ y i)
    (tot : ∑ i ∈ P, v i * y i ≤ ∑ i ∈ P, v i * x i) {j : κ} (hj : j ∈ P) (hvj : 0 < v j) (gain : y j < x j) : Sup P v x y := by
  refine sup_iff_caps.2 ⟨caps_of_level hv h tot, K, sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hvj⟩⟩
  · rcases h i hi with h | h
    · exact min_le_min_right K h.1
    · rw [min_eq_right h.1]; exact min_le_right _ _
  · rcases h j hj with h | h
    · rwa [min_eq_left h.2, min_eq_left (h.1.trans h.2)]
    · exact absurd h.2 (not_le.2 gain)

end Level

section Clause

variable {ι : Type*} [Fintype ι] {w c t : ι → ℝ} {v b x : ℝ}

def lot (b x : ℝ) (t c : ι → ℝ) (q : ℝ) : Option ι → ℝ := fun o => o.elim (b - (1 - q) * x) fun i => t i - q * c i

def weights (v : ℝ) (w : ι → ℝ) : Option ι → ℝ := fun o => o.elim v w

theorem unbound_iff (hv : 0 ≤ v) (hw : ∀ i, 0 ≤ w i) (hx : 0 ≤ x) (hc : ∀ i, 0 ≤ c i) (low : ∀ i, t i ≤ b - x) :
    (∀ q, 0 < q → q ≤ 1 → Weak univ (weights v w) (lot b x t c 0) (lot b x t c q)) ↔ v * x ≤ ∑ i, w i * c i := by
  constructor
  · intro h
    have := (h 1 one_pos le_rfl).mean
    simp only [Fintype.sum_option, weights, lot, Option.elim, mul_sub, sum_sub_distrib, zero_mul, sub_zero, one_mul, sub_self] at this
    linarith
  · intro h q hq _
    refine weak_of_level (K := b - x) (fun o _ => by cases o <;> simp [weights, hv, hw]) (fun o _ => ?_) ?_
    · rcases o with _ | i
      · refine Or.inr ⟨?_, ?_⟩ <;> simp only [lot, Option.elim] <;> nlinarith
      · refine Or.inl ⟨?_, ?_⟩ <;> simp only [lot, Option.elim]
        · nlinarith [mul_nonneg hq.le (hc i)]
        · linarith [low i]
    · have e : ∑ i, w i * (t i - q * c i) = ∑ i, w i * t i - q * ∑ i, w i * c i := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      simp only [Fintype.sum_option, weights, lot, Option.elim, e]
      simp only [zero_mul, sub_zero, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h hq.le]

example (q : ℝ) (h : 0 < q) (h' : q ≤ 1) : Weak univ (weights 1 fun _ : Fin 1 => 1) (lot 2 1 (fun _ => 1) (fun _ => 2) 0) (lot 2 1 (fun _ => 1) (fun _ => 2) q) :=
  (unbound_iff zero_le_one (fun _ => zero_le_one) zero_le_one (fun _ => zero_le_two) fun _ => by norm_num).2 (by simp) q h h'

end Clause

section Channels

variable {m n p a b c L : ℝ}

def shares (m n p : ℝ) : Fin 2 → ℝ := ![m, n * p]

def direct (a b : ℝ) : Fin 2 → ℝ := ![a, b]

def government (a b c L : ℝ) : Fin 2 → ℝ := ![a + c, b - L]

theorem government_better_iff (hn : 0 < n) (hp : 0 < p) (hc : 0 < c) (hL : 0 < L) (less : n * p * L < m * c) (weigh : n * p ≤ m) :
    Sup univ (shares m n p) (government a b c L) (direct a b) ↔ a ≤ b - L := by
  have hnp := mul_pos hn hp
  constructor
  · intro h
    by_contra hlt
    have := weak_iff_caps.1 h.1 a
    simp only [shares, government, direct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [min_self, min_eq_right (show a ≤ a + c by linarith), min_eq_left (show b - L ≤ a by linarith)] at this
    have : b - L < min b a := lt_min (by linarith) (by linarith)
    nlinarith
  · intro h
    refine ⟨weak_iff_caps.2 fun k => ?_, id, chooser_id, ?_⟩ <;>
      simp only [shares, government, direct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rcases le_total k (b - L) with h1 | h1
      · rw [min_eq_right h1, min_eq_right (show k ≤ b by linarith)]
        nlinarith [min_le_min_right k (show a ≤ a + c by linarith)]
      · rw [min_eq_left h1, min_eq_left (show a ≤ k by linarith)]
        rcases le_total (a + c) k with h2 | h2
        · rw [min_eq_left h2]; nlinarith [min_le_left b k]
        · rw [min_eq_right h2]
          have h3 : n * p * (min b k - (b - L)) ≤ n * p * (k - (b - L)) := mul_le_mul_of_nonneg_left (by linarith [min_le_right b k]) hnp.le
          have h4 : n * p * (k - (b - L)) ≤ m * (k - a) := mul_le_mul weigh (by linarith) (by linarith) (by linarith)
          linarith
    · simp only [id]; linarith

theorem direct_better_iff (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hc : 0 < c) (hL : 0 < L) (less : m * c < n * p * L) (level : b ≤ a + c) :
    Sup univ (shares m n p) (direct a b) (government a b c L) ↔ b - L ≤ a := by
  have hnp := mul_pos hn hp
  constructor
  · intro h
    by_contra hlt
    have := weak_iff_caps.1 h.1 (b - L)
    simp only [shares, government, direct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [min_self, min_eq_right (show b - L ≤ b by linarith), min_eq_left (show a ≤ b - L by linarith)] at this
    have : a < min (a + c) (b - L) := lt_min (by linarith) (by linarith)
    nlinarith
  · intro h
    refine ⟨weak_iff_caps.2 fun k => ?_, id, chooser_id, ?_⟩ <;>
      simp only [shares, government, direct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rcases le_total k a with h1 | h1
      · rw [min_eq_right h1, min_eq_right (show k ≤ a + c by linarith)]
        nlinarith [min_le_min_right k (show b - L ≤ b by linarith)]
      · rw [min_eq_left h1, min_eq_left (show b - L ≤ k by linarith)]
        rcases le_total b k with h2 | h2
        · rw [min_eq_left h2]; nlinarith [min_le_left (a + c) k]
        · rw [min_eq_right h2]
          have h3 : m * (min (a + c) k - a) ≤ m * (k - a) := mul_le_mul_of_nonneg_left (by linarith [min_le_right (a + c) k]) hm.le
          have h4 : m * (k - a) ≤ n * p * (k - (b - L)) := by
            rcases (h1.trans h2).eq_or_lt with h5 | h5
            · rw [show k = a by linarith, sub_self, mul_zero]; exact mul_nonneg hnp.le (by linarith)
            · have e1 : 0 ≤ (b - k) * (n * p * (a - (b - L))) := mul_nonneg (by linarith) (mul_nonneg hnp.le (by linarith))
              have e2 : 0 ≤ (k - a) * (n * p * L - m * (b - a)) := mul_nonneg (by linarith) (by nlinarith)
              have e3 : (b - a) * (n * p * (k - (b - L)) - m * (k - a)) = (b - k) * (n * p * (a - (b - L))) + (k - a) * (n * p * L - m * (b - a)) := by ring
              have := nonneg_of_mul_nonneg_right (e3 ▸ add_nonneg e1 e2) (sub_pos.2 h5)
              linarith
          linarith
    · simp only [id]; linarith

def split (a b c L x : ℝ) : Fin 2 → ℝ := ![a + c * x, b - L * x]

theorem split_iff (hm : 0 < m) (hn : 0 ≤ n) (hp : 0 ≤ p) (hc : 0 < c) (hL : 0 ≤ L) (hab : a < b) :
    (∃ x, 0 < x ∧ x ≤ 1 ∧ Sup univ (shares m n p) (split a b c L x) (split a b c L 0)) ↔ n * p * L ≤ m * c := by
  constructor
  · rintro ⟨x, hx, -, h⟩
    have := h.1.mean
    simp only [shares, split, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    refine le_of_mul_le_mul_right ?_ hx
    linarith
  · intro h
    have hcL : 0 < c + L := by linarith
    refine ⟨min 1 ((b - a) / (c + L)), lt_min one_pos (div_pos (by linarith) hcL), min_le_left _ _, ?_⟩
    have hx : 0 < min 1 ((b - a) / (c + L)) := lt_min one_pos (div_pos (by linarith) hcL)
    have hle : min 1 ((b - a) / (c + L)) * (c + L) ≤ b - a := (le_div_iff₀ hcL).1 (min_le_right _ _)
    generalize min 1 ((b - a) / (c + L)) = x at hx hle ⊢
    refine sup_of_level (K := a + c * x) (j := 0) (fun i _ => ?_) (fun i _ => ?_) ?_ (mem_univ 0) (by simpa [shares] using hm) ?_
    · fin_cases i
      · exact hm.le
      · exact mul_nonneg hn hp
    · fin_cases i
      · refine Or.inl ⟨?_, le_rfl⟩
        show a + c * 0 ≤ a + c * x
        nlinarith
      · refine Or.inr ⟨?_, ?_⟩
        · show a + c * x ≤ b - L * x
          nlinarith
        · show b - L * x ≤ b - L * 0
          nlinarith [mul_nonneg hL hx.le]
    · simp only [shares, split, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [mul_le_mul_of_nonneg_right h hx.le]
    · show a + c * 0 < a + c * x
      nlinarith [mul_pos hc hx]

example : ¬ Sup univ (shares 1 1 (1 / 4)) (direct 2 12) (government 2 12 1 8) := fun h => by
  have := weak_iff_caps.1 h.1 3
  simp only [shares, government, direct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  norm_num at this

example : Sup univ (shares 1 1 (1 / 2)) (government 2 4 1 1) (direct 2 4) :=
  (government_better_iff one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)).2 (by norm_num)

end Channels

end Lex.LevelBetween
