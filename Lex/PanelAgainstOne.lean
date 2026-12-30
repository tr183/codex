import Lex.SureAndChance
import Lex.SmallTable

namespace Lex.PanelAgainstOne

open Finset Contract FiniteLots

variable {κ : Type*} {P : Finset κ} {q h : κ → ℝ} {a p H c r h₁ u v b : ℝ}

theorem panel_iff (hH : 0 < H) (hq : ∀ k ∈ P, 0 ≤ q k) (one : ∑ k ∈ P, q k = 1) (h0 : ∀ k ∈ P, 0 ≤ h k)
    (hle : ∀ k ∈ P, h k ≤ H) :
    (∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ ∑ k ∈ P, q k * φ (a - h k)) ↔ ∑ k ∈ P, q k * h k ≤ p * H := by
  have key := SureAndChance.ends_iff (P := P) (w := q) (x := fun k => a - h k) (lo := a - H) (hi := a) (A := p)
    (B := 1 - p) (by linarith) hq (fun k hk => by have := hle k hk; show a - H ≤ a - h k; linarith)
    (fun k hk => by have := h0 k hk; show a - h k ≤ a; linarith) (by rw [one]; ring)
  have e : ∑ k ∈ P, q k * (a - h k) = a - ∑ k ∈ P, q k * h k := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  rw [e] at key
  constructor
  · intro H'
    have := key.1 fun φ hφ => by linarith [H' φ hφ]
    linarith
  · intro H' φ hφ
    have := key.2 (by linarith) φ hφ
    linarith

theorem one_iff [DecidableEq κ] (hH : 0 < H) (hq : ∀ k ∈ P, 0 ≤ q k) (one : ∑ k ∈ P, q k = 1) (h0 : ∀ k ∈ P, 0 ≤ h k)
    (hle : ∀ k ∈ P, h k ≤ H) :
    (∀ φ, Chooser φ → ∑ k ∈ P, q k * φ (a - h k) ≤ (1 - p) * φ a + p * φ (a - H)) ↔ p ≤ ∑ k ∈ P with h k = H, q k := by
  have key := SureAndChance.ends_rule_iff (P := P) (w := q) (x := fun k => a - h k) (lo := a - H) (hi := a) (A := p)
    (B := 1 - p) (by linarith) hq (fun k hk => by have := hle k hk; show a - H ≤ a - h k; linarith)
    (fun k hk => by have := h0 k hk; show a - h k ≤ a; linarith) (by rw [one]; ring)
  have e : (P.filter fun k => a - h k = a - H) = P.filter fun k => h k = H :=
    filter_congr fun k _ => by constructor <;> intro g <;> linarith
  rw [e] at key
  rw [← key]
  exact forall₂_congr fun φ _ => by rw [add_comm]

def three (p : ℝ) : Fin 3 → ℝ := ![(1 - p) ^ 3, 3 * p * (1 - p) ^ 2, 3 * p ^ 2 * (1 - p) + p ^ 3]

theorem three_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin 3) : 0 ≤ three p k := by
  have h := sub_nonneg.2 h1
  have e2 : 0 ≤ 3 * p ^ 2 * (1 - p) + p ^ 3 := add_nonneg (mul_nonneg (by positivity) h) (pow_nonneg h0 3)
  have e1 : 0 ≤ 3 * p * (1 - p) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  fin_cases k
  exacts [pow_nonneg h 3, e1, e2]

theorem three_sum : ∑ k, three p k = 1 := by
  simp only [three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem three_iff (hp : 0 < p) (hp1 : p < 1) (hH : 0 < H) (h0 : 0 ≤ h₁) (hle : h₁ ≤ H) :
    (∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ ∑ k, three p k * φ (a - ![0, h₁, H] k)) ↔
      3 * (1 - p) * h₁ ≤ (1 - 2 * p) * H := by
  rw [panel_iff hH (fun k _ => three_nonneg hp.le hp1.le k) three_sum
    (fun k _ => by fin_cases k; exacts [le_rfl, h0, hH.le]) (fun k _ => by fin_cases k; exacts [hH.le, hle, le_rfl])]
  have e : p * H - ∑ k, three p k * (![0, h₁, H] : Fin 3 → ℝ) k =
      p * (1 - p) * ((1 - 2 * p) * H - 3 * (1 - p) * h₁) := by
    simp only [three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  have hpos : 0 < p * (1 - p) := mul_pos hp (by linarith)
  constructor
  · intro g
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (by linarith) hpos)
  · intro g
    linarith [mul_nonneg hpos.le (sub_nonneg.2 g)]

theorem third_alone_refused (hp : 0 < p) (hp1 : p < 1) (hH : 0 < H) (hle : h₁ ≤ H) (third : H / 3 ≤ h₁) :
    ¬ ∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ ∑ k, three p k * φ (a - ![0, h₁, H] k) := fun g => by
  have h1 := (three_iff hp hp1 hH (by linarith) hle).1 g
  have h2 := mul_le_mul_of_nonneg_left third (by linarith : 0 ≤ 3 * (1 - p))
  have h3 := mul_pos hp hH
  nlinarith

theorem one_iff_of_part (hp : 0 < p) (hp1 : p < 1) (hH : 0 < H) (h0 : 0 ≤ h₁) (hlt : h₁ < H) :
    (∀ φ, Chooser φ → ∑ k, three p k * φ (a - ![0, h₁, H] k) ≤ (1 - p) * φ a + p * φ (a - H)) ↔ 1 / 2 ≤ p := by
  rw [one_iff hH (fun k _ => three_nonneg hp.le hp1.le k) three_sum
    (fun k _ => by fin_cases k; exacts [le_rfl, h0, hH.le])
    (fun k _ => by fin_cases k; exacts [hH.le, hlt.le, le_rfl])]
  have e : (univ.filter fun k => (![0, h₁, H] : Fin 3 → ℝ) k = H) = {2} := by
    ext k; fin_cases k <;> simp [hH.ne, hlt.ne]
  rw [e, sum_singleton]
  have e2 : three p 2 - p = p * (1 - p) * (2 * p - 1) := by
    simp only [three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hpos : 0 < p * (1 - p) := mul_pos hp (by linarith)
  constructor
  · intro g
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ p * (1 - p) * (2 * p - 1)) hpos
    linarith
  · intro g
    linarith [mul_nonneg hpos.le (by linarith : 0 ≤ 2 * p - 1)]

theorem cost_iff (hH : 0 < H) (hc : 0 ≤ c) (hq : ∀ k ∈ P, 0 < q k) (one : ∑ k ∈ P, q k = 1) (h0 : ∀ k ∈ P, 0 ≤ h k) :
    (∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ ∑ k ∈ P, q k * φ (a - c - h k)) ↔
      (∀ k ∈ P, c + h k ≤ H) ∧ c + ∑ k ∈ P, q k * h k ≤ p * H := by
  have e : ∑ k ∈ P, q k * (c + h k) = c + ∑ k ∈ P, q k * h k := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
  have conv : ∀ φ : ℝ → ℝ, ∑ k ∈ P, q k * φ (a - c - h k) = ∑ k ∈ P, q k * φ (a - (c + h k)) := fun φ =>
    sum_congr rfl fun k _ => by rw [sub_sub]
  simp only [conv]
  constructor
  · intro g
    have low : ∀ k ∈ P, c + h k ≤ H := by
      intro k hk
      by_contra hlt
      rw [not_le] at hlt
      have h1 := g _ (chooser_min (a - H))
      rw [min_eq_right (by linarith : a - H ≤ a), min_self] at h1
      have h2 : ∑ j ∈ P, q j * min (a - (c + h j)) (a - H) < ∑ j ∈ P, q j * (a - H) :=
        sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (min_le_right _ _) (hq j hj).le)
          ⟨k, hk, mul_lt_mul_of_pos_left (by rw [min_eq_left (by linarith)]; linarith) (hq k hk)⟩
      rw [← sum_mul, one] at h2
      linarith
    refine ⟨low, ?_⟩
    rw [← e]
    exact (panel_iff hH (fun k hk => (hq k hk).le) one (fun k hk => add_nonneg hc (h0 k hk)) low).1 g
  · rintro ⟨low, tot⟩
    exact (panel_iff hH (fun k hk => (hq k hk).le) one (fun k hk => add_nonneg hc (h0 k hk)) low).2 (by rwa [e])

theorem whole_harm_with_cost_refused (hH : 0 < H) (hc : 0 < c) (hq : ∀ k ∈ P, 0 < q k) (one : ∑ k ∈ P, q k = 1)
    (h0 : ∀ k ∈ P, 0 ≤ h k) {k : κ} (hk : k ∈ P) (whole : h k = H) :
    ¬ ∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ ∑ k ∈ P, q k * φ (a - c - h k) := fun g => by
  have := ((cost_iff hH hc.le hq one h0).1 g).1 k hk
  linarith

theorem quorum_iff (hH : 0 < H) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hcH : c ≤ H) :
    (∀ φ, Chooser φ → (1 - p) * φ a + p * φ (a - H) ≤ (1 - r) * φ (a - c) + r * φ (a - H)) ↔
      (1 - r) * c ≤ (p - r) * H := by
  have key := panel_iff (P := (univ : Finset (Fin 2))) (q := ![1 - r, r]) (h := ![c, H]) (a := a) (p := p) hH
    (fun k _ => by fin_cases k; exacts [sub_nonneg.2 hr1, hr]) (by simp [Fin.sum_univ_two])
    (fun k _ => by fin_cases k; exacts [hc, hH.le]) (fun k _ => by fin_cases k; exacts [hcH, le_rfl])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
  rw [key]
  constructor <;> intro g <;> linarith

theorem paid_iff (hH : 0 < H) (hq : ∀ k ∈ P, 0 ≤ q k) (one : ∑ k ∈ P, q k = 1) (h0 : ∀ k ∈ P, 0 ≤ h k)
    (hle : ∀ k ∈ P, h k ≤ H) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (high : a ≤ b - c) :
    (∀ φ, Chooser φ → v * ((1 - p) * φ a + p * φ (a - H)) + u * φ b ≤
        v * ∑ k ∈ P, q k * φ (a - h k) + u * φ (b - c)) ↔ u * c + v * ∑ k ∈ P, q k * h k ≤ v * (p * H) := by
  have e : ∀ m : ℝ, ∑ k ∈ P, q k * (m - h k) = m - ∑ k ∈ P, q k * h k := fun m => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  constructor
  · intro g
    have := g id chooser_id
    simp only [id, e] at this
    linarith
  · intro g φ hφ
    have panel : (∑ k ∈ P, q k * h k) * (φ a - φ (a - H)) ≥ (φ a - ∑ k ∈ P, q k * φ (a - h k)) * H := by
      have : φ a - ∑ k ∈ P, q k * φ (a - h k) = ∑ k ∈ P, q k * (φ a - φ (a - h k)) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
      rw [this, sum_mul, sum_mul]
      refine sum_le_sum fun k hk => ?_
      have := Chooser.secant_le' hφ (x₁ := a - H) (y₁ := a) (x₂ := a - h k) (y₂ := a) (by linarith)
        (by linarith [h0 k hk]) (by linarith [hle k hk]) le_rfl
      nlinarith [mul_le_mul_of_nonneg_left this (hq k hk)]
    have pay := Chooser.secant_le' hφ (x₁ := a - H) (y₁ := a) (x₂ := b - c) (y₂ := b) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hm : 0 ≤ φ a - φ (a - H) := sub_nonneg.2 (hφ.1 (by linarith))
    have g' := mul_le_mul_of_nonneg_right g hm
    have p1 := mul_le_mul_of_nonneg_left panel hv
    have p2 := mul_le_mul_of_nonneg_left pay hu
    refine le_of_mul_le_mul_right ?_ hH
    nlinarith

section InContract

variable {W : World} {C : Contract W} {panel sole : C.Law} [Fintype κ] {B : κ → Prop} [DecidablePred B]

theorem sole_eq (one : ∑ k, q k = 1) (φ : ℝ → ℝ) : ∑ k, q k * φ (if B k then a - H else a) =
    (1 - ∑ k with B k, q k) * φ a + (∑ k with B k, q k) * φ (a - H) := by
  rw [← one, ← sum_filter_add_sum_filter_not univ B q, ← sum_filter_add_sum_filter_not univ B, sum_mul]
  have e1 : ∑ k with B k, q k * φ (if B k then a - H else a) = ∑ k with B k, q k * φ (a - H) :=
    sum_congr rfl fun k hk => by rw [ite_eq_left (mem_filter.1 hk).2]
  have e2 : ∑ k with ¬ B k, q k * φ (if B k then a - H else a) = (∑ k with ¬ B k, q k) * φ a := by
    rw [sum_mul]; exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_filter.1 hk).2]
  rw [e1, e2]; ring

theorem panel_prefers_iff (hL : OnLots C (C.welfare panel) (C.welfare sole) (univ : Finset κ) q (fun k => a - h k)
      fun k => if B k then a - H else a) (hH : 0 < H) (hq : ∀ k, 0 ≤ q k) (one : ∑ k, q k = 1) (h0 : ∀ k, 0 ≤ h k)
    (hle : ∀ k, h k ≤ H) : C.Prefers panel sole ↔ ∑ k, q k * h k ≤ (∑ k with B k, q k) * H := by
  have e : C.Prefers panel sole ↔ Weak univ q (fun k => a - h k) fun k => if B k then a - H else a := prefersP_iff hL
  rw [e, ← panel_iff (a := a) hH (fun k _ => hq k) one (fun k _ => h0 k) fun k _ => hle k]
  exact forall₂_congr fun φ _ => by rw [sole_eq one]

theorem panel_superior (hL : OnLots C (C.welfare panel) (C.welfare sole) (univ : Finset κ) q (fun k => a - h k)
      fun k => if B k then a - H else a) (hH : 0 < H) (hq : ∀ k, 0 ≤ q k) (one : ∑ k, q k = 1) (h0 : ∀ k, 0 ≤ h k)
    (hle : ∀ k, h k ≤ H) (less : ∑ k, q k * h k < (∑ k with B k, q k) * H) : C.Superior panel sole := by
  rw [superior_iff hL]
  refine ⟨(prefersP_iff hL).1 ((panel_prefers_iff hL hH hq one h0 hle).2 less.le), id, chooser_id, ?_⟩
  rw [sole_eq one]
  have : ∑ k, q k * id (a - h k) = a - ∑ k, q k * h k := by
    simp only [id, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul]
  rw [this]
  simp only [id]
  linarith

end InContract

theorem enough_consent_le {ι : Type*} {S : Finset ι} {yes : κ → ι → Prop} [∀ k i, Decidable (yes k i)] {m : ℕ}
    (hq : ∀ k ∈ P, 0 ≤ q k) : (m : ℝ) * ∑ k ∈ P with m ≤ #{i ∈ S | yes k i}, q k ≤ ∑ i ∈ S, ∑ k ∈ P with yes k i, q k := by
  have e : ∑ i ∈ S, ∑ k ∈ P with yes k i, q k = ∑ k ∈ P, (#{i ∈ S | yes k i} : ℝ) * q k := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [e, sum_filter, mul_sum]
  refine sum_le_sum fun k hk => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hq k hk)
  · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg _) (hq k hk)

example : ((2 : ℕ) : ℝ) * ∑ k : Fin 4 with 2 ≤ #{_i : Fin 3 | k = 0}, (1 / 4 : ℝ) ≤ ∑ _i : Fin 3, ∑ k : Fin 4 with k = 0, (1 / 4 : ℝ) :=
  enough_consent_le (P := univ) (S := univ) (yes := fun (k : Fin 4) (_ : Fin 3) => k = 0) fun _ _ => by norm_num

example : (∀ φ, Chooser φ → (1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1) ≤ ∑ k, three (1 / 10) k * φ (0 - ![0, 1 / 4, 1] k)) ∧
    ¬ ∀ φ, Chooser φ → (1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1) ≤ ∑ k, three (1 / 10) k * φ (0 - ![0, 1 / 3, 1] k) :=
  ⟨(three_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    third_alone_refused (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

example : ∀ φ, Chooser φ → ∑ k, three (6 / 10) k * φ (0 - ![0, 1 / 4, 1] k) ≤ (1 - 6 / 10) * φ 0 + 6 / 10 * φ (0 - 1) :=
  (one_iff_of_part (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ∀ φ, Chooser φ → (1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1) ≤ (1 - 1 / 50) * φ (0 - 1 / 20) + 1 / 50 * φ (0 - 1) :=
  (quorum_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → (1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1) ≤
      ∑ k : Fin 2, ![9 / 10, 1 / 10] k * φ (0 - 1 / 20 - ![0, 1 / 2] k)) ∧
    ¬ ∀ φ, Chooser φ → (1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1) ≤
      ∑ k : Fin 2, ![99 / 100, 1 / 100] k * φ (0 - 1 / 20 - ![0, 1] k) :=
  ⟨(cost_iff (P := univ) (by norm_num) (by norm_num) (fun k _ => by fin_cases k <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) fun k _ => by fin_cases k <;> norm_num).2
      ⟨fun k _ => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    whole_harm_with_cost_refused (P := univ) (by norm_num) (by norm_num) (fun k _ => by fin_cases k <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) (fun k _ => by fin_cases k <;> norm_num) (mem_univ (1 : Fin 2)) (by norm_num)⟩

example : ∀ φ, Chooser φ → 100 * ((1 - 1 / 10) * φ 0 + 1 / 10 * φ (0 - 1)) + 10 * φ 5 ≤
    100 * ∑ k : Fin 2, ![98 / 100, 2 / 100] k * φ (0 - ![0, 1] k) + 10 * φ (5 - 1 / 100) :=
  (paid_iff (P := univ) (by norm_num) (fun k _ => by fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (fun k _ => by fin_cases k <;> norm_num) (fun k _ => by fin_cases k <;> norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 (by norm_num [Fin.sum_univ_two])

def exPanel (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 5 - (if l then ![1, 1, 0] s else ![3, 0, 0] s) else 7

example : (SmallTable.mk exPanel).Superior true false := by
  have hL : OnLots (SmallTable.mk exPanel) ((SmallTable.mk exPanel).welfare true) ((SmallTable.mk exPanel).welfare false)
      (univ : Finset (Fin 3)) (fun _ => 1 / 3) (fun k => 5 - ![1, 1, 0] k) fun k => if k = 0 then 5 - 3 else 5 := by
    refine ⟨fun _ => 3, fun _ φ => 12 * φ 7, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exPanel true s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exPanel false s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exPanel] <;> ring
  refine panel_superior hL (by norm_num) (fun _ => by norm_num) (by norm_num) (fun k => by fin_cases k <;> norm_num)
    (fun k => by fin_cases k <;> norm_num) ?_
  have : (univ.filter fun k : Fin 3 => k = 0) = {0} := by decide
  rw [this, sum_singleton]
  norm_num [Fin.sum_univ_three]

end Lex.PanelAgainstOne
