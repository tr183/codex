import Lex.OneHarm
import Lex.DrawRanges
import Lex.SureTable

namespace Lex.EvenLot

open Finset Contract FiniteLots

section Payments

variable {ι : Type*} [Fintype ι] {W p c w : ι → ℝ} {k d : ℝ}

noncomputable def payment (c p : ι → ℝ) (i : ι) : ℝ := c i * (p i - 1 / Fintype.card ι)

theorem same_mean (i : ι) : W i - c i / Fintype.card ι - payment c p i = W i - p i * c i := by
  unfold payment; ring

variable [Nonempty ι]

private theorem card_pos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

theorem payments_zero (C : ℝ) (one : ∑ i, p i = 1) : ∑ i, payment (fun _ : ι => C) p i = 0 := by
  unfold payment
  rw [← mul_sum, sum_sub_distrib, one, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel card_pos'.ne', sub_self,
    mul_zero]

omit [Nonempty ι] in

theorem surplus_eq : ∑ i, payment c p i = ∑ i, c i * p i - (∑ i, c i) / Fintype.card ι := by
  unfold payment
  rw [sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem surplus_iff : 0 ≤ ∑ i, payment c p i ↔
    ∀ i, W i - p i * c i ≤ W i - c i / Fintype.card ι - payment c p i + (∑ j, payment c p j) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := card_pos'
  constructor
  · intro h i
    rw [same_mean]
    linarith [div_nonneg h hn.le]
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := h i
    rw [same_mean] at this
    have h2 : 0 ≤ (∑ j, payment c p j) / Fintype.card ι := by linarith
    have h3 := mul_nonneg h2 hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at h3

theorem surplus_nonneg (along : Monovary c p) (one : ∑ i, p i = 1) : 0 ≤ ∑ i, payment c p i := by
  have hn : (0 : ℝ) < Fintype.card ι := card_pos'
  have h := along.sum_mul_sum_le_card_mul_sum
  rw [one, mul_one] at h
  rw [surplus_eq, sub_nonneg, div_le_iff₀ hn]
  linarith

theorem even_lot_superior (hw : ∀ i, 0 < w i) (more : 0 < ∑ i, payment c p i) :
    Sup univ w (fun i => W i - c i / Fintype.card ι - payment c p i + (∑ j, payment c p j) / Fintype.card ι)
      fun i => W i - p i * c i := by
  have hn : (0 : ℝ) < Fintype.card ι := card_pos'
  have lt : ∀ i, W i - p i * c i < W i - c i / Fintype.card ι - payment c p i +
      (∑ j, payment c p j) / Fintype.card ι := fun i => by
    rw [same_mean]
    linarith [div_pos more hn]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact sup_of_le (fun i _ => (hw i).le) (fun i _ => (lt i).le) (mem_univ i) (hw i) (lt i)

omit [Fintype ι] [Nonempty ι] in

theorem death_loses_more (hk : 0 ≤ k) (along : Monovary W p) : Monovary (fun i => k * (W i - d)) p := fun i j h =>
  mul_le_mul_of_nonneg_left (by linarith [along h]) hk

omit [Nonempty ι] in

theorem worst_kept {C : ℝ} {i₀ : ι} (hC : 0 ≤ C) (lowest : ∀ i, W i₀ - p i₀ * C ≤ W i - p i * C)
    (even : p i₀ ≤ 1 / Fintype.card ι) (i : ι) : W i₀ - C ≤ W i - payment (fun _ => C) p i - C := by
  have h := lowest i
  have h2 := mul_le_mul_of_nonneg_right even hC
  unfold payment
  linarith

end Payments

variable {a b u v u' v' x y c s t p q : ℝ}

private theorem between {p q p' q' : ℝ} (h1 : min p' q' ≤ min p q) (h2 : max p q ≤ max p' q') (hp : p' < p) (hq : q < q') :
    p' ≤ q ∧ p ≤ q' := by
  constructor
  · by_contra h
    rw [not_le] at h
    exact absurd h1 (not_le.2 ((min_le_right p q).trans_lt (lt_min h hq)))
  · by_contra h
    rw [not_le] at h
    exact absurd h2 (not_le.2 ((max_lt hp h).trans_le (le_max_left p q)))

theorem equal_totals_iff (ha : 0 < a) (hb : 0 < b) (tot : a * u + b * v = a * u' + b * v') :
    (∀ φ, Chooser φ → a * φ u' + b * φ v' ≤ a * φ u + b * φ v) ↔ min u' v' ≤ min u v ∧ max u v ≤ max u' v' := by
  constructor
  · intro G
    constructor
    · by_contra h
      rw [not_le] at h
      have g := G _ (chooser_min (min u' v'))
      rw [min_eq_right (min_le_left u' v'), min_eq_right (min_le_right u' v')] at g
      have l1 := mul_le_mul_of_nonneg_left (min_le_right u (min u' v')) ha.le
      have l2 := mul_le_mul_of_nonneg_left (min_le_right v (min u' v')) hb.le
      rcases min_lt_iff.1 h with e | e
      · rw [min_eq_left e.le] at g
        linarith [mul_lt_mul_of_pos_left e ha]
      · rw [min_eq_left e.le] at g
        linarith [mul_lt_mul_of_pos_left e hb]
    · by_contra h
      rw [not_le] at h
      have g := G _ (chooser_min (max u' v'))
      rw [min_eq_left (le_max_left u' v'), min_eq_left (le_max_right u' v')] at g
      have l1 := mul_le_mul_of_nonneg_left (min_le_left u (max u' v')) ha.le
      have l2 := mul_le_mul_of_nonneg_left (min_le_left v (max u' v')) hb.le
      rcases lt_max_iff.1 h with e | e
      · rw [min_eq_right e.le] at g
        linarith [mul_lt_mul_of_pos_left e ha]
      · rw [min_eq_right e.le] at g
        linarith [mul_lt_mul_of_pos_left e hb]
  · rintro ⟨h1, h2⟩ φ hφ
    have h1' : min v' u' ≤ min v u := by rw [min_comm v', min_comm v]; exact h1
    have h2' : max v u ≤ max v' u' := by rw [max_comm v', max_comm v]; exact h2
    have key := ExchangeMoves.exchange_weak (P := (univ : Finset (Fin 2))) (w := ![a, b]) (x := ![u, v]) (y := ![u', v'])
      (fun i _ => by fin_cases i; exacts [ha.le, hb.le])
      (fun i _ j _ hi hj => by
        fin_cases i <;> fin_cases j
        · exact absurd hi (lt_asymm hj)
        · exact between h1 h2 hi hj
        · exact between h1' h2' hi hj
        · exact absurd hi (lt_asymm hj))
      (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; exact tot.ge)
      φ hφ
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using key

theorem equalizing_best {r : ℝ} (ha : 0 < a) (hb : 0 < b) (tie : a * c = b * s) (even : x - (1 - t) * c = y - t * s) :
    ∀ φ, Chooser φ → a * φ (x - (1 - r) * c) + b * φ (y - r * s) ≤ a * φ (x - (1 - t) * c) + b * φ (y - t * s) := by
  have tot : a * (x - (1 - t) * c) + b * (y - t * s) = a * (x - (1 - r) * c) + b * (y - r * s) := by
    linear_combination (t - r) * tie
  refine (equal_totals_iff ha hb tot).2 ?_
  rw [← even, min_self, max_self]
  have h : (a + b) * (x - (1 - t) * c) = a * (x - (1 - r) * c) + b * (y - r * s) := by rw [← tot, ← even]; ring
  constructor
  · by_contra hno
    rw [not_le, lt_min_iff] at hno
    linarith [mul_lt_mul_of_pos_left hno.1 ha, mul_lt_mul_of_pos_left hno.2 hb]
  · by_contra hno
    rw [not_le, max_lt_iff] at hno
    linarith [mul_lt_mul_of_pos_left hno.1 ha, mul_lt_mul_of_pos_left hno.2 hb]

theorem equalizing_alone {r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (tie : a * c = b * s) (even : x - (1 - t) * c = y - t * s) (hr : r ≠ t) :
    ∃ φ, Chooser φ ∧ a * φ (x - (1 - r) * c) + b * φ (y - r * s) < a * φ (x - (1 - t) * c) + b * φ (y - t * s) := by
  by_contra h
  push Not at h
  have h1 := (equal_totals_iff ha hb (by linear_combination (r - t) * tie)).1 h
  rw [← even, min_self, max_self] at h1
  have h2 := h1.1.trans (min_le_left _ _)
  have h3 := (le_max_left _ _).trans h1.2
  have h4 : (r - t) * c = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact hr (sub_eq_zero.1 h5)
  · exact hc.ne' h5

theorem nearer_same_side (ha : 0 < a) (hb : 0 < b) (tot : a * u + b * v = a * u' + b * v') (side : v ≤ u)
    (nearer : u - v ≤ u' - v') : ∀ φ, Chooser φ → a * φ u' + b * φ v' ≤ a * φ u + b * φ v := by
  have hab : 0 < a + b := by linarith
  have h1 : v' ≤ v := by
    refine le_of_mul_le_mul_left ?_ hab
    have := mul_le_mul_of_nonneg_left nearer ha.le
    linarith
  have h2 : u ≤ u' := by
    refine le_of_mul_le_mul_left ?_ hab
    have := mul_le_mul_of_nonneg_left nearer hb.le
    linarith
  refine (equal_totals_iff ha hb tot).2 ⟨?_, ?_⟩
  · rw [min_eq_right side, min_eq_right (by linarith)]; exact h1
  · rw [max_eq_left side, max_eq_left (by linarith)]; exact h2

theorem swap_sup {k : ℝ} (hk : 0 < k) (ne : p ≠ q) :
    Sup (univ : Finset (Fin 2)) (fun _ => k) (fun _ => (p + q) / 2) ![p, q] := by
  rw [OneHarm.level_sup_iff fun _ _ => hk]
  refine ⟨le_of_eq ?_, 0, mem_univ _, fun h => ne ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · have : p = (p + q) / 2 := h
    linarith

theorem swap_superior {W : World} {C : Contract W} {cap : W.Being → Prop} {draw fixed : C.Law} {k : ℝ} (hk : 0 < k)
    (ne : p ≠ q) (hL : OnLots C (C.apgProfile cap (C.welfare draw)) (C.apgProfile cap (C.welfare fixed))
      (univ : Finset (Fin 2)) (fun _ => k) (fun _ => (p + q) / 2) ![p, q]) :
    C.SuperiorAPG cap draw fixed ∧ (draw ∈ C.feasible → ¬ C.JustifiedAPG cap fixed) := by
  have h : C.SuperiorAPG cap draw fixed := (superiorP_iff hL).2 (swap_sup hk ne)
  exact ⟨h, fun hf hJ => hJ.2 draw hf h⟩

noncomputable def pains (a b p q : ℝ) : (ℝ → ℝ) → ℝ → ℝ := DrawRanges.twoVal (fun _ => 0) a (-p) p b 0 q

theorem pains_iff (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (b * q < a * p → (DrawRanges.Permitted (pains a b p q) t ↔ p / (p + q) ≤ t)) ∧
      (a * p < b * q → (DrawRanges.Permitted (pains a b p q) t ↔ t ≤ p / (p + q))) ∧
        (a * p = b * q → (DrawRanges.Permitted (pains a b p q) t ↔ t = p / (p + q))) := by
  have hpq : 0 < p + q := by linarith
  have e : DrawRanges.clamp01 (DrawRanges.cross (-p) p 0 q) = p / (p + q) := by
    unfold DrawRanges.cross
    rw [show (0 : ℝ) - -p = p by ring]
    exact DrawRanges.clamp01_of_mem (div_pos hp hpq).le ((div_le_one hpq).2 (by linarith))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [pains, DrawRanges.twoGroup_permitted_iff ha hb hp hq h ht, e]
  · rw [pains, DrawRanges.twoGroup_permitted_iff_of_lt ha hb hp hq h ht, e]
  · rw [pains, DrawRanges.twoGroup_permitted_iff_of_eq ha hb hp hq h ht, e]

example : (∑ i : Fin 2, payment (fun _ => 4) ![1 / 4, 3 / 4] i = 0) ∧
    ∀ i : Fin 2, (![10, 12] : Fin 2 → ℝ) i - 4 / Fintype.card (Fin 2) - payment (fun _ => 4) ![1 / 4, 3 / 4] i = 9 :=
  ⟨payments_zero 4 (by norm_num [Fin.sum_univ_two]), fun i => by
    have := same_mean (W := ![10, 12]) (p := ![1 / 4, 3 / 4]) (c := fun _ : Fin 2 => 4) i
    rw [this]; fin_cases i <;> norm_num⟩

example : 0 ≤ ∑ i : Fin 2, payment (fun i => 1 / 2 * ((![1, 3] : Fin 2 → ℝ) i - 0)) ![1 / 4, 3 / 4] i :=
  surplus_nonneg (death_loses_more (by norm_num) fun i j h => by fin_cases i <;> fin_cases j <;> norm_num at *)
    (by norm_num [Fin.sum_univ_two])

example : Sup univ (fun _ : Fin 2 => (1 : ℝ))
    (fun i => (![1, 3] : Fin 2 → ℝ) i - (![1 / 2, 3 / 2] : Fin 2 → ℝ) i / Fintype.card (Fin 2) -
      payment ![1 / 2, 3 / 2] ![1 / 4, 3 / 4] i + (∑ j, payment ![1 / 2, 3 / 2] ![1 / 4, 3 / 4] j) / Fintype.card (Fin 2))
    fun i => (![1, 3] : Fin 2 → ℝ) i - (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (![1 / 2, 3 / 2] : Fin 2 → ℝ) i :=
  even_lot_superior (fun _ => one_pos) (by norm_num [payment, Fin.sum_univ_two])

example : ∀ i : Fin 2, (10 : ℝ) - 4 ≤ ![10, 12] i - payment (fun _ => 4) ![1 / 4, 3 / 4] i - 4 :=
  worst_kept (W := ![10, 12]) (i₀ := (0 : Fin 2)) (by norm_num) (fun i => by fin_cases i <;> norm_num) (by norm_num)

example : (∀ φ, Chooser φ → 1 * φ 2 + 2 * φ 5 ≤ 1 * φ 4 + 2 * φ 4) ∧
    ¬ ∀ φ, Chooser φ → 1 * φ 6 + 2 * φ 3 ≤ 1 * φ 2 + 2 * φ 5 :=
  ⟨(equal_totals_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), fun h => by
    have := ((equal_totals_iff (by norm_num) (by norm_num) (by norm_num)).1 h).1
    norm_num at this⟩

example : ∀ φ, Chooser φ → 1 * φ (10 - (1 - 1 / 2) * 4) + 1 * φ (12 - 1 / 2 * 4) ≤
    1 * φ (10 - (1 - 3 / 4) * 4) + 1 * φ (12 - 3 / 4 * 4) :=
  equalizing_best (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : DrawRanges.Permitted (pains 1 1 1 3) (1 / 4) ∧ ¬ DrawRanges.Permitted (pains 1 1 1 3) (1 / 2) :=
  ⟨((pains_iff one_pos one_pos one_pos (by norm_num) (by norm_num)).2.1 (by norm_num)).2 (by norm_num), fun h => by
    have := ((pains_iff one_pos one_pos one_pos (by norm_num) (by norm_num)).2.1 (by norm_num)).1 h
    norm_num at this⟩

example : Sup (univ : Finset (Fin 2)) (fun _ => (3 : ℝ)) (fun _ => (2 + 6) / 2) ![2, 6] := swap_sup (by norm_num) (by norm_num)

example : ∀ φ, Chooser φ → 1 * φ 7 + 2 * φ 1 ≤ 1 * φ 5 + 2 * φ 2 :=
  nearer_same_side (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def exSwap (l : Bool) (b : Fin 5) : ℝ := if b = 0 then (if l then (2 + 6) / 2 else 2) else if b = 1 then (if l then (2 + 6) / 2 else 6) else 9

example (cap : Checks.TwoOffices.world.Being → Prop) :
    (SureTable.con exSwap).SuperiorAPG cap true false ∧ ¬ (SureTable.con exSwap).JustifiedAPG cap false := by
  have hL : OnLots (SureTable.con exSwap) ((SureTable.con exSwap).apgProfile cap ((SureTable.con exSwap).welfare true))
      ((SureTable.con exSwap).apgProfile cap ((SureTable.con exSwap).welfare false)) (univ : Finset (Fin 2)) (fun _ => 1)
      (fun _ => (2 + 6) / 2) ![2, 6] := by
    refine ⟨fun _ => 3, fun _ φ => 9 * φ 9, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ?_⟩⟩
    rw [SureTable.apg_eq, SureTable.apg_eq, SmallTable.valueP_eq, SmallTable.valueP_eq]
    constructor <;> simp [Fin.sum_univ_succ, exSwap] <;> ring
  have h := swap_superior one_pos (by norm_num) hL
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

example {r : ℝ} (hr : r ≠ 1 / 3) : (∀ φ, Chooser φ → 2 * φ (0 - (1 - r) * 1) + 1 * φ (0 - r * 2) ≤
      2 * φ (0 - (1 - 1 / 3) * 1) + 1 * φ (0 - 1 / 3 * 2)) ∧
    ∃ φ, Chooser φ ∧ 2 * φ (0 - (1 - r) * 1) + 1 * φ (0 - r * 2) < 2 * φ (0 - (1 - 1 / 3) * 1) + 1 * φ (0 - 1 / 3 * 2) :=
  ⟨equalizing_best (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    equalizing_alone (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr⟩

example : (∀ x : ℝ, ∀ φ, Chooser φ → 1 * φ (3 - x) + 1 * φ (-6 + x) ≤ 1 * φ (3 - 9 / 2) + 1 * φ (-6 + 9 / 2)) ∧
    ((∀ φ, Chooser φ → 1 * φ 8 + 1 * φ 4 ≤ 1 * φ 6 + 1 * φ 6) ∧ ¬ ∀ φ, Chooser φ → 1 * φ 6 + 1 * φ 6 ≤ 1 * φ 8 + 1 * φ 4) ∧
    (∀ φ, Chooser φ → 1 * φ (10 - 2) + 1 * φ 2 ≤ 1 * φ (10 - 4) + 1 * φ 4) ∧
      ¬ ∀ φ, Chooser φ → 1 * φ (10 - 4) + 1 * φ 4 ≤ 1 * φ (10 - 2) + 1 * φ 2 := by
  refine ⟨fun x => (equal_totals_iff one_pos one_pos (by ring)).2 ⟨?_, ?_⟩, ⟨(equal_totals_iff one_pos one_pos (by norm_num)).2 (by norm_num), ?_⟩,
    (equal_totals_iff one_pos one_pos (by norm_num)).2 (by norm_num), ?_⟩
  · rcases le_total x (9 / 2) with h | h
    · exact (min_le_right _ _).trans (le_min (by linarith) (by linarith))
    · exact (min_le_left _ _).trans (le_min (by linarith) (by linarith))
  · rcases le_total x (9 / 2) with h | h
    · exact (max_le (by linarith) (by linarith)).trans (le_max_left _ _)
    · exact (max_le (by linarith) (by linarith)).trans (le_max_right _ _)
  · rw [equal_totals_iff one_pos one_pos (by norm_num)]; norm_num
  · rw [equal_totals_iff one_pos one_pos (by norm_num)]; norm_num

end Lex.EvenLot
