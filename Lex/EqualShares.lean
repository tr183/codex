import Lex.MadeGood
import Lex.LevelRange

namespace Lex.EqualShares

open Finset Contract FiniteLots

section Patients

variable {x y g G l : ℝ}

theorem benefit_over_draw_iff (hg : 0 < g) (hG : g < G) :
    (∀ φ, Chooser φ → φ (x + g / 2) + φ (y + G / 2) ≤ φ x + φ (y + G)) ↔ y + G / 2 ≤ x := by
  have h := MadeGood.pay_instead_iff (a := y + G) (h := G / 2) (y := x + g / 2) (k := g / 2) (by linarith) (by linarith)
  rw [show y + G - G / 2 = y + G / 2 by ring, add_sub_cancel_right] at h
  rw [show (∀ φ, Chooser φ → φ (x + g / 2) + φ (y + G / 2) ≤ φ x + φ (y + G)) ↔
    ∀ φ, Chooser φ → φ (y + G / 2) + φ (x + g / 2) ≤ φ (y + G) + φ x from
      forall₂_congr fun φ _ => by rw [add_comm (φ (x + g / 2)), add_comm (φ x)], h]
  exact and_iff_left (by linarith)

theorem draw_not_beaten_by (hG : g < G) : ¬ ∀ φ, Chooser φ → φ x + φ (y + G) ≤ φ (x + g / 2) + φ (y + G / 2) :=
    fun H => by
  have := H id chooser_id
  simp only [id] at this
  linarith

theorem paid_in_advance : (x + g / 2 ≤ x + g / 2 ∧ y + G / 2 ≤ y + G - l * (g / 2)) ↔ l * g ≤ G := by
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨le_rfl, by linarith⟩

end Patients

section Copies

variable {x g w r : ℝ}

theorem claim_averaged_iff (hg : 0 < g) (hw : 0 < w) (hr : 0 < r)
    (hwr : w * r < 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ p' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![w, 1] ![x + (1 - p') * r * g, x + p' * g] ![x + (1 - p) * r * g,
      x + p * g]) ↔
      r / (1 + r) ≤ p := by
  have h1r : 0 < 1 + r := by linarith
  have hrg := mul_pos hr hg
  have hl1 : r / (1 + r) ≤ 1 := (div_le_one h1r).2 (by linarith)
  have hl : r / (1 + r) * (1 + r) = r := div_mul_cancel₀ _ h1r.ne'
  have tot : ∀ v v' : ℝ, v < v' → w * (x + (1 - v) * r * g) + 1 * (x + v * g) < w * (x + (1 - v') * r * g) + 1 * (x +
      v' * g) :=
    fun v v' h => by
      have := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 hwr)) hg
      linarith
  have shape : LevelRange.Shape (Set.Icc (0 : ℝ) 1) w 1 (fun v => x + (1 - v) * r * g) (fun v => x +
      v * g) 1 (r / (1 + r)) := by
    refine ⟨hw, one_pos, ⟨zero_le_one, le_rfl⟩, ⟨div_nonneg hr.le h1r.le, hl1⟩, fun v _ v' _ h => ?_,
        fun v _ v' _ h => ?_,
      fun v _ v' _ h _ => tot v v' h, fun v _ v' hv' h hm => absurd (hm.trans_lt h) (not_lt.2 hv'.2), fun v _ h => ?_,
        fun v _ h => ?_⟩
    · have := mul_pos (sub_pos.2 h) hrg
      show x + (1 - v') * r * g < x + (1 - v) * r * g
      linarith
    · have := mul_pos (sub_pos.2 h) hg
      show x + v * g < x + v' * g
      linarith
    all_goals
      have e : (1 - r / (1 + r)) * r * g = r / (1 + r) * g := by
        have : (1 - r / (1 + r)) * r = r / (1 + r) := by field_simp; ring
        rw [this]
    · exact (add_le_add_iff_left x).2 e.le
    · exact (add_le_add_iff_left x).2 e.ge
  have k := LevelRange.menu_iff shape hp
  rw [min_eq_right hl1, max_eq_left hl1] at k
  exact k.trans (and_iff_left hp.2)

theorem claim_case_by_case {v p p' : ℝ} (hg : 0 < g) (hv : v < 1) (h : p < p') :
    (∀ φ, Chooser φ → p * φ (x + g) + (1 - p) * φ x + v * ((1 - p) * φ (x + g) + p * φ x) ≤
        p' * φ (x + g) + (1 - p') * φ x + v * ((1 - p') * φ (x + g) + p' * φ x)) ∧
      ∃ φ, Chooser φ ∧ p * φ (x + g) + (1 - p) * φ x + v * ((1 - p) * φ (x + g) + p * φ x) <
        p' * φ (x + g) + (1 - p') * φ x + v * ((1 - p') * φ (x + g) + p' * φ x) := by
  have key : ∀ φ : ℝ → ℝ, p' * φ (x + g) + (1 - p') * φ x + v * ((1 - p') * φ (x + g) + p' * φ x) -
      (p * φ (x + g) + (1 - p) * φ x + v * ((1 - p) * φ (x + g) + p * φ x)) = (p' - p) * (1 - v) * (φ (x +
        g) - φ x) := fun φ => by
    ring
  have hc := mul_pos (sub_pos.2 h) (sub_pos.2 hv)
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have := mul_nonneg hc.le (sub_nonneg.2 (hφ.1 (by linarith : x ≤ x + g)))
    linarith [key φ]
  · have := mul_pos hc hg
    have e := key id
    simp only [id, add_sub_cancel_left] at e
    show p * (x + g) + (1 - p) * x + v * ((1 - p) * (x + g) + p * x) < p' * (x + g) + (1 - p') * x +
        v * ((1 - p') * (x + g) + p' * x)
    linarith

end Copies

section Separation

variable {m n a g y d : ℝ}

theorem separation_iff (hm : 0 ≤ m) (hn : 0 < n) (hg : 0 ≤ g) (hd : 0 < d) :
    (∀ φ, Chooser φ → m * φ a + n * φ y ≤ m * φ (a + g) + n * φ (y - d)) ↔
      a ≤ y - d ∧ n * d ≤ m * g ∧ n * d ≤ m * (y - a) := by
  have h := LossForLoss.loss_iff (p := n) (q := m) (a := y) (b := a + g) (c := d) (h := g) hn hm hd hg
  rw [add_sub_cancel_right] at h
  rw [← h]
  exact forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith

theorem opening_iff (hm : 0 < m) (hn : 0 ≤ n) (hg : 0 < g) (hd : 0 ≤ d) :
    (∀ φ, Chooser φ → m * φ (a + g) + n * φ (y - d) ≤ m * φ a + n * φ y) ↔
      y - d ≤ a ∧ m * g ≤ n * d ∧ m * g ≤ n * (a + g - (y - d)) := by
  have h := LossForLoss.loss_iff (p := m) (q := n) (a := a + g) (b := y) (c := g) (h := d) hm hn hg hd
  rw [add_sub_cancel_right] at h
  rw [← h]
  exact forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith

end Separation

example : (∀ φ, Chooser φ → φ (55 + 6 / 2) + φ (50 + 10 / 2) ≤ φ 55 + φ (50 + 10)) ∧
    ¬ ∀ φ, Chooser φ → φ (54 + 6 / 2) + φ (50 + 10 / 2) ≤ φ 54 + φ (50 + 10) :=
  ⟨(benefit_over_draw_iff (by norm_num) (by norm_num)).2 (by norm_num),
    fun H => absurd ((benefit_over_draw_iff (by norm_num) (by norm_num)).1 H) (by norm_num)⟩

example : (∀ p' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1 / 2, 1] ![3 + (1 - p') * 1 * 5,
    3 + p' * 5] ![3 + (1 - 1 / 2) * 1 * 5, 3 + 1 / 2 * 5]) ∧
    ∀ p' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup univ ![1, 1] ![3 + (1 - p') * (1 / 2) * 5,
        3 + p' * 5] ![3 + (1 - 1 / 3) * (1 / 2) * 5, 3 + 1 / 3 * 5] :=
  ⟨(claim_averaged_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num,
    by norm_num⟩).2 (by norm_num),
    (claim_averaged_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num,
      by norm_num⟩).2 (by norm_num)⟩

example : ∃ φ, Chooser φ ∧ 1 / 2 * φ (3 + 5) + (1 - 1 / 2) * φ 3 + 1 / 2 * ((1 - 1 / 2) * φ (3 + 5) + 1 / 2 * φ 3) <
    1 * φ (3 + 5) + (1 - 1) * φ 3 + 1 / 2 * ((1 - 1) * φ (3 + 5) + 1 * φ 3) :=
  (claim_case_by_case (x := 3) (g := 5) (v := 1 / 2) (p := 1 / 2) (p' := 1) (by norm_num) (by norm_num) (by norm_num)).2

example : (¬ ∀ φ, Chooser φ → 4 * φ (5 + 1) + 1 * φ (10 - 5) ≤ 4 * φ 5 + 1 * φ 10) ∧
    ¬ ∀ φ, Chooser φ → 4 * φ 5 + 1 * φ 10 ≤ 4 * φ (5 + 1) + 1 * φ (10 - 5) :=
  ⟨fun H => absurd ((opening_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 H).2.2 (by norm_num),
    fun H => absurd ((separation_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 H).2.1 (by norm_num)⟩

example : (¬ ∀ φ, Chooser φ → φ 54 + φ (50 + 10) ≤ φ (54 + 6 / 2) + φ (50 + 10 / 2)) ∧
    ((54 : ℝ) + 6 / 2 ≤ 54 + 6 / 2 ∧ (50 : ℝ) + 10 / 2 ≤ 50 + 10 - 3 / 2 * (6 / 2)) :=
  ⟨draw_not_beaten_by (by norm_num), paid_in_advance.2 (by norm_num)⟩

end Lex.EqualShares
