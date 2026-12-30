import Lex.LossForLoss

namespace Lex.HearingAtOnce

open Finset Contract FiniteLots

variable {g u v c t r y b q q' s V : ℝ}

theorem sure_loss_le {φ : ℝ → ℝ} (hφ : Chooser φ) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    (1 - g) * φ y + g * φ (y - t) ≤ φ (y - g * t) := by
  have := hφ.2.2 (Set.mem_univ y) (Set.mem_univ (y - t)) (sub_nonneg.2 hg1) hg (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 - g) * y + g * (y - t) = y - g * t := by ring
  rwa [e] at this

theorem hearing_iff (hg : 0 ≤ g) (hg1 : g ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (high : b ≤ y - c) :
    (∀ φ, Chooser φ → u * ((1 - g) * φ y + g * φ (y - t)) + v * (g * φ (b - r)) ≤ u * φ (y - c) + v * (g * φ b)) ↔
      u * c ≤ g * (u * t + v * r) := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    linarith
  · intro H φ hφ
    have j := mul_le_mul_of_nonneg_left (sure_loss_le (y := y) (t := t) hφ hg hg1) hu
    have mono : 0 ≤ φ b - φ (b - r) := sub_nonneg.2 (hφ.1 (by linarith))
    have hvg : 0 ≤ v * g := mul_nonneg hv hg
    rcases le_total c (g * t) with h | h
    · have h1 := mul_le_mul_of_nonneg_left (hφ.1 (by linarith : y - g * t ≤ y - c)) hu
      linarith [mul_nonneg hvg mono]
    · have hs := Chooser.secant_le' hφ (x₁ := b - r) (y₁ := b) (x₂ := y - c) (y₂ := y - g * t) (by linarith)
        (by linarith) (by linarith) (by linarith)
      rcases hr.eq_or_lt with e | hr0
      · subst e
        have h0 : u * (c - g * t) = 0 := le_antisymm (by linarith) (mul_nonneg hu (sub_nonneg.2 h))
        rcases mul_eq_zero.1 h0 with h1 | h1
        · rw [h1] at j ⊢; simp at j ⊢
        · rw [show c = g * t by linarith]; simp only [sub_zero]; linarith
      · have h1 := mul_le_mul_of_nonneg_left hs hu
        have h2 : u * (c - g * t) * (φ b - φ (b - r)) ≤ v * g * r * (φ b - φ (b - r)) :=
          mul_le_mul_of_nonneg_right (by linarith) mono
        have h3 : u * (φ (y - g * t) - φ (y - c)) ≤ v * g * (φ b - φ (b - r)) := by
          refine le_of_mul_le_mul_right ?_ hr0
          nlinarith
        linarith

theorem hearing_against_nothing_iff (hg : 0 ≤ g) (hg1 : g ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (high : b ≤ y - c) :
    (∀ φ, Chooser φ → u * φ y + v * (g * φ (b - r)) ≤ u * φ (y - c) + v * (g * φ b)) ↔ u * c ≤ g * (v * r) := by
  have := hearing_iff (t := 0) hg hg1 hu hv hr high
  simp only [sub_zero, mul_zero, zero_add] at this
  rw [← this]
  exact forall₂_congr fun φ _ => by rw [show (1 - g) * φ y + g * φ y = φ y by ring]

theorem hearing_against_full_payment_iff (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    (∀ φ, Chooser φ → (1 - g) * φ y + g * φ (y - t) ≤ φ (y - c)) ↔ c ≤ g * t := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    linarith
  · intro H φ hφ
    exact (sure_loss_le hφ hg hg1).trans (hφ.1 (by linarith))

theorem money_alone_refused (hg : 0 < g) (hu : 0 ≤ u) (hg1 : g ≤ 1) (hv : 0 < v) (hr : 0 < r) (high : b ≤ y - c) :
    ¬ ∀ φ, Chooser φ → u * φ (y - c) + v * (g * φ b) ≤ u * ((1 - g) * φ y + g * φ (y - t)) + v * (g * φ (b - r)) := by
  intro H
  have h := H _ (chooser_min b)
  rw [min_eq_right high, min_self, min_eq_left (by linarith : b - r ≤ b)] at h
  have h1 := mul_le_mul_of_nonneg_left (min_le_right y b) (sub_nonneg.2 hg1)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (y - t) b) hg.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hu
  have h4 := mul_pos (mul_pos hv hg) hr
  nlinarith

theorem earlier_day_iff {d : ℝ} (hg : 0 ≤ g) (hu : 0 < u) (hv : 0 ≤ v) (hc : 0 < c) (hd : 0 ≤ d) (high : b ≤ y - c) :
    (∀ φ, Chooser φ → u * (φ y - φ (y - c)) ≤ v * g * (φ b - φ (b - d))) ↔ u * c ≤ g * (v * d) := by
  rw [LossForLoss.loss_iff_of_high hu (mul_nonneg hv hg) hc hd high]
  constructor <;> intro h <;> linarith

theorem own_decision_iff (hV : 0 < V) :
    (∀ φ, Chooser φ → (1 - q' * s) * φ b + q' * s * φ (b + V) ≤ (1 - q) * φ b + q * φ (b + V)) ↔ q' * s ≤ q := by
  constructor
  · intro H
    have := H id chooser_id
    simp only [id] at this
    have h : 0 ≤ (q - q' * s) * V := by linarith
    linarith [nonneg_of_mul_nonneg_left h hV]
  · intro H φ hφ
    linarith [mul_le_mul_of_nonneg_right H (sub_nonneg.2 (hφ.1 (by linarith : b ≤ b + V)))]

theorem remand_iff (hV : 0 < V) :
    (∀ φ, Chooser φ → (1 - q) * φ b + q * φ (b + V) ≤ (1 - q' * s) * φ b + q' * s * φ (b + V)) ↔ q ≤ q' * s := by
  have := own_decision_iff (b := b) (q := q' * s) (q' := q) (s := 1) hV
  simpa only [mul_one] using this

section InContract

variable {W : World} {C : Contract W} {hear pay : C.Law}

theorem hearing_prefers_iff (hL : OnLots C (C.welfare hear) (C.welfare pay) (univ : Finset (Fin 3))
      ![u * (1 - g), u * g, v * g] ![y - c, y - c, b] ![y, y - t, b - r])
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (high : b ≤ y - c) :
    C.Prefers hear pay ↔ u * c ≤ g * (u * t + v * r) := by
  have e : C.Prefers hear pay ↔ Weak (univ : Finset (Fin 3)) ![u * (1 - g), u * g, v * g] ![y - c, y - c, b]
    ![y, y - t, b - r] := prefersP_iff hL
  rw [e, ← hearing_iff (t := t) hg hg1 hu hv hr high]
  unfold Weak
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  refine forall₂_congr fun φ _ => ?_
  constructor <;> intro h <;> linarith

theorem hearing_superior (hL : OnLots C (C.welfare hear) (C.welfare pay) (univ : Finset (Fin 3))
      ![u * (1 - g), u * g, v * g] ![y - c, y - c, b] ![y, y - t, b - r])
    (hg : 0 < g) (hg1 : g ≤ 1) (hu : 0 ≤ u) (hv : 0 < v) (hr : 0 < r) (high : b ≤ y - c)
    (worth : u * c ≤ g * (u * t + v * r)) : C.Superior hear pay := by
  rw [superior_iff hL]
  refine ⟨(prefersP_iff hL).1 ((hearing_prefers_iff hL hg.le hg1 hu hv.le hr.le high).2 worth), ?_⟩
  by_contra hno
  push Not at hno
  refine money_alone_refused (c := c) (t := t) hg hu hg1 hv hr high fun φ hφ => ?_
  have := hno φ hφ
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at this
  linarith

end InContract

theorem leave_iff {ι : Type*} {U : Finset ι} {g : ι → ℝ} {k : ℝ} :
    ∑ i ∈ U, g i ≤ ∑ i ∈ U, max (g i) 0 - #U * k ↔ #U * k ≤ ∑ i ∈ U, max (-g i) 0 := by
  have e : ∑ i ∈ U, max (g i) 0 = ∑ i ∈ U, g i + ∑ i ∈ U, max (-g i) 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (g i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [e]
  constructor <;> intro h <;> linarith

example : ∑ i : Fin 3, ![4, -1, -3] i ≤ ∑ i : Fin 3, max ((![4, -1, -3] : Fin 3 → ℝ) i) 0 - #(univ : Finset (Fin 3)) * 1 :=
  leave_iff.2 (by simp [Fin.sum_univ_three])

example : (∀ φ, Chooser φ → 1 * ((1 - 1 / 5) * φ 10 + 1 / 5 * φ (10 - 4)) + 1 * (1 / 5 * φ (5 - 2)) ≤
      1 * φ (10 - 1) + 1 * (1 / 5 * φ 5)) ∧
    ¬ ∀ φ, Chooser φ → 1 * ((1 - 1 / 5) * φ 10 + 1 / 5 * φ (10 - 4)) + 1 * (1 / 5 * φ (5 - 2)) ≤
      1 * φ (10 - 3 / 2) + 1 * (1 / 5 * φ 5) :=
  ⟨(hearing_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => by
      have := (hearing_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h
      norm_num at this⟩

example : (∀ φ, Chooser φ → 1 * φ 10 + 1 * (1 / 5 * φ (5 - 6)) ≤ 1 * φ (10 - 1) + 1 * (1 / 5 * φ 5)) ∧
    (∀ φ, Chooser φ → (1 - 1 / 5) * φ 10 + 1 / 5 * φ (10 - 6) ≤ φ (10 - 1)) ∧
    ¬ ∀ φ, Chooser φ → 1 * φ (10 - 3 / 2) + 1 * (1 / 5 * φ 5) ≤
      1 * ((1 - 1 / 5) * φ 10 + 1 / 5 * φ (10 - 4)) + 1 * (1 / 5 * φ (5 - 2)) :=
  ⟨(hearing_against_nothing_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num), (hearing_against_full_payment_iff (by norm_num) (by norm_num)).2 (by norm_num),
    money_alone_refused (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * (φ 10 - φ (10 - 1)) ≤ 1 * (1 / 5) * (φ 5 - φ (5 - 5)) :=
  (earlier_day_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → (1 - 9 / 10 * (1 / 2)) * φ 0 + 9 / 10 * (1 / 2) * φ (0 + 1) ≤
      (1 - 3 / 4) * φ 0 + 3 / 4 * φ (0 + 1)) ∧
    ∀ φ, Chooser φ → (1 - 3 / 4) * φ 0 + 3 / 4 * φ (0 + 1) ≤
      (1 - 9 / 10 * (19 / 20)) * φ 0 + 9 / 10 * (19 / 20) * φ (0 + 1) :=
  ⟨(own_decision_iff (by norm_num)).2 (by norm_num), (remand_iff (by norm_num)).2 (by norm_num)⟩

def exHear (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 9 else if s = 0 then 9 else 10) else if b = 1 then (if l then 5 else if s = 0 then 1 else 5)
  else 7

example : (SmallTable.mk exHear).Superior true false := by
  have hL : OnLots (SmallTable.mk exHear) ((SmallTable.mk exHear).welfare true) ((SmallTable.mk exHear).welfare false)
      (univ : Finset (Fin 3)) ![3 * (1 - 1 / 3), 3 * (1 / 3), 3 * (1 / 3)] ![10 - 1, 10 - 1, 5] ![10, 10 - 1, 5 - 4] := by
    refine ⟨fun _ => 1, fun _ φ => 2 * φ 5 + 9 * φ 7, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exHear true s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exHear false s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exHear] <;> norm_num <;> ring
  exact hearing_superior hL (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Lex.HearingAtOnce
