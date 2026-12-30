import Lex.TransportMeans

namespace Lex.LikeChances

open Finset Contract FiniteLots

variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {v a : ι → ℝ} {w b : κ → ℝ} {L G t x y l : ℝ}

def Alike (I : Finset ι) (J : Finset κ) (v a : ι → ℝ) (w b : κ → ℝ) : Prop :=
  ∀ z, ∑ i ∈ I with a i ≤ z, v i = ∑ j ∈ J with b j ≤ z, w j

theorem half_beats (hw : ∀ j ∈ J, 0 ≤ w j) (h : Alike I J v a w b) (some : ∃ j ∈ J, 0 < w j) (ht : t ≠ L / 2) :
    (∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i - (L - t)) + ∑ j ∈ J, w j * φ (b j - t) ≤
      ∑ i ∈ I, v i * φ (a i - (L - L / 2)) + ∑ j ∈ J, w j * φ (b j - L / 2)) ∧
      ∃ φ, Chooser φ ∧ ∑ i ∈ I, v i * φ (a i - (L - t)) + ∑ j ∈ J, w j * φ (b j - t) <
        ∑ i ∈ I, v i * φ (a i - (L - L / 2)) + ∑ j ∈ J, w j * φ (b j - L / 2) := by
  refine ⟨TransportMeans.nearer_half_weak hw h (by rw [sub_self, abs_zero]; exact abs_nonneg _), ?_⟩
  obtain ⟨j₀, hj₀, h0⟩ := some
  refine ⟨_, chooser_min (b j₀ - L / 2), ?_⟩
  have hφ := chooser_min (b j₀ - L / 2)
  have e : ∀ r, ∑ i ∈ I, v i * min (a i - r) (b j₀ - L / 2) = ∑ j ∈ J, w j * min (b j - r) (b j₀ - L / 2) := fun r =>
    TransportMeans.sum_eq_of_alike h (φ := fun z => min (z - r) (b j₀ - L / 2)) fun x y hxy => hφ.1 (by linarith)
  rw [e, e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_lt_sum (fun j hj => ?_) ⟨j₀, hj₀, ?_⟩
  · rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw j hj)
    rcases le_total t (L / 2) with h1 | h1
    · exact Chooser.two_point_spread hφ (by linarith) (by linarith) (by linarith)
    · rw [add_comm]
      exact Chooser.two_point_spread hφ (by linarith) (by linarith) (by linarith)
  · rw [← mul_add, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ h0
    rw [show L - L / 2 = L / 2 by ring, min_self]
    rcases lt_or_gt_of_ne ht with h1 | h1
    · have g1 := min_le_left (b j₀ - (L - t)) (b j₀ - L / 2)
      have g2 := min_le_right (b j₀ - t) (b j₀ - L / 2)
      linarith
    · have g1 := min_le_right (b j₀ - (L - t)) (b j₀ - L / 2)
      have g2 := min_le_left (b j₀ - t) (b j₀ - L / 2)
      linarith

theorem ends_tie (h : Alike I J v a w b) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∑ i ∈ I, v i * φ (a i - L) + ∑ j ∈ J, w j * φ (b j) = ∑ i ∈ I, v i * φ (a i) + ∑ j ∈ J, w j * φ (b j - L) := by
  rw [TransportMeans.sum_eq_of_alike h (φ := fun z => φ (z - L)) fun x y hxy => hφ (by linarith),
    TransportMeans.sum_eq_of_alike h hφ, add_comm]

theorem either_side (x y : ℝ) (l : ℝ) : Alike (univ : Finset (Fin 2)) (univ : Finset (Fin 2)) (fun _ => l) ![x, y] (fun _ => l) ![y, x] := by
  intro z
  simp only [sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact add_comm _ _

theorem actor_pays (hw : ∀ j ∈ J, 0 ≤ w j) (h : Alike I J v a w b) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i + G) + ∑ j ∈ J, w j * φ (b j - L) ≤
      ∑ i ∈ I, v i * φ (a i + G - L) + ∑ j ∈ J, w j * φ (b j) := by
  intro φ hφ
  have key := TransportMeans.nearer_half_weak (P := L - G) (s := 0) (t := L) hw h (by
    rw [show 0 - (L - G) / 2 = -((L - G) / 2) by ring, abs_neg, show L - (L - G) / 2 = (L + G) / 2 by ring,
      abs_of_nonneg (by linarith : 0 ≤ (L + G) / 2), abs_le]
    constructor <;> linarith) φ hφ
  have e1 : ∀ i, a i - (L - G - L) = a i + G := fun i => by ring
  have e2 : ∀ i, a i - (L - G - 0) = a i + G - L := fun i => by ring
  have e3 : ∀ j, b j - 0 = b j := fun j => sub_zero _
  simp only [e1, e2, e3] at key
  exact key

theorem exit_with_compensation (hw : ∀ j ∈ J, 0 ≤ w j) (h : Alike I J v a w b) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * φ (a i + G) + ∑ j ∈ J, w j * φ (b j - L) ≤
      if L ≤ G then ∑ i ∈ I, v i * φ (a i + G - L) + ∑ j ∈ J, w j * φ (b j) else ∑ i ∈ I, v i * φ (a i) + ∑ j ∈ J, w j * φ (b j) := by
  intro φ hφ
  split_ifs with hGL
  · exact actor_pays hw h hG hL φ hφ
  · have h1 := actor_pays hw h hG hG φ hφ
    simp only [add_sub_cancel_right] at h1
    refine le_trans (add_le_add le_rfl (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hφ.1 ?_) (hw j hj))) h1
    linarith [not_le.1 hGL]

theorem ends_differ : ∃ φ, Chooser φ ∧
    3 / 4 * (φ (10 - 1) + φ (2 - 1)) + 1 / 4 * (φ (2 - 1) + φ (10 - 1)) <
      3 / 4 * (φ (10 - 2) + φ 2) + 1 / 4 * (φ (2 - 2) + φ 10) ∧
    3 / 4 * (φ 10 + φ (2 - 2)) + 1 / 4 * (φ 2 + φ (10 - 2)) < 3 / 4 * (φ (10 - 2) + φ 2) + 1 / 4 * (φ (2 - 2) + φ 10) :=
  ⟨_, chooser_min 2, by norm_num, by norm_num⟩

theorem half_keeps_care {X Y : Type*} {cx : X → ℝ} {cy : Y → ℝ} {h : X → Y → ℝ} {xs : X} {ys : Y}
    (best : ∀ x y, cx xs + cy ys + h xs ys ≤ cx x + cy y + h x y) (hh : 0 ≤ h xs ys) :
    (∀ x, cx xs + h xs ys / 2 ≤ cx x + h x ys) ∧ ∀ y, cy ys + h xs ys / 2 ≤ cy y + h xs y :=
  ⟨fun x => by linarith [best x ys], fun y => by linarith [best xs y]⟩

theorem share_beats_chance {q L : ι → ℝ} (hv : ∀ i ∈ I, 0 ≤ v i) (h0 : ∀ i ∈ I, 0 ≤ q i) (h1 : ∀ i ∈ I, q i ≤ 1) :
    ∀ φ, Chooser φ → ∑ i ∈ I, v i * (q i * φ (a i - L i) + (1 - q i) * φ (a i)) ≤ ∑ i ∈ I, v i * φ (a i - q i * L i) := by
  intro φ hφ
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
  have key := hφ.2.2 (Set.mem_univ (a i - L i)) (Set.mem_univ (a i)) (h0 i hi) (sub_nonneg.2 (h1 i hi)) (by ring)
  simp only [smul_eq_mul] at key
  rwa [show q i * (a i - L i) + (1 - q i) * a i = a i - q i * L i by ring] at key

theorem flat_tax_refused : 1 * 1 + 1 * 1 = 1 / 2 * (4 : ℝ) ∧
    ¬ ∀ φ, Chooser φ → φ 2 + (1 / 2 * φ (10 - 4) + 1 / 2 * φ 10) ≤ φ (2 - 1) + φ (10 - 1) :=
  ⟨by norm_num, fun h => by have := h _ (chooser_min 2); norm_num at this⟩

theorem one_leaves {g₁ g₂ : ℝ} (gain : 0 < g₁ + g₂) : (0 < g₁ ∧ -g₂ < g₁) ∨ (0 < g₂ ∧ -g₁ < g₂) := by
  rcases lt_or_ge 0 g₁ with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

example : ((0 : ℝ) < 5 ∧ - -3 < (5 : ℝ)) ∨ ((0 : ℝ) < -3 ∧ -5 < (-3 : ℝ)) := one_leaves (by norm_num)

example : (∀ φ, Chooser φ → ∑ i : Fin 2, 1 * φ (![1, 1] i - (-10 - 0)) + ∑ j : Fin 2, 1 * φ (![1, 1] j - 0) ≤
      ∑ i : Fin 2, 1 * φ (![1, 1] i - (-10 - -10 / 2)) + ∑ j : Fin 2, 1 * φ (![1, 1] j - -10 / 2)) ∧
    ∃ φ, Chooser φ ∧ ∑ i : Fin 2, 1 * φ (![1, 1] i - (-10 - 0)) + ∑ j : Fin 2, 1 * φ (![1, 1] j - 0) <
      ∑ i : Fin 2, 1 * φ (![1, 1] i - (-10 - -10 / 2)) + ∑ j : Fin 2, 1 * φ (![1, 1] j - -10 / 2) :=
  half_beats (I := univ) (J := univ) (v := fun _ => 1) (w := fun _ => 1) (fun _ _ => zero_le_one) (either_side 1 1 1)
    ⟨0, mem_univ _, one_pos⟩ (by norm_num)

example {φ : ℝ → ℝ} (hφ : Chooser φ) : ∑ i : Fin 2, 1 * φ (![9, 4] i - 3) + ∑ j : Fin 2, 1 * φ (![4, 9] j) =
    ∑ i : Fin 2, 1 * φ (![9, 4] i) + ∑ j : Fin 2, 1 * φ (![4, 9] j - 3) :=
  ends_tie (either_side 9 4 1) hφ.1

example : ∀ φ, Chooser φ → ∑ i : Fin 2, 1 * φ (![9, 4] i + 5) + ∑ j : Fin 2, 1 * φ (![4, 9] j - 3) ≤
    ∑ i : Fin 2, 1 * φ (![9, 4] i + 5 - 3) + ∑ j : Fin 2, 1 * φ (![4, 9] j) :=
  actor_pays (I := univ) (J := univ) (v := fun _ => 1) (w := fun _ => 1) (fun _ _ => zero_le_one) (either_side 9 4 1)
    (by norm_num) (by norm_num)

example : ∀ x : Bool, (if true then (1 : ℝ) else 0) + 1 / 2 ≤ (if x then (1 : ℝ) else 0) + (if x then 1 else 3) :=
  (half_keeps_care (cx := fun x : Bool => if x then (1 : ℝ) else 0) (cy := fun y : Bool => if y then (1 : ℝ) else 0)
    (h := fun x y : Bool => if x then (if y then (1 : ℝ) else 3) else if y then 3 else 6) (xs := true) (ys := true)
    (fun x y => by cases x <;> cases y <;> norm_num) (by norm_num)).1

example : ∀ φ, Chooser φ → ∑ i : Fin 2, 1 * (![0, 1 / 2] i * φ (![2, 10] i - ![0, 4] i) + (1 - ![0, 1 / 2] i) * φ (![2, 10] i)) ≤
    ∑ i : Fin 2, 1 * φ (![2, 10] i - ![0, 1 / 2] i * ![0, 4] i) :=
  share_beats_chance (I := univ) (v := fun _ : Fin 2 => 1) (fun _ _ => zero_le_one) (fun i _ => by fin_cases i <;> norm_num)
    fun i _ => by fin_cases i <;> norm_num

example : ∀ φ, Chooser φ → ∑ i : Fin 2, 1 * φ (![9, 4] i + 2) + ∑ j : Fin 2, 1 * φ (![4, 9] j - 3) ≤
    ∑ i : Fin 2, 1 * φ (![9, 4] i) + ∑ j : Fin 2, 1 * φ (![4, 9] j) := fun φ hφ => by
  have := exit_with_compensation (I := univ) (J := univ) (fun _ _ => zero_le_one) (either_side 9 4 1) (G := 2) (L := 3) (by norm_num) (by norm_num) φ hφ
  rwa [ite_eq_right (by norm_num)] at this

end Lex.LikeChances
