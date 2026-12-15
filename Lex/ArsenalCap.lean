import Lex.Basic

namespace Lex
namespace ArsenalCap

noncomputable def harm (η₁ η₂ k X : ℝ) : ℝ := η₁ * min X k + η₂ * max (X - k) 0

noncomputable def gain (g a X : ℝ) : ℝ := g * min X a

noncomputable def net (η₁ η₂ k g a X : ℝ) : ℝ := gain g a X - harm η₁ η₂ k X

theorem no_cap_above_knee {G H : ℝ → ℝ} {k X Y : ℝ} (hG : Monotone G) (hH : ∀ x, k ≤ x → H x = H k)
    (hX : k ≤ X) (hXY : X ≤ Y) : G X - H X ≤ G Y - H Y := by
  rw [hH X hX, hH Y (hX.trans hXY)]
  linarith [hG hXY]

theorem harm_const {η₁ k x : ℝ} (hx : k ≤ x) : harm η₁ 0 k x = harm η₁ 0 k k := by
  unfold harm; rw [min_eq_right hx, min_self]; ring

theorem min_add_max (x k : ℝ) : min x k + max (x - k) 0 = x := by
  rcases le_total x k with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem harm_mono {η₁ η₂ k X Y : ℝ} (h1 : 0 ≤ η₁) (h2 : 0 ≤ η₂) (hXY : X ≤ Y) :
    harm η₁ η₂ k X ≤ harm η₁ η₂ k Y := by
  unfold harm
  have a1 := mul_le_mul_of_nonneg_left (min_le_min_right k hXY) h1
  have a2 := mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hXY k)) h2
  linarith

theorem harm_lip {η₁ η₂ k X Y : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hXY : X ≤ Y) :
    harm η₁ η₂ k Y - harm η₁ η₂ k X ≤ η₁ * (Y - X) := by
  unfold harm
  have e1 := min_add_max X k
  have e2 := min_add_max Y k
  have hB : 0 ≤ max (Y - k) 0 - max (X - k) 0 := sub_nonneg.2 (max_le_max_right 0 (sub_le_sub_right hXY k))
  nlinarith

theorem harm_ge {η₁ η₂ k X : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hX : 0 ≤ X) (hk : 0 ≤ k) :
    η₂ * X ≤ harm η₁ η₂ k X := by
  unfold harm
  have e := min_add_max X k
  have hm : 0 ≤ min X k := le_min hX hk
  nlinarith

theorem cap_at_deterrence {η₁ η₂ k g a X : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hg : η₁ < g) :
    net η₁ η₂ k g a X ≤ net η₁ η₂ k g a a := by
  have h1 : 0 ≤ η₁ := h2.trans h21
  unfold net gain
  rw [min_self]
  rcases le_total X a with hxa | hxa
  · rw [min_eq_left hxa]
    have := harm_lip (k := k) h2 h21 hxa
    nlinarith
  · rw [min_eq_right hxa]
    have := harm_mono (k := k) h1 h2 hxa
    nlinarith

theorem below_cap_strict {η₁ η₂ k g a X : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hg : η₁ < g) (hXa : X < a) :
    net η₁ η₂ k g a X < net η₁ η₂ k g a a := by
  unfold net gain
  rw [min_self, min_eq_left hXa.le]
  have := harm_lip (k := k) h2 h21 hXa.le
  nlinarith

theorem cap_strict {η₁ η₂ k g a X : ℝ} (hpos : 0 < η₂) (h21 : η₂ ≤ η₁) (haX : a < X) :
    net η₁ η₂ k g a X < net η₁ η₂ k g a a := by
  unfold net gain
  rw [min_self, min_eq_right haX.le]

  have key : η₂ * (X - a) ≤ harm η₁ η₂ k X - harm η₁ η₂ k a := by
    unfold harm
    have e1 := min_add_max X k
    have e2 := min_add_max a k
    have hA : 0 ≤ min X k - min a k := sub_nonneg.2 (min_le_min_right k haX.le)
    nlinarith
  nlinarith

theorem cap_strict_sat {η₁ η₂ k g a X : ℝ} (hpos : 0 < η₁) (h2 : 0 ≤ η₂) (hak : a < k) (haX : a < X) :
    net η₁ η₂ k g a X < net η₁ η₂ k g a a := by
  unfold net gain harm
  rw [min_self, min_eq_right haX.le, min_eq_left hak.le, max_eq_right (by linarith : a - k ≤ 0)]
  have hB : 0 ≤ max (X - k) 0 := le_max_right _ _
  have hm : a < min X k := lt_min haX hak
  nlinarith

theorem disarm_of_low_gain {η₁ η₂ k g a X : ℝ} (h2 : 0 ≤ η₂) (h21 : η₂ ≤ η₁) (hg0 : 0 ≤ g) (hg : g ≤ η₂)
    (hX : 0 ≤ X) (hk : 0 ≤ k) : net η₁ η₂ k g a X ≤ 0 := by
  unfold net gain
  have := harm_ge h2 h21 hX hk
  have hm : g * min X a ≤ g * X := mul_le_mul_of_nonneg_left (min_le_left _ _) hg0
  nlinarith

theorem disarm_of_low_gain' {η₁ η₂ k g a X : ℝ} (h2 : 0 ≤ η₂) (hg0 : 0 ≤ g) (hg : g ≤ η₁) (hak : a ≤ k)
    (hX : 0 ≤ X) (ha : 0 ≤ a) : net η₁ η₂ k g a X ≤ 0 := by
  unfold net gain harm
  have hm : min X a ≤ min X k := min_le_min_left X hak
  have hm0 : 0 ≤ min X a := le_min hX ha
  have hB : 0 ≤ max (X - k) 0 := le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left hm (hg0.trans hg), mul_le_mul_of_nonneg_right hg hm0]

theorem net_zero {η₁ η₂ k g a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) : net η₁ η₂ k g a 0 = 0 := by
  unfold net gain harm
  rw [min_eq_left ha, min_eq_left hk, max_eq_right (by linarith : (0:ℝ) - k ≤ 0)]; ring

theorem all_or_nothing {η₁ η₂ k g a X : ℝ} (hk : 0 ≤ k) (hka : k < a) (hg2 : η₂ < g) (hg1 : g ≤ η₁)
    (hX0 : 0 < X) (hXa : X < a) : net η₁ η₂ k g a X < max (net η₁ η₂ k g a 0) (net η₁ η₂ k g a a) := by
  rw [net_zero hk (hk.trans hka.le)]
  have ea : net η₁ η₂ k g a a = g * a - (η₁ * k + η₂ * (a - k)) := by
    unfold net gain harm
    rw [min_self, min_eq_right hka.le, max_eq_left (by linarith : (0:ℝ) ≤ a - k)]
  rw [ea]
  unfold net gain harm
  rw [min_eq_left hXa.le]
  rcases le_total X k with hxk | hxk
  · rw [min_eq_left hxk, max_eq_right (by linarith : X - k ≤ 0)]
    rcases lt_or_eq_of_le hg1 with hlt | heq
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      nlinarith
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      subst heq
      nlinarith [mul_lt_mul_of_pos_left (sub_pos.2 hka) (sub_pos.2 hg2)]
  · rw [min_eq_right hxk, max_eq_left (by linarith : (0:ℝ) ≤ X - k)]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    nlinarith [mul_lt_mul_of_pos_left hXa (sub_pos.2 hg2)]

end ArsenalCap
end Lex
