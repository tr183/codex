import Lex.LineageCap
import Lex.OrdinalSuffering

namespace Lex.LineageCapConvex

open Finset Lex.LineageCap

noncomputable def valH (φ : ℝ → ℝ) (p q G : ℝ) (H : ℝ → ℝ) (σ : ℝ) : ℝ :=
  q * φ (G - H σ) + 2 * (p - q) * φ (G - H (σ / 2)) + (1 - 2 * p + q) * φ (G - H 0)

theorem valH_id (p q G : ℝ) {H : ℝ → ℝ} (h0 : H 0 = 0) (σ : ℝ) : valH id p q G H σ = utilE p q G H σ := by
  simp only [valH, utilE, id, h0]; ring

theorem valH_linear (φ : ℝ → ℝ) (p q G h σ : ℝ) : valH φ p q G (fun x => h * x) σ = valE φ p q G h σ := by
  simp only [valH, valE, mul_zero, sub_zero]

lemma capped3 {w₁ w₂ w₃ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw : w₁ + w₂ + w₃ = 1) (hy₁ : y₁ ≤ y₂) (hy₂ : y₂ ≤ y₃) (hd₁ : y₂ - x₂ ≤ y₁ - x₁) (hd₂ : y₃ - x₃ ≤ y₂ - x₂)
    (hmean : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃) (k : ℝ) :
    w₁ * min x₁ k + w₂ * min x₂ k + w₃ * min x₃ k ≤ w₁ * min y₁ k + w₂ * min y₂ k + w₃ * min y₃ k := by
  have a1 := mul_le_mul_of_nonneg_left (min_le_left x₁ k) hw₁
  have a2 := mul_le_mul_of_nonneg_left (min_le_left x₂ k) hw₂
  have a3 := mul_le_mul_of_nonneg_left (min_le_left x₃ k) hw₃
  have b1 := mul_le_mul_of_nonneg_left (min_le_right x₁ k) hw₁
  have b2 := mul_le_mul_of_nonneg_left (min_le_right x₂ k) hw₂
  have b3 := mul_le_mul_of_nonneg_left (min_le_right x₃ k) hw₃

  have hd1 : 0 ≤ y₁ - x₁ := by
    by_contra h'
    have h := not_le.mp h'
    have e : (w₁ + w₂ + w₃) * (y₁ - x₁) = y₁ - x₁ := by rw [hw, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hd₁ hw₂, mul_le_mul_of_nonneg_left (hd₂.trans hd₁) hw₃]
  have hd12 : 0 ≤ w₁ * (y₁ - x₁) + w₂ * (y₂ - x₂) := by
    rcases le_total 0 (y₃ - x₃) with h | h
    · nlinarith [mul_nonneg hw₁ (h.trans (hd₂.trans hd₁)), mul_nonneg hw₂ (h.trans hd₂)]
    · nlinarith [mul_nonneg hw₃ (neg_nonneg.2 h)]
  rcases le_total k y₁ with hk1 | hk1
  · rw [min_eq_right hk1, min_eq_right (hk1.trans hy₁), min_eq_right ((hk1.trans hy₁).trans hy₂)]
    nlinarith
  rcases le_total k y₂ with hk2 | hk2
  · rw [min_eq_left hk1, min_eq_right hk2, min_eq_right (hk2.trans hy₂)]
    nlinarith [mul_nonneg hw₁ hd1]
  rcases le_total k y₃ with hk3 | hk3
  · rw [min_eq_left hk1, min_eq_left hk2, min_eq_right hk3]
    nlinarith
  · rw [min_eq_left hk1, min_eq_left hk2, min_eq_left hk3]
    nlinarith

theorem chooser3 {φ : ℝ → ℝ} (hφ : Chooser φ) {w₁ w₂ w₃ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hw : w₁ + w₂ + w₃ = 1) (hy₁ : y₁ ≤ y₂) (hy₂ : y₂ ≤ y₃) (hd₁ : y₂ - x₂ ≤ y₁ - x₁)
    (hd₂ : y₃ - x₃ ≤ y₂ - x₂) (hmean : w₁ * x₁ + w₂ * x₂ + w₃ * x₃ ≤ w₁ * y₁ + w₂ * y₂ + w₃ * y₃) :
    w₁ * φ x₁ + w₂ * φ x₂ + w₃ * φ x₃ ≤ w₁ * φ y₁ + w₂ * φ y₂ + w₃ * φ y₃ := by
  have hS : ∀ k, OrdinalSuffering.shortfall Finset.univ ![w₁, w₂, w₃] ![y₁, y₂, y₃] k ≤
      OrdinalSuffering.shortfall Finset.univ ![w₁, w₂, w₃] ![x₁, x₂, x₃] k := by
    intro k
    have hy := OrdinalSuffering.sum_min_eq (P := Finset.univ) (w := ![w₁, w₂, w₃]) ![y₁, y₂, y₃] k
    have hx := OrdinalSuffering.sum_min_eq (P := Finset.univ) (w := ![w₁, w₂, w₃]) ![x₁, x₂, x₃] k
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hy hx
    have := capped3 hw₁ hw₂ hw₃ hw hy₁ hy₂ hd₁ hd₂ hmean k
    linarith
  have := (OrdinalSuffering.shortfall_iff (P := Finset.univ) (w := ![w₁, w₂, w₃])).1 hS φ ⟨hφ.1, hφ.2⟩
  simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using this

lemma half_gap {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2 * H b + H (2 * a) ≤ 2 * H a + H (2 * b) := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb0
  · subst hb0
    have : a = 0 := le_antisymm hab ha
    subst this; simp
  have hD : 0 < 2 * b - a := by linarith
  have hD0 : 2 * b - a ≠ 0 := hD.ne'
  have ma : a ∈ Set.Ici (0 : ℝ) := ha
  have m2b : 2 * b ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith

  have c1 := hH.2 ma m2b (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (show b / (2 * b - a) + (b - a) / (2 * b - a) = 1 by rw [← add_div, div_eq_one_iff_eq hD0]; ring)
  have e1 : (b / (2 * b - a)) • a + ((b - a) / (2 * b - a)) • (2 * b) = b := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0]; ring
  rw [e1] at c1

  have c2 := hH.2 ma m2b (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
    (show (2 * (b - a)) / (2 * b - a) + a / (2 * b - a) = 1 by rw [← add_div, div_eq_one_iff_eq hD0]; ring)
  have e2 : ((2 * (b - a)) / (2 * b - a)) • a + (a / (2 * b - a)) • (2 * b) = 2 * a := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD0]; ring
  rw [e2] at c2
  simp only [smul_eq_mul] at c1 c2
  have k1 : (2 * b - a) * H b ≤ b * H a + (b - a) * H (2 * b) := by
    have := mul_le_mul_of_nonneg_left c1 hD.le
    have e : (2 * b - a) * (b / (2 * b - a) * H a + (b - a) / (2 * b - a) * H (2 * b)) =
        b * H a + (b - a) * H (2 * b) := by field_simp
    linarith
  have k2 : (2 * b - a) * H (2 * a) ≤ 2 * (b - a) * H a + a * H (2 * b) := by
    have := mul_le_mul_of_nonneg_left c2 hD.le
    have e : (2 * b - a) * (2 * (b - a) / (2 * b - a) * H a + a / (2 * b - a) * H (2 * b)) =
        2 * (b - a) * H a + a * H (2 * b) := by field_simp
    linarith
  have : (2 * b - a) * (2 * H b + H (2 * a)) ≤ (2 * b - a) * (2 * H a + H (2 * b)) := by nlinarith
  exact le_of_mul_le_mul_left this hD

theorem gap_mono {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H) {σ₁ σ₂ : ℝ} (h0 : 0 ≤ σ₁) (h : σ₁ ≤ σ₂) :
    H σ₁ - 2 * H (σ₁ / 2) ≤ H σ₂ - 2 * H (σ₂ / 2) := by
  have := half_gap hH (a := σ₁ / 2) (b := σ₂ / 2) (by linarith) (by linarith)
  rw [show 2 * (σ₁ / 2) = σ₁ by ring, show 2 * (σ₂ / 2) = σ₂ by ring] at this
  linarith

theorem monotoneOn_of_convex_nonneg {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0)
    (hn : ∀ x, 0 ≤ x → 0 ≤ H x) : MonotoneOn H (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rcases eq_or_lt_of_le (hx.trans hxy) with hy0 | hy0
  · subst hy0
    have : x = 0 := le_antisymm hxy hx
    rw [this]
  have c := hH.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hy) (div_nonneg (by linarith) hy0.le)
    (div_nonneg hx hy0.le) (show (y - x) / y + x / y = 1 by rw [← add_div, div_eq_one_iff_eq hy0.ne']; ring)
  have e : ((y - x) / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  rw [e] at c
  simp only [smul_eq_mul, h0, mul_zero, zero_add] at c
  have hxy' : x / y ≤ 1 := (div_le_one hy0).2 hxy
  nlinarith [mul_le_mul_of_nonneg_right hxy' (hn y hy)]

theorem aggregate_down_convex {φ : ℝ → ℝ} (hφ : Chooser φ) {p q G₁ G₂ σ₁ σ₂ : ℝ} {H : ℝ → ℝ} (hq0 : 0 ≤ q)
    (hqp : q ≤ p) (hr : 0 ≤ 1 - 2 * p + q) (hm : MonotoneOn H (Set.Ici 0)) (hc : ConvexOn ℝ (Set.Ici 0) H)
    (h0 : H 0 = 0) (hσ0 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hmean : utilE p q G₂ H σ₂ ≤ utilE p q G₁ H σ₁) :
    valH φ p q G₂ H σ₂ ≤ valH φ p q G₁ H σ₁ := by
  have i0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.2 le_rfl
  have i1 : σ₁ / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have i2 : σ₁ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hσ0
  have i3 : σ₂ / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have hy₁ : G₁ - H σ₁ ≤ G₁ - H (σ₁ / 2) := by linarith [hm i1 i2 (by linarith)]
  have hy₂ : G₁ - H (σ₁ / 2) ≤ G₁ - H 0 := by linarith [hm i0 i1 (by linarith)]
  have hd₂ : (G₁ - H 0) - (G₂ - H 0) ≤ (G₁ - H (σ₁ / 2)) - (G₂ - H (σ₂ / 2)) := by
    linarith [hm i1 i3 (by linarith)]
  have hd₁ : (G₁ - H (σ₁ / 2)) - (G₂ - H (σ₂ / 2)) ≤ (G₁ - H σ₁) - (G₂ - H σ₂) := by
    have g := gap_mono hc hσ0 hσ
    linarith [hm i1 i3 (by linarith)]
  have hmean' : q * (G₂ - H σ₂) + 2 * (p - q) * (G₂ - H (σ₂ / 2)) + (1 - 2 * p + q) * (G₂ - H 0) ≤
      q * (G₁ - H σ₁) + 2 * (p - q) * (G₁ - H (σ₁ / 2)) + (1 - 2 * p + q) * (G₁ - H 0) := by
    have e1 := valH_id p q G₁ h0 σ₁
    have e2 := valH_id p q G₂ h0 σ₂
    simp only [valH, id_eq] at e1 e2
    linarith
  exact chooser3 hφ hq0 (by linarith) hr (by ring) hy₁ hy₂ hd₁ hd₂ hmean'

theorem void_upper {φ : ℝ → ℝ} (hφ : Chooser φ) {p q₁ q₂ G₁ G₂ σ₁ σ₂ : ℝ} {H : ℝ → ℝ} (hq : q₁ ≤ q₂)
    (hq0 : 0 ≤ q₂) (hqp : q₂ ≤ p) (hr : 0 ≤ 1 - 2 * p + q₂) (hm : MonotoneOn H (Set.Ici 0))
    (hc : ConvexOn ℝ (Set.Ici 0) H) (h0 : H 0 = 0) (hσ0 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂)
    (hmean : utilE p q₁ G₂ H σ₂ ≤ utilE p q₁ G₁ H σ₁) :
    valH φ p q₂ G₂ H σ₂ ≤ valH φ p q₂ G₁ H σ₁ := by
  have := threshold_mono (p := p) (G₁ := G₁) (G₂ := G₂) hq (gap_mono hc hσ0 hσ)
  exact aggregate_down_convex hφ hq0 hqp hr hm hc h0 hσ0 hσ (by linarith)

theorem overshoot :
    (1 / 2 : ℝ) * 0 + (1 / 2) * 1 = (1 / 2) * 3 + (1 / 2) * (-2) ∧
      (1 / 2 : ℝ) * min 3 1 + (1 / 2) * min (-2) 1 < (1 / 2) * min 0 1 + (1 / 2) * min 1 1 := by
  norm_num

theorem split_strict_of_lt {p q g a b : ℝ} {H : ℝ → ℝ} (hq : q < p) (hlt : H ((a + b) / 2) < H b) :
    val2 (fun x => min x (g - H ((a + b) / 2))) p q g H a b <
      val2 (fun x => min x (g - H ((a + b) / 2))) p q g H ((a + b) / 2) ((a + b) / 2) := by
  have hsum : (a + b) / 2 + (a + b) / 2 = a + b := add_halves (a + b)
  simp only [val2]
  rw [hsum, min_self, min_eq_left (show g - H b ≤ g - H ((a + b) / 2) by linarith)]
  have m1 := min_le_right (g - H a) (g - H ((a + b) / 2))
  have hpq : 0 < p - q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left m1 hpq.le, mul_pos hpq (show 0 < H b - H ((a + b) / 2) by linarith)]

theorem split_strict_or_same {p q g a b : ℝ} {H : ℝ → ℝ} (hq : q < p) (hm : MonotoneOn H (Set.Ici 0))
    (hc : H ((a + b) / 2) ≤ (H a + H b) / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∀ φ : ℝ → ℝ, val2 φ p q g H a b = val2 φ p q g H ((a + b) / 2) ((a + b) / 2)) ∨
      val2 (fun x => min x (g - H ((a + b) / 2))) p q g H a b <
        val2 (fun x => min x (g - H ((a + b) / 2))) p q g H ((a + b) / 2) ((a + b) / 2) := by
  have iA : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 ha
  have iM : (a + b) / 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have iB : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  rcases lt_or_ge (H ((a + b) / 2)) (H b) with hlt | hge
  · exact Or.inr (split_strict_of_lt hq hlt)
  · left
    have hMB : H ((a + b) / 2) = H b := le_antisymm (hm iM iB (by linarith)) hge
    have hAM : H a ≤ H ((a + b) / 2) := hm iA iM (by linarith)
    have hA : H a = H ((a + b) / 2) := le_antisymm hAM (by linarith)
    intro φ
    have hsum : (a + b) / 2 + (a + b) / 2 = a + b := add_halves (a + b)
    simp only [val2]
    rw [hsum, ← hMB, hA]

end Lex.LineageCapConvex
