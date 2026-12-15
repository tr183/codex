import Lex.AnimalsII

namespace Lex.NYDConstUses

open AnimalsII

theorem perm_levels_iff {a b x y L e : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hL : 0 ≤ L) (he : 0 < e) :
    (∀ φ, Chooser φ → banL a b x y L φ ≤ permL a b x y e φ) ↔
      x - L ≤ y - e ∧ b * e ≤ a * L ∧ (x ≤ y ∨ b * e ≤ a * (y - x + L)) := by
  constructor
  · intro h
    have hid := h id chooser_id
    simp only [banL, permL, id] at hid
    have hmean : b * e ≤ a * L := by linarith
    have hbot : x - L ≤ y - e := by
      by_contra hc
      have := cautious_bans_of_below (a := a) hb he hL (lt_of_not_ge hc)
      linarith [h (fun z => min z (x - L)) (chooser_min (x - L))]
    refine ⟨hbot, hmean, ?_⟩
    by_contra hc
    have hyx : y < x := lt_of_not_ge fun h' => hc (Or.inl h')
    have hgap : a * (y - x + L) < b * e := lt_of_not_ge fun h' => hc (Or.inr h')
    have := cautious_bans_of_gap hyx hbot he.le hgap
    linarith [h (fun z => min z y) (chooser_min y)]
  · rintro ⟨hbot, hmean, hgap⟩ φ hφ
    exact perm_levels ha hb.le hL he.le hbot hmean hgap hφ

theorem split_of_above_bottom {a b x y L e : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (he : 0 < e)
    (habove : y - e < x - L) (hmean : b * e < a * L) :
    banL a b x y L id < permL a b x y e id ∧
      permL a b x y e (fun z => min z (x - L)) < banL a b x y L (fun z => min z (x - L)) := by
  refine ⟨?_, cautious_bans_of_below hb he hL habove⟩
  simp only [banL, permL, id]
  linarith

theorem arctic_exempt_iff {k α x y L e : ℝ} (hk : 0 < k) (hα : 0 < α) (hL : 0 ≤ L) (he : 0 < e) :
    (∀ φ, Chooser φ → banL 1 (k * α) x y L φ ≤ permL 1 (k * α) x y e φ) ↔
      x - y + e ≤ L ∧ k * α * e ≤ L ∧ (x ≤ y ∨ k * α * e ≤ y - x + L) := by
  rw [perm_levels_iff zero_le_one (mul_pos hk hα) hL he]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)

theorem arctic_exempt_of_counts {k α x y L e : ℝ} (hk : 0 ≤ k) (hα : 0 ≤ α) (hcount : k * α ≤ 1) (hL : 0 ≤ L)
    (he : 0 ≤ e) (hbot : x - y + e ≤ L) (hmean : k * α * e ≤ L) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banL 1 (k * α) x y L φ ≤ permL 1 (k * α) x y e φ :=
  perm_levels_of_counts (mul_nonneg hk hα) hcount hL he (by linarith) (by linarith) hφ

theorem arctic_split {k α x y L e : ℝ} (hk : 0 < k) (hα : 0 < α) (hL : 0 ≤ L) (he : 0 < e)
    (habove : L < x - y + e) (hmean : k * α * e < L) :
    banL 1 (k * α) x y L id < permL 1 (k * α) x y e id ∧
      permL 1 (k * α) x y e (fun z => min z (x - L)) < banL 1 (k * α) x y L (fun z => min z (x - L)) :=
  split_of_above_bottom (mul_pos hk hα) hL he (by linarith) (by linarith)

theorem surfactant_exempt {n δ α x y L e : ℝ} (hα : 0 ≤ α) (hcount : α ≤ n * δ) (he : 0 ≤ e) (heL : e ≤ L)
    (hbot : x - L ≤ y - e) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banL (n * δ) α x y L φ ≤ permL (n * δ) α x y e φ :=
  perm_levels_of_counts hα hcount (he.trans heL) he hbot
    (by nlinarith [mul_le_mul_of_nonneg_right hcount he, mul_le_mul_of_nonneg_left heL (hα.trans hcount)]) hφ

theorem surfactant_exempt_of_one {n δ α x y L e : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hn : 1 ≤ n * δ) (he : 0 ≤ e)
    (heL : e ≤ L) (hbot : x - L ≤ y - e) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    banL (n * δ) α x y L φ ≤ permL (n * δ) α x y e φ :=
  surfactant_exempt hα (hα1.trans hn) he heL hbot hφ

theorem surfactant_banned_below {n δ α x y L e : ℝ} (hlt : n * δ * L < α * e) :
    permL (n * δ) α x y e id < banL (n * δ) α x y L id := by
  simp only [banL, permL, id]
  linarith

end Lex.NYDConstUses
