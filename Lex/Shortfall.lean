import Mathlib

namespace Lex.Shortfall

theorem payer_pool (a a' : ℚ) (h : a + a' ≤ 33 / 2) :
    a - (max (a - 33 / 4) 0 - max (a' - 33 / 4) 0) ≤ 33 / 4 ∧
      a' + (max (a - 33 / 4) 0 - max (a' - 33 / 4) 0) ≤ 33 / 4 := by
  constructor <;> · rw [max_def, max_def]; split_ifs <;> linarith

theorem payer_floor (a a' : ℚ) (h : a + a' ≤ 33 / 2) :
    2 ≤ 41 / 4 - (a - (max (a - 33 / 4) 0 - max (a' - 33 / 4) 0)) ∧
      2 ≤ 41 / 4 - (a' + (max (a - 33 / 4) 0 - max (a' - 33 / 4) 0)) := by
  obtain ⟨h1, h2⟩ := payer_pool a a' h
  constructor <;> linarith

theorem holder_pool_received (w : ℚ) : 2 ≤ w - 11 / 4 + max (19 / 4 - w) 0 := by
  have := le_max_left (19 / 4 - w) 0
  linarith

theorem holder_pool (w w' : ℚ) (hw : 4 ≤ w) (hw' : 4 ≤ w') :
    5 / 2 ≤ 13 / 4 - (max (19 / 4 - w) 0 + max (19 / 4 - w') 0) / 2 := by
  have h1 : max (19 / 4 - w) 0 ≤ 3 / 4 := max_le (by linarith) (by norm_num)
  have h2 : max (19 / 4 - w') 0 ≤ 3 / 4 := max_le (by linarith) (by norm_num)
  linarith

def witnessEw : ℚ := 8 / 41 * ((67 / 12 + 4) / 2) + 33 / 41 * (29 / 6)

def witnessEL : ℚ :=
  4 / 41 * (1 / 2 * 2 + 1 / 4 * 2 + 1 / 4 * (67 / 12)) + 4 / 41 * (1 / 2 * 2 + 1 / 2 * 4) +
    33 / 41 * (1 / 2 * 2 + 1 / 2 * (29 / 6))

def witnessH : ℚ := 1 / 4 + witnessEw / 2 - 5 / 2

def witnessG : ℚ := witnessH + (33 / 4 - 3 / 4 * witnessEw - 1 / 16 * (4 / 41)) - 19 / 4

theorem witness_h : witnessH = 20 / 123 := by norm_num [witnessH, witnessEw]

theorem witness_margin : 1 / 4 + witnessEw / 2 = 1 + witnessEL / 2 := by
  norm_num [witnessEw, witnessEL]

theorem witness_g : witnessG = 37 / 984 := by norm_num [witnessG, witnessH, witnessEw]

theorem witness_score : witnessG + witnessH / 2 = 39 / 328 := by
  rw [witness_g, witness_h]; norm_num

theorem witness_bills :
    (1 + 1 / 8 + 3 / 2 * (67 / 12 : ℚ)) + (1 + 3 / 2 * 4) = 33 / 2 ∧ 2 * (1 + 3 / 2 * (29 / 6 : ℚ)) = 33 / 2 := by
  norm_num

theorem witness_before_after :
    (41 / 4 : ℚ) - 19 / 2 = 3 / 4 ∧ (4 : ℚ) - 11 / 4 = 5 / 4 ∧
      (41 / 4 : ℚ) - 19 / 2 + 5 / 4 = 2 ∧ (4 : ℚ) - 11 / 4 + 3 / 4 = 2 ∧ (41 / 4 : ℚ) - 7 - 5 / 4 = 2 ∧
      (13 / 4 : ℚ) - 3 / 8 = 23 / 8 := by
  norm_num

theorem score_identity (Ew C : ℚ) :
    let h := 1 / 4 + Ew / 2 - 5 / 2
    let g := h + (33 / 4 - 3 / 4 * Ew - C) - 19 / 4
    g + h / 2 = 1 / 8 - C := by
  intro h g; simp only [h, g]; ring

theorem least_rate (h q : ℚ) (hc : 24 * h + q ≤ 4) (hi : 12 ≤ 48 * h + 43 * q) : 4 / 41 ≤ q := by
  linarith

theorem score_bound (h q : ℚ) (hc : 24 * h + q ≤ 4) (hi : 12 ≤ 48 * h + 43 * q) :
    (1 / 8 - h / 2 - q / 16) + h / 2 ≤ 39 / 328 := by
  have := least_rate h q hc hi; linarith

theorem witness_unbeaten (h g m : ℚ) (hs : g + h / 2 ≤ 39 / 328) (hm : m ≤ h) :
    ¬ (37 / 984 ≤ g ∧ 20 / 123 ≤ m ∧ (37 / 984 < g ∨ 20 / 123 < m)) := by
  rintro ⟨h1, h2, h3 | h3⟩ <;> linarith

theorem max_score_unbeaten (S h g h' g' m' : ℚ) (hmax : g + h / 2 = S) (hs : g' + h' / 2 ≤ S) (hm : m' ≤ h') :
    ¬ (g ≤ g' ∧ h ≤ m' ∧ (g < g' ∨ h < m')) := by
  rintro ⟨h1, h2, h3 | h3⟩ <;> linarith

theorem prepaid_margin :
    (1 / 4 + (19 / 4 : ℚ) / 2) - (1 + (1 / 2 * (1 / 2 * 2 + 1 / 4 * 2 + 1 / 4 * (19 / 4)) +
      1 / 2 * (1 + 1 / 2 * (19 / 4))) / 2) = 7 / 64 := by norm_num

theorem prepaid_margin_reserved :
    (1 / 4 + (19 / 4 : ℚ) / 2) - (1 + (1 / 4 * (1 / 2 * 2 + 1 / 4 * 2 + 1 / 4 * (19 / 4)) +
      3 / 4 * (1 + 1 / 2 * (19 / 4))) / 2) = 3 / 128 := by norm_num

theorem prepaid_bound_iff (F : ℚ) :
    39 / 328 ≤ (1 / 16 - F / 4) + (1 / 8 : ℚ) / 2 ↔ F ≤ 1 / 41 := by
  constructor <;> intro h <;> linarith

theorem prepaid_payer (F : ℚ) : (41 / 4 : ℚ) - (1 + 3 / 2 * (19 / 4)) - F / 4 = 17 / 8 - F / 4 := by ring

theorem peruse_matched (t d W r P : ℚ) (hW : W = 17 / 3 - 2 * t / 3) (hr : r * (W - 2) = 10 - 2 * d)
    (hP : (1 - 2 * r) * P = d - r * (W + 4)) :
    r * (W + 4) + (1 - 2 * r) * P = d ∧
      -3 / 4 + (d - (r * (3 / 2 + W / 4 + 3) + (1 - 2 * r) * (1 + P / 2))) / 2 = 0 ∧
      (1 + t + 3 / 2 * W) + 7 = 33 / 2 := by
  refine ⟨by linear_combination hP, by linear_combination (-1 / 4 : ℚ) * hP + (1 / 8 : ℚ) * hr,
    by linear_combination (3 / 2 : ℚ) * hW⟩

theorem peruse_example :
    let t : ℚ := 1 / 50
    let W := 17 / 3 - 2 * t / 3
    let r := (10 - 2 * (19 / 4)) / (W - 2)
    let P := (19 / 4 - r * (W + 4)) / (1 - 2 * r)
    W = 424 / 75 ∧ r = 75 / 548 ∧ P = 1879 / 398 ∧ (t - 2 * r * t) / 4 = 199 / 54800 ∧
      41 / 4 - (1 + t + 3 / 2 * W) = 3 / 4 ∧ 4 ≤ P ∧ P ≤ 29 / 6 := by
  norm_num

def firstFive (a b c d e : Bool) : ℕ := a.toNat + b.toNat + c.toNat + d.toNat + e.toNat

theorem stop_verdict : ∀ a b c d e f g : Bool,
    (firstFive a b c d e = 4 ∨ firstFive a b c d e = 1 ∨ firstFive a b c d e = 5 ∨ firstFive a b c d e = 0) →
      (3 ≤ firstFive a b c d e ↔ 4 ≤ firstFive a b c d e + f.toNat + g.toNat) := by
  decide

theorem stop_seats :
    (7 : ℚ) - 2 * (5 * (3 / 4) ^ 4 * (1 / 4) + 5 * (3 / 4) * (1 / 4) ^ 4) = 791 / 128 := by norm_num

theorem stop_seats_also_unanimous :
    (7 : ℚ) - 2 * (5 * (3 / 4) ^ 4 * (1 / 4) + 5 * (3 / 4) * (1 / 4) ^ 4 + (3 / 4) ^ 5 + (1 / 4) ^ 5) = 365 / 64 := by
  norm_num

theorem seven_error :
    ((1 : ℚ) + 7 * 3 + 21 * 3 ^ 2 + 35 * 3 ^ 3) / 4 ^ 7 = 289 / 4096 := by norm_num

def ai : Fin 3 → ℚ := ![15, 19, 15]
def court : Fin 3 → ℚ := ![18, 14, 14]

theorem k13_informed_floor : ∀ s : Fin 3, min (max (ai s) (court s)) 15 = 15 ∧ max (ai 2) (court 2) = 15 := by
  decide

theorem k13_fee_floor (pick : Fin 3 → Bool) (c : ℚ) (hc : 0 < c) :
    (if pick 2 then ai 2 else court 2) - c < 15 := by
  cases pick 2 <;> simp [ai, court] <;> linarith

theorem k13_cover_iff (c : ℚ) :
    (∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ 18 - c ≤ 18 - 3 * p ∧ 19 - c ≤ 14 + 5 * p ∧ 15 - c ≤ 14 + p) ↔ 15 / 8 ≤ c := by
  constructor
  · rintro ⟨p, -, -, h1, h2, -⟩; linarith
  · intro hc; exact ⟨5 / 8, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩

theorem zero_floor_value {S A : Type*} (f : S → A → ℚ) (V : ℚ) (s0 : S) (hs0 : ∀ a, f s0 a ≤ V)
    (rule : S → A) (c : ℚ) (hc : 0 < c) : ∃ s, f s (rule s) - c < V :=
  ⟨s0, by have := hs0 (rule s0); linarith⟩

def capSum (x y t : ℚ) : ℚ := (min x t + min y t) / 2

theorem cap_regression :
    capSum 1 1 0 = capSum 0 2 0 ∧ capSum 1 1 2 = capSum 0 2 2 ∧ (1 + 1 : ℚ) / 2 = (0 + 2) / 2 ∧
      capSum 0 2 1 < capSum 1 1 1 := by
  norm_num [capSum]

theorem concave_test_example (y11 y12 y21 y22 t : ℚ) (r1 : y11 + y12 = 2) (r2 : y21 + y22 = 2)
    (f1 : t ≤ y11) (f2 : t ≤ y21) (tail : 3 ≤ y12 + y22) : t ≤ 1 / 2 := by
  linarith

theorem concave_test_attained :
    (1 / 2 + 3 / 2 : ℚ) = 2 ∧ (2 + 2 : ℚ) = 4 ∧ (1 / 2 + 1 / 2 + 2 : ℚ) = 0 + 1 + 2 ∧
      (3 / 2 + 3 / 2 + 2 : ℚ) = 2 + 1 + 2 ∧ (0 : ℚ) ≤ 1 / 2 ∧ (1 : ℚ) ≤ 1 / 2 + 1 / 2 ∧ (1 : ℚ) ≤ 3 / 2 ∧
      (3 : ℚ) ≤ 3 / 2 + 3 / 2 := by
  norm_num

def bookingCost (b : ℕ) : ℚ := b / 10 + 3 / 20 * (max (12 - (b : ℚ)) 0)

theorem twelve_unique (b : ℕ) (hb : b ≠ 12) : bookingCost 12 < bookingCost b := by
  unfold bookingCost
  rcases lt_or_gt_of_ne hb with h | h
  · have h' : (b : ℚ) + 1 ≤ 12 := by exact_mod_cast h
    rw [max_eq_left (by linarith : (0 : ℚ) ≤ 12 - b)]
    norm_num; linarith
  · have h' : (13 : ℚ) ≤ b := by exact_mod_cast h
    rw [max_eq_right (by linarith : 12 - (b : ℚ) ≤ 0)]
    norm_num; linarith

end Lex.Shortfall
