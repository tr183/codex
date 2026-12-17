import Lex.General.Thresholds

namespace Lex.ChooserBreadth

open Lex

def phi (a w : ℝ) : ℝ := (1 - a) * w + a * min w 1

theorem phi_chooser {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Chooser (phi a) := by
  refine ⟨fun x y h => ?_, convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  · have := min_le_min_right (1 : ℝ) h
    simp only [phi]
    nlinarith [mul_le_mul_of_nonneg_left this ha0, mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - a by linarith)]
  · have h := (chooser_min 1).2.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
    simp only [smul_eq_mul] at h ⊢
    simp only [phi]
    have h2 := mul_le_mul_of_nonneg_left h ha0
    have e : t = 1 - s := by linarith
    subst e
    nlinarith

theorem narrow_family_prefers {a : ℝ} (ha : a ≤ 1 / 4) :
    phi a 1 + phi a 1 < phi a 0 + phi a 3 := by
  simp only [phi, min_eq_left (show (0 : ℝ) ≤ 1 by norm_num), min_eq_right (show (1 : ℝ) ≤ 3 by norm_num), min_self]
  linarith

theorem cap_prefers_other : min (0 : ℝ) 1 + min 3 1 < min (1 : ℝ) 1 + min 1 1 := by
  norm_num [min_def]

theorem superior_example :
    (∀ φ : ℝ → ℝ, Chooser φ → φ 0 + φ 2 ≤ φ 1 + φ 1) ∧ min (0 : ℝ) 1 + min 2 1 < min (1 : ℝ) 1 + min 1 1 := by
  refine ⟨fun φ hφ => Lex.General.Thresholds.pair_le hφ ?_ ?_, ?_⟩ <;> norm_num [min_def]

theorem identity_ties : id (0 : ℝ) + id 2 = id (1 : ℝ) + id 1 := by norm_num

theorem complete_list_mixture (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i : Fin 3, w i * (min (0 : ℝ) ((i : ℕ) : ℝ) + min 2 ((i : ℕ) : ℝ)) <
      ∑ i : Fin 3, w i * (min (1 : ℝ) ((i : ℕ) : ℝ) + min 1 ((i : ℕ) : ℝ)) := by
  have h1 := hw 1
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num [min_def]
  linarith

end Lex.ChooserBreadth
