import Lex.OrgansII
import Lex.FiniteLots

namespace Lex.ClemencyBesideReopening

open Finset FiniteLots Contract OrgansII

variable {e r p c β : ℝ}

def rateOne (e r p c β : ℝ) : ℝ := e * ((1 - r) * (1 - (1 - p) * c)) + p * β

theorem rate_gap (e r p c β : ℝ) : rateOne e r p c β - rate2 e r p c β = p * (1 - p) * (β - e * (1 - r) * c) := by
  unfold rateOne rate2; ring

theorem better_iff (h0 : 0 < p) (h1 : p < 1) : rate2 e r p c β < rateOne e r p c β ↔ e * (1 - r) * c < β := by
  rw [← sub_pos, rate_gap, mul_pos_iff_of_pos_left (mul_pos h0 (sub_pos.2 h1)), sub_pos]

theorem superior {W : World} {C : Contract W} {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) (h0 : 0 ≤ p) (h1 : p ≤ 1) (worth : e * (1 - r) * c ≤ β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = rateOne e r p c β * case b ∧ Courts.mass C R.wrong' b = rate2 e r p c β * case b)
    (hlt : R.burden < p * (1 - p) * (β - e * (1 - r) * c) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_gap R hp hc h (mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 worth)) (rate_gap e r p c β).ge hlt

example : rateOne e 1 (1 / 4) c (1 / 4) - rate2 e 1 (1 / 4) c (1 / 4) = 3 / 64 := by rw [rate_gap]; norm_num

variable {v w A B : ℝ}

def worth (φ : ℝ → ℝ) (e v w A B u x : ℝ) : ℝ := e * (u * φ (w - A) + (1 - u) * φ w) + (x * φ (v - B) + (1 - x) * φ v)

theorem two_stakes_iff (h0 : 0 < p) (h1 : p < 1) (hA : 0 < A) (hβ : 0 < β) (hB : 0 < B) (hk : 0 < e * (1 - r) * c) :
    (∀ φ, Chooser φ → worth φ e v w A B ((1 - r) * (1 - (1 - p) * c)) (p * β) ≤ worth φ e v w A B ((1 - r) * (1 - (1 - p) ^ 2 * c)) (p ^ 2 * β)) ↔
      v - B ≤ w - A ∧ e * (1 - r) * c * A ≤ β * (min v w - (v - B)) := by
  have hq : 0 < p * (1 - p) := mul_pos h0 (sub_pos.2 h1)
  have step : ∀ φ : ℝ → ℝ, worth φ e v w A B ((1 - r) * (1 - (1 - p) * c)) (p * β) ≤ worth φ e v w A B ((1 - r) * (1 - (1 - p) ^ 2 * c)) (p ^ 2 * β) ↔
      e * (1 - r) * c * (φ w - φ (w - A)) ≤ β * (φ v - φ (v - B)) := fun φ => by
    have : worth φ e v w A B ((1 - r) * (1 - (1 - p) ^ 2 * c)) (p ^ 2 * β) - worth φ e v w A B ((1 - r) * (1 - (1 - p) * c)) (p * β) =
        p * (1 - p) * (β * (φ v - φ (v - B)) - e * (1 - r) * c * (φ w - φ (w - A))) := by unfold worth; ring
    rw [← sub_nonneg, this, mul_nonneg_iff_of_pos_left hq, sub_nonneg]
  have caps : (∀ φ, Chooser φ → worth φ e v w A B ((1 - r) * (1 - (1 - p) * c)) (p * β) ≤ worth φ e v w A B ((1 - r) * (1 - (1 - p) ^ 2 * c)) (p ^ 2 * β)) ↔
      ∀ k, e * (1 - r) * c * (min w k - min (w - A) k) ≤ β * (min v k - min (v - B) k) := by
    have h := weak_iff_caps (P := univ) (w := ![β, e * (1 - r) * c]) (x := ![v, w - A]) (y := ![v - B, w])
    simp only [Weak, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    constructor
    · intro H k
      linarith [h.1 (fun φ hφ => by linarith [(step φ).1 (H φ hφ)]) k]
    · intro H φ hφ
      exact (step φ).2 (by linarith [h.2 (fun k => by linarith [H k]) φ hφ])
  rw [caps]
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have := H (v - B)
      rw [min_self, min_eq_right (show v - B ≤ v by linarith), sub_self, mul_zero, min_eq_left (show w - A ≤ v - B by linarith)] at this
      have h2 : w - A < min w (v - B) := lt_min (by linarith) (by linarith)
      nlinarith
    · have := H w
      rw [min_self, min_eq_left (show w - A ≤ w by linarith)] at this
      nlinarith [min_le_left (v - B) w, min_le_right (v - B) w, H w, mul_le_mul_of_nonneg_left (show min v w - min (v - B) w ≤ min v w - (v - B) by
        rcases le_total (v - B) w with h | h
        · rw [min_eq_left h]
        · have := H (v - B)
          rw [min_self, min_eq_right (show v - B ≤ v by linarith), sub_self, mul_zero, min_eq_left h, min_eq_left (show w - A ≤ v - B by linarith)] at this
          nlinarith) hβ.le]
  · rintro ⟨low, tot⟩ k
    rcases le_total k (w - A) with h2 | h2
    · rw [min_eq_right h2, min_eq_right (show k ≤ w by linarith), sub_self, mul_zero]
      exact mul_nonneg hβ.le (sub_nonneg.2 (min_le_min_right k (by linarith)))
    · rw [min_eq_left h2, min_eq_left (low.trans h2)]
      rcases le_total w k with h3 | h3
      · rw [min_eq_left h3]
        nlinarith [mul_le_mul_of_nonneg_left (min_le_min_left v h3) hβ.le]
      · rw [min_eq_right h3]
        rcases le_total v k with h4 | h4
        · rw [min_eq_left h4]; rw [min_eq_left (h4.trans h3)] at tot
          nlinarith [mul_le_mul_of_nonneg_left (show k - (w - A) ≤ A by linarith) hk.le]
        · rw [min_eq_right h4]
          have h5 := min_le_right v w
          have h6 : e * (1 - r) * c * A ≤ β * (w - (v - B)) := tot.trans (mul_le_mul_of_nonneg_left (by linarith) hβ.le)
          have h7 : 0 ≤ A * (β * (k - (v - B)) - e * (1 - r) * c * (k - (w - A))) := by
            have e1 : A * (β * (k - (v - B)) - e * (1 - r) * c * (k - (w - A))) =
                (k - (w - A)) * (β * (w - (v - B)) - e * (1 - r) * c * A) + (w - k) * (β * (w - A - (v - B))) := by ring
            rw [e1]
            exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (mul_nonneg hβ.le (by linarith)))
          linarith [nonneg_of_mul_nonneg_right h7 hA]

end Lex.ClemencyBesideReopening
