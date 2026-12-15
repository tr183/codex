import Lex.Basic

namespace Lex.Revision.HandThreshold

open Lex

def twoPoint (N n a w0 : ℝ) (φ : ℝ → ℝ) : ℝ := n * φ (w0 - a) + (N - n) * φ w0

def AllWeak (N w0 n a m b : ℝ) : Prop := ∀ φ, Chooser φ → twoPoint N m b w0 φ ≤ twoPoint N n a w0 φ

theorem twoPoint_le_iff (N w0 n a m b : ℝ) (φ : ℝ → ℝ) :
    twoPoint N m b w0 φ ≤ twoPoint N n a w0 φ ↔ n * (φ w0 - φ (w0 - a)) ≤ m * (φ w0 - φ (w0 - b)) := by
  unfold twoPoint
  constructor <;> intro h <;> linarith

theorem loss_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) (w0 : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (φ w0 - φ (w0 - a)) ≤ a * (φ w0 - φ (w0 - b)) := by
  rcases (ha.trans hab).lt_or_eq with hb | hb
  · have hs : 0 ≤ a / b := div_nonneg ha hb.le
    have ht : 0 ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hb]; exact hab
    have hc := hφ.2.2 (Set.mem_univ (w0 - b)) (Set.mem_univ w0) hs ht (by ring)
    have e : (a / b) • (w0 - b) + (1 - a / b) • w0 = w0 - a := by
      rw [smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    have hc2 := mul_le_mul_of_nonneg_left hc hb.le
    have hc' : b * (a / b * φ (w0 - b) + (1 - a / b) * φ w0) = a * φ (w0 - b) + (b - a) * φ w0 := by
      field_simp
    rw [hc'] at hc2
    linarith
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    subst ha0
    rw [← hb]

theorem allWeak_iff (N w0 : ℝ) {n m a b : ℝ} (hn : 0 < n) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AllWeak N w0 n a m b ↔ a ≤ b ∧ n * a ≤ m * b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push_neg at hlt
      have h1 := (twoPoint_le_iff N w0 n a m b _).1 (h (fun x => min x (w0 - b)) (chooser_min _))
      beta_reduce at h1
      rw [min_self, min_eq_left (by linarith : w0 - a ≤ w0 - b), min_eq_right (by linarith : w0 - b ≤ w0)] at h1
      nlinarith [mul_pos hn (sub_pos.2 hlt)]
    · have h1 := (twoPoint_le_iff N w0 n a m b _).1 (h id chooser_id)
      simp only [id_eq] at h1
      linarith
  · rintro ⟨hab, hnm⟩ φ hφ
    rw [twoPoint_le_iff]
    have hDa : 0 ≤ φ w0 - φ (w0 - a) := sub_nonneg.2 (hφ.1 (by linarith))
    have hDb : 0 ≤ φ w0 - φ (w0 - b) := sub_nonneg.2 (hφ.1 (by linarith))
    have hr := loss_ratio hφ w0 ha hab
    rcases ha.lt_or_eq with ha' | ha'
    · have hb' : 0 < b := lt_of_lt_of_le ha' hab

      have h2 : n * (b * (φ w0 - φ (w0 - a))) ≤ n * (a * (φ w0 - φ (w0 - b))) :=
        mul_le_mul_of_nonneg_left hr hn.le
      have h3 : 0 ≤ (m * b - n * a) * (φ w0 - φ (w0 - b)) := mul_nonneg (by linarith) hDb
      have h4 : 0 ≤ b * (m * (φ w0 - φ (w0 - b)) - n * (φ w0 - φ (w0 - a))) := by nlinarith
      have := (mul_nonneg_iff_of_pos_left hb').1 h4
      linarith
    · subst ha'
      simp only [sub_zero, sub_self, mul_zero]
      exact mul_nonneg hm.le hDb

theorem split_iff (N w0 : ℝ) {n m a b : ℝ} (hn : 0 < n) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (¬ AllWeak N w0 n a m b ∧ ¬ AllWeak N w0 m b n a) ↔ ¬ (a ≤ b ∧ n * a ≤ m * b) ∧ ¬ (b ≤ a ∧ m * b ≤ n * a) := by
  rw [allWeak_iff N w0 hn hm ha hb, allWeak_iff N w0 hm hn hb ha]

theorem R2_4_split (N w0 : ℝ) : ¬ AllWeak N w0 5 12 7 10 ∧ ¬ AllWeak N w0 7 10 5 12 := by
  rw [split_iff N w0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem R28_4_split (N w0 : ℝ) : ¬ AllWeak N w0 2 6 1 10 ∧ ¬ AllWeak N w0 1 10 2 6 := by
  rw [split_iff N w0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem R11_12_split (N w0 : ℝ) : ¬ AllWeak N w0 3 2 1 5 ∧ ¬ AllWeak N w0 1 5 3 2 := by
  rw [split_iff N w0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Lex.Revision.HandThreshold
