import Lex.FiniteLots

namespace Lex.TwoLevels

open Finset Contract FiniteLots

private theorem chord {u K t₀ t₁ : ℝ} (hK : t₀ ≤ K) (h1 : K ≤ t₁) (hu : u ≤ t₁) : max (u - K) 0 * (t₁ - t₀) ≤ max (u - t₀) 0 * (t₁ - K) := by
  rcases le_total u K with h | h
  · rw [max_eq_right (by linarith : u - K ≤ 0), zero_mul]
    exact mul_nonneg (le_max_right _ _) (by linarith)
  · rw [max_eq_left (by linarith : 0 ≤ u - K), max_eq_left (by linarith : 0 ≤ u - t₀)]
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hK)]

private theorem excess_step {u K t : ℝ} (h : K ≤ t) : max (u - K) 0 ≤ max (u - t) 0 + (t - K) :=
  max_le (by linarith [le_max_left (u - t) 0]) (by linarith [le_max_right (u - t) 0])

private theorem cap_eq (a u k : ℝ) : min (a - u) k = k - max (u - (a - k)) 0 := by
  rcases le_total (a - u) k with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem two_losses_iff {a p r s₀ s₁ t₀ t₁ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : s₀ ≤ s₁) (ht : t₀ ≤ t₁) :
    (∀ φ, Chooser φ → r * φ (a - t₁) + (1 - r) * φ (a - t₀) ≤ p * φ (a - s₁) + (1 - p) * φ (a - s₀)) ↔
      s₁ ≤ t₁ ∧ p * max (s₁ - t₀) 0 + (1 - p) * max (s₀ - t₀) 0 ≤ r * (t₁ - t₀) := by
  constructor
  · intro H
    have at_ : ∀ K, p * max (s₁ - K) 0 + (1 - p) * max (s₀ - K) 0 ≤ r * max (t₁ - K) 0 + (1 - r) * max (t₀ - K) 0 := fun K => by
      have h := H _ (chooser_min (a - K))
      simp only [cap_eq, sub_sub_cancel] at h
      linarith
    constructor
    · by_contra hn
      rw [not_le] at hn
      have h := at_ t₁
      rw [sub_self, max_self, max_eq_right (by linarith : t₀ - t₁ ≤ 0), max_eq_left (by linarith : 0 ≤ s₁ - t₁)] at h
      linarith [mul_pos hp (sub_pos.2 hn), mul_nonneg (sub_nonneg.2 hp1) (le_max_right (s₀ - t₁) 0)]
    · have h := at_ t₀
      rw [sub_self, max_self, max_eq_left (sub_nonneg.2 ht)] at h
      linarith
  · rintro ⟨h1, h2⟩
    have caps : ∀ k, r * min (a - t₁) k + (1 - r) * min (a - t₀) k ≤ p * min (a - s₁) k + (1 - p) * min (a - s₀) k := fun k => by
      simp only [cap_eq]
      set K := a - k
      suffices p * max (s₁ - K) 0 + (1 - p) * max (s₀ - K) 0 ≤ r * max (t₁ - K) 0 + (1 - r) * max (t₀ - K) 0 by linarith
      rcases le_total K t₀ with h | h
      · rw [max_eq_left (by linarith : 0 ≤ t₁ - K), max_eq_left (by linarith : 0 ≤ t₀ - K)]
        have e1 := mul_le_mul_of_nonneg_left (excess_step (u := s₁) h) hp.le
        have e0 := mul_le_mul_of_nonneg_left (excess_step (u := s₀) h) (sub_nonneg.2 hp1)
        linarith
      · rcases le_total t₁ K with h' | h'
        · rw [max_eq_right (by linarith : s₁ - K ≤ 0), max_eq_right (by linarith : s₀ - K ≤ 0)]
          linarith [mul_nonneg hr (le_max_right (t₁ - K) 0), mul_nonneg (sub_nonneg.2 hr1) (le_max_right (t₀ - K) 0)]
        · rcases (h.trans h').eq_or_lt with e | hlt
          · have eK : K = t₁ := le_antisymm h' (by linarith)
            rw [max_eq_right (by linarith : s₁ - K ≤ 0), max_eq_right (by linarith : s₀ - K ≤ 0)]
            linarith [mul_nonneg hr (le_max_right (t₁ - K) 0), mul_nonneg (sub_nonneg.2 hr1) (le_max_right (t₀ - K) 0)]
          · rw [max_eq_left (by linarith : 0 ≤ t₁ - K), max_eq_right (by linarith : t₀ - K ≤ 0), mul_zero, add_zero]
            have c1 := mul_le_mul_of_nonneg_left (chord h h' h1) hp.le
            have c0 := mul_le_mul_of_nonneg_left (chord h h' (hs.trans h1)) (sub_nonneg.2 hp1)
            have c2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h')
            refine le_of_mul_le_mul_right ?_ (sub_pos.2 hlt)
            nlinarith
    intro φ hφ
    have table : Weak (univ : Finset (Bool × Bool)) (fun q => (if q.1 then p else 1 - p) * (if q.2 then r else 1 - r)) (fun q => if q.1 then a - s₁ else a - s₀) fun q => if q.2 then a - t₁ else a - t₀ :=
      weak_iff_caps.2 fun k => by
        have := caps k
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        linarith
    have := table φ hφ
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at this
    linarith

section Check

variable {a k L m r : ℝ}

theorem rule_over_check_iff (hm : 0 < m) (hm1 : m ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → r * φ (a - (k + L)) + (1 - r) * φ (a - k) ≤ m * φ (a - L) + (1 - m) * φ (a - 0)) ↔ m * (L - k) ≤ r * L := by
  rw [two_losses_iff hm hm1 hr hr1 hL (by linarith)]
  rw [max_eq_right (by linarith : 0 - k ≤ 0), mul_zero, add_zero, add_sub_cancel_left]
  constructor
  · rintro ⟨-, h⟩
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le).trans h
  · intro h
    refine ⟨by linarith, ?_⟩
    rcases le_total (L - k) 0 with h' | h'
    · rw [max_eq_right h', mul_zero]; exact mul_nonneg hr hL
    · rwa [max_eq_left h']

theorem printed_form (hm : 0 < m) : m * (L - k) ≤ r * L ↔ L * (1 - r / m) ≤ k := by
  have : m * (L * (1 - r / m)) = m * L - r * L := by field_simp
  constructor <;> intro h
  · refine le_of_mul_le_mul_left ?_ hm
    linarith
  · have := mul_le_mul_of_nonneg_left h hm.le
    linarith

theorem check_over_rule_iff (hm : 0 ≤ m) (hm1 : m ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → m * φ (a - L) + (1 - m) * φ (a - 0) ≤ r * φ (a - (k + L)) + (1 - r) * φ (a - k)) ↔ k = 0 ∧ r * L ≤ m * L := by
  rw [two_losses_iff hr hr1 hm hm1 (by linarith) hL]
  simp only [sub_zero]
  rw [max_eq_left (by linarith : 0 ≤ k + L), max_eq_left hk]
  constructor
  · rintro ⟨h1, h2⟩
    have : k = 0 := by linarith
    subst this
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h⟩
    exact ⟨by linarith, by linarith⟩

theorem check_that_errs (hm : 0 ≤ m) (hm1 : m ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hk : 0 < k) (hL : 0 ≤ L) :
    ¬ ∀ φ, Chooser φ → m * φ (a - L) + (1 - m) * φ (a - 0) ≤ r * φ (a - (k + L)) + (1 - r) * φ (a - k) :=
  fun h => hk.ne' ((check_over_rule_iff hm hm1 hr hr1 hk.le hL).1 h).1

theorem sure_check_iff (hm : 0 ≤ m) (hm1 : m ≤ 1) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → m * φ (a - L) + (1 - m) * φ (a - 0) ≤ φ (a - k)) ↔ k ≤ m * L := by
  have h := two_losses_iff (a := a) (p := 1) (r := m) (s₀ := k) (s₁ := k) (t₀ := 0) (t₁ := L) one_pos le_rfl hm hm1 le_rfl hL
  simp only [sub_self, zero_mul, add_zero, one_mul, sub_zero, max_eq_left hk] at h
  simp only [sub_zero]
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨h.trans (by nlinarith), h⟩⟩

theorem mean_line : m * (a - L) + (1 - m) * a ≤ r * (a - (k + L)) + (1 - r) * (a - k) ↔ k ≤ (m - r) * L := by
  constructor <;> intro h <;> nlinarith

end Check

section Example

example : (∀ φ, Chooser φ → 1 / 10 * φ ((40 : ℝ) - (50 + 100)) + (1 - 1 / 10) * φ (40 - 50) ≤ 1 / 5 * φ (40 - 100) + (1 - 1 / 5) * φ (40 - 0)) ∧
    ¬ (∀ φ, Chooser φ → 1 / 10 * φ ((40 : ℝ) - (15 + 100)) + (1 - 1 / 10) * φ (40 - 15) ≤ 1 / 5 * φ (40 - 100) + (1 - 1 / 5) * φ (40 - 0)) ∧
    ¬ (∀ φ, Chooser φ → 1 / 5 * φ ((40 : ℝ) - 100) + (1 - 1 / 5) * φ (40 - 0) ≤ 1 / 10 * φ (40 - (15 + 100)) + (1 - 1 / 10) * φ (40 - 15)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rule_over_check_iff] <;> norm_num
  · rw [rule_over_check_iff] <;> norm_num
  · exact check_that_errs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ¬ (∀ φ, Chooser φ → 1 / 4 * φ ((10 : ℝ) - (1 + 10)) + (1 - 1 / 4) * φ (10 - 1) ≤ 1 / 2 * φ (10 - 10) + (1 - 1 / 2) * φ (10 - 0)) ∧
    ¬ (∀ φ, Chooser φ → 1 / 2 * φ ((10 : ℝ) - 10) + (1 - 1 / 2) * φ (10 - 0) ≤ 1 / 4 * φ (10 - (1 + 10)) + (1 - 1 / 4) * φ (10 - 1)) ∧
    (1 : ℝ) ≤ (1 / 2 - 1 / 4) * 10 := by
  refine ⟨?_, check_that_errs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
  rw [rule_over_check_iff] <;> norm_num

example : (∀ φ, Chooser φ → 1 / 4 * φ ((9 : ℝ) - 4) + (1 - 1 / 4) * φ (9 - 2) ≤ 1 / 2 * φ (9 - 3) + (1 - 1 / 2) * φ (9 - 1)) := by
  rw [two_losses_iff] <;> norm_num

end Example

end Lex.TwoLevels
