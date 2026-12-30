import Lex.Axioms

namespace Lex.TheBar

open Finset

theorem every_chooser {p q hi lo : ℝ} (h : lo < hi) : (∀ φ, Chooser φ → p * φ hi + (1 - p) * φ lo ≤ q * φ hi + (1 - q) * φ lo) ↔ p ≤ q := by
  refine ⟨fun H => ?_, fun hpq φ hφ => ?_⟩
  · have := H id chooser_id
    simp only [id] at this
    nlinarith
  · have := mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 (hφ.1 h.le))
    nlinarith

variable {X : Type*} [Fintype X] {p₁ p₂ : X → ℝ} {r r' : X → ℝ} {k : ℝ}

def Rule (r : X → ℝ) : Prop := ∀ x, 0 ≤ r x ∧ r x ≤ 1

def right₁ (p₁ r : X → ℝ) : ℝ := ∑ x, p₁ x * r x

def right₂ (p₂ r : X → ℝ) : ℝ := ∑ x, p₂ x * (1 - r x)

def Better (p₁ p₂ r' r : X → ℝ) : Prop := right₁ p₁ r ≤ right₁ p₁ r' ∧ right₂ p₂ r ≤ right₂ p₂ r' ∧ (right₁ p₁ r < right₁ p₁ r' ∨ right₂ p₂ r < right₂ p₂ r')

def Bar (p₁ p₂ : X → ℝ) (k : ℝ) (r : X → ℝ) : Prop := ∀ x, (k * p₂ x < p₁ x → r x = 1) ∧ (p₁ x < k * p₂ x → r x = 0)

theorem weighed (p₁ p₂ r : X → ℝ) (k : ℝ) : right₁ p₁ r + k * right₂ p₂ r = ∑ x, (p₁ x - k * p₂ x) * r x + k * ∑ x, p₂ x := by
  unfold right₁ right₂
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem bar_kept (hk : 0 < k) (hr : Bar p₁ p₂ k r) (hr' : Rule r') : ¬ Better p₁ p₂ r' r := by
  rintro ⟨h1, h2, h3⟩
  have h : right₁ p₁ r' + k * right₂ p₂ r' ≤ right₁ p₁ r + k * right₂ p₂ r := by
    rw [weighed, weighed]
    refine add_le_add_left (sum_le_sum fun x _ => ?_) _
    rcases lt_trichotomy (k * p₂ x) (p₁ x) with hx | hx | hx
    · rw [(hr x).1 hx]; nlinarith [(hr' x).2]
    · rw [hx]; simp
    · rw [(hr x).2 hx]; nlinarith [(hr' x).1]
  have h4 := mul_le_mul_of_nonneg_left h2 hk.le
  rcases h3 with h3 | h3
  · linarith
  · have := mul_lt_mul_of_pos_left h3 hk
    linarith

theorem no_height (hk : 0 < k) : ∃ r : X → ℝ, Rule r ∧ Bar p₁ p₂ k r ∧ ∀ r', Rule r' → ¬ Better p₁ p₂ r' r := by
  classical
  refine ⟨fun x => if k * p₂ x < p₁ x then 1 else 0, fun x => ?_, fun x => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h.le.not_gt⟩, fun r' hr' => bar_kept hk (fun x => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h.le.not_gt⟩) hr'⟩
  dsimp only
  split_ifs <;> norm_num

theorem form (h1 : ∀ x, 0 ≤ p₁ x) (h2 : ∀ x, 0 ≤ p₂ x) (hr : Rule r) (hb : ∀ r', Rule r' → ¬ Better p₁ p₂ r' r) {x y : X} (hx : 0 < r x) (hy : r y < 1) : p₁ y * p₂ x ≤ p₁ x * p₂ y := by
  classical
  by_contra h
  push Not at h
  have hne : x ≠ y := by rintro rfl; exact absurd h (by linarith [mul_comm (p₁ x) (p₂ x)])
  have hpy : 0 < p₁ y := lt_of_le_of_ne (h1 y) fun e => by rw [← e, zero_mul] at h; exact absurd h (mul_nonneg (h1 x) (h2 y)).not_gt
  have hd : 0 < p₁ x + p₁ y := add_pos_of_nonneg_of_pos (h1 x) hpy

  obtain ⟨s, hs, s1, s2⟩ : ∃ s : ℝ, 0 < s ∧ s * p₁ y ≤ r x ∧ s * p₁ x ≤ 1 - r y := by
    have hm : 0 < min (r x) (1 - r y) := lt_min hx (by linarith)
    refine ⟨min (r x) (1 - r y) / (p₁ x + p₁ y), div_pos hm hd, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      exact mul_le_mul (min_le_left _ _) (by linarith [h1 x]) hpy.le hx.le
    · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      exact mul_le_mul (min_le_right _ _) (by linarith) (h1 x) (by linarith)
  let r' : X → ℝ := fun z => r z + if z = x then -(s * p₁ y) else if z = y then s * p₁ x else 0
  have ex : r' x = r x - s * p₁ y := by simp [r']; ring
  have ey : r' y = r y + s * p₁ x := by simp [r', hne.symm]
  have eo : ∀ z, z ≠ x → z ≠ y → r' z = r z := fun z h3 h4 => by simp [r', h3, h4]
  have hR : Rule r' := fun z => by
    by_cases h3 : z = x
    · subst h3; rw [ex]; exact ⟨by linarith, by linarith [(hr z).2, mul_nonneg hs.le hpy.le]⟩
    by_cases h4 : z = y
    · subst h4; rw [ey]; exact ⟨by linarith [(hr z).1, mul_nonneg hs.le (h1 x)], by linarith⟩
    rw [eo z h3 h4]; exact hr z
  have hsum : ∀ c : X → ℝ, ∑ z, c z * r' z = ∑ z, c z * r z + s * (c y * p₁ x - c x * p₁ y) := fun c => by
    have : ∀ z, c z * r' z = c z * r z + (if z = x then -(c x * (s * p₁ y)) else 0) + (if z = y then c y * (s * p₁ x) else 0) := fun z => by
      by_cases h3 : z = x
      · subst h3; rw [ex, ite_eq_left rfl, ite_eq_right hne]; ring
      by_cases h4 : z = y
      · subst h4; rw [ey, ite_eq_right h3, ite_eq_left rfl]; ring
      rw [eo z h3 h4, ite_eq_right h3, ite_eq_right h4]; ring
    rw [sum_congr rfl fun z _ => this z, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ x, sum_ite_eq' univ y, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
    ring
  have e1 : right₁ p₁ r' = right₁ p₁ r := by unfold right₁; rw [hsum]; ring
  have e2 : right₂ p₂ r' = right₂ p₂ r + s * (p₁ y * p₂ x - p₁ x * p₂ y) := by
    have : ∀ q : X → ℝ, right₂ p₂ q = ∑ z, p₂ z - ∑ z, p₂ z * q z := fun q => by
      unfold right₂; rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
    rw [this, this, hsum]; ring
  have hp := mul_pos hs (sub_pos.2 h)
  exact hb r' hR ⟨e1.ge, by linarith, Or.inr (by linarith)⟩

theorem bar_at_nil : Bar (![1, 0] : Fin 2 → ℝ) ![0, 1] 0 (fun _ => 1) ∧ Better (![1, 0] : Fin 2 → ℝ) ![0, 1] ![1, 0] fun _ => 1 := by
  refine ⟨fun x => ⟨fun _ => rfl, fun h => ?_⟩, ?_⟩
  · fin_cases x <;> norm_num at h
  · unfold Better right₁ right₂
    norm_num [Fin.sum_univ_two]

theorem yes_or_no : (∀ r' : Fin 3 → ℝ, (∀ x, r' x = 0 ∨ r' x = 1) → ¬ Better ![1 / 2, 2 / 5, 1 / 10] ![3 / 10, 1 / 10, 3 / 5] r' ![1, 0, 0]) ∧
    (1 / 2 : ℝ) * (1 / 10) < 2 / 5 * (3 / 10) := by
  refine ⟨fun r' h => ?_, by norm_num⟩
  unfold Better right₁ right₂
  simp only [Fin.sum_univ_three]
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;> rw [h0, h1, h2] <;> norm_num

theorem never_excluded {p : ℝ} (hp : p < 1) (n : ℕ) : ∃ α : ℝ, 0 < α ∧ α ≤ (1 - p) ^ n := ⟨_, pow_pos (sub_pos.2 hp) n, le_rfl⟩

theorem excluded_from {p α : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hα : 0 < α) : ∃ m : ℕ, ∀ n, m ≤ n → (1 - p) ^ n < α := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hα (show 1 - p < 1 by linarith)
  exact ⟨m, fun n hn => (pow_le_pow_of_le_one (by linarith) (by linarith) hn).trans_lt hm⟩

end Lex.TheBar
