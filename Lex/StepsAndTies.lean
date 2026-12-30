import Lex.LambdaRatios

namespace Lex.StepsAndTies

theorem step_passes_iff {lam y : ℝ} (hl : 1 / 2 < lam) (hy : 0 < y) :
    LambdaRatios.Passes lam (((1 + y) / 2) ^ 2 / 2 - 1 / 8) (((1 + y) / 2 - 1 / 2) ^ 2) ↔ y < 2 / (2 * lam - 1) := by
  rw [LambdaRatios.monopsony_passes_iff hl (by linarith), lt_div_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem some_step_passes_iff {lam u : ℝ} (hl : 1 / 2 < lam) (hu : 0 < u) :
    (∃ n : ℕ, 0 < n ∧ n * u ≤ 1 ∧ LambdaRatios.Passes lam (((1 + n * u) / 2) ^ 2 / 2 - 1 / 8) (((1 + n * u) / 2 - 1 / 2) ^ 2)) ↔ u ≤ 1 ∧ u < 2 / (2 * lam - 1) := by
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : u ≤ n * u := by nlinarith
    exact ⟨this.trans h1, this.trans_lt ((step_passes_iff hl (by linarith)).1 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨1, one_pos, by simpa using h1, by simpa using (step_passes_iff hl hu).2 h2⟩

example : (∃ n : ℕ, 0 < n ∧ n * (1 / 4 : ℝ) ≤ 1 ∧ LambdaRatios.Passes 4 (((1 + n * (1 / 4)) / 2) ^ 2 / 2 - 1 / 8) (((1 + n * (1 / 4)) / 2 - 1 / 2) ^ 2)) ∧
    ¬ ∃ n : ℕ, 0 < n ∧ n * (1 / 3 : ℝ) ≤ 1 ∧ LambdaRatios.Passes 4 (((1 + n * (1 / 3)) / 2) ^ 2 / 2 - 1 / 8) (((1 + n * (1 / 3)) / 2 - 1 / 2) ^ 2) := by
  rw [some_step_passes_iff (by norm_num) (by norm_num), some_step_passes_iff (by norm_num) (by norm_num)]
  norm_num

noncomputable def atWork (w q p : ℝ) : ℝ := (if p < w then 1 else 0) + if p < w - q then 1 else 0

noncomputable def minimum (X w q p : ℝ) : ℝ := (X + p * atWork w q p) / 3

theorem minimum_both {X w q p : ℝ} (hq : 0 ≤ q) (h : p < w - q) : minimum X w q p = (X + 2 * p) / 3 := by
  unfold minimum atWork; rw [ite_eq_left (by linarith : p < w), ite_eq_left h]; ring

theorem minimum_one {X w q p : ℝ} (h : p < w) (h' : w - q ≤ p) : minimum X w q p = (X + p) / 3 := by
  unfold minimum atWork; rw [ite_eq_left h, ite_eq_right (not_lt.2 h')]; ring

theorem not_attained {X w q p : ℝ} (hq : 0 ≤ q) (h : p < w - q) : ∃ p', p' < w - q ∧ minimum X w q p < minimum X w q p' := by
  obtain ⟨p', h1, h2⟩ := exists_between h
  exact ⟨p', h2, by rw [minimum_both hq h, minimum_both hq h2]; linarith⟩

theorem both_at_work_iff {X w q : ℝ} (hq : 0 < q) : (∃ p, p < w - q ∧ ∀ p', w - q ≤ p' → p' < w → minimum X w q p' < minimum X w q p) ↔ 2 * q < w := by
  constructor
  · rintro ⟨p, hp, h⟩
    by_contra hn
    have h1 : max (w - q) ((w + 2 * p) / 2) < w := max_lt (by linarith) (by linarith)
    have h2 := h _ (le_max_left _ _) h1
    rw [minimum_one h1 (le_max_left _ _), minimum_both hq.le hp] at h2
    have := le_max_right (w - q) ((w + 2 * p) / 2)
    linarith
  · intro h
    obtain ⟨p, h1, h2⟩ := exists_between (by linarith : w / 2 < w - q)
    exact ⟨p, h2, fun p' h3 h4 => by rw [minimum_one h4 h3, minimum_both hq.le h2]; linarith⟩

theorem tie_at_twice {X q : ℝ} (hq : 0 < q) : (∀ p, p < 2 * q - q → ∃ p', 2 * q - q ≤ p' ∧ p' < 2 * q ∧ minimum X (2 * q) q p < minimum X (2 * q) q p') ∧
    ∀ p', 2 * q - q ≤ p' → p' < 2 * q → ∃ p, p < 2 * q - q ∧ minimum X (2 * q) q p' < minimum X (2 * q) q p := by
  constructor
  · intro p hp
    obtain ⟨p', h1, h2⟩ := exists_between (max_lt (by linarith : 2 * q - q < 2 * q) (by linarith : 2 * p < 2 * q))
    have h3 := (le_max_left _ _).trans h1.le; have h4 := (le_max_right (2 * q - q) (2 * p)).trans_lt h1
    exact ⟨p', h3, h2, by rw [minimum_both hq.le hp, minimum_one h2 h3]; linarith⟩
  · intro p' h1 h2
    obtain ⟨p, h3, h4⟩ := exists_between (by linarith : p' / 2 < 2 * q - q)
    exact ⟨p, h4, by rw [minimum_one h2 h1, minimum_both hq.le h4]; linarith⟩

example : minimum 0 3 1 (19 / 10) = 38 / 30 ∧ minimum 0 3 1 2 = 2 / 3 ∧ (∃ p, p < (3 : ℝ) - 1 ∧ ∀ p', (3 : ℝ) - 1 ≤ p' → p' < 3 → minimum 0 3 1 p' < minimum 0 3 1 p) :=
  ⟨by norm_num [minimum, atWork], by norm_num [minimum, atWork], (both_at_work_iff one_pos).2 (by norm_num)⟩

end Lex.StepsAndTies
