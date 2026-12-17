import Mathlib

namespace Lex
namespace ResidenceCopies

theorem gain_eq (s N n k : ℝ) (hN : 0 < N) (hk : 0 ≤ k) :
    s * (n + k) / (N + k) - s * n / N = s * k * (N - n) / (N * (N + k)) := by
  have h1 : N + k ≠ 0 := by positivity
  field_simp
  ring

theorem gain_lt_bound {s N n k : ℝ} (hs : 0 < s) (hN : 0 < N) (hn : n < N) (hk : 0 ≤ k) :
    s * k * (N - n) / (N * (N + k)) < s * (1 - n / N) := by
  have hNk : 0 < N + k := by linarith
  have e : s * k * (N - n) / (N * (N + k)) = s * (1 - n / N) * (k / (N + k)) := by
    field_simp
  rw [e]
  have hpos : 0 < s * (1 - n / N) := by
    have : n / N < 1 := (div_lt_one hN).2 hn
    nlinarith
  have hlt : k / (N + k) < 1 := (div_lt_one hNk).2 (by linarith)
  nlinarith

theorem gain_eq_zero_iff {s N n k : ℝ} (hs : 0 < s) (hN : 0 < N) (hk : 0 < k) :
    s * k * (N - n) / (N * (N + k)) = 0 ↔ n = N := by
  have hNk : 0 < N * (N + k) := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · linarith
      · linarith
    · linarith
  · intro h; left; rw [h, sub_self, mul_zero]

theorem carries_iff (M k : ℕ) : (2 / 5 : ℝ) < (k : ℝ) / (1 + M) ↔ 2 * (1 + M) < 5 * k := by
  have h : (0 : ℝ) < 1 + M := by positivity
  rw [lt_div_iff₀ h]
  constructor
  · intro hk; exact_mod_cast (by linarith : (2 : ℝ) * (1 + M) < 5 * k)
  · intro hk
    have : (2 : ℝ) * (1 + M) < 5 * k := by exact_mod_cast hk
    linarith

def CarriesBoth (M : ℕ) : Prop :=
  ∃ k₁ ∈ Finset.range (M + 1), ∃ k₂ ∈ Finset.range (M + 1), k₁ + k₂ ≤ M ∧ 2 * (1 + M) < 5 * k₁ ∧ 2 * (1 + M) < 5 * k₂

instance (M : ℕ) : Decidable (CarriesBoth M) := by unfold CarriesBoth; infer_instance

theorem exact_count_not_monotone : ¬ CarriesBoth 5 ∧ CarriesBoth 6 ∧ ¬ CarriesBoth 7 ∧ CarriesBoth 8 := by
  decide

theorem disjoint_needs {a b : ℝ} (ha : 3 / 5 ≤ a) (hb : 3 / 5 ≤ b) : 6 / 5 ≤ a + b := by linarith

theorem nested_suffices {x y : ℝ} (hy : 0 ≤ y) (hin : 3 / 5 ≤ x) (_hout : 3 / 5 ≤ x + y) : 3 / 5 ≤ x + y ∧
    ((3 / 5 : ℝ) ≤ 3 / 5 ∧ (3 / 5 : ℝ) ≤ 3 / 5 + 0) := by
  constructor <;> [linarith; norm_num]

theorem triangle_needs {a b c : ℝ} (hab : 7 / 10 ≤ a + b) (hbc : 7 / 10 ≤ b + c) (hca : 7 / 10 ≤ c + a) :
    21 / 20 ≤ a + b + c := by linarith

theorem triangle_attained :
    (7 / 10 : ℝ) ≤ 7 / 20 + 7 / 20 ∧ (7 / 20 + 7 / 20 + 7 / 20 : ℝ) = 21 / 20 := by norm_num

theorem triangle_pairs {a b c : ℝ} (_ha : 0 ≤ a) (hc : 0 ≤ c) (hab : 7 / 10 ≤ a + b) (_hbc : 7 / 10 ≤ b + c) :
    7 / 10 ≤ a + b + c ∧ ((7 / 10 : ℝ) ≤ 0 + 7 / 10 ∧ (7 / 10 : ℝ) ≤ 7 / 10 + 0 ∧ (0 + 7 / 10 + 0 : ℝ) < 1) := by
  constructor <;> [linarith; norm_num]

end ResidenceCopies
end Lex
