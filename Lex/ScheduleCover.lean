import Lex.X29Cycle

namespace Lex.ScheduleCover

open X29Cycle

theorem one_amount {r ρ : ℝ} (hr : 1 / 3 < r) (h1 : r ≤ ρ) (h2 : ρ ≤ 4 * r - 1) : 1 / r ∈ Pset ρ := by
  have hr0 : 0 < r := by linarith
  rw [mem_Pset_high (by linarith)]
  refine ⟨one_div_le_one_div_of_le hr0 h1, ?_⟩
  rw [div_le_div_iff₀ hr0 (by linarith)]
  linarith

theorem schedule_enough {a b : ℝ} (ha : 1 / 3 < a) {n : ℕ} (hn : 0 < n) (hb : 3 * b - 1 ≤ 4 ^ n * (3 * a - 1)) :
    ∃ xs : Fin n → ℝ, ∀ ρ ∈ Set.Icc a b, ∃ i, xs i ∈ Pset ρ := by
  have h0 : 0 < 3 * a - 1 := by linarith
  refine ⟨fun i => 1 / ((4 ^ (i : ℕ) * (3 * a - 1) + 1) / 3), fun ρ hρ => ?_⟩

  have key : ∀ m : ℕ, 0 < m → 3 * ρ - 1 ≤ 4 ^ m * (3 * a - 1) →
      ∃ i < m, 4 ^ i * (3 * a - 1) ≤ 3 * ρ - 1 ∧ 3 * ρ - 1 ≤ 4 * (4 ^ i * (3 * a - 1)) := by
    intro m
    induction m with
    | zero => intro h; exact absurd h (lt_irrefl _)
    | succ m ih =>
      intro _ hm
      rcases le_or_gt (4 ^ m * (3 * a - 1)) (3 * ρ - 1) with h | h
      · exact ⟨m, m.lt_succ_self, h, by rw [pow_succ] at hm; linarith⟩
      · rcases m.eq_zero_or_pos with rfl | hm0
        · simp only [pow_zero, one_mul] at h
          linarith [hρ.1]
        · obtain ⟨i, hi, h1, h2⟩ := ih hm0 h.le
          exact ⟨i, hi.trans m.lt_succ_self, h1, h2⟩
  obtain ⟨i, hi, h1, h2⟩ := key n hn (by linarith [hρ.2])
  have hpos : 0 < 4 ^ i * (3 * a - 1) := mul_pos (pow_pos (by norm_num) i) h0
  exact ⟨⟨i, hi⟩, one_amount (by linarith) (by linarith) (by linarith)⟩

theorem schedule_iff {a b : ℝ} (ha : 1 / 3 < a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    (∃ xs : Fin n → ℝ, ∀ ρ ∈ Set.Icc a b, ∃ i, xs i ∈ Pset ρ) ↔ 3 * b - 1 ≤ 4 ^ n * (3 * a - 1) :=
  ⟨fun ⟨xs, h⟩ => schedule_bound ha hab xs h, schedule_enough ha hn⟩

example : (¬ ∃ xs : Fin 1 → ℝ, ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ) ∧
    ∃ xs : Fin 2 → ℝ, ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ := by
  rw [schedule_iff (by norm_num) (by norm_num) (by norm_num), schedule_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Lex.ScheduleCover
