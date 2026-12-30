import Lex.X29Cycle

namespace Lex.X29Cycle

theorem mem_of_window {r ρ : ℝ} (hr : 1 / 3 < r) (h1 : r ≤ ρ) (h2 : ρ ≤ 4 * r - 1) : 1 / r ∈ Pset ρ := by
  have hr0 : 0 < r := by linarith
  refine (mem_Pset_high (hr.le.trans h1)).2 ⟨one_div_le_one_div_of_le hr0 h1, ?_⟩
  rw [div_le_div_iff₀ hr0 (by linarith)]; linarith

noncomputable def start (a : ℝ) (k : ℕ) : ℝ := 1 / 3 + 4 ^ k * (a - 1 / 3)

theorem schedule_serves {a : ℝ} (ha : 1 / 3 < a) : ∀ n : ℕ, ∀ ρ, a ≤ ρ → 3 * ρ - 1 ≤ 4 ^ (n + 1) * (3 * a - 1) →
    ∃ k ≤ n, 1 / start a k ∈ Pset ρ := by
  have hs : ∀ k, 1 / 3 < start a k := fun k => by
    unfold start
    have : 0 < (4 : ℝ) ^ k * (a - 1 / 3) := mul_pos (by positivity) (by linarith)
    linarith
  intro n
  induction n with
  | zero =>
    intro ρ h1 h2
    refine ⟨0, le_rfl, mem_of_window (hs 0) ?_ ?_⟩ <;> · unfold start; norm_num at h2 ⊢; linarith
  | succ n ih =>
    intro ρ h1 h2
    rcases le_total (3 * ρ - 1) (4 ^ (n + 1) * (3 * a - 1)) with h | h
    · obtain ⟨k, hk, hm⟩ := ih ρ h1 h
      exact ⟨k, hk.trans (Nat.le_succ n), hm⟩
    · refine ⟨n + 1, le_rfl, mem_of_window (hs _) ?_ ?_⟩
      · unfold start; linarith
      · unfold start; rw [pow_succ] at h2; linarith

theorem reading_iff {a b e : ℝ} (ha : 1 / 3 < a) (hab : a ≤ b) (he : 0 ≤ e) :
    (∀ y, ∃ x, ∀ ρ, a ≤ ρ → ρ ≤ b → y - e ≤ ρ → ρ ≤ y + e → x ∈ Pset ρ) ↔ min (b - a) (2 * e) ≤ 3 * a - 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h (a + e)
    have hs : a ≤ min b (a + 2 * e) := le_min hab (by linarith)
    have h1 := hx a le_rfl hab (by linarith) (by linarith)
    have h2 := hx (min b (a + 2 * e)) hs (min_le_left _ _) (by linarith) (by linarith [min_le_right b (a + 2 * e)])
    have h3 := (reach_iff ha.le hs).1 ⟨x, h1, h2⟩
    rcases min_cases b (a + 2 * e) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] at h3
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · intro h y
    refine ⟨1 / max a (y - e), fun ρ h1 h2 h3 h4 => mem_of_window (lt_max_of_lt_left ha) (max_le h1 h3) ?_⟩
    have hm : a ≤ max a (y - e) := le_max_left _ _
    have hm' : y - e ≤ max a (y - e) := le_max_right _ _
    rcases min_le_iff.1 h with h5 | h5 <;> linarith

theorem least_schedule {a b : ℝ} (ha : 1 / 3 < a) (hab : a ≤ b) (n : ℕ) :
    (∃ xs : Fin (n + 1) → ℝ, ∀ ρ ∈ Set.Icc a b, ∃ i, xs i ∈ Pset ρ) ↔ 3 * b - 1 ≤ 4 ^ (n + 1) * (3 * a - 1) := by
  constructor
  · rintro ⟨xs, h⟩
    exact schedule_bound ha hab xs h
  · intro h
    refine ⟨fun i => 1 / start a i, fun ρ hρ => ?_⟩
    obtain ⟨k, hk, hm⟩ := schedule_serves ha n ρ hρ.1 (by linarith [hρ.2])
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hm⟩

example : (∃ xs : Fin (1 + 1) → ℝ, ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ) ∧
    ¬ (∃ xs : Fin (0 + 1) → ℝ, ∀ ρ ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), ∃ i, xs i ∈ Pset ρ) ∧
    1 / start (2 / 5) 0 = 5 / 2 ∧ 1 / start (2 / 5) 1 = 5 / 3 := by
  rw [least_schedule (by norm_num) (by norm_num), least_schedule (by norm_num) (by norm_num)]
  norm_num [start]

example {e : ℝ} (he : 0 ≤ e) : (∀ y, ∃ x, ∀ ρ, (2 : ℝ) / 5 ≤ ρ → ρ ≤ 4 / 5 → y - e ≤ ρ → ρ ≤ y + e → x ∈ Pset ρ) ↔ e ≤ 1 / 10 := by
  rw [reading_iff (by norm_num) (by norm_num) he, min_le_iff]
  constructor
  · rintro (h | h) <;> [norm_num at h; linarith]
  · intro h; right; linarith

end Lex.X29Cycle
