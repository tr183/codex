import Mathlib

namespace Lex.ReviewGuarantee

def score (c : ℚ) (wrong checks : ℕ) (fee : ℚ) : ℚ := 20 - 2 * wrong - c * checks - fee

theorem short_U (c : ℚ) : score c 0 2 0 = 20 - 2 * c := by unfold score; push_cast; ring

theorem short_rest (c : ℚ) : score c 1 2 0 = 18 - 2 * c := by unfold score; push_cast; ring

def searchScore (c : ℚ) (K : ℕ) : ℚ := score c 0 (2 + K) 0

theorem search_mean (c : ℚ) :
    (∑ k ∈ Finset.range 8, searchScore c (k + 1)) / 8 = 20 - 13 * c / 2 := by
  simp [Finset.sum_range_succ, searchScore, score]; ring

theorem search_improves_iff (c : ℚ) : 18 - 2 * c < 20 - 13 * c / 2 ↔ c < 4 / 9 := by
  constructor <;> intro h <;> linarith

theorem search_worst (c : ℚ) (hc : 0 ≤ c) (K : ℕ) (hK : K ≤ 8) : 20 - 10 * c ≤ searchScore c K := by
  unfold searchScore score
  have : (K : ℚ) ≤ 8 := by exact_mod_cast hK
  push_cast; nlinarith

theorem at_two_fifths :
    score (2 / 5) 1 2 0 = 86 / 5 ∧ score (2 / 5) 0 2 0 = 96 / 5 ∧ 20 - 13 * (2 / 5 : ℚ) / 2 = 87 / 5 ∧
      searchScore (2 / 5) 8 = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [score, searchScore]

theorem aggregate_eq_iff (c : ℚ) :
    2 * (2 * c) + 8 * (13 * c / 2) = 56 * c ∧ 2 * (2 * c) + 8 * (2 + 2 * c) = 16 + 20 * c ∧
      (56 * c = 16 + 20 * c ↔ c = 4 / 9) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

def attain (c : ℚ) : ℚ := max (max (20 - 10 * c) (18 - 2 * c)) (max (17 - c) 15)

def survive (c : ℚ) : ℚ :=
  if c < 4 / 9 then 20 - 10 * c else if c ≤ 1 then 18 - 2 * c else if c < 2 then 17 - c else 15

def attainDisputed (c : ℚ) : ℚ := max (18 - 2 * c) (max (17 - c) 15)

theorem gap_iff (c : ℚ) : survive c < attain c ↔ 1 / 4 < c ∧ c < 4 / 9 := by
  simp only [survive, attain, max_def]
  split_ifs <;> constructor <;> intro h <;>
    first
    | (obtain ⟨h4, h5⟩ := h; linarith)
    | exact ⟨by linarith, by linarith⟩

theorem disputed_no_gap (c : ℚ) (hc : 1 / 4 ≤ c) : attain c = attainDisputed c := by
  unfold attain attainDisputed
  rw [max_assoc]; apply max_eq_right
  exact le_max_of_le_left (by linarith)

theorem jump : 20 - 10 * (4 / 9 : ℚ) = 140 / 9 ∧ survive (4 / 9) = 154 / 9 ∧ attain (2 / 5) = 86 / 5 ∧
    survive (2 / 5) = 16 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · unfold survive; norm_num
  · unfold attain; norm_num
  · unfold survive; norm_num

def ceiling (z e : ℚ) : ℚ := 3 * (z - 2 * e) / (8 - z / 2 - 3 * e)

theorem ceiling_pos_iff (z e : ℚ) (hz : z ≤ 1) (he : e ≤ 1) : 0 < ceiling z e ↔ 2 * e < z := by
  unfold ceiling
  have hd : 0 < 8 - z / 2 - 3 * e := by linarith
  rw [div_pos_iff_of_pos_right hd]
  constructor <;> intro h <;> linarith

theorem ceilings :
    ceiling (4 / 5) (1 / 20) = 42 / 149 ∧ ceiling (4 / 5) (1 / 10) = 18 / 73 ∧ ceiling (4 / 5) (1 / 5) = 6 / 35 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [ceiling]

theorem screen_draw : (14 : ℚ) - 2 * (1 / 5) = 68 / 5 ∧ (68 / 5 : ℚ) < 14 ∧ (68 / 5 : ℚ) < 15 := by
  norm_num

theorem reserve_least (S : ℚ) : 4 * (17 - (96 / 5 - S / 5)) = 4 / 5 * (S - 11) := by ring

theorem transfer_floor (S s : ℚ) (hS : 11 ≤ S) (hs : s ≤ S) :
    17 ≤ 96 / 5 - s / 5 + 4 / 5 * (S - 11) * (s - 9) / (4 * (S - 9)) := by
  have hne : S - 9 ≠ 0 := by intro h; linarith
  rw [← sub_nonneg]
  have key : 96 / 5 - s / 5 + 4 / 5 * (S - 11) * (s - 9) / (4 * (S - 9)) - 17 =
      2 * (S - s) / (5 * (S - 9)) := by
    field_simp; ring
  rw [key]; apply div_nonneg <;> linarith

theorem transfer_table :
    (96 / 5 - 5 / 5 + 8 / 5 * (5 - 9) / (4 * 4) : ℚ) = 89 / 5 ∧
      (96 / 5 - 9 / 5 + 8 / 5 * (9 - 9) / (4 * 4) : ℚ) = 87 / 5 ∧
      (96 / 5 - 13 / 5 + 8 / 5 * (13 - 9) / (4 * 4) : ℚ) = 17 ∧ 4 / 5 * ((13 : ℚ) - 11) = 8 / 5 ∧
      4 / 5 * ((16 : ℚ) - 11) = 4 := by
  norm_num

theorem strictMono_gap (a : ℕ → ℕ) (ha : StrictMono a) : ∀ k i, a i + k ≤ a (i + k)
  | 0, i => by simp
  | k + 1, i => by
    have h1 := strictMono_gap a ha k i
    have h2 : a (i + k) < a (i + (k + 1)) := ha (by omega)
    omega

theorem pair_bound (m N : ℕ) (a : ℕ → ℕ) (ha : StrictMono a) (htop : a (m - 1) ≤ N) (i : ℕ) (hi : i < m) :
    a i + a (m - 1 - i) ≤ 2 * N + 1 - m := by
  have h1 := strictMono_gap a ha (m - 1 - i) i
  have h2 := strictMono_gap a ha i (m - 1 - i)
  have e1 : i + (m - 1 - i) = m - 1 := by omega
  have e2 : m - 1 - i + i = m - 1 := by omega
  rw [e1] at h1; rw [e2] at h2
  omega

theorem pair_bound_eight : 2 * 8 + 1 - 4 = 13 ∧ 2 * 8 + 1 - 2 = 15 ∧ 2 * 8 + 1 - 8 = 9 := by norm_num

theorem restricted_mixture :
    ((12 / 5 + 14 / 5) / 2 : ℚ) = 13 / 5 ∧ ((19 / 5 + 6 / 5) / 2 : ℚ) = 5 / 2 ∧ (5 / 2 : ℚ) < 13 / 5 := by
  norm_num

theorem split_cancels (p1 p2 p3 : ℚ) (h1 : p1 + 2 * p2 + 3 * p3 = 6 / 5) (h2 : p2 + 3 * p3 = 12 / 25) :
    (p2 + p3) - 2 / 3 * p2 + 2 / 3 * (p1 + p2) * (1 / 8) = 11 / 50 ∧ 2 / 3 * (p1 + p2) = 12 / 25 ∧
      p1 + p2 = 18 / 25 := by
  refine ⟨by linarith, by linarith, by linarith⟩

end Lex.ReviewGuarantee
