import Mathlib

namespace Lex.ReviewChain

def stage (r s e : ℚ) : ℚ := s + (1 - r - s) * e

def chain : List (ℚ × ℚ) → ℚ → ℚ
  | [], e => e
  | (r, s) :: L, e => chain L (stage r s e)

def slopes : List (ℚ × ℚ) → ℚ
  | [] => 1
  | (r, s) :: L => (1 - r - s) * slopes L

theorem stage_sub (r s a b : ℚ) : stage r s a - stage r s b = (1 - r - s) * (a - b) := by
  unfold stage; ring

theorem chain_sub (L : List (ℚ × ℚ)) (a b : ℚ) : chain L a - chain L b = slopes L * (a - b) := by
  induction L generalizing a b with
  | nil => simp [chain, slopes]
  | cons p L ih =>
    obtain ⟨r, s⟩ := p
    simp only [chain, slopes]
    rw [ih, stage_sub]; ring

theorem chain_affine (L : List (ℚ × ℚ)) (e : ℚ) : chain L e = chain L 0 + slopes L * e := by
  have := chain_sub L e 0; linarith

structure Level where
  r : ℚ
  s : ℚ
  k : ℚ

def total (stake : ℚ) : List Level → ℚ → ℚ
  | [], e => stake * e
  | l :: L, e => l.k * e + total stake L (stage l.r l.s e)

def weight (stake : ℚ) : List Level → ℚ
  | [] => stake
  | l :: L => l.k + (1 - l.r - l.s) * weight stake L

theorem total_sub (stake : ℚ) (L : List Level) (a b : ℚ) :
    total stake L a - total stake L b = weight stake L * (a - b) := by
  induction L generalizing a b with
  | nil => simp [total, weight]; ring
  | cons l L ih =>
    simp only [total, weight]
    have h := ih (stage l.r l.s a) (stage l.r l.s b)
    rw [stage_sub] at h
    linear_combination h

theorem weight_noCost (stake : ℚ) (L : List Level) (h : ∀ l ∈ L, l.k = 0) :
    weight stake L = stake * slopes (L.map fun l => (l.r, l.s)) := by
  induction L with
  | nil => simp [weight, slopes]
  | cons l L ih =>
    simp only [weight, List.map, slopes]
    rw [h l (by simp), ih (fun l' hl' => h l' (by simp [hl']))]; ring

theorem gain_neg_of_overcorrect (r s a b : ℚ) (hrs : 1 < r + s) (hab : b < a) :
    chain [(r, s)] a - chain [(r, s)] b < 0 := by
  rw [chain_sub]; simp only [slopes]
  have h1 : 1 - r - s < 0 := by linarith
  have h2 : 0 < a - b := by linarith
  nlinarith

theorem counsel_none : chain [] (2 / 5) - chain [] (3 / 10) = 1 / 10 := by norm_num [chain]

theorem counsel_good :
    chain [(3 / 4, 0)] (2 / 5) = 1 / 10 ∧ chain [(3 / 4, 0)] (3 / 10) = 3 / 40 ∧
      chain [(3 / 4, 0)] (2 / 5) - chain [(3 / 4, 0)] (3 / 10) = 1 / 40 := by
  norm_num [chain, stage]

theorem counsel_over :
    chain [(9 / 10, 1 / 5)] (2 / 5) = 4 / 25 ∧ chain [(9 / 10, 1 / 5)] (3 / 10) = 17 / 100 ∧
      chain [(9 / 10, 1 / 5)] (2 / 5) - chain [(9 / 10, 1 / 5)] (3 / 10) = -1 / 100 := by
  norm_num [chain, stage]

theorem counsel_laterCost :
    total 1 [⟨3 / 4, 0, 1 / 4⟩] (2 / 5) - total 1 [⟨3 / 4, 0, 1 / 4⟩] (3 / 10) = 1 / 20 := by
  norm_num [total, stage]

def Feasible (x : ℚ) : Prop :=
  ∃ c o : ℚ, 0 ≤ c ∧ c ≤ 90 ∧ 0 ≤ 207 - c ∧ 207 - c ≤ 140 ∧ 0 ≤ o ∧ o ≤ 270 ∧ 0 ≤ 210 - o ∧ 210 - o ≤ 780 ∧
    x = c - o

theorem split_range (x : ℚ) : Feasible x ↔ -143 ≤ x ∧ x ≤ 90 := by
  constructor
  · rintro ⟨c, o, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    refine ⟨max 67 x, max 67 x - x, ?_⟩
    rcases le_total x 67 with h | h
    · rw [max_eq_left h]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [max_eq_right h]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem split_range_int (x : ℤ) :
    (∃ c o : ℤ, 0 ≤ c ∧ c ≤ 90 ∧ 0 ≤ 207 - c ∧ 207 - c ≤ 140 ∧ 0 ≤ o ∧ o ≤ 270 ∧ 0 ≤ 210 - o ∧ 210 - o ≤ 780 ∧
      x = c - o) ↔ -143 ≤ x ∧ x ≤ 90 := by
  constructor
  · rintro ⟨c, o, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    constructor <;> omega
  · rintro ⟨hl, hu⟩
    refine ⟨max 67 x, max 67 x - x, ?_⟩
    omega

def prog (x : ℚ) : Fin 6 → ℚ × ℚ
  | 0 => (320, -32)
  | 1 => (230, 9)
  | 2 => (224, 0)
  | 3 => (233, 41)
  | 4 => (230 - x, 18)
  | 5 => (233 + x, 32)

def crit (p : ℚ × ℚ) : ℚ × ℚ := (25 / 2 * p.1, 25 / 2 * p.1 + 5 * p.2)

def Beats (x : ℚ) (i j : Fin 6) : Prop :=
  (crit (prog x i)).1 ≤ (crit (prog x j)).1 ∧ (crit (prog x i)).2 ≤ (crit (prog x j)).2 ∧
    ((crit (prog x i)).1 < (crit (prog x j)).1 ∨ (crit (prog x i)).2 < (crit (prog x j)).2)

theorem regime_agree : ∀ j : Fin 6, j ≠ 5 → Beats (-32) 5 j := by
  intro j hj; fin_cases j <;> simp_all [Beats, prog, crit] <;> norm_num

theorem regime_one : ∀ j : Fin 6, j ≠ 2 → Beats 0 2 j := by
  intro j hj; fin_cases j <;> simp_all [Beats, prog, crit] <;> norm_num

theorem regime_split : ∀ j : Fin 6, j ≠ 4 → Beats 32 4 j := by
  intro j hj; fin_cases j <;> simp_all [Beats, prog, crit] <;> norm_num

end Lex.ReviewChain
