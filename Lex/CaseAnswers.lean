import Mathlib

namespace Lex.CaseAnswers.ReviewWorst

open Finset

theorem not_dominated_of_weighted_min {ι κ : Type*} [Fintype ι] (v : κ → ι → ℚ) (w : ι → ℚ)
    (hw : ∀ i, 0 < w i) (x : κ) (hx : ∀ t, ∑ i, w i * v x i ≤ ∑ i, w i * v t i)
    (S : Finset κ) (p : κ → ℚ) (hp : ∀ t ∈ S, 0 ≤ p t) (hp1 : ∑ t ∈ S, p t = 1) :
    ¬ ((∀ i, ∑ t ∈ S, p t * v t i ≤ v x i) ∧ ∃ i, ∑ t ∈ S, p t * v t i < v x i) := by
  rintro ⟨hle, j, hj⟩
  have h1 : ∑ i, w i * (∑ t ∈ S, p t * v t i) < ∑ i, w i * v x i := by
    apply Finset.sum_lt_sum
    · intro i _; exact mul_le_mul_of_nonneg_left (hle i) (hw i).le
    · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj (hw j)⟩
  have h2 : ∑ i, w i * (∑ t ∈ S, p t * v t i) = ∑ t ∈ S, p t * ∑ i, w i * v t i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ t ∈ S, p t * ∑ i, w i * v x i ≤ ∑ t ∈ S, p t * ∑ i, w i * v t i :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hx t) (hp t ht)
  rw [← Finset.sum_mul, hp1, one_mul] at h3
  linarith

theorem not_dominated_of_unique_coord {ι κ : Type*} (v : κ → ι → ℚ) (x : κ) (j : ι)
    (hx : ∀ t, t ≠ x → v x j < v t j)
    (S : Finset κ) (p : κ → ℚ) (hp : ∀ t ∈ S, 0 ≤ p t) (hp1 : ∑ t ∈ S, p t = 1) :
    ¬ ((∀ i, ∑ t ∈ S, p t * v t i ≤ v x i) ∧ ∃ i, ∑ t ∈ S, p t * v t i < v x i) := by
  rintro ⟨hle, i, hi⟩

  have hsum : ∑ t ∈ S, p t * (v t j - v x j) ≤ 0 := by
    have : ∑ t ∈ S, p t * (v t j - v x j) = ∑ t ∈ S, p t * v t j - ∑ t ∈ S, p t * v x j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, ← Finset.sum_mul, hp1, one_mul]; linarith [hle j]
  have hnn : ∀ t ∈ S, 0 ≤ p t * (v t j - v x j) := by
    intro t ht
    by_cases h : t = x
    · subst h; simp
    · exact mul_nonneg (hp t ht) (by linarith [hx t h])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (Finset.sum_nonneg hnn))
  have hpt : ∀ t ∈ S, p t * v t i = p t * v x i := by
    intro t ht
    by_cases h : t = x
    · rw [h]
    · have := hzero t ht
      have hne : v t j - v x j ≠ 0 := by linarith [hx t h]
      have : p t = 0 := by
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · exact absurd h0 hne
      simp [this]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hp1, one_mul] at hi
  exact lt_irrefl _ hi

theorem A_sums (c : ℚ) :
    (2 * c + 2 * c) + ∑ j ∈ Finset.range 8, ((j : ℚ) + 3) * c = 56 * c ∧
      ∑ j ∈ Finset.range 8, ((j : ℚ) + 3) * c = 52 * c := by
  constructor <;> simp [Finset.sum_range_succ] <;> ring

theorem B_sums (c : ℚ) : (2 * c + c) + 8 * (4 + c) = 32 + 11 * c ∧ 8 * (4 + c) = 32 + 8 * c := by
  constructor <;> ring

def vw (k : ℕ) (c : ℚ) : ℚ :=
  (∑ j ∈ Finset.range k, ((j : ℚ) + 3) * c) + (7 - k) * (5 + k * c) + (1 + k * c)

theorem vw_seven (c : ℚ) : vw 7 c = 1 + 49 * c := by
  simp [vw, Finset.sum_range_succ]; ring

theorem vw_sub (k : ℕ) (hk : k ≤ 7) (c : ℚ) :
    vw k c - vw 7 c = (7 - k) * (5 - (14 - k) * c / 2) := by
  interval_cases k <;> simp [vw, Finset.sum_range_succ] <;> ring

theorem vw_shorter_gt (k : ℕ) (hk : k < 7) (c : ℚ) (hc0 : 0 ≤ c) (hc : c ≤ 4 / 9) : vw 7 c < vw k c := by
  have h := vw_sub k hk.le c
  have hk' : (k : ℚ) < 7 := by exact_mod_cast hk
  have hk0 : (0 : ℚ) ≤ k := by positivity
  have : 0 < (7 - (k : ℚ)) * (5 - (14 - k) * c / 2) := by
    apply mul_pos (by linarith)
    nlinarith
  linarith

theorem c7_lt_A_iff (c : ℚ) : 1 + 49 * c < 52 * c ↔ 1 / 3 < c := by
  constructor <;> intro h <;> linarith

theorem c7_lt_B_iff (c : ℚ) : 1 + 49 * c < 32 + 8 * c ↔ c < 31 / 41 := by
  constructor <;> intro h <;> linarith

theorem ck_beaten (k : ℕ) (c : ℚ) (hc : 3 * c ≤ 1) : ((k : ℚ) + 3) * c ≤ 1 + k * c := by
  nlinarith

theorem worst_order (c : ℚ) (h1 : 1 / 4 < c) (h2 : c < 4 / 9) :
    2 + 2 * c < 10 * c ∧ 10 * c < 4 + c ∧ 4 + c < 5 + 7 * c := by
  refine ⟨by linarith, by linarith, by linarith⟩

def best (c : ℚ) : ℚ := 18 - 2 * c

def bestLeft (c : ℚ) : ℚ := 20 - 10 * c

def worst (c : ℚ) : ℚ := if c ≤ 1 / 3 then 16 - c else 15 - 7 * c

theorem at_two_fifths : best (2 / 5) = 86 / 5 ∧ bestLeft (2 / 5) = 16 ∧ worst (2 / 5) = 61 / 5 := by
  refine ⟨by norm_num [best], by norm_num [bestLeft], by norm_num [worst]⟩

theorem jump : worst (1 / 3) = 47 / 3 ∧ 15 - 7 * (1 / 3 : ℚ) = 38 / 3 := by
  refine ⟨by norm_num [worst], by norm_num⟩

theorem ordered (c : ℚ) (h1 : 1 / 4 < c) (h2 : c < 4 / 9) : worst c < bestLeft c ∧ bestLeft c < best c := by
  unfold worst bestLeft best
  split_ifs <;> constructor <;> linarith

theorem worst_below_unchecked (c : ℚ) (h : 1 / 3 < c) : worst c < 14 := by
  unfold worst; split_ifs <;> linarith

end Lex.CaseAnswers.ReviewWorst

namespace Lex.CaseAnswers

def rulesW (ρ : ℚ) (_bad : Bool) : ℚ := -ρ

def discW (m : ℚ) (bad : Bool) : ℚ := if bad then -m else 0

theorem disc_dominates (ρ m : ℚ) (hm : m ≤ ρ) (hρ : 0 < ρ) :
    (∀ b, rulesW ρ b ≤ discW m b) ∧ rulesW ρ false < discW m false := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> simp [rulesW, discW] <;> linarith
  · simp [rulesW, discW]; linarith

theorem rules_dominate (ρ m : ℚ) (hρ : ρ ≤ 0) (hm : 0 < m) :
    (∀ b, discW m b ≤ rulesW ρ b) ∧ discW m true < rulesW ρ true := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> simp [rulesW, discW] <;> linarith
  · simp [rulesW, discW]; linarith

theorem admin_cost_example :
    (∀ b, rulesW 1 b ≤ discW 1 b) ∧ rulesW 1 false < discW 1 false :=
  disc_dominates 1 1 le_rfl one_pos

theorem band_example :
    (1 : ℚ) * (1 / 3) < 1 / 2 ∧ (1 / 2 : ℚ) < 1 ∧ discW 1 true < rulesW (1 / 2) true ∧
      -(1 / 2 : ℚ) < (1 / 3) * discW 1 true + (2 / 3) * discW 1 false := by
  norm_num [discW, rulesW]

def cost (S q f l : ℚ) (me other : Bool) : ℚ :=
  match me, other with
  | false, false => q * S
  | true, false => f
  | false, true => S
  | true, true => (f + l) / 2

theorem silence_equilibrium (S q l : ℚ) : ∀ a, cost S q (q * S) l false false ≤ cost S q (q * S) l a false := by
  intro a; cases a <;> simp [cost]

theorem report_equilibrium (S q f l : ℚ) (h : (f + l) / 2 ≤ S) : ∀ a, cost S q f l true true ≤ cost S q f l a true := by
  intro a; cases a <;> simp [cost, h]

theorem two_equilibria :
    (∀ a, cost 10 (1 / 2) 5 9 false false ≤ cost 10 (1 / 2) 5 9 a false) ∧
      (∀ a, cost 10 (1 / 2) 5 9 true true ≤ cost 10 (1 / 2) 5 9 a true) ∧
      cost 10 (1 / 2) 5 9 false false < cost 10 (1 / 2) 5 9 true true := by
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · cases a <;> norm_num [cost]
  · cases a <;> norm_num [cost]
  · norm_num [cost]

theorem report_strict (S q f l : ℚ) (hf : f < q * S) (hj : (f + l) / 2 < S) :
    ∀ o, cost S q f l true o < cost S q f l false o := by
  intro o; cases o <;> simp [cost] <;> linarith

theorem no_largest_below (B : ℚ) : ¬ ∃ f, f < B ∧ ∀ g, g < B → g ≤ f := by
  rintro ⟨f, hf, h⟩
  have := h ((f + B) / 2) (by linarith)
  linarith

theorem routes :
    (10000 : ℚ) * (60 / 100) = 6000 ∧ (10000 : ℚ) * (40 / 100) = 4000 ∧ (6000 : ℚ) + 4000 = 10000 := by
  norm_num

def carrierCost (care : Bool) (K : ℚ) : ℚ := if care then 100 else (1 / 2) * K

theorem no_overdeterrence : carrierCost false 3 < carrierCost true 3 ∧ carrierCost false 6 < carrierCost true 6 := by
  norm_num [carrierCost]

theorem risk_moves :
    (1 / 2 : ℚ) * 0 + (1 / 2) * (-4) = -2 ∧ (1 / 2 : ℚ) * 2 + (1 / 2) * (2 - 4) = 0 ∧ (-4 : ℚ) < -2 ∧ (2 - 4 : ℚ) < 0 := by
  norm_num

end Lex.CaseAnswers

namespace Lex.CaseAnswers

def finderLevel (wf c r : ℚ) : ℚ := wf - c + r

def benLevel (k : ℕ) (wb V r : ℚ) : ℚ := wb + (V - r) / k

def equalizer (k : ℕ) (wf wb c V : ℚ) : ℚ := (k * (wb - wf + c) + V) / (k + 1)

theorem equalizer_excl (k : ℕ) (hk : 0 < k) (wf wb c V : ℚ) :
    finderLevel wf c (equalizer k wf wb c V) = benLevel k wb V (equalizer k wf wb c V) := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  unfold finderLevel benLevel equalizer
  field_simp
  ring

theorem equalizer_gt_iff (k : ℕ) (wf wb c V : ℚ) :
    c < equalizer k wf wb c V ↔ (k : ℚ) * (wf - wb) < V - c := by
  unfold equalizer
  have h1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rw [lt_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

theorem poorer_at_least_iff (k : ℕ) (hk : 0 < k) (wf wb c V : ℚ) :
    finderLevel wf c c < benLevel k wb V c ↔ (k : ℚ) * (wf - wb) < V - c := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  unfold finderLevel benLevel
  rw [show wf - c + c = wf by ring, ← sub_lt_iff_lt_add', lt_div_iff₀ hk']
  constructor <;> intro h <;> linarith

theorem richer_finder_example :
    (1 : ℚ) < 2 ∧ finderLevel 2 1 1 = 2 ∧ benLevel 1 1 4 1 = 4 ∧ equalizer 1 2 1 1 4 = 2 ∧
      finderLevel 2 1 2 = 3 ∧ benLevel 1 1 4 2 = 3 ∧
      min (finderLevel 2 1 1) 3 + min (benLevel 1 1 4 1) 3 = 5 ∧
      min (finderLevel 2 1 2) 3 + min (benLevel 1 1 4 2) 3 = 6 := by
  norm_num [finderLevel, benLevel, equalizer]

def finderLevelIncl (k : ℕ) (wf c V r : ℚ) : ℚ := wf - c + r + (V - r) / (k + 1)
def benLevelIncl (k : ℕ) (wb V r : ℚ) : ℚ := wb + (V - r) / (k + 1)

theorem equalizer_incl (k : ℕ) (wf wb c V : ℚ) :
    finderLevelIncl k wf c V (wb - wf + c) = benLevelIncl k wb V (wb - wf + c) := by
  unfold finderLevelIncl benLevelIncl; ring

theorem inclusive_example :
    equalizer 1 1 2 1 4 = 3 ∧ finderLevelIncl 1 1 1 4 3 = 7 / 2 ∧ benLevelIncl 1 2 4 3 = 5 / 2 ∧
      finderLevelIncl 1 1 1 4 2 = 3 ∧ benLevelIncl 1 2 4 2 = 3 := by
  norm_num [equalizer, finderLevelIncl, benLevelIncl]

def WeaklyOver (x y : ℚ × ℚ) : Prop := min y.1 y.2 ≤ min x.1 x.2 ∧ y.1 + y.2 ≤ x.1 + x.2

def single (A g c : ℚ) : ℚ × ℚ := (-A, g - c)

def panel (A g c Δ s : ℚ) : ℚ × ℚ := (-A + Δ, g - c * (2 + s))

theorem single_weakly_iff (A g c Δ s : ℚ) (hΔ : 0 < Δ) (hpos : -A ≤ g - c) :
    WeaklyOver (single A g c) (panel A g c Δ s) ↔ g + A ≤ c * (2 + s) ∧ Δ ≤ c * (1 + s) := by
  unfold WeaklyOver single panel
  simp only
  rw [min_eq_left hpos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    rcases min_choice (-A + Δ) (g - c * (2 + s)) with h | h
    · rw [h] at h1; linarith
    · rw [h] at h1; linarith
  · rintro ⟨h1, h2⟩
    exact ⟨min_le_of_right_le (by linarith), by linarith⟩

theorem panel_weakly_iff (A g c Δ s : ℚ) (hΔ : 0 < Δ) (hpos : -A ≤ g - c) :
    WeaklyOver (panel A g c Δ s) (single A g c) ↔ c * (2 + s) ≤ g + A ∧ c * (1 + s) ≤ Δ := by
  unfold WeaklyOver single panel
  simp only
  rw [min_eq_left hpos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    have := le_min_iff.mp h1
    linarith [this.2]
  · rintro ⟨h1, h2⟩
    exact ⟨le_min (by linarith) (by linarith), by linarith⟩

theorem panel_three_error :
    (3 : ℚ) * (1 / 4) ^ 2 * (3 / 4) + (1 / 4) ^ 3 = 5 / 32 ∧ (1 / 4 : ℚ) - 5 / 32 = 3 / 32 ∧
      (3 / 4 : ℚ) * (1 / 4) * (2 * (3 / 4) - 1) = 3 / 32 := by
  norm_num

theorem panel_beats_single_example :
    WeaklyOver (panel (1 / 4) 2 (1 / 100) (3 / 32) 1) (single (1 / 4) 2 (1 / 100)) ∧
      (single (1 / 4) 2 (1 / 100)).1 + (single (1 / 4) 2 (1 / 100)).2 <
        (panel (1 / 4) 2 (1 / 100) (3 / 32) 1).1 + (panel (1 / 4) 2 (1 / 100) (3 / 32) 1).2 := by
  refine ⟨(panel_weakly_iff _ _ _ _ _ (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [single, panel]

theorem seat_cost_example :
    (2 : ℚ) * (3 / 4) * (1 / 4) = 3 / 8 ∧ (1 / 20 : ℚ) * (1 + 3 / 8) = 11 / 160 ∧
      (11 / 160 : ℚ) < 3 / 32 ∧ (3 / 32 : ℚ) < 2 * (1 / 20) := by
  norm_num

end Lex.CaseAnswers
