import Lex.FundedAlternatives

namespace Lex.SettlementUse

open FundedAlternatives Finset

noncomputable section

def Reaches (k c B : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ (m : ℕ) (p y : Fin m → ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧ (∀ i, 0 < p i → 9 ≤ 8 + (k * y i - c)) ∧
    q = (∑ i, p i * (k * y i - c), ∑ i, p i * y i)

variable {k c B : ℝ}

theorem mem_menu {k c B : ℝ} {q : ℝ × ℝ} (h : q ∈ ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ))) : q ∈ (i13 k c B).F :=
  subset_convexHull ℝ _ h

theorem Reaches.use {q : ℝ × ℝ} (h : Reaches k c B q) : ∃ y, 0 ≤ y ∧ y ≤ B ∧ 1 ≤ k * y - c ∧ q = (k * y - c, y) := by
  obtain ⟨m, p, y, hp, one, hy, hr, rfl⟩ := h
  have e : ∑ i, p i * (k * y i - c) = k * ∑ i, p i * y i - c := by
    calc ∑ i, p i * (k * y i - c) = ∑ i, (k * (p i * y i) - p i * c) := sum_congr rfl fun i _ => by ring
      _ = k * ∑ i, p i * y i - c := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, one, one_mul]
  refine ⟨∑ i, p i * y i, sum_nonneg fun i _ => mul_nonneg (hp i) (hy i).1, ?_, ?_, by rw [e]⟩
  · calc ∑ i, p i * y i ≤ ∑ i, p i * B := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i).2 (hp i)
      _ = B := by rw [← sum_mul, one, one_mul]
  · rw [← e, ← one]
    refine sum_le_sum fun i _ => ?_
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · nlinarith [hr i h0]

theorem reaches_of_use {y : ℝ} (h0 : 0 ≤ y) (hB : y ≤ B) (h1 : 1 ≤ k * y - c) : Reaches k c B (k * y - c, y) :=
  ⟨1, fun _ => 1, fun _ => y, fun _ => zero_le_one, by simp, fun _ => ⟨h0, hB⟩, fun _ _ => by linarith, by simp⟩

theorem part_mem {q : ℝ × ℝ} {l : ℝ} (h : q ∈ (i13 k c B).F) (h0 : 0 ≤ l) (h1 : l ≤ 1) : (l * q.1, l * q.2) ∈ (i13 k c B).F := by
  have := (convex_convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ))) h
    (mem_menu (k := k) (c := c) (B := B) (q := ((0 : ℝ), (0 : ℝ))) (by simp)) h0 (sub_nonneg.2 h1) (by ring)
  rwa [show l • q + (1 - l) • ((0 : ℝ), (0 : ℝ)) = (l * q.1, l * q.2) by ext <;> simp] at this

theorem free_use_iff {y : ℝ} (hk2 : 2 ≤ k) (hk : k < 3) (hy : 0 < y) (hyB : y ≤ B) :
    (i13 k 0 B).Justified (k * y - 0, y) ∧ Reaches k 0 B (k * y - 0, y) ↔ 1 ≤ k * y ∧ y * (1 + k) ≤ 2 := by
  have hk0 : 0 < k := by linarith
  have loss : k * y < 3 * y := mul_lt_mul_of_pos_right hk hy
  constructor
  · rintro ⟨hJ, hR⟩
    obtain ⟨y', -, -, h1, he⟩ := hR.use
    have h2 : y = y' := (Prod.ext_iff.1 he).2
    subst h2
    refine ⟨by linarith, ?_⟩
    by_contra hc
    push Not at hc
    have hs : 0 < y + k * y := by positivity
    have hb := cross_beats (w := 3) (P := 8) (D := 2) (A := y) (V := k * y) (by norm_num) two_pos loss (by linarith)
    have hl0 : 0 ≤ 2 / (y + k * y) := by positivity
    have hl1 : 2 / (y + k * y) ≤ 1 := (div_le_one hs).2 (by linarith)
    have hu : (k * y - 0, y) ∈ (i13 k 0 B).F := by
      have := part_mem (k := k) (c := 0) (B := B) (l := y / B) (mem_menu (k := k) (c := 0) (B := B) (q := (k * B - 0, B)) (by simp))
        (div_nonneg hy.le (hy.le.trans hyB)) ((div_le_one (hy.trans_le hyB)).2 hyB)
      have hB0 : B ≠ 0 := (hy.trans_le hyB).ne'
      have e1 : y / B * (k * B - 0) = k * y - 0 := by field_simp; ring
      have e2 : y / B * B = y := by field_simp
      simpa only [e1, e2] using this
    refine hJ _ (part_mem hu hl0 hl1) ?_
    have e : (i13 k 0 B).welf (2 / (y + k * y) * (k * y - 0), 2 / (y + k * y) * y) =
        pr (8 + 2 / (y + k * y) * (k * y)) (8 + 2 / (y + k * y) * (k * y)) := by
      show pr (8 + _) (8 + 2 - _) = _
      rw [sub_zero, cross_point hs 8]
    have e' : (i13 k 0 B).welf (k * y - 0, y) = pr (8 + k * y) (8 + 2 - y) := by
      show pr (8 + _) (8 + 2 - _) = _
      rw [sub_zero]
    rw [e, e']; exact hb
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq hb => ?_, reaches_of_use hy.le hyB (by linarith)⟩
    have hsub : ({((0 : ℝ), (0 : ℝ)), (2, 1), (-0, 0), (k * B - 0, B)} : Set (ℝ × ℝ)) ⊆ {q : ℝ × ℝ | y * q.1 ≤ k * y * q.2} := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show y * 0 ≤ k * y * 0; simp
      · show y * 2 ≤ k * y * 1; nlinarith
      · show y * -0 ≤ k * y * 0; simp
      · show y * (k * B - 0) ≤ k * y * B; nlinarith
    have hc : y * q.1 ≤ k * y * q.2 := convexHull_min hsub (cone_convex _ _) hq
    refine unit_unbeaten (w := 3) (P := 8) (D := 2) (A := y) (V := k * y) (by norm_num) hy (by positivity) loss (by linarith) hc ?_
    have e' : (i13 k 0 B).welf (k * y - 0, y) = pr (8 + k * y) (8 + 2 - y) := by
      show pr (8 + _) (8 + 2 - _) = _
      rw [sub_zero]
    rw [e'] at hb
    exact hb

theorem meets_iff (hB : 0 < B) (hB1 : B ≤ 1) (hc : 0 ≤ c) (hk : k < 3) :
    (∃ q, (i13 k c B).Justified q ∧ Reaches k c B q) ↔
      (0 < c ∧ 2 * B ≤ k * B - c ∧ 1 ≤ k * B - c ∧ B + (k * B - c) ≤ 2) ∨ (c = 0 ∧ 2 ≤ k ∧ 1 ≤ k * B) := by
  constructor
  · rintro ⟨q, hJ, hR⟩
    obtain ⟨y, hy0, hyB, h1, rfl⟩ := hR.use
    have hy : 0 < y := by
      rcases hy0.eq_or_lt with h | h
      · rw [← h] at h1; linarith
      · exact h
    rcases hc.eq_or_lt with h0 | h0
    · refine Or.inr ⟨h0.symm, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hm : (y * 2, y * 1) ∈ (i13 k c B).F :=
          part_mem (mem_menu (k := k) (c := c) (B := B) (q := ((2 : ℝ), (1 : ℝ))) (by simp)) hy.le (hyB.trans hB1)
        rw [mul_one] at hm
        exact hJ _ hm (return_beats (P := 8) (R := 8 + 2) (by show (0 : ℝ) ≤ 3; norm_num) (by nlinarith))
      · have hkpos : 0 < k := by
          by_contra hn
          push Not at hn
          nlinarith [mul_nonneg hy.le (sub_nonneg.2 hn)]
        nlinarith [mul_le_mul_of_nonneg_left hyB hkpos.le]
    · refine Or.inl ⟨h0, ?_⟩
      rcases hyB.eq_or_lt with h2 | h2
      · subst h2
        refine (i13_settlement_iff hB hB1 hc hk).1 ⟨hJ, ?_, ?_⟩
        · show 8 + 1 ≤ 8 + (k * y - c); linarith
        · show 8 + 1 ≤ 8 + 2 - y; linarith
      · exfalso
        have hm := part_mem (k := k) (c := c) (B := B) (l := y / B) (mem_menu (k := k) (c := c) (B := B) (q := (k * B - c, B)) (by simp))
          (by positivity) ((div_le_one hB).2 hyB)
        have e2 : y / B * B = y := by field_simp
        simp only [e2] at hm
        refine hJ _ hm ?_
        have hb := i13_partial_beaten (k := k) hB h0 h2
        have e1 : (10 : ℝ) - y = 8 + 2 - y := by ring
        rw [e1] at hb
        exact hb
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩)
    · exact ⟨_, ((i13_settlement_iff hB hB1 hc hk).2 ⟨h1, h2, h3⟩).1, reaches_of_use hB.le le_rfl h2⟩
    · have hk0 : 0 < k := by linarith
      have hy : 0 < 1 / k := by positivity
      have hyB : 1 / k ≤ B := by rw [div_le_iff₀ hk0]; linarith
      refine ⟨_, (free_use_iff h1 hk hy hyB).2 ⟨?_, ?_⟩⟩
      · rw [mul_one_div_cancel hk0.ne']
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk0]; linarith

theorem part_needed : ¬ (i13 (5 / 2) 0 (4 / 5)).Justified (5 / 2 * (4 / 5) - 0, 4 / 5) ∧
    (i13 (5 / 2) 0 (4 / 5)).Justified (5 / 2 * (1 / 2) - 0, 1 / 2) ∧ Reaches (5 / 2) 0 (4 / 5) (5 / 2 * (1 / 2) - 0, 1 / 2) := by
  refine ⟨fun hJ => ?_, (free_use_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩
  have := (free_use_iff (k := 5 / 2) (y := 4 / 5) (B := 4 / 5) (by norm_num) (by norm_num) (by norm_num) le_rfl).1
    ⟨hJ, reaches_of_use (by norm_num) le_rfl (by norm_num)⟩
  norm_num at this

end

end Lex.SettlementUse
