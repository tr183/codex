import Lex.CostlyTwoGroup

namespace Lex.UnionWageOrder

open Lex.CostlyTwoGroup

theorem monopsony_choice :
    (∀ q : ℝ, (40 * q - 2 * q ^ 2) - 2 * q * q ≤ 100) ∧
      (40 * 5 - 2 * 5 ^ 2 : ℝ) - 2 * 5 * 5 = 100 ∧ (2 * 5 * 5 : ℝ) - 5 ^ 2 = 25 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - 5)], by norm_num, by norm_num⟩

theorem union_choice :
    (∀ q : ℝ, (40 - 4 * q) * q - q ^ 2 ≤ 80) ∧ (40 - 4 * 4 : ℝ) = 24 ∧ (4 : ℝ) ≤ 24 / 2 ∧
      (40 * 4 - 2 * 4 ^ 2 : ℝ) - 24 * 4 = 32 ∧ (24 * 4 : ℝ) - 4 ^ 2 = 80 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - 4)], by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem conditioned_choice :
    (∀ w : ℝ, 10 ≤ w → w ≤ 40 / 3 → w * (w / 2) - (w / 2) ^ 2 ≤ 75) ∧
      (∀ q : ℝ, 5 ≤ q → 40 * q - 5 * q ^ 2 ≤ 75) ∧
      (40 * 5 - 2 * 5 ^ 2 : ℝ) - 20 * 5 = 50 ∧ (20 * 5 : ℝ) - 5 ^ 2 = 75 := by
  refine ⟨fun w h1 h2 => by nlinarith, fun q hq => by nlinarith, by norm_num, by norm_num⟩

theorem total_ge_iff {q : ℝ} (hq : q ≤ 20 / 3) : 125 ≤ 40 * q - 3 * q ^ 2 ↔ 5 ≤ q := by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem exemption_beaten_iff {lam : ℝ} (hlam : 1 < lam) {q : ℝ} (hq0 : 0 ≤ q) (hqQ : q ≤ Q 32 80 lam) :
    (∃ r, 0 ≤ r ∧ r ≤ H 32 80 68 55 lam ∧ Beats (Rr 32 80 68 55 lam r) (Fq 32 80 lam q)) ↔ lam < 20 / 7 := by
  rw [F_beaten_iff hlam (by norm_num) (by norm_num) hq0 hqQ, A, δ, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem ban_beats_every_exemption :
    (∀ q : ℝ, 0 ≤ q → Beats (Rr 32 80 68 55 (6 / 5) 30) (Fq 32 80 (6 / 5) q)) ∧
      (∀ q : ℝ, 0 ≤ q → Beats (Rr 32 80 68 55 (6 / 5) 30) (Fq₂ 32 80 (6 / 5) q)) := by
  have hR : Rr 32 80 68 55 (6 / 5 : ℝ) 30 = (64, 55) := by simp only [Rr]; norm_num
  constructor
  · intro q hq
    rw [hR, beats_iff]
    have hm : min (Fq 32 80 (6 / 5 : ℝ) q).1 (Fq 32 80 (6 / 5) q).2 ≤ 55 := by
      simp only [Fq]
      rcases le_total q 23 with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have h55 : min (64 : ℝ) 55 = 55 := by norm_num
    refine ⟨by rw [h55]; exact hm, ?_, Or.inr ?_⟩ <;> simp only [Fq] <;> linarith
  · intro q hq
    rw [hR, beats_iff]
    have hm : min (Fq₂ 32 80 (6 / 5 : ℝ) q).1 (Fq₂ 32 80 (6 / 5) q).2 ≤ 32 := by
      simp only [Fq₂]; exact (min_le_left _ _).trans (by linarith)
    have h55 : min (64 : ℝ) 55 = 55 := by norm_num
    refine ⟨by rw [h55]; linarith, ?_, Or.inr ?_⟩ <;> simp only [Fq₂] <;> linarith

theorem conditioned_beats_every_ban {lam : ℝ} (hlam : 1 < lam) :
    (∀ r : ℝ, 0 ≤ r → Beats (Fq 50 75 lam (max 0 (r - 25))) (Rr 50 75 50 50 lam r)) ∧
      (∀ r : ℝ, 0 ≤ r → Beats (Fq 50 75 lam 0) (100 + r, 25 - lam * r)) := by
  constructor
  · intro r hr
    rw [beats_iff]; unfold Cover
    rcases le_total r 25 with h | h
    · rw [max_eq_left (by linarith)]
      have hmF : min (Fq 50 75 lam 0).1 (Fq 50 75 lam 0).2 = 50 := by simp only [Fq]; norm_num
      have hmR : min (Rr 50 75 50 50 lam r).1 (Rr 50 75 50 50 lam r).2 ≤ 25 + r := by
        simp only [Rr]; exact (min_le_right _ _).trans (by linarith)
      rw [hmF]
      refine ⟨by linarith, ?_, ?_⟩
      · simp only [Fq, Rr]; nlinarith
      · rcases eq_or_lt_of_le hr with h0 | h0
        · left; subst h0; linarith
        · right; simp only [Fq, Rr]; nlinarith
    · rw [max_eq_right (by linarith)]
      have hmR : min (Rr 50 75 50 50 lam r).1 (Rr 50 75 50 50 lam r).2 =
          min (25 + r) (100 - lam * r) := by simp only [Rr]; rw [min_comm]; ring_nf
      have hmF : min (Fq 50 75 lam (r - 25)).1 (Fq 50 75 lam (r - 25)).2 =
          min (25 + r) (75 - lam * (r - 25)) := by simp only [Fq]; ring_nf
      rw [hmR, hmF]
      refine ⟨min_le_min le_rfl (by nlinarith), ?_, Or.inr ?_⟩ <;> simp only [Fq, Rr] <;> nlinarith
  · intro r hr
    rw [beats_iff]; unfold Cover
    have hmF : min (Fq 50 75 lam 0).1 (Fq 50 75 lam 0).2 = 50 := by simp only [Fq]; norm_num
    rw [hmF]
    refine ⟨(min_le_right _ _).trans (by nlinarith), ?_, Or.inl ((min_le_right _ _).trans_lt (by nlinarith))⟩
    simp only [Fq]; nlinarith

end Lex.UnionWageOrder
