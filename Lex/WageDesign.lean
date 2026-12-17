import Lex.CostlyTwoGroup

namespace Lex.WageDesign

open Lex.CostlyTwoGroup

def dem (q : ℝ) : ℝ × ℝ := (2 * q ^ 2, 40 * q - 5 * q ^ 2)

def sup (q : ℝ) : ℝ × ℝ := (40 * q - 4 * q ^ 2, q ^ 2)

def toW (lam t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - lam * t, p.2 + t)

def toE (lam s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + s, p.2 - lam * s)

theorem weighted_le_toW {lam t : ℝ} (hl : 1 ≤ lam) (ht : 0 ≤ t) (p : ℝ × ℝ) :
    (toW lam t p).1 + (toW lam t p).2 + (lam - 1) * min (toW lam t p).1 (toW lam t p).2 ≤
      min (lam * p.1 + p.2) (p.1 + lam * p.2) := by
  have h1 := min_le_left (toW lam t p).1 (toW lam t p).2
  have h2 := min_le_right (toW lam t p).1 (toW lam t p).2
  have hl0 : 0 ≤ lam - 1 := by linarith
  simp only [toW] at *
  refine le_min ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_nonneg hl0 (mul_nonneg (by linarith : (0:ℝ) ≤ lam + 1) ht)]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hl0]

theorem weighted_le_toE {lam s : ℝ} (hl : 1 ≤ lam) (hs : 0 ≤ s) (p : ℝ × ℝ) :
    (toE lam s p).1 + (toE lam s p).2 + (lam - 1) * min (toE lam s p).1 (toE lam s p).2 ≤
      min (lam * p.1 + p.2) (p.1 + lam * p.2) := by
  have h1 := min_le_left (toE lam s p).1 (toE lam s p).2
  have h2 := min_le_right (toE lam s p).1 (toE lam s p).2
  have hl0 : 0 ≤ lam - 1 := by linarith
  simp only [toE] at *
  refine le_min ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_left h1 hl0]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hl0, mul_nonneg hl0 (mul_nonneg (by linarith : (0:ℝ) ≤ lam + 1) hs)]

def Menu (lam : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ q t, 0 ≤ q ∧ 0 ≤ t ∧
    (x = toW lam t (dem q) ∨ x = toE lam t (dem q) ∨
      (q ≤ 20 / 3 ∧ (x = toW lam t (sup q) ∨ x = toE lam t (sup q))))

theorem admin_point : dem (40 / 7) = (3200 / 49, 3200 / 49) := by simp only [dem]; norm_num

theorem admin_beats_total {y : ℝ × ℝ} (hy : y.1 + y.2 ≤ 125) : Beats (3200 / 49, 3200 / 49) y := by
  rw [beats_iff]
  have hm : min y.1 y.2 ≤ 125 / 2 := by
    rcases le_total y.1 y.2 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have : min (3200 / 49 : ℝ) (3200 / 49) = 3200 / 49 := min_self _
  refine ⟨by rw [this]; linarith, by norm_num; linarith, Or.inl (by rw [this]; linarith)⟩

theorem admin_beats_ban_family {lam r : ℝ} (hl : 1 ≤ lam) (hr : 0 ≤ r) :
    Beats (3200 / 49, 3200 / 49) (toW lam r (sup 5)) ∧ Beats (3200 / 49, 3200 / 49) (toE lam r (sup 5)) :=
  ⟨admin_beats_total (by simp only [toW, sup]; nlinarith), admin_beats_total (by simp only [toE, sup]; nlinarith)⟩

theorem admin_beats_agreement_family {lam r : ℝ} (hl : 1 ≤ lam) (hr : 0 ≤ r) :
    Beats (3200 / 49, 3200 / 49) (toW lam r (dem 4)) ∧ Beats (3200 / 49, 3200 / 49) (toE lam r (dem 4)) :=
  ⟨admin_beats_total (by simp only [toW, dem]; nlinarith), admin_beats_total (by simp only [toE, dem]; nlinarith)⟩

theorem frontier_point : toW (6 / 5) (60 / 11) (dem 6) = (720 / 11, 720 / 11) := by
  simp only [toW, dem]; norm_num

theorem frontier_beats_admin : Beats (720 / 11, 720 / 11) (3200 / 49, 3200 / 49) := by
  rw [beats_iff]; unfold Cover; norm_num

theorem not_beats_of_weighted {lam m : ℝ} (hl : 1 < lam) {x : ℝ × ℝ}
    (hx : x.1 + x.2 + (lam - 1) * min x.1 x.2 ≤ (lam + 1) * m) : ¬ Beats x (m, m) := by
  rw [beats_iff]; unfold Cover
  rintro ⟨hm, hs, hst⟩
  simp only [min_self] at hm hst hs
  rcases hst with h | h <;> nlinarith

theorem dem_six_fifths (q : ℝ) : min (6 / 5 * (dem q).1 + (dem q).2) ((dem q).1 + 6 / 5 * (dem q).2) ≤
    (6 / 5 + 1) * (720 / 11) := by
  simp only [dem]
  exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (q - 6)])

theorem sup_six_fifths {q : ℝ} (hq : q ≤ 20 / 3) :
    min (6 / 5 * (sup q).1 + (sup q).2) ((sup q).1 + 6 / 5 * (sup q).2) ≤ (6 / 5 + 1) * (720 / 11) := by
  simp only [sup]
  exact (min_le_right _ _).trans (by nlinarith)

theorem frontier_unbeaten {x : ℝ × ℝ} (hx : Menu (6 / 5) x) : ¬ Beats x (720 / 11, 720 / 11) := by
  apply not_beats_of_weighted (lam := 6 / 5) (by norm_num)
  obtain ⟨q, t, hq, ht, h⟩ := hx
  rcases h with h | h | ⟨hq2, h | h⟩ <;> subst h
  · exact (weighted_le_toW (by norm_num) ht _).trans (dem_six_fifths q)
  · exact (weighted_le_toE (by norm_num) ht _).trans (dem_six_fifths q)
  · exact (weighted_le_toW (by norm_num) ht _).trans (sup_six_fifths hq2)
  · exact (weighted_le_toE (by norm_num) ht _).trans (sup_six_fifths hq2)

theorem dem_admin_bound {lam : ℝ} (hl : 4 / 3 ≤ lam) {q : ℝ} (hq : 0 ≤ q) :
    min (lam * (dem q).1 + (dem q).2) ((dem q).1 + lam * (dem q).2) ≤ (lam + 1) * (3200 / 49) := by
  simp only [dem]
  rcases le_total q (40 / 7) with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : (0:ℝ) ≤ 40 + (2 * lam - 5) * (q + 40 / 7)),
      mul_nonneg (sub_nonneg.2 h) hq]
  · refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by nlinarith : (0:ℝ) ≤ (5 * lam - 2) * (q + 40 / 7) - 40 * lam)]

theorem sup_admin_bound {lam : ℝ} (hl : 4 / 3 ≤ lam) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 20 / 3) :
    min (lam * (sup q).1 + (sup q).2) ((sup q).1 + lam * (sup q).2) ≤ (lam + 1) * (3200 / 49) := by
  simp only [sup]
  refine (min_le_right _ _).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (by nlinarith : (0:ℝ) ≤ 40 + (lam - 4) * (q + 20 / 3)),
    mul_nonneg (sub_nonneg.2 hq) hq0]

theorem admin_unbeaten {lam : ℝ} (hl : 4 / 3 ≤ lam) {x : ℝ × ℝ} (hx : Menu lam x) :
    ¬ Beats x (3200 / 49, 3200 / 49) := by
  apply not_beats_of_weighted (lam := lam) (by linarith)
  obtain ⟨q, t, hq, ht, h⟩ := hx
  have h1 : (1:ℝ) ≤ lam := by linarith
  rcases h with h | h | ⟨hq2, h | h⟩ <;> subst h
  · exact (weighted_le_toW h1 ht _).trans (dem_admin_bound hl hq)
  · exact (weighted_le_toE h1 ht _).trans (dem_admin_bound hl hq)
  · exact (weighted_le_toW h1 ht _).trans (sup_admin_bound hl hq hq2)
  · exact (weighted_le_toE h1 ht _).trans (sup_admin_bound hl hq hq2)

theorem dem_bound (lam q : ℝ) :
    (5 * lam - 2) * ((dem q).1 + lam * (dem q).2) ≤ 400 * lam ^ 2 := by
  simp only [dem]; nlinarith [sq_nonneg ((5 * lam - 2) * q - 20 * lam)]

theorem agreement_beaten_by_floor {lam : ℝ} (hlam : 1 < lam) {q : ℝ} (hq0 : 0 ≤ q) (hqQ : q ≤ Q 32 80 lam) :
    ∃ r, 0 ≤ r ∧ r ≤ H 32 80 (512 / 9) (320 / 9) lam ∧
      Beats (Rr 32 80 (512 / 9) (320 / 9) lam r) (Fq 32 80 lam q) := by
  rw [F_beaten_iff hlam (by norm_num) (by norm_num) hq0 hqQ, A, δ, lt_div_iff₀ (by linarith)]
  nlinarith

theorem band_agreement_beaten_iff {lam : ℝ} (hlam : 1 < lam) {q : ℝ} (hq0 : 0 ≤ q) (hqQ : q ≤ Q 50 75 lam) :
    (∃ r, 0 ≤ r ∧ r ≤ H 50 75 (350 / 9) (275 / 9) lam ∧
      Beats (Rr 50 75 (350 / 9) (275 / 9) lam r) (Fq 50 75 lam q)) ↔ lam < 5 / 2 := by
  rw [F_beaten_iff hlam (by norm_num) (by norm_num) hq0 hqQ, A, δ, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end Lex.WageDesign
