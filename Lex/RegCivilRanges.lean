import Lex.SettledFamilies

namespace Lex.RegCivilRanges

theorem overshoot_beaten {φ : ℝ → ℝ} (hφ : Chooser φ) {wP wR p r t : ℝ} (hwR : 0 ≤ wR) (hw : wR ≤ wP)
    (ht : p - r ≤ 2 * t) :
    wP * φ (p - t) + wR * φ (r + t) ≤ wP * φ ((p + r) / 2) + wR * φ ((p + r) / 2) := by
  have hpull : φ (r + t) + φ (p - t) ≤ φ ((p + r) / 2) + φ ((p + r) / 2) := by
    have h := SettledFamilies.concave_pull hφ.2 (a := r + t) (b := p - t) (d := (2 * t - (p - r)) / 2)
      (by linarith) (by linarith)
    have e1 : r + t - (2 * t - (p - r)) / 2 = (p + r) / 2 := by ring
    have e2 : p - t + (2 * t - (p - r)) / 2 = (p + r) / 2 := by ring
    rwa [e1, e2] at h
  have hmono : φ (p - t) ≤ φ ((p + r) / 2) := hφ.1 (by linarith)
  set D1 := φ ((p + r) / 2) - φ (p - t)
  set D2 := φ (r + t) - φ ((p + r) / 2)
  have hD : D2 ≤ D1 := by simp only [D1, D2]; linarith
  have hD1 : 0 ≤ D1 := by simp only [D1]; linarith
  have key : wR * D2 ≤ wP * D1 := by
    rcases le_total D2 0 with h0 | h0
    · nlinarith
    · nlinarith
  simp only [D1, D2] at key
  linarith

theorem overshoot_beaten_util {wP wR p r t : ℝ} (hw : wR < wP) (ht : p - r < 2 * t) :
    wP * (p - t) + wR * (r + t) < wP * ((p + r) / 2) + wR * ((p + r) / 2) := by
  nlinarith

theorem in_range_util {wP wR p r u t : ℝ} (hw : wR < wP) (hut : u < t) :
    wP * (p - t) + wR * (r + t) < wP * (p - u) + wR * (r + u) := by
  nlinarith

theorem in_range_cautious {wP wR p r u t : ℝ} (hwR : 0 < wR) (hwP : 0 ≤ wP) (hu : u < t) (ht : 2 * t ≤ p - r) :
    wP * min (p - u) (r + t) + wR * min (r + u) (r + t) < wP * min (p - t) (r + t) + wR * min (r + t) (r + t) := by
  have h1 : min (p - u) (r + t) = r + t := min_eq_right (by linarith)
  have h2 : min (p - t) (r + t) = r + t := min_eq_right (by linarith)
  have h3 : min (r + u) (r + t) = r + u := min_eq_left (by linarith)
  rw [h1, h2, h3, min_self]
  nlinarith

theorem copies_witness :
    (1 : ℝ) * 10 + 1 / 2 * 2 > 1 * 8 + 1 / 2 * 4 ∧
    (1 : ℝ) * min 10 4 + 1 / 2 * min 2 4 < 1 * min 8 4 + 1 / 2 * min 4 4 := by
  norm_num

end Lex.RegCivilRanges
