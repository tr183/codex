import Mathlib

namespace Lex
namespace UnequalRisks

def lAward (w B : ℚ) : ℚ := 1 / 2 * 2 + 1 / 2 * (B * (1 / 2 * 2 + 1 / 2 * w) + (1 - B) * w)

def gap (w B : ℚ) : ℚ := w - lAward w B

theorem gap_eq (w B : ℚ) : gap w B = (w - 2) * (1 / 2 + B / 4) := by unfold gap lAward; ring

noncomputable def D (p : ℚ) : ℚ := 3 / (4 * p)

theorem gap_none (w₁ w₂ : ℚ) (hb : w₁ + w₂ ≤ 29 / 3) : (gap w₁ 0 + gap w₂ 0) / 2 ≤ 17 / 12 := by
  rw [gap_eq, gap_eq]; linarith

theorem gap_one (w₁ w₂ : ℚ) (h₂ : 4 ≤ w₂) (hb : w₁ + w₂ ≤ 115 / 12) :
    (gap w₁ 1 + gap w₂ 0) / 2 ≤ 59 / 32 := by
  rw [gap_eq, gap_eq]; linarith

theorem gap_one_attained : (gap (67 / 12) 1 + gap 4 0) / 2 = 59 / 32 := by rw [gap_eq, gap_eq]; norm_num

theorem gap_two (w₁ w₂ : ℚ) (hb : w₁ + w₂ ≤ 19 / 2) : (gap w₁ 1 + gap w₂ 1) / 2 ≤ 33 / 16 := by
  rw [gap_eq, gap_eq]; linarith

theorem threshold_iff (p : ℚ) (hp : 0 < p) : D p ≤ 33 / 16 ↔ 4 / 11 ≤ p := by
  unfold D
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

noncomputable def qReq (p : ℚ) : ℚ := max (48 / 41 * (D p - 17 / 12)) (16 / 7 * (D p - 13 / 8))

theorem q_half : qReq (1 / 2) = 4 / 41 := by unfold qReq D; norm_num
theorem q_two_fifths : qReq (2 / 5) = 4 / 7 := by unfold qReq D; norm_num
theorem q_four_elevenths : qReq (4 / 11) = 1 := by unfold qReq D; norm_num

theorem mix_two_fifths : (6 / 7 : ℚ) * 1 + 1 / 7 * 2 = 2 * (4 / 7) := by norm_num

theorem old_rate_short : (2 / 5 : ℚ) * (3 / 2) - 3 / 4 = -(3 / 20) := by norm_num

def holderC (w : ℚ) : ℚ := w - 11 / 4
def payerC (w b : ℚ) : ℚ := 41 / 4 - 1 - 3 / 2 * w - b / 8

theorem settled :
    holderC (67 / 12) = 17 / 6 ∧ holderC 4 = 5 / 4 ∧ payerC (67 / 12) 1 = 3 / 4 ∧ payerC 4 0 = 13 / 4 ∧
    holderC (67 / 12) - 3 / 4 = 25 / 12 ∧ holderC 4 + 3 / 4 = 2 ∧ payerC (67 / 12) 1 + 5 / 4 = 2 ∧
    payerC 4 0 - 5 / 4 = 2 := by
  unfold holderC payerC; norm_num

theorem proof_loss : (2 : ℚ) - 3 / 4 - 2 = -(3 / 4) := by norm_num

theorem levy_shift (a π : ℚ) : π * a * (3 / 4) - (1 - π) * (2 * a) * (3 / 8) = 3 / 4 * a * (2 * π - 1) := by ring

theorem levy_two_fifths : (3 / 4 : ℚ) * (3 / 7) * (2 * (2 / 5) - 1) = -(9 / 140) := by norm_num

theorem branch_bound (E w₁ w₂ t : ℚ) (ht : t ≤ E) (h₂ : 19 / 4 ≤ w₂ + t) (hb : w₁ + w₂ ≤ 115 / 12) :
    (gap w₁ 1 + gap w₂ 0) / 2 ≤ 7 / 4 + E / 8 := by
  rw [gap_eq, gap_eq]; linarith

theorem branch_attained (E : ℚ) :
    (gap (29 / 6 + E) 1 + gap (19 / 4 - E) 0) / 2 = 7 / 4 + E / 8 ∧
    holderC (29 / 6 + E) - E = 25 / 12 ∧ holderC (19 / 4 - E) + E = 2 ∧
    payerC (29 / 6 + E) 1 + (1 / 8 + 3 * E / 2) = 2 ∧ payerC (19 / 4 - E) 0 - (1 / 8 + 3 * E / 2) = 2 := by
  unfold holderC payerC; rw [gap_eq, gap_eq]; refine ⟨by ring, by ring, by ring, by ring, by ring⟩

noncomputable def qE (p E : ℚ) : ℚ :=
  max ((D p - 17 / 12) / (2 / 3 + E / 4)) ((D p - 23 / 16 - E / 4) / (5 / 8 - E / 4))

theorem qE_two_fifths : qE (2 / 5) 0 = 7 / 10 := by unfold qE D; norm_num

theorem rival_means :
    (3 / 5 : ℚ) * ((29 / 6 + 19 / 4) / 2) + 2 / 5 * (19 / 4) = 191 / 40 ∧
    (6 / 7 : ℚ) * ((67 / 12 + 4) / 2) + 1 / 7 * (19 / 4) = 67 / 14 ∧ (67 / 14 : ℚ) - 191 / 40 = 3 / 280 := by
  norm_num

theorem rival_payer : (3 / 2 : ℚ) * (191 / 40) + 7 / 10 / 8 = 29 / 4 ∧ (3 / 2 : ℚ) * (67 / 14) + 4 / 7 / 8 = 29 / 4 := by
  norm_num

theorem rival_gaps :
    3 / 5 * ((gap (29 / 6) 1 + gap (19 / 4) 0) / 2) + 2 / 5 * ((gap (19 / 4) 1 + gap (19 / 4) 1) / 2) = 15 / 8 ∧
    6 / 7 * ((gap (67 / 12) 1 + gap 4 0) / 2) + 1 / 7 * ((gap (19 / 4) 1 + gap (19 / 4) 1) / 2) = 15 / 8 ∧
    D (2 / 5) = 15 / 8 := by
  simp only [gap_eq, D]; norm_num

theorem rival_floor :
    2 ≤ holderC (29 / 6) ∧ 2 ≤ holderC (19 / 4) ∧ payerC (29 / 6) 1 + 1 / 8 = 2 ∧ payerC (19 / 4) 0 - 1 / 8 = 2 ∧
    payerC (19 / 4) 1 = 2 ∧ holderC 4 = 5 / 4 := by
  unfold holderC payerC; norm_num

theorem rival_realized : min (holderC 4) 2 < min (holderC (19 / 4)) 2 := by unfold holderC; norm_num

def hHn (π z : ℚ) : ℚ := 13 / 4 + π * (4 + z - 6)
def hLn (π : ℚ) : ℚ := 4 + π * (4 - 6)
def pHn (π z : ℚ) : ℚ := 29 / 4 - π * (3 / 2 * (4 + z) - 2)
def pLn (π : ℚ) : ℚ := 6 - π * (3 / 2 * 4 - 2)

theorem named_rival (π z : ℚ) (hπ : 0 ≤ π) (hπ1 : π ≤ 1) (hz1 : z ≤ 4 / 5) :
    (1 / 2 * (4 - z) + 1 / 2 * (4 + z) = 4) ∧
    hHn π z - hLn π = π * z - 3 / 4 ∧ 1 / 20 ≤ pHn π z - pLn π ∧ (4 + z) + 4 ≤ 29 / 3 := by
  unfold hHn hLn pHn pLn
  refine ⟨by ring, by ring, ?_, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hz1 hπ]

theorem named_rival_strict : (1 : ℚ) * (4 / 5) - 3 / 4 = 1 / 20 := by norm_num

def hH (d π : ℚ) : ℚ := 13 / 4 + π * (d - 6)
def pH (d b π : ℚ) : ℚ := 29 / 4 - π * (3 / 2 * d - 2 + b / 8)
def hL (e π : ℚ) : ℚ := 4 + π * (e - 6)
def pL (e b π : ℚ) : ℚ := 6 - π * (3 / 2 * e - 2 + b / 16)

theorem loss_HH (d b p : ℚ) (hs : 1 - p ≠ 0) :
    8 * (14 + 13 / (8 * (1 - p)) - (hH d p + pH d b p + hH d (1 - p) + pH d b (1 - p) +
      hH d (1 - p) / (2 * (1 - p)))) = b := by
  unfold hH pH; field_simp; ring

theorem loss_LH (d e b p : ℚ) (hs : 1 - p ≠ 0) :
    8 * (14 + 13 / (8 * (1 - p)) - (hL e p + pL e b p + hH d (1 - p) + pH d b (1 - p) +
      hH d (1 - p) / (2 * (1 - p)))) = 4 - 4 * p * (d - e) + (1 - p / 2) * b := by
  unfold hH pH hL pL; field_simp; ring

theorem loss_LL (e b p : ℚ) (hs : 1 - p ≠ 0) :
    8 * (14 + 13 / (8 * (1 - p)) - (hL e p + pL e b p + hL e (1 - p) + pL e b (1 - p) +
      hL e (1 - p) / (2 * (1 - p)))) = 8 - 3 / (1 - p) + b / 2 := by
  unfold hL pL; field_simp; ring

theorem ends_positive :
    min (7 - 13 * (4 / 11 : ℚ)) (9 - 35 / 2 * (4 / 11)) - 2 * qReq (4 / 11) = 3 / 11 ∧
    min (7 - 13 * (1 / 2 : ℚ)) (9 - 35 / 2 * (1 / 2)) - 2 * qReq (1 / 2) = 9 / 164 := by
  rw [q_four_elevenths, q_half]; norm_num

theorem register_offer :
    (29 / 6 : ℚ) - 2 * (1 / 14) / 3 = 67 / 14 ∧ (2 / 5 : ℚ) * (7 / 10) * (67 / 14 - 2) - 3 / 4 = 3 / 100 ∧
    holderC (67 / 14) = 57 / 28 ∧ payerC (67 / 14) 0 - 1 / 14 = 2 ∧
    min ((4 / 7 : ℚ) / 8) (17 / 4 - 3 * (15 / 8) / (2 * (7 / 10))) = 1 / 14 := by
  unfold holderC payerC; norm_num

theorem upgrade_rival :
    3 / 2 * ((118 : ℚ) / 21 + 4) + 1 / 14 = 29 / 2 ∧ 3 / 2 * (2 * (67 / 14 : ℚ)) + 2 * (1 / 14) = 29 / 2 ∧
    2 / 5 * ((118 / 21 + 4 : ℚ) / 2) + 3 / 5 * (67 / 14) - 67 / 14 = 1 / 105 ∧
    2 / 5 * (2 / 5 * ((7 / 10 * (118 / 21 - 2) + 1 / 2 * (4 - 2)) / 2) + 3 / 5 * (7 / 10 * (67 / 14 - 2)))
      - 3 / 4 = (1 / 1500 : ℚ) := by
  norm_num

theorem two_providers :
    (7 / 5 : ℚ) * 4 + 1 / 4 + (5 / 4 * 6 + 1) = 287 / 20 ∧ (29 / 2 - 287 / 20 : ℚ) / 4 = 3 / 80 ∧
    (7 / 5 : ℚ) * 5 + 1 / 4 = 29 / 4 ∧ (5 / 4 : ℚ) * 5 + 1 = 29 / 4 ∧
    holderC 4 = 5 / 4 ∧ (41 / 4 - 1 - (5 / 4 * 6 + 1) : ℚ) = 3 / 4 ∧ gap 5 0 = 3 / 2 := by
  unfold holderC; rw [gap_eq]; norm_num

theorem third_bid :
    (29 / 4 : ℚ) - (70 / 53 * 5 + 61 / 106) = 15 / 212 ∧ (70 / 53 : ℚ) * (283 / 56) + 61 / 106 = 29 / 4 ∧
    1 / 2 * gap (283 / 56) 0 - 3 / 4 = 3 / 224 ∧ 2 * (283 / 56 : ℚ) - 6 = 115 / 28 ∧
    (70 / 53 : ℚ) * (115 / 28) + 61 / 106 = 7 / 5 * (115 / 28) + 1 / 4 ∧
    (70 / 53 : ℚ) * 6 + 61 / 106 = 5 / 4 * 6 + 1 := by
  rw [gap_eq]; norm_num

theorem joint_quote :
    (63 / 50 : ℚ) * (725 / 126) = 29 / 4 ∧ (5 / 4 : ℚ) * (725 / 126) + 1 / 20 ≤ 29 / 4 ∧
    2 / 5 * gap (725 / 126) 0 - 3 / 4 = 1 / 1260 ∧ 189 / 473 * gap (725 / 126) 0 = 3 / 4 := by
  rw [gap_eq]; norm_num

def meanP (U : Fin 3 → ℚ) : ℚ := U 0 / 2 + U 1 / 4 + U 2 / 4
def meanQ (U : Fin 3 → ℚ) : ℚ := U 0 / 4 + U 1 / 2 + U 2 / 4

theorem toy_family (U : Fin 3 → ℚ) (hP : meanP U = 3 / 2) (hQ : meanQ U = 9 / 4) :
    U 1 = 3 + U 0 ∧ U 2 = 3 - 3 * U 0 := by
  unfold meanP meanQ at *; constructor <;> linarith

theorem toy_capped_floor (U : Fin 3 → ℚ) (hP : meanP U = 3 / 2) (hQ : meanQ U = 9 / 4) (h3 : U 1 ≤ 3) :
    U 0 ≤ 0 := by
  have := (toy_family U hP hQ).1; linarith

theorem two_calibrations (U V : Fin 3 → ℚ) (z₁ z₂ : ℚ) (hz : z₁ ≠ z₂)
    (hP₁ : z₁ * meanP U + (1 - z₁) * meanP V = 3 / 2) (hP₂ : z₂ * meanP U + (1 - z₂) * meanP V = 3 / 2)
    (hQ₁ : (1 - z₁) * meanQ U + z₁ * meanQ V = 9 / 4) (hQ₂ : (1 - z₂) * meanQ U + z₂ * meanQ V = 9 / 4) :
    meanP U = 3 / 2 ∧ meanP V = 3 / 2 ∧ meanQ U = 9 / 4 ∧ meanQ V = 9 / 4 := by
  have hd : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
  have e1 : (z₁ - z₂) * (meanP U - meanP V) = 0 := by linear_combination hP₁ - hP₂
  have e2 : (z₁ - z₂) * (meanQ V - meanQ U) = 0 := by linear_combination hQ₁ - hQ₂
  have a1 : meanP U = meanP V := by
    have := (mul_eq_zero.mp e1).resolve_left hd; linarith
  have a2 : meanQ U = meanQ V := by
    have := (mul_eq_zero.mp e2).resolve_left hd; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← a1] at hP₁; linarith
  · rw [a1] at hP₁; linarith
  · rw [a2] at hQ₁; linarith
  · rw [a2] at hQ₁; linarith

theorem table_75 :
    (3 / 4 : ℚ) * (6 / 5) + 1 / 4 * (1 / 2 * 2 + 1 / 4 * (14 / 5) + 1 / 4 * (14 / 5)) = 3 / 2 ∧
    (1 / 4 : ℚ) * (6 / 5) + 3 / 4 * (1 / 4 * 2 + 1 / 2 * (14 / 5) + 1 / 4 * (14 / 5)) = 9 / 4 := by
  norm_num

theorem constant_beats (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (m : ℝ) : u m + u (4 - m) ≤ u 2 + u 2 := by
  have h := hu.2 (Set.mem_univ m) (Set.mem_univ (4 - m)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • (4 - m) = 2 := by simp only [smul_eq_mul]; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  linarith

theorem tolerance_table :
    let pP := fun z : ℚ => z * (1 / 2 * 1 + 1 / 4 * (4643 / 1611) + 1 / 4 * 1) +
      (1 - z) * (1 / 2 * 1 + 1 / 4 * 3 + 1 / 4 * (3431 / 1611))
    let pQ := fun z : ℚ => (1 - z) * (1 / 4 * 1 + 1 / 2 * (4643 / 1611) + 1 / 4 * 1) +
      z * (1 / 4 * 1 + 1 / 2 * 3 + 1 / 4 * (3431 / 1611))
    |pP (9 / 10) - 3 / 2| ≤ 11 / 6444 ∧ |pP (91 / 100) - 3 / 2| ≤ 11 / 6444 ∧
    |pQ (9 / 10) - 9 / 4| ≤ 11 / 6444 ∧ |pQ (91 / 100) - 9 / 4| ≤ 11 / 6444 ∧
    (|pP (9 / 10) - 3 / 2| = 11 / 6444 ∨ |pP (91 / 100) - 3 / 2| = 11 / 6444 ∨
      |pQ (9 / 10) - 9 / 4| = 11 / 6444 ∨ |pQ (91 / 100) - 9 / 4| = 11 / 6444) := by
  intro pP pQ
  simp only [pP, pQ]
  norm_num [abs_of_nonneg, abs_of_nonpos, abs_le]

theorem register_thresholds :
    (11 / 4 : ℚ) * (103 / 154) + 1 / 28 = 15 / 8 ∧ ((67 / 14 : ℚ) - 2) * (35 / 52) = 15 / 8 ∧
    (2 / 5 : ℚ) * (15 / 8 - (11 / 4 * (67 / 100) + 67 / 100 / 28)) = 3 / 875 ∧ holderC 2 = -(3 / 4) := by
  unfold holderC; norm_num

end UnequalRisks
end Lex
