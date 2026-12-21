import Lex.LambdaRatios

open Finset

namespace Lex.NoLossRows

open Lex.LambdaRatios

section Forms

variable {lam g L R S : ℝ}

def PassesP (lam g L R : ℝ) : Prop := lam * L < g + lam * R

theorem passesP_iff_passes : PassesP lam g L R ↔ Passes lam g (L - R) := by
  unfold PassesP Passes; rw [mul_sub]; constructor <;> intro h <;> linarith

theorem passesP_purse_iff (hlam : 0 < lam) : PassesP lam 0 L R ↔ L < R := by
  unfold PassesP; rw [zero_add]
  constructor
  · intro h; by_contra h'; have := not_lt.1 h'; nlinarith
  · intro h; nlinarith

theorem passesP_iff_lt (h : R < L) : PassesP lam g L R ↔ lam < g / (L - R) := by
  rw [passesP_iff_passes]; exact passes_iff_lt_ratio (by linarith)

theorem passesP_of_le (hg : 0 < g) (hlam : 0 ≤ lam) (h : L ≤ R) : PassesP lam g L R := by
  unfold PassesP; nlinarith

theorem passesP_add_transfer (τ : ℝ) : PassesP lam g (L + τ) (R + τ) ↔ PassesP lam g L R := by
  unfold PassesP; rw [mul_add, mul_add]; constructor <;> intro h <;> linarith

theorem passes_of_nonpos_loss (hg : 0 < g) (hlam : 0 ≤ lam) (hL : L ≤ 0) : Passes lam g L := by
  unfold Passes; nlinarith

theorem passes_scale {A : ℝ} (hA : 0 < A) : Passes lam (A * g) (A * L) ↔ Passes lam g L := by
  unfold Passes
  rw [show lam * (A * L) = A * (lam * L) by ring]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hA.le, fun h => mul_lt_mul_of_pos_left h hA⟩

theorem holds_iff' (hL : 0 < L) : (∀ lam, Admitted lam → Passes lam g L) ↔ 4 * L < g := by
  rw [holds_iff hL, lt_div_iff₀ hL]

theorem fails_iff' (hL : 0 < L) : (∀ lam, Admitted lam → ¬ Passes lam g L) ↔ g ≤ 103 / 100 * L := by
  rw [fails_iff hL, div_le_iff₀ hL]

theorem depends_iff' (hL : 0 < L) :
    ((∃ lam, Admitted lam ∧ Passes lam g L) ∧ (∃ lam, Admitted lam ∧ ¬ Passes lam g L)) ↔
      103 / 100 * L < g ∧ g ≤ 4 * L := by
  rw [depends_iff hL, lt_div_iff₀ hL, div_le_iff₀ hL]

theorem rect_holds_iff' (hL : 0 < L) : (∀ lam, Admitted lam → Passes lam (S + L) L) ↔ 3 * L < S := by
  rw [holds_iff' hL]; constructor <;> intro h <;> linarith

theorem rect_fails_iff' (hL : 0 < L) : (∀ lam, Admitted lam → ¬ Passes lam (S + L) L) ↔ 100 * S ≤ 3 * L := by
  rw [fails_iff' hL]; constructor <;> intro h <;> linarith

end Forms

section Quadratic

variable {lam a b c t : ℝ}

theorem quad_passes_iff (ht : 0 < t) :
    Passes lam (a * t - c * t ^ 2) (b * t ^ 2) ↔ lam * b * t + c * t < a := by
  unfold Passes
  constructor
  · intro h
    have h2 : (lam * b * t + c * t) * t < a * t := by nlinarith
    exact lt_of_mul_lt_mul_right h2 ht.le
  · intro h; nlinarith

theorem quad_some_passes (hlam : 0 ≤ lam) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ t, 0 < t ∧ Passes lam (a * t - c * t ^ 2) (b * t ^ 2) := by
  have hD : 0 < lam * b + c + 1 := by nlinarith [mul_nonneg hlam hb]
  have ht : 0 < a / (2 * (lam * b + c + 1)) := div_pos ha (by linarith)
  refine ⟨a / (2 * (lam * b + c + 1)), ht, ?_⟩
  rw [quad_passes_iff ht]
  have e : lam * b * (a / (2 * (lam * b + c + 1))) + c * (a / (2 * (lam * b + c + 1))) =
      (lam * b + c) * a / (2 * (lam * b + c + 1)) := by ring
  rw [e, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos ha hD]

theorem quad_joint_iff' (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Passes lam (a * (a / (2 * (b + c))) - c * (a / (2 * (b + c))) ^ 2) (b * (a / (2 * (b + c))) ^ 2) ↔
      lam * b < 2 * b + c := by
  have hbc : 0 < b + c := by linarith
  have ht : 0 < a / (2 * (b + c)) := div_pos ha (by linarith)
  rw [quad_passes_iff ht]
  have e : lam * b * (a / (2 * (b + c))) + c * (a / (2 * (b + c))) = (lam * b + c) * a / (2 * (b + c)) := by ring
  rw [e, div_lt_iff₀ (by linarith)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem quad_joint_passes_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Passes lam (a * (a / (2 * (b + c))) - c * (a / (2 * (b + c))) ^ 2) (b * (a / (2 * (b + c))) ^ 2) ↔
      lam < 2 + c / b := by
  rw [quad_joint_iff' ha hb hc]
  rw [show (2 : ℝ) + c / b = (2 * b + c) / b by rw [add_div, mul_div_assoc, div_self hb.ne', mul_one],
    lt_div_iff₀ hb]

theorem quad_joint_holds_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (∀ lam, Admitted lam →
      Passes lam (a * (a / (2 * (b + c))) - c * (a / (2 * (b + c))) ^ 2) (b * (a / (2 * (b + c))) ^ 2)) ↔
      2 * b < c := by
  constructor
  · intro h
    have := (quad_joint_iff' ha hb hc).1 (h 4 ⟨by norm_num, le_rfl⟩)
    linarith
  · intro h lam hl
    rw [quad_joint_iff' ha hb hc]
    nlinarith [hl.2]

theorem quad_joint_not_fails (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Passes (11 / 10) (a * (a / (2 * (b + c))) - c * (a / (2 * (b + c))) ^ 2) (b * (a / (2 * (b + c))) ^ 2) := by
  rw [quad_joint_iff' ha hb hc]; linarith

theorem v69_present_loss {V x₁ : ℝ} (hx : 2 * b * x₁ = V) (t : ℝ) :
    (V * x₁ - b * x₁ ^ 2) - (V * (x₁ - t) - b * (x₁ - t) ^ 2) = b * t ^ 2 := by
  linear_combination (-t) * hx

theorem v69_blocking_gain (e x₁ : ℝ) : (-e * (x₁ - t) ^ 2) - (-e * x₁ ^ 2) = (2 * e * x₁) * t - e * t ^ 2 := by ring

theorem v69_followon_gain (W q x₁ : ℝ) :
    W * (x₁ - t) * (1 - q * (x₁ - t)) - W * x₁ * (1 - q * x₁) = (W * (2 * q * x₁ - 1)) * t - (q * W) * t ^ 2 := by
  ring

theorem v69_blocking_joint_iff {e x₁ : ℝ} (he : 0 < e) (hx : 0 < x₁) (hb : 0 < b) :
    Passes lam ((2 * e * x₁) * ((2 * e * x₁) / (2 * (b + e))) - e * ((2 * e * x₁) / (2 * (b + e))) ^ 2)
      (b * ((2 * e * x₁) / (2 * (b + e))) ^ 2) ↔ lam < 2 + e / b :=
  quad_joint_passes_iff (mul_pos (mul_pos two_pos he) hx) hb he.le

theorem v69_followon_joint_iff {W q x₁ : ℝ} (hW : 0 < W) (hq : 0 ≤ q) (hqx : 1 < 2 * q * x₁) (hb : 0 < b) :
    Passes lam ((W * (2 * q * x₁ - 1)) * ((W * (2 * q * x₁ - 1)) / (2 * (b + q * W)))
        - (q * W) * ((W * (2 * q * x₁ - 1)) / (2 * (b + q * W))) ^ 2)
      (b * ((W * (2 * q * x₁ - 1)) / (2 * (b + q * W))) ^ 2) ↔ lam < 2 + q * W / b :=
  quad_joint_passes_iff (mul_pos hW (by linarith)) hb (mul_nonneg hq hW.le)

theorem m2_full_cap_iff {h : ℝ} (hh : 0 < h) :
    Passes lam (h * (h / (2 * (1 / 2 + 0))) - 0 * (h / (2 * (1 / 2 + 0))) ^ 2) (1 / 2 * (h / (2 * (1 / 2 + 0))) ^ 2) ↔
      lam < 2 := by
  rw [quad_joint_passes_iff hh (by norm_num) le_rfl]; norm_num

theorem m2_some_correction {h : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam) :
    ∃ t, 0 < t ∧ Passes lam (h * t - 0 * t ^ 2) (1 / 2 * t ^ 2) :=
  quad_some_passes hlam hh (by norm_num) le_rfl

end Quadratic

section Tort

noncomputable def tortGain (D b fL fF : ℝ) : ℝ := D / fL - b * D / fF

def tortLoss (D b e : ℝ) : ℝ := (1 - b) * D + e

theorem tort_ratio_ge {D b fL fF : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hL : 0 < fL) (hLF : fL ≤ fF) :
    tortLoss D b 0 / fL ≤ tortGain D b fL fF := by
  unfold tortLoss tortGain
  have h1 : b * D / fF ≤ b * D / fL := div_le_div_of_nonneg_left (mul_nonneg hb hD) hL hLF
  have e : ((1 - b) * D + 0) / fL = D / fL - b * D / fL := by ring
  rw [e]; linarith

theorem tort_passes_below {lam D b fL fF : ℝ} (hD : 0 < D) (hb : 0 ≤ b) (hb1 : b < 1) (hL : 0 < fL)
    (hLF : fL ≤ fF) (hlam : lam * fL < 1) : Passes lam (tortGain D b fL fF) (tortLoss D b 0) := by
  have h := tort_ratio_ge hD.le hb hL hLF
  have hpos : 0 < tortLoss D b 0 := by unfold tortLoss; nlinarith
  unfold Passes
  have : lam * tortLoss D b 0 < tortLoss D b 0 / fL := by
    rw [lt_div_iff₀ hL]; nlinarith
  linarith

theorem tort_holds_iff_share {D b fL fF : ℝ} (hD : 0 < D) :
    4 * tortLoss D b 0 < tortGain D b fL fF ↔ 4 - 1 / fL < b * (4 - 1 / fF) := by
  have e1 : tortGain D b fL fF = D * (1 / fL - b * (1 / fF)) := by unfold tortGain; ring
  have e2 : 4 * tortLoss D b 0 = D * (4 - 4 * b) := by unfold tortLoss; ring
  rw [e1, e2]
  generalize 1 / fL = X
  generalize 1 / fF = Y
  constructor
  · intro h; by_contra h'; have := not_lt.1 h'; nlinarith
  · intro h; nlinarith

theorem tort_b0_depends {fL fF : ℝ} (h1 : 43 / 100 ≤ fL) (h2 : fL ≤ 56 / 100) :
    ((∃ lam, Admitted lam ∧ Passes lam (tortGain 1 0 fL fF) (tortLoss 1 0 0)) ∧
      (∃ lam, Admitted lam ∧ ¬ Passes lam (tortGain 1 0 fL fF) (tortLoss 1 0 0))) := by
  have hL : (0 : ℝ) < tortLoss 1 0 0 := by unfold tortLoss; norm_num
  rw [depends_iff' hL]
  have e : tortGain 1 0 fL fF = 1 / fL := by unfold tortGain; ring
  have e' : tortLoss 1 0 0 = 1 := by unfold tortLoss; ring
  rw [e, e', lt_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith

theorem tort_central_holds_iff {b : ℝ} :
    4 * tortLoss 1 b 0 < tortGain 1 b (46 / 100) (89 / 100) ↔ 1869 / 2944 < b := by
  unfold tortLoss tortGain
  constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

end Tort

section Spectrum

variable {lam mean vmax v2 e : ℝ}

theorem lottery_split : (v2 - e) - (mean - (vmax - v2)) = vmax - e - mean := by ring

theorem lottery_purse_iff (hlam : 0 < lam) : PassesP lam 0 (mean - (vmax - v2)) (v2 - e) ↔ mean + e < vmax := by
  rw [passesP_purse_iff hlam]; constructor <;> intro h <;> linarith

theorem lottery_holds (h : mean + e < vmax) :
    ∀ lam, Admitted lam → PassesP lam 0 (mean - (vmax - v2)) (v2 - e) :=
  fun _ hl => (lottery_purse_iff (by linarith [hl.1])).2 h

theorem lottery_uniform_private_iff {n : ℝ} (hn : 1 < n) :
    Passes lam ((n - 1) / (n + 1)) (1 / 2 - (n / (n + 1) - (n - 1) / (n + 1))) ↔ lam < 2 := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hn1' : n + 1 ≠ 0 := hn1.ne'
  have eL : 1 / 2 - (n / (n + 1) - (n - 1) / (n + 1)) = (n - 1) / (2 * (n + 1)) := by
    rw [div_sub_div_same, show n - (n - 1) = (1 : ℝ) by ring, div_sub_div _ _ two_ne_zero hn1']
    congr 1; ring
  have eG : (n - 1) / (n + 1) = 2 * ((n - 1) / (2 * (n + 1))) := by
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  have hpos : 0 < (n - 1) / (2 * (n + 1)) := div_pos (by linarith) (by linarith)
  rw [eL, eG]
  unfold Passes
  constructor
  · intro h; by_contra h'; have := not_lt.1 h'; nlinarith
  · intro h; nlinarith

end Spectrum

section Fees

variable {lam J cp cd cs Δ : ℝ}

theorem fee_split : (J + cd + cs) - (J - cp + Δ) = -(Δ - cp - cd - cs) := by ring

theorem fee_passes_iff (h : cs < J - cp + Δ) :
    PassesP lam (J + cd) (J - cp + Δ) cs ↔ lam < (J + cd) / (J - cp + Δ - cs) :=
  passesP_iff_lt h

theorem fee_ratio_gt_one (h : cs < J - cp + Δ) (hneg : Δ < cp + cd + cs) : 1 < (J + cd) / (J - cp + Δ - cs) := by
  rw [one_lt_div (by linarith)]; linarith

theorem fee_tillinghast_not_holds (hΔ : 0 ≤ Δ) : ¬ PassesP 4 (65 + 35) (65 - 19 + Δ) 0 := by
  unfold PassesP; intro h; linarith

theorem fee_tillinghast_fails_iff (hΔ : 0 ≤ Δ) :
    (∀ lam, Admitted lam → ¬ PassesP lam (65 + 35) (65 - 19 + Δ) 0) ↔ 5262 / 103 ≤ Δ := by
  have hL : (0 : ℝ) < 65 - 19 + Δ - 0 := by linarith
  have e : ∀ lam, PassesP lam (65 + 35) (65 - 19 + Δ) 0 ↔ Passes lam (65 + 35) (65 - 19 + Δ - 0) :=
    fun _ => passesP_iff_passes
  simp only [e]
  rw [fails_iff' hL]; constructor <;> intro h <;> linarith

theorem fee_tillinghast_depends :
    (∃ lam, Admitted lam ∧ PassesP lam (65 + 35) (65 - 19 + 0) 0) ∧
      (∃ lam, Admitted lam ∧ ¬ PassesP lam (65 + 35) (65 - 19 + 0) 0) := by
  refine ⟨⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨3, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · unfold PassesP; norm_num
  · unfold PassesP; norm_num

end Fees

section Borders

variable {lam k a d nA nB : ℝ}

noncomputable def gainA (k nA nB : ℝ) : ℝ := k - k * nA / (nA + nB)

noncomputable def lossB (k a d nA nB : ℝ) : ℝ := a * d * nB - (k - k * nB / (nA + nB))

theorem union_split (hN : 0 < nA + nB) : gainA k nA nB - lossB k a d nA nB = k - a * d * nB := by
  unfold gainA lossB
  have : k * nA / (nA + nB) + k * nB / (nA + nB) = k := by
    rw [← add_div, ← mul_add, mul_div_assoc, div_self hN.ne', mul_one]
  linarith

theorem union_passes_iff (hN : 0 < nA + nB) (hL : 0 < lossB k a d nA nB) :
    Passes lam (gainA k nA nB) (lossB k a d nA nB) ↔ lam < 1 + (k - a * d * nB) / lossB k a d nA nB := by
  have : gainA k nA nB = (k - a * d * nB) + lossB k a d nA nB := by linarith [union_split (k := k) (a := a) (d := d) hN]
  rw [this]; exact passes_total_iff hL

theorem union_no_loser (hg : 0 < gainA k nA nB) (hlam : 0 ≤ lam) (h : lossB k a d nA nB ≤ 0) :
    Passes lam (gainA k nA nB) (lossB k a d nA nB) :=
  passes_of_nonpos_loss hg hlam h

theorem mandate_unworthy_iff {v c : ℝ} (hlam : 0 < lam) : Passes lam (lam * c) v ↔ v < c := by
  unfold Passes
  constructor
  · intro h; by_contra h'; have := not_lt.1 h'; nlinarith
  · intro h; nlinarith

theorem mandate_shift_fails {c : ℝ} (hlam : 1 < lam) (hc : 0 < c) : ¬ Passes lam (lam * c) (lam * c) := by
  unfold Passes; intro h; nlinarith [mul_pos (by linarith : (0:ℝ) < lam) hc]

end Borders

section Transfers

variable {lam k Δ B L : ℝ}

theorem carriage_passes_iff (hlam : 0 < lam) (hΔ : 0 < Δ) : Passes lam (lam * Δ) (k * Δ) ↔ k < 1 := by
  unfold Passes
  constructor
  · intro h; by_contra h'; have := not_lt.1 h'; nlinarith [mul_pos hlam hΔ]
  · intro h; nlinarith [mul_pos hlam hΔ]

theorem carriage_below_never {t : ℝ} (hlam : 1 ≤ lam) (hk : k ≤ 1) (ht : 0 < t) : ¬ Passes lam (k * t) (lam * t) := by
  unfold Passes; intro h
  nlinarith [mul_le_mul_of_nonneg_right hlam ht.le, mul_le_mul_of_nonneg_right hk ht.le,
    mul_nonneg (sub_nonneg.2 hlam) (mul_nonneg (by linarith : (0:ℝ) ≤ lam) ht.le)]

theorem m45_passes_iff (hL : 0 < L) : Passes lam (B + L) L ↔ lam < 1 + B / L := passes_total_iff hL

theorem m45_text_is_lambda_one : Passes 1 (B + L) L ↔ 0 < B := by
  unfold Passes; constructor <;> intro h <;> linarith

theorem m45_positive_net_fails : ∀ lam, Admitted lam → ¬ Passes lam (3 + 100) 100 := by
  intro lam hl h; unfold Passes at h; linarith [hl.1]

theorem relief_holds {ι : Type*} {U : Finset ι} {v : ι → ℝ} {p s : ℝ} (hlam : 0 < lam) (hU : U.Nonempty)
    (hv : ∀ i ∈ U, v i < p) : PassesP lam 0 (∑ i ∈ U, (v i - (p - s))) (∑ _i ∈ U, s) := by
  rw [passesP_purse_iff hlam]
  exact Finset.sum_lt_sum_of_nonempty hU fun i hi => by linarith [hv i hi]

end Transfers

section Regulation

variable {lam ρ H c R s Es : ℝ}

theorem m49a_split : (1 - ρ) * H - (c + R - ρ * H - s) = H + s - c - R := by ring

theorem m49a_passes_iff (hL : 0 < c + R - ρ * H - s) :
    Passes lam ((1 - ρ) * H) (c + R - ρ * H - s) ↔ lam < 1 + (H + s - c - R) / (c + R - ρ * H - s) := by
  rw [show (1 - ρ) * H = (H + s - c - R) + (c + R - ρ * H - s) by ring]; exact passes_total_iff hL

theorem m49a_no_loser (hg : 0 < (1 - ρ) * H) (hlam : 0 ≤ lam) (h : c + R ≤ ρ * H + s) :
    Passes lam ((1 - ρ) * H) (c + R - ρ * H - s) :=
  passes_of_nonpos_loss hg hlam (by linarith)

theorem m49b_general_revenue_iff (hR : 0 < R) : PassesP lam Es 0 (-R) ↔ lam < Es / R := by
  rw [passesP_iff_passes, zero_sub, neg_neg]; exact passes_iff_lt_ratio hR

theorem m49b_fee_holds (hlam : 0 ≤ lam) (h : R < Es) : Passes lam (Es - R) 0 :=
  passes_of_nonpos_loss (by linarith) hlam le_rfl

theorem deposit_passes_iff {ι : Type*} {U : Finset ι} {r : ι → ℝ} {h : ℝ} (hr : 0 < ∑ i ∈ U, r i) :
    Passes lam (∑ _i ∈ U, h) (∑ i ∈ U, r i) ↔ lam < (∑ _i ∈ U, h) / ∑ i ∈ U, r i :=
  passes_iff_lt_ratio hr

theorem deposit_ratio_gt_one {ι : Type*} {U : Finset ι} {r : ι → ℝ} {h : ℝ} (hU : U.Nonempty)
    (hr : 0 < ∑ i ∈ U, r i) (hrh : ∀ i ∈ U, r i < h) : 1 < (∑ _i ∈ U, h) / ∑ i ∈ U, r i := by
  rw [one_lt_div hr]; exact Finset.sum_lt_sum_of_nonempty hU hrh

theorem disclosure_split {πx πs cx cxs P : ℝ} :
    (πx * H - P) - ((cxs + πs * H) - (cx + P)) = (cx + πx * H) - (cxs + πs * H) := by ring

theorem disclosure_no_loser {πx πs cx cxs P : ℝ} (hP : P = πx * H) (heff : cxs + πs * H < cx + πx * H) :
    (cxs + πs * H) - (cx + P) < 0 := by rw [hP]; linarith

end Regulation

section Named

variable {lam : ℝ}

theorem water_trade_passes_iff {a b' q ℓ : ℝ} (hℓ : 0 < ℓ) :
    Passes lam ((b' - a) * q + ℓ) ℓ ↔ lam < 1 + (b' - a) * q / ℓ := passes_total_iff hℓ

theorem water_nonuse_passes_iff {w J : ℝ} (hJ : 0 < J) : Passes lam (w + J) J ↔ lam < 1 + w / J :=
  passes_total_iff hJ

theorem jointcost_expost_iff {c c' : ℝ} (hc' : 0 < c') : Passes lam c c' ↔ lam < c / c' := passes_iff_lt_ratio hc'

theorem jointcost_priced {c c' p : ℝ} (hlam : 0 ≤ lam) (h1 : c' ≤ p) (h2 : p ≤ c) (hlt : c' < c) :
    0 ≤ c - p ∧ 0 ≤ p - c' ∧ Passes lam ((c - p) + (p - c')) 0 :=
  ⟨by linarith, by linarith, passes_of_nonpos_loss (by linarith) hlam le_rfl⟩

theorem jointcost_reciprocal {c c' : ℝ} (hlam : 0 ≤ lam) (hlt : c' < c) :
    (c - c') / 2 + (c - c') / 2 = c - c' ∧ Passes lam (c - c') 0 :=
  ⟨by ring, passes_of_nonpos_loss (by linarith) hlam le_rfl⟩

theorem agreed_sum_passes_iff {P D S : ℝ} (h : D < P) : Passes lam (S + (P - D)) (P - D) ↔ lam < 1 + S / (P - D) :=
  passes_total_iff (by linarith)

theorem ordinary_course_passes_iff {N c₀ πv m : ℝ} (hL : 0 < πv + m) :
    Passes lam (N * c₀ + πv) (πv + m) ↔ lam < (N * c₀ + πv) / (πv + m) := passes_iff_lt_ratio hL

theorem collection_passes_iff {h ΔR κ : ℝ} (hL : 0 < ΔR + κ) :
    Passes lam (h + ΔR) (ΔR + κ) ↔ lam < (h + ΔR) / (ΔR + κ) := passes_iff_lt_ratio hL

theorem proxy_passes_iff {Θ P : ℝ} (hP : 0 < P) : Passes lam (Θ + P) P ↔ lam < 1 + Θ / P := passes_total_iff hP

end Named

end Lex.NoLossRows
