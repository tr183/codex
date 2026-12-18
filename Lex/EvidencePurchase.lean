import Mathlib

namespace Lex
namespace EvidencePurchase

def budget (C : ℚ) : ℚ := 29 / 3 - 2 * C / 3

def maxGap (lo hi C : ℚ) : ℚ := 2 * lo + hi * (budget C - 6)

theorem maxGap_bound (lo hi C w₁ w₂ v₁ v₂ : ℚ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) (h1 : 4 ≤ w₁)
    (hb : w₁ + w₂ ≤ budget C) (hv1 : 2 ≤ v₁) (hv2 : 2 ≤ v₂) :
    lo * (w₁ - v₁) + hi * (w₂ - v₂) ≤ maxGap lo hi C := by
  unfold maxGap
  nlinarith [mul_nonneg hlo (by linarith : (0:ℚ) ≤ v₁ - 2), mul_nonneg (le_trans hlo hle) (by linarith : (0:ℚ) ≤ v₂ - 2),
    mul_nonneg (sub_nonneg.2 hle) (by linarith : (0:ℚ) ≤ w₁ - 4), mul_nonneg (le_trans hlo hle)
      (by linarith : (0:ℚ) ≤ budget C - w₁ - w₂)]

def rows : List (ℚ × ℚ × ℚ) :=
  [(1/2, 1/2, 0), (1/2, 7/10, 1/14), (1/2, 3/4, 1/8), (1/2, 19/20, 11/56), (7/10, 7/10, 1/7),
   (7/10, 3/4, 11/56), (7/10, 19/20, 15/56), (3/4, 3/4, 1/4), (3/4, 19/20, 9/28), (19/20, 19/20, 11/28)]

theorem row_values :
    rows.map (fun r => maxGap r.1 r.2.1 r.2.2) =
      [17/6, 53/15, 59/16, 2441/560, 39/10, 2269/560, 7919/1680, 33/8, 803/168, 4313/840] := by
  norm_num [rows, maxGap, budget]

theorem rows_below_line1 : ∀ r ∈ rows, maxGap r.1 r.2.1 r.2.2 ≤ 17/6 + 49/5 * r.2.2 := by
  intro r hr; simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst h <;> norm_num [maxGap, budget]

theorem rows_below_line2 : ∀ r ∈ rows, maxGap r.1 r.2.1 r.2.2 ≤ 9001/2940 + 1387/210 * r.2.2 := by
  intro r hr; simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst h <;> norm_num [maxGap, budget]

theorem mixture_below {ι : Type*} (s : Finset ι) (w g C : ι → ℚ) (α β : ℚ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (hrow : ∀ i ∈ s, g i ≤ α + β * C i) :
    ∑ i ∈ s, w i * g i ≤ α + β * ∑ i ∈ s, w i * C i := by
  calc ∑ i ∈ s, w i * g i ≤ ∑ i ∈ s, w i * (α + β * C i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)
    _ = α * ∑ i ∈ s, w i + β * ∑ i ∈ s, w i * C i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = α + β * ∑ i ∈ s, w i * C i := by rw [hs, mul_one]

theorem cost_lower (g C : ℚ) (hline : g ≤ 9001/2940 + 1387/210 * C) (hneed : 15/4 ≤ g) : 1012/9709 ≤ C := by
  linarith

theorem rival_gap :
    ((1 - 364/1387) * (7/10 * (118/21 - 2)) + 364/1387 * (19/20 * (155/28 - 2)) + 1/2 * (4 - 2)) / 2
      = (15/8 : ℚ) ∧ budget (1/14) - 4 = 118/21 ∧ budget (11/56) - 4 = 155/28 := by
  norm_num [budget]

theorem rival_cost : ((1 - 364/1387) * (1/14) + 364/1387 * (11/56) : ℚ) = 1012/9709 := by norm_num

theorem rival_low : (4 - 11/4 : ℚ) = 5/4 ∧ (37/4 - 3/2 * (118/21) - 1/14 : ℚ) = 3/4 := by norm_num

theorem protected_gap :
    (9/31 * (1/2 * (19/4 - 2) + 7/10 * (409/84 - 2)) + 22/31 * (2 * (7/10 * (67/14 - 2))) : ℚ) = 15/4 := by
  norm_num

theorem protected_cost : (9/31 * (1/14) + 22/31 * (1/7) : ℚ) = 53/434 := by norm_num

theorem protected_positions :
    (19/4 - 11/4 : ℚ) = 2 ∧ (2 : ℚ) ≤ 409/84 - 11/4 ∧ (2 : ℚ) ≤ 67/14 - 11/4 ∧
    (37/4 - 3/2 * (19/4) - 1/8 : ℚ) = 2 ∧ (37/4 - 3/2 * (409/84) - 1/14 + 1/8 : ℚ) = 2 ∧
    (37/4 - 3/2 * (67/14) - 1/14 : ℚ) = 2 := by norm_num

theorem rival_beats_protected :
    (29/6 - (53/434)/3 : ℚ) = 1040/217 ∧ (29/6 - (1012/9709)/3 : ℚ) = 93179/19418 ∧
    (1040/217 : ℚ) < 93179/19418 := by norm_num

theorem threshold_iff (p : ℚ) (hp : 0 < p) : 3 / (2 * p) ≤ 2441/560 ↔ 840/2441 ≤ p := by
  rw [div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem exposure_positions (C : ℚ) (hC : C ≤ 1/4) :
    (4 - 11/4 + 3/4 : ℚ) = 2 ∧ 2 ≤ budget C - 4 - 11/4 - 3/4 ∧ (37/4 - 3/2 * 4 - 5/4 : ℚ) = 2 ∧
    37/4 - 3/2 * (budget C - 4) - C + 5/4 = 2 ∧ (2 - 2 - 3/4 : ℚ) = -3/4 := by
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · unfold budget; linarith
  · unfold budget; ring

def dRes (b : ℚ) : ℚ := 29/6 - 2 * b / 3

theorem early_beaten_iff (b : ℚ) : dRes b < 93179/19418 ↔ 506/9709 < b := by
  unfold dRes; constructor <;> intro h <;> linarith

theorem early_margin :
    dRes (1/20) = 24/5 ∧ 2/5 * (7/10 * (dRes (1/20) - 2)) - 3/4 = 17/500 ∧ dRes (1/20) - 11/4 = 41/20 ∧
    37/4 - 3/2 * dRes (1/20) - 1/20 = 2 := by norm_num [dRes]

theorem early_floor_risk : 2 * (7/10 * (dRes 0 - 2)) = 3 / (2 * (45/119 : ℚ)) := by norm_num [dRes]

theorem late_slope_iff (b : ℚ) (hb : 0 < b) :
    49/5 ≤ (2 * (7/10 * (dRes b - 2)) - 17/6) / (2 * b) ↔ b ≤ 17/308 := by
  unfold dRes
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem late_draw :
    (15/8 - 17/12) / (7/10 * (dRes (17/308) - 2) - 17/12) = (605/714 : ℚ) ∧
    (605/714 : ℚ) * (17/308) = 55/1176 ∧ (1 : ℚ) - (17/308) / (1/14) = 5/22 := by norm_num [dRes]

theorem crossing : (105/1387 : ℚ) * (3 / (2 * (4851/12259)) - 9001/2940) = 17/308 := by norm_num

theorem late_leak : (2/5 : ℚ) * (17/12) - 3/4 = -11/60 := by norm_num

theorem common_lower (x y gA gP : ℚ) (hA2 : gA ≤ 13/8 + 7/2 * x)
    (hP : gP ≤ 9001/5880 + 1387/210 * y) (hlo : 15/8 ≤ 4/5 * gA + 1/5 * gP) :
    1976/30289 ≤ (1 - 2608/12981) * (4/5 * x + 1/5 * y) + 2608/12981 * (1/5 * x + 4/5 * y) := by
  linarith

theorem common_lower_max (x y gA gP : ℚ) (hA2 : gA ≤ 13/8 + 7/2 * x)
    (hP : gP ≤ 9001/5880 + 1387/210 * y) (hlo : 15/8 ≤ 4/5 * gA + 1/5 * gP) :
    1976/30289 ≤ 4/5 * x + 1/5 * y ∨ 1976/30289 ≤ 1/5 * x + 4/5 * y := by
  have := common_lower x y gA gP hA2 hP hlo
  by_contra h; rw [not_or, not_le, not_le] at h; nlinarith [h.1, h.2]

theorem known_lower (x y gA gP : ℚ) (hA1 : gA ≤ 17/12 + 41/6 * x) (hA2 : gA ≤ 13/8 + 7/2 * x)
    (hP : gP ≤ 9001/5880 + 1387/210 * y) (hlo : 15/8 ≤ 4/5 * gA + 1/5 * gP) :
    3117/48545 ≤ 4/5 * x + 1/5 * y := by
  linarith

theorem known_attained :
    let th : ℚ := 784/1387
    4/5 * (1/16) + 1/5 * ((1 - th) * (1/28) + th * (11/112)) = (3117/48545 : ℚ) ∧
    4/5 * (59/32) + 1/5 * ((1 - th) * (53/30) + th * (2441/1120)) = (15/8 : ℚ) := by norm_num

theorem common_attained :
    (1327/30289 * (1/4) + (1 - 1327/30289) * (1/8)) / 2 = (1976/30289 : ℚ) ∧
    (2044/4327 * (11/56) + (1 - 2044/4327) * (1/14)) / 2 = (1976/30289 : ℚ) ∧
    (1327/30289 * (33/8) + (1 - 1327/30289) * (59/16)) / 2 = (64155/34616 : ℚ) ∧
    (2044/4327 * (2441/560) + (1 - 2044/4327) * (53/15)) / 2 = (67905/34616 : ℚ) ∧
    4/5 * (64155/34616 : ℚ) + 1/5 * (67905/34616) = 15/8 := by norm_num

theorem quote_between : (3117/48545 : ℚ) < 13/200 ∧ (13/200 : ℚ) < 1976/30289 := by norm_num

def theta2 (r : ℚ) : ℚ :=
  41069/55480 * (1 - r) ^ 2 + 13329/55480 * (2 * r * (1 - r)) + 2533/6935 * r ^ 2

theorem bernstein (r : ℚ) : theta2 r = 784/1387 - 3/4 * (r - 1/5) + 5/8 * (r - 1/5) ^ 2 := by
  unfold theta2; ring

def cost (r θ : ℚ) : ℚ := 1/16 + r * (θ - 3/7) / 16
def gap (r θ : ℚ) : ℚ := 59/32 + r * (53/30 - 59/32 + 1387/3360 * θ)

theorem theta2_prob (r : ℚ) (h0 : 1/5 ≤ r) (h1 : r ≤ 4/5) : 0 ≤ theta2 r ∧ theta2 r ≤ 1 := by
  rw [bernstein]; constructor <;> nlinarith [sq_nonneg (r - 1/5)]

theorem two_obs_cost (r : ℚ) (h0 : 1/5 ≤ r) (h1 : r ≤ 4/5) : cost r (theta2 r) ≤ 3117/48545 := by
  rw [bernstein]; unfold cost
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)) (sub_nonneg.2 h1)]

theorem two_obs_saves (r : ℚ) (h0 : 1/5 < r) (h1 : r ≤ 4/5) : cost r (theta2 r) < 3117/48545 := by
  rw [bernstein]; unfold cost
  nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 h0), mul_nonneg (le_of_lt (sub_pos.2 h0)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (le_of_lt (sub_pos.2 h0)) (le_of_lt (sub_pos.2 h0))) (sub_nonneg.2 h1)]

theorem two_obs_gap (r : ℚ) (h0 : 1/5 ≤ r) (h1 : r ≤ 4/5) : 15/8 ≤ gap r (theta2 r) := by
  rw [bernstein]; unfold gap
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)) (sub_nonneg.2 h0)]

theorem one_obs_fails (s : ℚ) (hs : s ≤ -(5 * 1327) / 9709) :
    let th := 784/1387 + s * (4/5 - 1/5)
    th ≤ 1507/9709 ∧ gap (4/5) th < 15/8 ∧ 0 < 8 * (cost (4/5) th - 3117/48545) + 3 * (15/8 - gap (4/5) th) := by
  intro th
  have hth : th ≤ 1507/9709 := by simp only [th]; linarith
  refine ⟨hth, ?_, ?_⟩
  · unfold gap; linarith
  · unfold cost gap; linarith

theorem one_obs_slope (s : ℚ) (h : ∀ ε : ℚ, 0 < ε → ε ≤ 1/10 →
      cost (1/5 + ε) (784/1387 + s * ε) ≤ 3117/48545) : s ≤ -(5 * 1327) / 9709 := by
  by_contra hs; rw [not_le] at hs
  have he0 : 0 < s + 5 * 1327 / 9709 := by linarith
  set e := s + 5 * 1327 / 9709 with he
  set ε := min (1/10) (e / (16 * (|s| + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1/10 := min_le_left _ _
  have hε2 : ε ≤ e / (16 * (|s| + 1)) := min_le_right _ _
  have hc := h ε hε0 hε1
  have key : ε * (16 * (|s| + 1)) ≤ e := by rwa [le_div_iff₀ (by positivity)] at hε2
  have hsε : -(|s| * ε) ≤ s * ε := by nlinarith [neg_abs_le s]
  have hpos : 0 < e / 5 + s * ε := by nlinarith [abs_nonneg s]
  have hprod : 0 < ε * (e / 5 + s * ε) := mul_pos hε0 hpos
  have hid : cost (1/5 + ε) (784/1387 + s * ε) = 3117/48545 + ε * (e / 5 + s * ε) / 16 := by
    unfold cost; rw [he]; ring
  rw [hid] at hc
  linarith

theorem copy_shift (r ρ : ℚ) :
    41069/55480 * (ρ * (1 - r) + (1 - ρ) * (1 - r) ^ 2) + 13329/55480 * ((1 - ρ) * (2 * r * (1 - r)))
      + 2533/6935 * (ρ * r + (1 - ρ) * r ^ 2) = theta2 r + 5/8 * ρ * r * (1 - r) := by
  unfold theta2; ring

theorem copy_cost (ρ : ℚ) : cost (1/5) (theta2 (1/5) + 5/8 * ρ * (1/5) * (1 - 1/5)) = 3117/48545 + ρ / 800 := by
  unfold cost theta2; ring

theorem copy_correct (r ρ : ℚ) (hρ : ρ ≠ 1) :
    41069/55480 * (ρ * (1 - r) + (1 - ρ) * (1 - r) ^ 2)
      + (13329/55480 - ρ * (41069/55480 + 2533/6935) / 2) / (1 - ρ) * ((1 - ρ) * (2 * r * (1 - r)))
      + 2533/6935 * (ρ * r + (1 - ρ) * r ^ 2) = theta2 r := by
  have : (1 - ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  unfold theta2; field_simp; ring

theorem copy_limit (ρ : ℚ) (hρ : ρ < 1) :
    0 ≤ (13329/55480 - ρ * (41069/55480 + 2533/6935) / 2) / (1 - ρ) ↔ ρ ≤ 26658/61333 := by
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith
  · intro h; left; constructor <;> linarith

theorem imitation_shortfall : 4 * (11/2 : ℚ) - (12 + 29/3) = 1/3 ∧ (19/4 - 11/4 : ℚ) = 2 := by norm_num

end EvidencePurchase
end Lex
