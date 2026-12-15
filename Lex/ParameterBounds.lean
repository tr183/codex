import Mathlib

namespace Lex.ParameterBounds

noncomputable def topRate (a e : ℝ) : ℝ := 1 / (1 + a * e)

theorem topRate_anti {a₀ a e₀ e : ℝ} (ha₀ : 0 ≤ a₀) (he₀ : 0 ≤ e₀) (ha : a₀ ≤ a) (he : e₀ ≤ e) :
    topRate a e ≤ topRate a₀ e₀ := by
  unfold topRate
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith [mul_le_mul ha he he₀ (le_trans ha₀ ha)]

theorem topRate_box {a e : ℝ} (ha : 3 / 2 ≤ a ∧ a ≤ 3) (he : 3 / 25 ≤ e ∧ e ≤ 2 / 5) :
    5 / 11 ≤ topRate a e ∧ topRate a e ≤ 50 / 59 := by
  constructor
  · have h := topRate_anti (a₀ := a) (e₀ := e) (a := 3) (e := 2 / 5) (by linarith) (by linarith) ha.2 he.2
    have : topRate 3 (2 / 5) = 5 / 11 := by unfold topRate; norm_num
    linarith
  · have h := topRate_anti (a₀ := 3 / 2) (e₀ := 3 / 25) (a := a) (e := e) (by norm_num) (by norm_num) ha.1 he.1
    have : topRate (3 / 2) (3 / 25) = 50 / 59 := by unfold topRate; norm_num
    linarith

theorem topRate_lawful_iff {a e t : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    t ≤ topRate a e ↔ t * (1 + a * e) ≤ 1 := by
  unfold topRate
  have hp : 0 < 1 + a * e := by positivity
  rw [le_div_iff₀ hp]

theorem topRate_55_flips :
    (11 / 20 : ℝ) ≤ topRate (3 / 2) (3 / 25) ∧ ¬ ((11 / 20 : ℝ) ≤ topRate 3 (2 / 5)) := by
  unfold topRate; norm_num

theorem topRate_55_us {a e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 8 / 5) (he : 0 ≤ e) (he' : e ≤ 2 / 5) :
    (11 / 20 : ℝ) ≤ topRate a e := by
  rw [topRate_lawful_iff ha he]
  nlinarith [mul_le_mul ha' he' he (by norm_num : (0 : ℝ) ≤ 8 / 5)]

noncomputable def share (x d : ℝ) : ℝ := x / (x + d)

theorem share_mono_left {x₀ x d : ℝ} (hx₀ : 0 ≤ x₀) (hd : 0 < d) (hx : x₀ ≤ x) :
    share x₀ d ≤ share x d := by
  unfold share
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem share_anti_right {x d₀ d : ℝ} (hx : 0 ≤ x) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) :
    share x d ≤ share x d₀ := by
  unfold share
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem share_mem_unit {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) : 0 ≤ share x d ∧ share x d ≤ 1 := by
  unfold share
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

theorem default_share_le_half {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : share s 1 ≤ 1 / 2 := by
  unfold share
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem charge_mem {h f r : ℝ} (hf : f ≤ h) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f ≤ h - r * (h - f) ∧ h - r * (h - f) ≤ h := by
  constructor <;> nlinarith

noncomputable def abuseBound (h A : ℝ) : ℝ := h / (h + A)

theorem abuse_lt_half_iff {h A : ℝ} (hh : 0 < h) (hA : 0 < A) : abuseBound h A < 1 / 2 ↔ h < A := by
  unfold abuseBound
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro H <;> linarith

theorem abuse_anti {h A₀ A : ℝ} (hh : 0 < h) (hA₀ : 0 < A₀) (hA : A₀ ≤ A) :
    abuseBound h A ≤ abuseBound h A₀ := by
  unfold abuseBound
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

noncomputable def reviewThreshold (e r : ℝ) : ℝ := e * r / (1 - e)

theorem review_gain_iff {e r e' : ℝ} (he : e < 1) :
    0 < e * r - (1 - e) * e' ↔ e' < reviewThreshold e r := by
  unfold reviewThreshold
  have hp : 0 < 1 - e := by linarith
  rw [lt_div_iff₀ hp]
  constructor <;> intro H <;> linarith

theorem review_gain_iff_share {e r e' S : ℝ} (hS : S = e * r + (1 - e) * e') :
    0 < e * r - (1 - e) * e' ↔ S < 2 * (e * r) := by
  subst hS
  constructor <;> intro H <;> linarith

theorem reviewThreshold_mono {e₀ e r₀ r : ℝ} (he₀ : 0 ≤ e₀) (he : e₀ ≤ e) (he1 : e < 1) (hr₀ : 0 ≤ r₀)
    (hr : r₀ ≤ r) : reviewThreshold e₀ r₀ ≤ reviewThreshold e r := by
  unfold reviewThreshold
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : e₀ * r₀ ≤ e * r := mul_le_mul he hr hr₀ (by linarith)
  nlinarith [mul_nonneg he₀ hr₀, mul_le_mul_of_nonneg_left he (mul_nonneg he₀ hr₀)]

theorem reviewThreshold_box {e r : ℝ} (he : 3 / 100 ≤ e ∧ e ≤ 1 / 10) (hr : 3 / 10 ≤ r ∧ r ≤ 9 / 10) :
    9 / 970 ≤ reviewThreshold e r ∧ reviewThreshold e r ≤ 1 / 10 := by
  constructor
  · have h := reviewThreshold_mono (e₀ := 3 / 100) (r₀ := 3 / 10) (by norm_num) he.1 (by linarith)
      (by norm_num) hr.1
    have : reviewThreshold (3 / 100) (3 / 10) = 9 / 970 := by unfold reviewThreshold; norm_num
    linarith
  · have h := reviewThreshold_mono (e₀ := e) (r₀ := r) (e := 1 / 10) (r := 9 / 10) (by linarith) he.2
      (by norm_num) (by linarith) hr.2
    have : reviewThreshold (1 / 10) (9 / 10) = 1 / 10 := by unfold reviewThreshold; norm_num
    linarith

def benchGain (q : ℝ) : ℝ := q * (1 - q) * (2 * q - 1)

theorem benchGain_le {q : ℝ} (hq : 1 / 2 ≤ q) (_hq1 : q ≤ 1) : benchGain q ≤ 77 / 800 := by
  unfold benchGain

  have hx : 0 ≤ 2 * q - 1 := by linarith
  nlinarith [mul_nonneg (sq_nonneg (2 * q - 1 - 2887 / 5000)) (by linarith : (0 : ℝ) ≤ 2 * q - 1 + 2887 / 2500)]

theorem benchGain_anti {x y : ℝ} (hx : 4 / 5 ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) : benchGain y ≤ benchGain x := by
  unfold benchGain
  have key : 0 ≤ 2 * (x ^ 2 + x * y + y ^ 2) - 3 * (x + y) + 1 := by nlinarith
  have hd : benchGain x - benchGain y = (y - x) * (2 * (x ^ 2 + x * y + y ^ 2) - 3 * (x + y) + 1) := by
    unfold benchGain; ring
  unfold benchGain at hd
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y - x) key]

theorem agreement_inverts {q : ℝ} (hq : 1 / 2 ≤ q) (hA : 77 / 100 ≤ q ^ 2 + (1 - q) ^ 2)
    (hA' : q ^ 2 + (1 - q) ^ 2 ≤ 4 / 5) : 867 / 1000 ≤ q ∧ q ≤ 888 / 1000 := by
  constructor
  · by_contra H0
    have H := lt_of_not_ge H0
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 H) (by linarith : (0 : ℝ) < q - 133 / 1000)]
  · by_contra H0
    have H := lt_of_not_ge H0
    nlinarith [mul_pos (sub_pos.2 H) (by linarith : (0 : ℝ) < q - 112 / 1000)]

theorem benchGain_box {q : ℝ} (hq : 867 / 1000 ≤ q) (hq' : q ≤ 888 / 1000) :
    77 / 1000 ≤ benchGain q ∧ benchGain q ≤ 85 / 1000 := by
  constructor
  · have h := benchGain_anti (x := q) (y := 888 / 1000) (by linarith) hq' (by norm_num)
    have : (77 / 1000 : ℝ) ≤ benchGain (888 / 1000) := by unfold benchGain; norm_num
    linarith
  · have h := benchGain_anti (x := 867 / 1000) (y := q) (by norm_num) hq (by linarith)
    have : benchGain (867 / 1000) ≤ (85 / 1000 : ℝ) := by unfold benchGain; norm_num
    linarith

theorem fine_anti_pi {G K c π₀ π : ℝ} (hG : 0 ≤ G) (hc : 0 < c) (hπ₀ : 0 < π₀) (hπ : π₀ ≤ π) :
    (G / π - K) / c ≤ (G / π₀ - K) / c := by
  apply div_le_div_of_nonneg_right _ hc.le
  have : G / π ≤ G / π₀ := div_le_div_of_nonneg_left hG hπ₀ hπ
  linarith

theorem fine_anti_c {X c₀ c : ℝ} (hX : 0 ≤ X) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) : X / c ≤ X / c₀ :=
  div_le_div_of_nonneg_left hX hc₀ hc

noncomputable def kstar (Rs Rh θ : ℝ) : ℝ := 1 - (Rs - θ * Rh) / (1 - θ)

theorem kstar_mono {Rs Rh θ₀ θ : ℝ} (hR : Rs < Rh) (_hθ₀ : 0 ≤ θ₀) (hθ : θ₀ ≤ θ) (hθ1 : θ < 1) :
    kstar Rs Rh θ₀ ≤ kstar Rs Rh θ := by
  unfold kstar
  have h0 : 0 < 1 - θ₀ := by linarith
  have h1 : 0 < 1 - θ := by linarith
  have : (Rs - θ * Rh) / (1 - θ) ≤ (Rs - θ₀ * Rh) / (1 - θ₀) := by
    rw [div_le_div_iff₀ h1 h0]
    nlinarith [mul_le_mul_of_nonneg_left hθ (by linarith : (0 : ℝ) ≤ Rh - Rs)]
  linarith

theorem refuge_clause_iff {x n : ℝ} (hn : 0 ≤ n) :
    (∀ εN εR : ℝ, 0 ≤ εN → εN ≤ n → 0 ≤ εR → 1 + εN < (x - 1) * (1 + εR)) ↔ 2 + n < x := by
  constructor
  · intro H
    have := H n 0 hn le_rfl le_rfl
    linarith
  · intro hx εN εR _ hN hR
    nlinarith

theorem pq_le_quarter (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

theorem emergency_ratio_gt_one {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2) : 1 < (1 - p) / p := by
  rw [lt_div_iff₀ hp]; linarith

theorem term_ratio_sq_gt_two {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2) : 2 < 1 / p := by
  rw [lt_div_iff₀ hp]; linarith

theorem termlimit_le_half {m : ℝ} (hm : 1 ≤ m) : 1 / (m + 1) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num); linarith

end Lex.ParameterBounds
