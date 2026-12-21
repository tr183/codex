import Lex.Basic

namespace Lex.JointTaxLabour

def Admitted (lam : ℝ) : Prop := 103 / 100 ≤ lam ∧ lam ≤ 4

noncomputable def net (G t r z : ℝ) : ℝ := (1 - t) * z + max (G - r * z) 0

theorem net_phase {G t r z : ℝ} (h : r * z ≤ G) : net G t r z = G + (1 - (t + r)) * z := by
  unfold net; rw [max_eq_left (by linarith)]; ring

theorem net_beyond {G t r z : ℝ} (h : G ≤ r * z) : net G t r z = (1 - t) * z := by
  unfold net; rw [max_eq_right (by linarith)]; ring

noncomputable def util (G τ w k h : ℝ) : ℝ := G + (1 - τ) * w * h - h ^ 2 / (2 * k)

theorem util_le_best {G τ w k : ℝ} (hk : 0 < k) (h : ℝ) :
    util G τ w k h ≤ util G τ w k (k * (1 - τ) * w) := by
  have e : util G τ w k (k * (1 - τ) * w) - util G τ w k h = (h - k * (1 - τ) * w) ^ 2 / (2 * k) := by
    unfold util; field_simp; ring
  have : 0 ≤ (h - k * (1 - τ) * w) ^ 2 / (2 * k) := by positivity
  linarith

theorem works_iff {G t r w k : ℝ} (hk : 0 < k) (hw : 0 < w) :
    (∃ h, 0 < h ∧ ∀ h', 0 ≤ h' → util G (t + r) w k h' ≤ util G (t + r) w k h) ↔ t + r < 1 := by
  constructor
  · rintro ⟨h, hh, hmax⟩
    by_contra hc'
    have hc : 1 ≤ t + r := not_lt.1 hc'
    have h0 := hmax 0 le_rfl
    have h1 : (1 - (t + r)) * w * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw.le) hh.le
    have h2 : 0 < h ^ 2 / (2 * k) := by positivity
    unfold util at h0
    simp at h0
    linarith
  · intro hlt
    refine ⟨k * (1 - (t + r)) * w, ?_, fun h' _ => util_le_best hk h'⟩
    have : 0 < 1 - (t + r) := by linarith
    positivity

theorem separate_bound_admits_trap {G t r w k : ℝ} (hk : 0 < k) (hw : 0 < w) (_hr : r < 1) (htr : 1 ≤ t + r) :
    ¬ ∃ h, 0 < h ∧ ∀ h', 0 ≤ h' → util G (t + r) w k h' ≤ util G (t + r) w k h := by
  rw [works_iff hk hw]; linarith

def revenue (w a b τ : ℝ) : ℝ := τ * w * (a - b * τ)

theorem revenue_le_peak {w a b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (τ : ℝ) :
    revenue w a b τ ≤ revenue w a b (a / (2 * b)) := by
  have e : revenue w a b (a / (2 * b)) - revenue w a b τ = w * b * (τ - a / (2 * b)) ^ 2 := by
    unfold revenue; field_simp; ring
  have : 0 ≤ w * b * (τ - a / (2 * b)) ^ 2 := by positivity
  linarith

noncomputable def elasticity (a b τ : ℝ) : ℝ := b * (1 - τ) / (a - b * τ)

theorem peak_iff_elasticity {a b τ : ℝ} (hpos : 0 < a - b * τ) (hτ : τ < 1) :
    a = 2 * b * τ ↔ elasticity a b τ * τ = 1 - τ := by
  unfold elasticity
  rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
  constructor
  · intro h; rw [h]; ring
  · intro h
    have h2 : (1 - τ) * (2 * b * τ - a) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith

theorem revenue_anti_above_peak {w a b τ τ' : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hpk : a ≤ 2 * b * τ') (hle : τ' ≤ τ) :
    revenue w a b τ ≤ revenue w a b τ' := by
  have e : revenue w a b τ' - revenue w a b τ = w * (τ - τ') * (b * (τ + τ') - a) := by
    unfold revenue; ring
  have h1 : 0 ≤ τ - τ' := by linarith
  have h2 : 0 ≤ b * (τ + τ') - a := by nlinarith [mul_le_mul_of_nonneg_left hle hb]
  have : 0 ≤ w * (τ - τ') * (b * (τ + τ') - a) := mul_nonneg (mul_nonneg hw h1) h2
  linarith

theorem withdrawal_peak_joint {w a b t : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (r : ℝ) :
    revenue w a b (t + r) ≤ revenue w a b (t + (a / (2 * b) - t)) := by
  rw [show t + (a / (2 * b) - t) = a / (2 * b) by ring]
  exact revenue_le_peak hw hb _

theorem separate_peak_overshoots {w a b t : ℝ} (hw : 0 < w) (hb : 0 < b) (ht : 0 < t) :
    revenue w a b (t + a / (2 * b)) < revenue w a b (a / (2 * b)) ∧
      a - b * (t + a / (2 * b)) < a - b * (a / (2 * b)) := by
  constructor
  · have e : revenue w a b (a / (2 * b)) - revenue w a b (t + a / (2 * b)) = w * b * t ^ 2 := by
      unfold revenue; field_simp; ring
    have : 0 < w * b * t ^ 2 := by positivity
    linarith
  · nlinarith

theorem maximin_rate_joint {w a b r : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (t : ℝ) :
    revenue w a b (t + r) ≤ revenue w a b ((a / (2 * b) - r) + r) := by
  rw [show a / (2 * b) - r + r = a / (2 * b) by ring]
  exact revenue_le_peak hw hb _

theorem revenue_deriv (w a b τ : ℝ) : HasDerivAt (fun x => revenue w a b x) (w * (a - 2 * b * τ)) τ := by
  have h : HasDerivAt (fun x => w * (a * x - b * x ^ 2)) (w * (a * 1 - b * (2 * τ))) τ := by
    have h1 : HasDerivAt (fun x : ℝ => a * x) (a * 1) τ := (hasDerivAt_id τ).const_mul a
    have h2 : HasDerivAt (fun x : ℝ => b * x ^ 2) (b * (2 * τ)) τ := by
      have := (hasDerivAt_pow 2 τ).const_mul b
      convert this using 1
      norm_num
    exact (h1.sub h2).const_mul w
  have hf : (fun x => revenue w a b x) = fun x => w * (a * x - b * x ^ 2) := by
    funext x; unfold revenue; ring
  rw [hf]
  convert h using 1
  ring

theorem cost_per_unit_eq {a b τ : ℝ} (hpos : 0 < a - b * τ) (hτ : τ < 1) :
    (a - 2 * b * τ) / (a - b * τ) = 1 - elasticity a b τ * τ / (1 - τ) := by
  unfold elasticity
  have h1 : (1 - τ) ≠ 0 := by linarith
  field_simp
  ring

theorem cost_per_unit_le_one {a b τ : ℝ} (hpos : 0 < a - b * τ) (hb : 0 ≤ b) (hτ : 0 ≤ τ) :
    (a - 2 * b * τ) / (a - b * τ) ≤ 1 := by
  rw [div_le_one hpos]; nlinarith

theorem minwage_joint_iff {lam κ b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) :
    lam * κ * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld ↔
      lam * κ < 1 + (b' + c) * d / (2 * c * Ld) := by
  have hL : 0 < c * d * Ld := by positivity
  have e : (b' + c) * d ^ 2 / 2 + c * d * Ld = (1 + (b' + c) * d / (2 * c * Ld)) * (c * d * Ld) := by
    field_simp; ring
  rw [e]
  exact mul_lt_mul_iff_left₀ hL

theorem minwage_joint_all {lam κ b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) (hbc : 0 < b' + c)
    (h : lam * κ ≤ 1) : lam * κ * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld := by
  rw [minwage_joint_iff hc hd hLd]
  have : 0 < (b' + c) * d / (2 * c * Ld) := by positivity
  linarith

theorem minwage_own_instrument {lam κ b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) (hbc : 0 < b' + c)
    (hκ : 0 < κ) (hlam : lam = 1 / κ) : lam * κ * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld :=
  minwage_joint_all hc hd hLd hbc (by rw [hlam, one_div_mul_cancel hκ.ne'])

theorem minwage_joint_small_fails {lam κ b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld)
    (hsmall : (b' + c) * d / (2 * c * Ld) ≤ lam * κ - 1) :
    ¬ lam * κ * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld := by
  rw [minwage_joint_iff hc hd hLd]; linarith

theorem minwage_separate_is_kappa_one {lam b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) :
    lam * 1 * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld ↔ lam < 1 + (b' + c) * d / (2 * c * Ld) := by
  rw [minwage_joint_iff hc hd hLd, mul_one]

theorem ptr_eq {G B τ z : ℝ} (hz : z ≠ 0) : 1 - ((G + (1 - τ) * z) - B) / z = τ + (B - G) / z := by
  field_simp; ring

theorem participates_iff {G B τ z ψ : ℝ} (hB : G ≤ B) :
    max B G < G + (1 - τ) * z - ψ ↔ B < G + (1 - τ) * z - ψ := by
  rw [max_eq_left hB]

theorem gross_replacement_not_enough {G τ z ψ : ℝ} (hG : G < τ * z) (hψ : 0 ≤ ψ) :
    G + (1 - τ) * z < z ∧ ¬ (G + (1 - τ) * z < G + (1 - τ) * z - ψ) := by
  constructor
  · linarith
  · intro h; linarith

theorem all_band_iff {κ : ℝ} (hκ : 0 ≤ κ) : (∀ lam, Admitted lam → lam * κ ≤ 1) ↔ κ ≤ 1 / 4 := by
  constructor
  · intro h; have := h 4 ⟨by norm_num, le_rfl⟩; linarith
  · intro h lam hl; nlinarith [hl.1, hl.2]

end Lex.JointTaxLabour
