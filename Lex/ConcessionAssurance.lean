import Mathlib

namespace Lex
namespace ConcessionAssurance

def holderH (d : ℚ) : ℚ := (-4 + 5 / 4) + (1 / 2) * 6 + (1 / 2) * d

def payerH (d c : ℚ) : ℚ := 41 / 4 - 1 - (1 / 2) * 2 - (1 / 2) * (3 / 2 * d + c)

def holderL (e : ℚ) : ℚ := -2 + (1 / 2) * 6 + (1 / 2) * e

def payerL (e c : ℚ) : ℚ := 9 - 1 - (1 / 2) * 2 - (1 / 2) * (3 / 2 * e + c)

theorem holderH_eq (d : ℚ) : holderH d = 1 / 4 + d / 2 := by unfold holderH; ring
theorem payerH_eq (d q k : ℚ) : payerH d (k * q) = 33 / 4 - 3 * d / 4 - k * q / 2 := by unfold payerH; ring
theorem holderL_eq (e : ℚ) : holderL e = 1 + e / 2 := by unfold holderL; ring

theorem payerL_eq (e q k : ℚ) : payerL e (k * q / 2) = 7 - 3 * e / 4 - k * q / 4 := by unfold payerL; ring

theorem reference : holderL 3 = 5 / 2 ∧ payerL 3 0 = 19 / 4 := by
  unfold holderL payerL; norm_num

theorem base_floor :
    (-2 + 4 : ℚ) = 2 ∧ (9 - 1 - 3 / 2 * 4 : ℚ) = 2 ∧ (-2 + 6 : ℚ) ≥ 2 ∧ (9 - 1 - 2 : ℚ) ≥ 2 := by norm_num

theorem base_floor_iff (w c : ℚ) (hc : 0 ≤ c) :
    (2 ≤ -2 + w ∧ 2 ≤ 9 - 1 - 3 / 2 * w - c) ↔ w = 4 ∧ c = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem base_floor_max (w c : ℚ) (hc : 0 ≤ c) : ¬ (2 < -2 + w ∧ 2 < 9 - 1 - 3 / 2 * w - c) := by
  rintro ⟨h1, h2⟩
  linarith

def hH (d : ℚ) : ℚ := holderH d - 5 / 2
def TH (d c : ℚ) : ℚ := holderH d + payerH d c - (5 / 2 + 19 / 4)
def hL (e : ℚ) : ℚ := holderL e - 5 / 2
def TL (e c : ℚ) : ℚ := holderL e + payerL e c - (5 / 2 + 19 / 4)

theorem base_beaten (k : ℚ) (hk : k ≤ 1 / 4) :
    2 / 5 * hH (9 / 2) + 3 / 5 * hL (14 / 3) = hL 4 ∧
    2 / 5 * TH (9 / 2) (k * (1 / 2)) + 3 / 5 * TL (14 / 3) 0 ≥ TL 4 0 + 1 / 40 := by
  unfold hH hL TH TL holderH payerH holderL payerL
  constructor
  · norm_num
  · nlinarith

theorem base_beaten_incentive : (9 / 2 : ℚ) - (2 / 2 + (1 - 1 / 2) * (9 / 2) / 2 + 1 / 2 * ((1 / 2 - 1 / 4) * 2 + 1 / 4 * (9 / 2)))
    = 25 / 16 := by norm_num

theorem reliance_beaten : hH (9 / 2) = hL 3 ∧ TH (9 / 2) (1 / 4 * (2 / 5)) = TL 3 0 + 3 / 40 := by
  unfold hH hL TH TL holderH payerH holderL payerL; norm_num

def dd (h : ℚ) : ℚ := 9 / 2 + 2 * h

def q0 (h : ℚ) : ℚ := (1 / 4 - h) * 16 / 11

def qm (h : ℚ) : ℚ := (1 / 4 - h) * 24 / 17

def n0 (h : ℚ) : ℚ := (dd h - qm h * (29 / 6 + 19 / 4)) / (1 - 2 * qm h)

variable {h : ℚ}

theorem qm_pos (h1 : h ≤ 5 / 31) : 0 < qm h := by unfold qm; nlinarith
theorem qm_lt (h1 : h ≤ 5 / 31) : qm h < q0 h := by unfold qm q0; nlinarith
theorem qm_eq : qm h = 33 / 34 * q0 h := by unfold qm q0; ring
theorem one_sub_pos (h0 : 1 / 8 ≤ h) : 0 < 1 - 2 * qm h := by unfold qm; nlinarith

theorem n0_mul (h0 : 1 / 8 ≤ h) : (1 - 2 * qm h) * n0 h = dd h - qm h * (115 / 12) := by
  have := one_sub_pos h0
  unfold n0; field_simp; ring

theorem n0_ge (h0 : 1 / 8 ≤ h) : 4 ≤ n0 h := by
  have hp := one_sub_pos h0
  have hm := n0_mul h0
  by_contra hc
  have hc : n0 h < 4 := lt_of_not_ge hc
  have : (1 - 2 * qm h) * n0 h < (1 - 2 * qm h) * 4 := mul_lt_mul_of_pos_left hc hp
  unfold dd qm at hm this; nlinarith

theorem n0_le (h0 : 1 / 8 ≤ h) (h1 : h ≤ 5 / 31) : n0 h ≤ 29 / 6 := by
  have hp := one_sub_pos h0
  have hm := n0_mul h0
  by_contra hc
  have hc : 29 / 6 < n0 h := lt_of_not_ge hc
  have : (1 - 2 * qm h) * (29 / 6) < (1 - 2 * qm h) * n0 h := mul_lt_mul_of_pos_left hc hp
  unfold dd qm at hm this; nlinarith

theorem matched_mean (h0 : 1 / 8 ≤ h) :
    qm h * (29 / 6) + qm h * (19 / 4) + (1 - 2 * qm h) * n0 h = dd h := by
  have := n0_mul h0; linarith

theorem matched_incentive : h + qm h * (29 / 6 - 2) / 4 = 1 / 4 := by unfold qm; ring

theorem matched_bill_oriented : (1 + 1 / 8 + 3 / 2 * (29 / 6) : ℚ) + (1 + 3 / 2 * (19 / 4)) + 2 * 3 = 45 / 2 := by
  norm_num
theorem matched_bill_plain (h0 : 1 / 8 ≤ h) (h1 : h ≤ 5 / 31) : 2 * (1 + 3 / 2 * n0 h) + 2 * 3 ≤ 45 / 2 := by
  have := n0_le h0 h1; linarith

theorem two_checks : (2 * (1 + 1 / 8 + 3 / 2 * (29 / 6)) + 2 * 3 : ℚ) = 91 / 4 ∧ (91 / 4 : ℚ) > 45 / 2 := by norm_num

theorem matched_checked_payer : (41 / 4 - 1 - 3 / 2 * (29 / 6) - 1 / 8 : ℚ) = 15 / 8 ∧ (15 / 8 : ℚ) < 2 := by norm_num

theorem matched_mean_floor (h0 : 1 / 8 ≤ h) (h1 : h ≤ 5 / 31) :
    2 ≤ (-4 + 5 / 4) + dd h ∧ 2 ≤ 41 / 4 - 1 - 3 / 2 * dd h - 1 / 8 * qm h := by
  unfold dd qm; constructor <;> nlinarith

theorem floor_expansion_bounds (q a b p c : ℚ)
    (ha1 : 19 / 4 * (1 - q) ≤ a) (ha2 : a ≤ 29 / 6 * (1 - q)) (hb : b = 19 / 4 * q)
    (hd : a + b = dd h) (hp : 2 ≤ p) (hc : 2 * q ≤ c)
    (hinc : (a + b) - (p / 2 + a / 2 + c / 4 + b / 4) ≥ 3 / 2) :
    1 / 8 ≤ h ∧ h ≤ 5 / 31 ∧ q0 h ≤ q := by
  unfold dd at hd
  have hq : q0 h ≤ q := by unfold q0; nlinarith
  refine ⟨by nlinarith, ?_, hq⟩
  unfold q0 at hq; nlinarith

theorem matched_beats (q a b p c : ℚ)
    (ha1 : 19 / 4 * (1 - q) ≤ a) (ha2 : a ≤ 29 / 6 * (1 - q)) (hb : b = 19 / 4 * q)
    (hd : a + b = dd h) (hp : 2 ≤ p) (hc : 2 * q ≤ c)
    (hinc : (a + b) - (p / 2 + a / 2 + c / 4 + b / 4) ≥ 3 / 2) :
    holderH (dd h) = holderH (dd h) ∧
    payerH (dd h) (1 / 8 * qm h) - payerH (dd h) (1 / 8 * q) ≥ (q0 h - qm h) / 16 ∧ 0 < (q0 h - qm h) / 16 := by
  obtain ⟨_, h1, hq⟩ := floor_expansion_bounds q a b p c ha1 ha2 hb hd hp hc hinc
  refine ⟨rfl, ?_, ?_⟩
  · unfold payerH; nlinarith
  · have := qm_lt h1; linarith

theorem old_segment : (1 / 8 - h / 2 - 1 / 8 * q0 h / 2) + 9 * h / 22 = 9 / 88 := by unfold q0; ring
theorem old_n (h0 : 1 / 8 ≤ h) (h1 : h ≤ 5 / 31) :
    19 / 4 * (1 - q0 h) ≤ dd h - q0 h * (19 / 4) ∧ dd h - q0 h * (19 / 4) ≤ 29 / 6 * (1 - q0 h) := by
  unfold dd q0; constructor <;> nlinarith
theorem old_incentive : h + q0 h * (19 / 4 - 2) / 4 = 1 / 4 := by unfold q0; ring

theorem base_fits : (2 * 8 + 2 * 3 : ℚ) ≤ 45 / 2 ∧ (1 + 1 / 8 + 3 / 2 * (9 / 2) : ℚ) ≤ 8 ∧ (1 + 3 / 2 * (14 / 3) : ℚ) ≤ 8 := by
  norm_num

theorem no_floor_survivor {α : Type*} (M : Finset α) (Sup : α → α → Prop) (Fl : α → Prop)
    (hbeat : ∀ a ∈ M, Fl a → ∃ b ∈ M, Sup b a) :
    ∀ a ∈ M, (∀ b ∈ M, ¬ Sup b a) → ¬ Fl a := by
  intro a ha hj hf
  obtain ⟨b, hb, hs⟩ := hbeat a ha hf
  exact hj b hb hs

theorem pareto_chooser (u : ℚ → ℚ) (hu : Monotone u) (x y y' : ℚ) (hy : y < y') :
    u x + u y + u 2 ≤ u x + u y' + u 2 := by
  have := hu hy.le; linarith

theorem raise_check_award (q t t' n : ℚ) (ht : 2 < t) (htt : t < t') (hq : 0 < q) (hq1 : q < 1) :
    let q' := q * (t - 2) / (t' - 2)
    let n' := ((1 - q) * n + 2 * (q - q')) / (1 - q')
    (1 - q') * n' + q' * t' = (1 - q) * n + q * t ∧ q' * (t' - 2) = q * (t - 2) ∧ q' < q := by
  intro q' n'
  have h2 : 0 < t' - 2 := by linarith
  have hqq : q' < q := by
    show q * (t - 2) / (t' - 2) < q
    rw [div_lt_iff₀ h2]; nlinarith
  have hq'1 : 1 - q' ≠ 0 := by linarith
  refine ⟨?_, ?_, hqq⟩
  · show (1 - q') * (((1 - q) * n + 2 * (q - q')) / (1 - q')) + q' * t' = (1 - q) * n + q * t
    rw [mul_div_cancel₀ _ hq'1]
    have : q' * (t' - 2) = q * (t - 2) := by
      show q * (t - 2) / (t' - 2) * (t' - 2) = q * (t - 2)
      field_simp
    linarith
  · show q * (t - 2) / (t' - 2) * (t' - 2) = q * (t - 2)
    field_simp

theorem low_mean (b x : ℚ) :
    2 * (1 - (1 / 2) * ((1 - b) + b * (2 * x))) + 4 * ((1 / 2) * ((1 - b) + b * (2 * x))) = 3 - b * (1 - 2 * x) := by
  ring

theorem low_mean_exact_iff (b x : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    3 - b * (1 - 2 * x) = 2 ↔ b = 1 ∧ x = 0 := by
  constructor
  · intro h
    have h1 : b * (1 - 2 * x) = 1 := by linarith
    have hb : b = 1 := by nlinarith
    subst hb; constructor
    · rfl
    · linarith
  · rintro ⟨rfl, rfl⟩; norm_num

theorem margin_cut (q v : ℚ) :
    holderH (4 + v) - holderL (2 * (1 - (1 / 2 - q / 4)) + (4 + v) * (1 / 2 - q / 4)) = ((2 + q) * (2 + v) - 6) / 8 := by
  unfold holderH holderL; ring

theorem margin_needs_full (v : ℚ) : 0 ≤ ((2 + 2 / 11) * (2 + v) - 6) / 8 ↔ 3 / 4 ≤ v := by
  constructor <;> intro h <;> nlinarith

def delta (v lam : ℚ) : ℚ :=
  (payerH (19 / 4) (1 / 8 * (2 / 11)) + lam * holderH (19 / 4)) -
  (payerL (2 * (1 - (1 / 2 - 2 / 11 / 4)) + (4 + v) * (1 / 2 - 2 / 11 / 4)) (1 / 8 * (2 / 11) / 2) +
    lam * holderL (2 * (1 - (1 / 2 - 2 / 11 / 4)) + (4 + v) * (1 / 2 - 2 / 11 / 4)))

theorem delta_eq (v lam : ℚ) : delta v lam = (15 * lam - 12 + (30 - 20 * lam) * v) / 88 := by
  unfold delta payerH holderH payerL holderL; ring

theorem honor_prospects : holderH (19 / 4) = 21 / 8 ∧ payerH (19 / 4) (1 / 8 * (2 / 11)) = 823 / 176 := by
  unfold holderH payerH; norm_num

def Sustains (v lam π ρ : ℚ) : Prop := π * ρ * delta v lam / (1 - ρ) ≥ (3 / 2 - lam) * (3 / 4 - v)

theorem sustain_iff_v (v : ℚ) : Sustains v 1 1 (9 / 10) ↔ 3 / 67 ≤ v := by
  unfold Sustains; rw [delta_eq]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

theorem sustain_iff_rho (π ρ : ℚ) (hπ : 0 < π) (hρ1 : ρ < 1) :
    Sustains 0 1 π ρ ↔ 11 / (11 + π) ≤ ρ := by
  unfold Sustains; rw [delta_eq]
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 11 + π := by linarith
  rw [div_le_iff₀ h2, ge_iff_le, le_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

theorem cut_regime (v lam : ℚ) (hv : v < 3 / 4) (hl : lam ≤ 1) : 0 < (3 / 2 - lam) * (3 / 4 - v) := by
  apply mul_pos <;> linarith

end ConcessionAssurance
end Lex
