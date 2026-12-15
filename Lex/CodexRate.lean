import Mathlib
import Lex.LambdaSize

namespace Lex.CodexRate

open Lex.LambdaSize Finset

noncomputable def cons (G y t w D ℓ v p : ℝ) : ℝ := ((1 - t) * G + (1 - t - w) * y + D - ℓ) / ((1 + v) * p)

noncomputable def tauC (t w v : ℝ) : ℝ := 1 - (1 - t - w) / (1 + v)

theorem cons_marginal {G y y' t w D ℓ v p : ℝ} (hv : -1 < v) (hp : 0 < p) :
    cons G y' t w D ℓ v p - cons G y t w D ℓ v p = (1 - tauC t w v) * (y' - y) / p := by
  have h1 : (1 + v) ≠ 0 := by intro h; linarith
  unfold cons tauC
  field_simp
  ring

theorem tauC_noVAT (t w : ℝ) : tauC t w 0 = t + w := by unfold tauC; ring

theorem tauC_incl {t w v : ℝ} (hv : -1 < v) : 1 - tauC t w v = (1 - t - w) * (1 - v / (1 + v)) := by
  have h1 : (1 + v) ≠ 0 := by intro h; linarith
  unfold tauC
  field_simp
  ring

theorem gross_form (t vg : ℝ) : t + vg - t * vg = t + vg * (1 - t) := by ring

theorem tauC_mem {t w v : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) (hv : 0 ≤ v) (htw : t + w < 1) :
    0 ≤ tauC t w v ∧ tauC t w v < 1 := by
  unfold tauC
  have h1 : 0 < 1 + v := by linarith
  constructor
  · rw [sub_nonneg, div_le_one h1]; linarith
  · have : 0 < (1 - t - w) / (1 + v) := div_pos (by linarith) h1
    linarith

theorem tauC_mono {t t' w w' v v' : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v') (htt : t ≤ t') (hww : w ≤ w')
    (h1 : t' + w' ≤ 1) : tauC t w v ≤ tauC t' w' v' := by
  unfold tauC
  have a1 : 0 < 1 + v := by linarith
  have a2 : 0 < 1 + v' := by linarith
  have : (1 - t' - w') / (1 + v') ≤ (1 - t - w) / (1 + v) := by
    rw [div_le_div_iff₀ a2 a1]
    nlinarith
  linarith

theorem cashflow_price {b p u : ℝ} (hb : b < 1) (h : (1 - b) * (p - u) = 0) : p = u := by
  have : (1 - b) ≠ 0 := by intro h'; linarith
  rcases mul_eq_zero.1 h with h' | h'
  · exact absurd h' this
  · linarith

theorem x17_no_wedge {G y y' t w D ℓ v b p u : ℝ} (hv : -1 < v) (hu : 0 < u) (hb : b < 1)
    (h : (1 - b) * (p - u) = 0) :
    cons G y' t w D ℓ v p - cons G y t w D ℓ v p = (1 - tauC t w v) * (y' - y) / u := by
  rw [cashflow_price hb h]
  exact cons_marginal hv hu

theorem lamF_zero {e a c v α δ : ℝ} : lamF (fe 0 e a) c v α δ = kf c v α δ := by
  unfold lamF fe kf
  simp

theorem codex_band_open {e a c v α δ L : ℝ} (he : 0 < e) (ha : 0 < a) (hc : 0 ≤ c) (hv : 0 ≤ v) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : kf c v α δ < L) :
    lamF (fe 0 e a) c v α δ < L ∧
      ∃ τ, 0 < τ ∧ τ < 1 / (1 + a * e) ∧ L ≤ lamF (fe τ e a) c v α δ := by
  refine ⟨by rw [lamF_zero]; exact hL, ?_⟩
  have hk := kf_pos hc hv hα1 hδ0
  have hL0 : 0 < L := by linarith
  set X := 1 - kf c v α δ / L with hX
  have hX0 : 0 < X := by
    rw [hX, sub_pos, div_lt_one hL0]; exact hL
  have hX1 : X < 1 := by
    rw [hX]; have : 0 < kf c v α δ / L := div_pos hk hL0; linarith
  have hae : 0 < a * e := mul_pos ha he
  have hden : 0 < X + a * e := by linarith
  refine ⟨X / (X + a * e), div_pos hX0 hden, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden (by linarith)]
    nlinarith
  · have hτ1 : X / (X + a * e) < 1 := by rw [div_lt_one hden]; linarith
    have hτ0 : 0 ≤ X / (X + a * e) := (div_pos hX0 hden).le
    have hpk : X / (X + a * e) < 1 / (1 + a * e) := by
      rw [div_lt_div_iff₀ hden (by linarith)]; nlinarith
    have hfe1 : fe (X / (X + a * e)) e a < 1 :=
      (fe_lt_one_iff hτ0 hτ1 hae.le).2 hpk
    have hadm : Adm (fe (X / (X + a * e)) e a) c v α δ :=
      ⟨fe_nonneg hτ0 hτ1 he.le ha.le, hfe1, hc, hv, hα0, hα1, hδ0, hδ1⟩
    have := lam_lt_iff_tau hadm hτ1 hae.le hL0 hX0
    rw [← hX] at this
    exact not_lt.1 fun h => lt_irrefl _ (this.1 h)

section Optimum

variable {ι : Type*} [Fintype ι]

noncomputable def gbar (ω z : ι → ℝ) (Zbar : ℝ) : ℝ := (∑ i, ω i * z i) / ((∑ i, ω i) * Zbar)

noncomputable def aggFe (z τv : ι → ℝ) (e : ℝ) : ℝ := (∑ j, z j * fe (τv j) e 1) / ∑ j, z j

theorem revenue_slope_agg (z τv : ι → ℝ) (e : ℝ) (hτ : ∀ j, τv j < 1) (hZ : 0 < ∑ j, z j) :
    ∑ j, (z j + τv j * (-(e * z j) / (1 - τv j))) = (∑ j, z j) * (1 - aggFe z τv e) := by
  have hterm : ∀ j, z j + τv j * (-(e * z j) / (1 - τv j)) = z j - z j * fe (τv j) e 1 := by
    intro j
    have : (1 - τv j) ≠ 0 := by have := hτ j; intro h; linarith
    unfold fe
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, aggFe, mul_sub, mul_one, mul_div_cancel₀ _ hZ.ne']

theorem aggFe_const (z : ι → ℝ) (τ e : ℝ) (hZ : 0 < ∑ j, z j) : aggFe z (fun _ => τ) e = fe τ e 1 := by
  unfold aggFe
  rw [← Finset.sum_mul, mul_comm, mul_div_assoc, div_self hZ.ne', mul_one]

theorem foc_of_localMax {Ψ u : ι → ℝ → ℝ} {ω z : ι → ℝ} {R' θ : ℝ}
    (hΨ : ∀ i, HasDerivAt (Ψ i) (ω i) (u i θ)) (hENV : ∀ i, HasDerivAt (u i) (-(z i) + R') θ)
    (hmax : IsLocalMax (fun s => ∑ i, Ψ i (u i s)) θ) :
    ∑ i, ω i * (-(z i) + R') = 0 := by
  have hd : HasDerivAt (fun s => ∑ i, Ψ i (u i s)) (∑ i, ω i * (-(z i) + R')) θ := by
    have := HasDerivAt.sum (u := Finset.univ) (A := fun i s => Ψ i (u i s))
      (A' := fun i => ω i * (-(z i) + R')) (x := θ) (fun i _ => (hΨ i).comp θ (hENV i))
    have he : (fun s => ∑ i, Ψ i (u i s)) = ∑ i, fun s => Ψ i (u i s) := by
      ext s; simp [Finset.sum_apply]
    rw [he]; exact this
  exact hmax.hasDerivAt_eq_zero hd

theorem opt_one_sub_fe {ω z : ι → ℝ} {Zbar Φ : ℝ} (hω : 0 < ∑ i, ω i) (hZ : 0 < Zbar)
    (hfoc : ∑ i, ω i * (-(z i) + Zbar * (1 - Φ)) = 0) : 1 - Φ = gbar ω z Zbar := by
  unfold gbar
  have h : ∑ i, ω i * (-(z i) + Zbar * (1 - Φ)) = -(∑ i, ω i * z i) + (∑ i, ω i) * Zbar * (1 - Φ) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h] at hfoc
  have hp : 0 < (∑ i, ω i) * Zbar := mul_pos hω hZ
  rw [eq_div_iff hp.ne']
  linarith

theorem opt_lam {ω z : ι → ℝ} {Zbar Φ c v α δ : ℝ} (hω : 0 < ∑ i, ω i) (hZ : 0 < Zbar)
    (hfoc : ∑ i, ω i * (-(z i) + Zbar * (1 - Φ)) = 0) (h : Adm Φ c v α δ) :
    lamF Φ c v α δ = kf c v α δ / gbar ω z Zbar := by
  rw [lam_eq_kf_mecf h, ← opt_one_sub_fe hω hZ hfoc, mecf, mul_one_div]

theorem opt_lam_lt_iff {ω z : ι → ℝ} {Zbar Φ c v α δ L : ℝ} (hω : 0 < ∑ i, ω i) (hZ : 0 < Zbar)
    (hfoc : ∑ i, ω i * (-(z i) + Zbar * (1 - Φ)) = 0) (h : Adm Φ c v α δ) (hL : 0 < L) :
    lamF Φ c v α δ < L ↔ kf c v α δ / L < gbar ω z Zbar := by
  have hg : 0 < gbar ω z Zbar := by rw [← opt_one_sub_fe hω hZ hfoc]; linarith [h.hφ1]
  have hk := kf_pos h.hc h.hv h.hα1 h.hδ0
  rw [opt_lam hω hZ hfoc h, div_lt_iff₀ hg, div_lt_iff₀ hL]
  constructor <;> intro hh <;> linarith [mul_comm L (gbar ω z Zbar)]

theorem lam_at_optimum {Ψ u : ι → ℝ → ℝ} {ω z τv : ι → ℝ} {e θ c v α δ : ℝ} [Nonempty ι]
    (hτ : ∀ j, τv j < 1) (hZ : 0 < ∑ j, z j) (hω : 0 < ∑ i, ω i)
    (hΨ : ∀ i, HasDerivAt (Ψ i) (ω i) (u i θ))
    (hENV : ∀ i, HasDerivAt (u i)
      (-(z i) + (∑ j, (z j + τv j * (-(e * z j) / (1 - τv j)))) / Fintype.card ι) θ)
    (hmax : IsLocalMax (fun s => ∑ i, Ψ i (u i s)) θ) (h : Adm (aggFe z τv e) c v α δ) :
    lamF (aggFe z τv e) c v α δ = kf c v α δ / gbar ω z ((∑ j, z j) / Fintype.card ι) := by
  have hfoc := foc_of_localMax hΨ hENV hmax
  rw [revenue_slope_agg z τv e hτ hZ] at hfoc
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hZbar : 0 < (∑ j, z j) / Fintype.card ι := div_pos hZ hn
  refine opt_lam hω hZbar ?_ h
  rw [← hfoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div]

theorem saez_rate {τ e g : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (he : 0 < e) (hg : 1 - fe τ e 1 = g) :
    τ = (1 - g) / (1 - g + e) := by
  have h1 : (1 - τ) ≠ 0 := by intro h; linarith
  have hfe : fe τ e 1 = 1 - g := by linarith
  unfold fe at hfe
  rw [div_eq_iff h1] at hfe
  have hnn : 0 ≤ 1 - g := by
    have : 0 ≤ τ * 1 * e := by positivity
    nlinarith
  have hd : 0 < 1 - g + e := by linarith
  rw [eq_div_iff hd.ne']
  linarith

end Optimum

noncomputable def tstarM (X m : ℝ) : ℝ := (X - m) / (2 * X - m)

theorem model_eti {t x : ℝ} (ht : t < 1) : -x = -(1 * ((1 - t) * x)) / (1 - t) := by
  have : (1 - t) ≠ 0 := by intro h; linarith
  field_simp

theorem model_mecf {t : ℝ} (ht : t < 1 / 2) : mecf (fe t 1 1) = (1 - t) / (1 - 2 * t) := by
  have := mecf_ssg (τ := t) (e := 1) (a := 1) (by linarith) (by linarith)
  rw [this]; ring_nf

theorem model_lt_iff {t L : ℝ} (_ht0 : 0 ≤ t) (ht : t < 1 / 2) (hL : 1 < L) :
    mecf (fe t 1 1) < L ↔ t < (L - 1) / (2 * L - 1) := by
  rw [model_mecf ht]
  have h1 : 0 < 1 - 2 * t := by linarith
  have h2 : 0 < 2 * L - 1 := by linarith
  rw [div_lt_iff₀ h1, lt_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

theorem model_mecf_tstar {X m : ℝ} (hm : 0 < m) (hmX : m < X) : mecf (fe (tstarM X m) 1 1) = X / m := by
  have hD : 0 < 2 * X - m := by linarith
  have ht : tstarM X m < 1 / 2 := by
    unfold tstarM; rw [div_lt_iff₀ hD]; linarith
  rw [model_mecf ht]
  unfold tstarM
  have hD' : 2 * X - m ≠ 0 := hD.ne'
  have hm' : m ≠ 0 := hm.ne'
  have h1 : 1 - (X - m) / (2 * X - m) = X / (2 * X - m) := by
    rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
  have h2 : 1 - 2 * ((X - m) / (2 * X - m)) = m / (2 * X - m) := by
    rw [eq_div_iff hD', sub_mul, mul_assoc, div_mul_cancel₀ _ hD']; ring
  rw [h1, h2, div_div_div_cancel_right₀ hD']

theorem model_gbar_maximin {t m X W : ℝ} (ht : t < 1) (hm : 0 < m) (hX : 0 < X) (hW : 0 < W) :
    (W * ((1 - t) * m)) / (W * ((1 - t) * X)) = m / X := by
  have : (1 - t) ≠ 0 := by intro h; linarith
  field_simp

theorem model_mecf_zero : mecf (fe 0 1 1) = 1 := by unfold mecf fe; simp

noncomputable def L1 : ℝ := (Real.sqrt 17 - 1) / 2

noncomputable def L2 : ℝ := (3 + Real.sqrt 17) / 4

theorem sqrt17_sq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)

theorem sqrt17_bounds : (41231 : ℝ) / 10000 < Real.sqrt 17 ∧ Real.sqrt 17 < 41232 / 10000 := by
  have h0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have := sqrt17_sq
  constructor <;> nlinarith

theorem L1_root : (L1 - 1) * (1 + L1 * (1 / 2)) = 1 := by
  unfold L1; nlinarith [sqrt17_sq]

theorem L2_root : L2 * 1 = (L2 - 1) * (1 / 2 + L2) := by
  unfold L2; nlinarith [sqrt17_sq]

theorem L1_bounds : (15615 : ℝ) / 10000 < L1 ∧ L1 < 15616 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt17_bounds; unfold L1; constructor <;> linarith

theorem L2_bounds : (17807 : ℝ) / 10000 < L2 ∧ L2 < 17808 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt17_bounds; unfold L2; constructor <;> linarith

theorem inv_L1 : 1 / L1 = (Real.sqrt 17 + 1) / 8 := by
  have := sqrt17_sq
  have h0 : 0 < Real.sqrt 17 - 1 := by nlinarith [sqrt17_bounds.1]
  unfold L1
  rw [div_div_eq_mul_div, div_eq_div_iff h0.ne' (by norm_num)]
  nlinarith

theorem inv_L2 : 1 / L2 = (Real.sqrt 17 - 3) / 2 := by
  have := sqrt17_sq
  have h0 : 0 < 3 + Real.sqrt 17 := by nlinarith [sqrt17_bounds.1]
  unfold L2
  rw [div_div_eq_mul_div, div_eq_div_iff h0.ne' (by norm_num)]
  nlinarith

theorem lam_le_corner {τ τ0 e c α δ : ℝ} (hτ : 0 ≤ τ) (hτ0 : τ ≤ τ0) (hτ0' : τ0 < 1) (he0 : 0 ≤ e)
    (he : e ≤ 2 / 5) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 10) (hα0 : 0 ≤ α) (hα : α ≤ 9 / 1000) (hδ : 95 / 100 ≤ δ)
    (hδ1 : δ ≤ 1) (hcorner : fe τ0 (2 / 5) 1 < 1) :
    lamF (fe τ e 1) c 0 α δ ≤ lamF (fe τ0 (2 / 5) 1) (1 / 10) 0 (9 / 1000) (95 / 100) := by
  have hφ : fe τ e 1 ≤ fe τ0 (2 / 5) 1 :=
    le_trans (fe_mono_e hτ (lt_of_le_of_lt hτ0 hτ0') zero_le_one he)
      (fe_mono_tau hτ hτ0 hτ0' (by norm_num))
  have hφ0 : 0 ≤ fe τ e 1 := fe_nonneg hτ (lt_of_le_of_lt hτ0 hτ0') he0 zero_le_one
  have hlo : Adm (fe τ e 1) c 0 α δ :=
    ⟨hφ0, lt_of_le_of_lt hφ hcorner, hc0, le_refl _, hα0, by linarith, by linarith, hδ1⟩
  have hhi : Adm (fe τ0 (2 / 5) 1) (1 / 10) 0 (9 / 1000) (95 / 100) :=
    ⟨le_trans hφ0 hφ, hcorner, by norm_num, le_refl _, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact (lam_box ⟨le_refl _, hφ⟩ ⟨le_refl _, hc⟩ ⟨le_refl _, le_refl _⟩ ⟨le_refl _, hα⟩ ⟨hδ, le_refl _⟩
    hlo hhi).2

theorem lam_ge_corner {τ τ0 e e0 c v α δ : ℝ} (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ) (he0 : 0 ≤ e0) (he : e0 ≤ e)
    (h : Adm (fe τ e 1) c v α δ) (hτ1 : τ < 1) :
    mecf (fe τ0 e0 1) ≤ lamF (fe τ e 1) c v α δ := by
  have hφ : fe τ0 e0 1 ≤ fe τ e 1 :=
    le_trans (fe_mono_e hτ0 (lt_of_le_of_lt hτ hτ1) zero_le_one he)
      (fe_mono_tau hτ0 hτ hτ1 (by linarith))
  have hφ0 : 0 ≤ fe τ0 e0 1 := fe_nonneg hτ0 (lt_of_le_of_lt hτ hτ1) he0 zero_le_one
  have h1 : mecf (fe τ0 e0 1) ≤ mecf (fe τ e 1) := by
    unfold mecf
    have : 0 < 1 - fe τ e 1 := by linarith [h.hφ1]
    exact one_div_le_one_div_of_le this (by linarith)
  have h2 : mecf (fe τ e 1) ≤ lamF (fe τ e 1) c v α δ := by
    rw [lam_eq_kf_mecf h]
    have hk : 1 ≤ kf c v α δ := by
      unfold kf
      rw [le_div_iff₀ (mul_pos h.hδ0 (by linarith [h.hα1]))]
      have : δ * (1 - α) ≤ 1 := by nlinarith [h.hδ1, h.hα0, h.hδ0]
      linarith [h.hc, h.hv]
    have := one_le_mecf h.hφ0 h.hφ1
    nlinarith
  exact le_trans h1 h2

theorem below_three_halves {τ e c α δ : ℝ} (hτ : 0 ≤ τ) (hτ0 : τ ≤ 7 / 20) (he0 : 0 ≤ e) (he : e ≤ 2 / 5)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 10) (hα0 : 0 ≤ α) (hα : α ≤ 9 / 1000) (hδ : 95 / 100 ≤ δ) (hδ1 : δ ≤ 1) :
    lamF (fe τ e 1) c 0 α δ < 3 / 2 := by
  refine lt_of_le_of_lt (lam_le_corner hτ hτ0 (by norm_num) he0 he hc0 hc hα0 hα hδ hδ1 (by unfold fe; norm_num)) ?_
  unfold lamF fe; norm_num

theorem below_L1 {τ e c α δ : ℝ} (hτ : 0 ≤ τ) (hτ0 : τ ≤ 3 / 8) (he0 : 0 ≤ e) (he : e ≤ 2 / 5)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 10) (hα0 : 0 ≤ α) (hα : α ≤ 9 / 1000) (hδ : 95 / 100 ≤ δ) (hδ1 : δ ≤ 1) :
    lamF (fe τ e 1) c 0 α δ < L1 := by
  refine lt_of_le_of_lt (lam_le_corner hτ hτ0 (by norm_num) he0 he hc0 hc hα0 hα hδ hδ1 (by unfold fe; norm_num)) ?_
  refine lt_trans ?_ L1_bounds.1
  unfold lamF fe; norm_num

theorem below_L2 {τ e c α δ : ℝ} (hτ : 0 ≤ τ) (hτ0 : τ ≤ 9 / 20) (he0 : 0 ≤ e) (he : e ≤ 2 / 5)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 10) (hα0 : 0 ≤ α) (hα : α ≤ 9 / 1000) (hδ : 95 / 100 ≤ δ) (hδ1 : δ ≤ 1) :
    lamF (fe τ e 1) c 0 α δ < L2 := by
  refine lt_of_le_of_lt (lam_le_corner hτ hτ0 (by norm_num) he0 he hc0 hc hα0 hα hδ hδ1 (by unfold fe; norm_num)) ?_
  refine lt_trans ?_ L2_bounds.1
  unfold lamF fe; norm_num

theorem above_L1 {τ e c v α δ : ℝ} (hτ : 3 / 4 ≤ τ) (hτ1 : τ < 1) (he : 3 / 25 ≤ e)
    (h : Adm (fe τ e 1) c v α δ) : L1 < lamF (fe τ e 1) c v α δ ∧ 3 / 2 < lamF (fe τ e 1) c v α δ := by
  have := lam_ge_corner (τ0 := 3 / 4) (e0 := 3 / 25) (by norm_num) hτ (by norm_num) he h hτ1
  have hv : mecf (fe (3 / 4) (3 / 25) 1) = 25 / 16 := by unfold mecf fe; norm_num
  rw [hv] at this
  have := L1_bounds.2
  constructor <;> linarith

theorem above_L2 {τ e c v α δ : ℝ} (hτ : 79 / 100 ≤ τ) (hτ1 : τ < 1) (he : 3 / 25 ≤ e)
    (h : Adm (fe τ e 1) c v α δ) : L2 < lamF (fe τ e 1) c v α δ := by
  have := lam_ge_corner (τ0 := 79 / 100) (e0 := 3 / 25) (by norm_num) hτ (by norm_num) he h hτ1
  have hv : (18 : ℝ) / 10 < mecf (fe (79 / 100) (3 / 25) 1) := by unfold mecf fe; norm_num
  have := L2_bounds.2
  linarith

theorem fixed_lt_iff {F : ℝ → ℝ} (hF : Antitone F) {x L : ℝ} (hx : F x = x) : x < L ↔ F L < L := by
  constructor
  · intro h
    have := hF h.le
    rw [hx] at this
    linarith
  · intro h
    by_contra hc
    have := hF (not_lt.1 hc)
    rw [hx] at this
    linarith

theorem fixed_lt_iff_gbar {F g : ℝ → ℝ} {k : ℝ} (hF : Antitone F) {x L : ℝ} (hL : 0 < L)
    (hx : F x = x) (hFL : F L = k / g L) (hg : 0 < g L) : x < L ↔ k / L < g L := by
  rw [fixed_lt_iff hF hx, hFL, div_lt_iff₀ hg, div_lt_iff₀ hL]
  constructor <;> intro h <;> linarith [mul_comm L (g L)]

end Lex.CodexRate
