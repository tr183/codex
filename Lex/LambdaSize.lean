import Mathlib

namespace Lex.LambdaSize

noncomputable def fe (τ e a : ℝ) : ℝ := τ * a * e / (1 - τ)

noncomputable def mecf (φ : ℝ) : ℝ := 1 / (1 - φ)

theorem fe_nonneg {τ e a : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (he : 0 ≤ e) (ha : 0 ≤ a) : 0 ≤ fe τ e a := by
  unfold fe
  have : 0 < 1 - τ := by linarith
  positivity

theorem mecf_top {τ e z zbar z' : ℝ} (hτ1 : τ < 1) (hz : zbar < z) (hz' : z' = -(e * z) / (1 - τ))
    (hpeak : τ * (z / (z - zbar)) * e < 1 - τ) :
    (z - zbar) / ((z - zbar) + τ * z') = mecf (fe τ e (z / (z - zbar))) := by
  have h1 : 0 < 1 - τ := by linarith
  have h2 : 0 < z - zbar := by linarith
  have h3 : (1 - τ) - τ * (z / (z - zbar)) * e ≠ 0 := by linarith
  have h4 : (z - zbar) * (1 - τ) - τ * e * z ≠ 0 := by
    have : τ * (z / (z - zbar)) * e * (z - zbar) = τ * e * z := by field_simp
    nlinarith
  unfold mecf fe
  rw [hz']
  have h5 : (z - zbar) + τ * (-(e * z) / (1 - τ)) = ((z - zbar) * (1 - τ) - τ * e * z) / (1 - τ) := by
    field_simp; ring
  have h6 : 1 - τ * (z / (z - zbar)) * e / (1 - τ) = ((z - zbar) * (1 - τ) - τ * e * z) / ((1 - τ) * (z - zbar)) := by
    field_simp
  rw [h5, h6]
  field_simp

theorem mecf_linear {τ e z z' : ℝ} (hτ1 : τ < 1) (hz : 0 < z) (hz' : z' = -(e * z) / (1 - τ))
    (hpeak : τ * e < 1 - τ) : z / (z + τ * z') = mecf (fe τ e 1) := by
  have := mecf_top (zbar := 0) hτ1 hz hz' (by rw [sub_zero, div_self hz.ne']; linarith)
  simpa [sub_zero, div_self hz.ne'] using this

theorem mecf_ssg {τ e a : ℝ} (hτ1 : τ < 1) (hpeak : τ * a * e < 1 - τ) :
    mecf (fe τ e a) = (1 - τ) / (1 - τ - e * a * τ) := by
  have h1 : (1 - τ) ≠ 0 := by intro h; linarith
  have h2 : 1 - τ - e * a * τ ≠ 0 := by intro h; nlinarith
  unfold mecf fe
  rw [div_eq_div_iff (by
      intro h
      have : τ * a * e / (1 - τ) = 1 := by linarith
      rw [div_eq_one_iff_eq h1] at this; linarith) h2]
  field_simp

theorem fe_lt_one_iff {τ e a : ℝ} (_hτ : 0 ≤ τ) (hτ1 : τ < 1) (hae : 0 ≤ a * e) :
    fe τ e a < 1 ↔ τ < 1 / (1 + a * e) := by
  have h1 : 0 < 1 - τ := by linarith
  have h2 : 0 < 1 + a * e := by linarith
  unfold fe
  rw [div_lt_one h1, lt_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

theorem mecf_unbounded (B : ℝ) : ∃ φ0 < 1, ∀ φ, φ0 < φ → φ < 1 → B < mecf φ := by
  refine ⟨1 - 1 / (|B| + 1), by have : 0 < 1 / (|B| + 1) := by positivity
                                linarith, ?_⟩
  intro φ h0 h1
  unfold mecf
  have hp : 0 < 1 - φ := by linarith
  have hb : 0 < |B| + 1 := by positivity
  have : 1 - φ < 1 / (|B| + 1) := by linarith
  rw [lt_div_iff₀ hp]
  have h3 : (|B| + 1) * (1 - φ) < 1 := by
    rw [lt_div_iff₀ hb] at this; linarith
  have h4 : B ≤ |B| := le_abs_self B
  nlinarith

theorem one_le_mecf {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) : 1 ≤ mecf φ := by
  unfold mecf
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem fe_mono_tau {τ τ' e a : ℝ} (_hτ : 0 ≤ τ) (hle : τ ≤ τ') (hτ1 : τ' < 1) (hae : 0 ≤ a * e) :
    fe τ e a ≤ fe τ' e a := by
  unfold fe
  have h1 : 0 < 1 - τ := by linarith
  have h2 : 0 < 1 - τ' := by linarith
  rw [div_le_div_iff₀ h1 h2]
  have : τ * a * e = τ * (a * e) := by ring
  have : τ' * a * e = τ' * (a * e) := by ring
  nlinarith [mul_nonneg hae (sub_nonneg.mpr hle)]

theorem fe_mono_e {τ e e' a : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (ha : 0 ≤ a) (hle : e ≤ e') :
    fe τ e a ≤ fe τ e' a := by
  unfold fe
  have h1 : 0 < 1 - τ := by linarith
  apply div_le_div_of_nonneg_right _ h1.le
  exact mul_le_mul_of_nonneg_left hle (mul_nonneg hτ ha)

theorem fe_mono_a {τ e a a' : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (he : 0 ≤ e) (hle : a ≤ a') :
    fe τ e a ≤ fe τ e a' := by
  unfold fe
  have h1 : 0 < 1 - τ := by linarith
  apply div_le_div_of_nonneg_right _ h1.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hτ) he

noncomputable def lamF (φ c v α δ : ℝ) : ℝ := (1 + c + v) / (δ * (1 - α) * (1 - φ))

noncomputable def kf (c v α δ : ℝ) : ℝ := (1 + c + v) / (δ * (1 - α))

structure Adm (φ c v α δ : ℝ) : Prop where
  hφ0 : 0 ≤ φ
  hφ1 : φ < 1
  hc : 0 ≤ c
  hv : 0 ≤ v
  hα0 : 0 ≤ α
  hα1 : α < 1
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1

theorem lam_eq_kf_mecf {φ c v α δ : ℝ} (h : Adm φ c v α δ) : lamF φ c v α δ = kf c v α δ * mecf φ := by
  have := h.hδ0; have : 0 < 1 - α := by linarith [h.hα1]
  have : 0 < 1 - φ := by linarith [h.hφ1]
  unfold lamF kf mecf
  field_simp

theorem den_pos {φ c v α δ : ℝ} (h : Adm φ c v α δ) : 0 < δ * (1 - α) * (1 - φ) := by
  have := h.hδ0; have : 0 < 1 - α := by linarith [h.hα1]
  have : 0 < 1 - φ := by linarith [h.hφ1]
  positivity

theorem den_le_one {φ c v α δ : ℝ} (h : Adm φ c v α δ) : δ * (1 - α) * (1 - φ) ≤ 1 := by
  have h1 : 0 < 1 - α := by linarith [h.hα1]
  have h2 : 0 < 1 - φ := by linarith [h.hφ1]
  have h3 : 1 - α ≤ 1 := by linarith [h.hα0]
  have h4 : 1 - φ ≤ 1 := by linarith [h.hφ0]
  have h5 : δ * (1 - α) ≤ 1 := by nlinarith [h.hδ1, h.hδ0]
  nlinarith [mul_pos h.hδ0 h1]

theorem lam_ge_one {φ c v α δ : ℝ} (h : Adm φ c v α δ) : 1 ≤ lamF φ c v α δ := by
  unfold lamF
  rw [le_div_iff₀ (den_pos h)]
  have := den_le_one h
  linarith [h.hc, h.hv]

theorem lam_eq_one_iff {φ c v α δ : ℝ} (h : Adm φ c v α δ) :
    lamF φ c v α δ = 1 ↔ φ = 0 ∧ c = 0 ∧ v = 0 ∧ α = 0 ∧ δ = 1 := by
  constructor
  · intro hl
    unfold lamF at hl
    rw [div_eq_one_iff_eq (den_pos h).ne'] at hl
    have hd := den_le_one h
    have hc := h.hc; have hv := h.hv
    have hcv : c = 0 ∧ v = 0 := by constructor <;> linarith
    have hD : δ * (1 - α) * (1 - φ) = 1 := by linarith
    have h1 : 0 < 1 - α := by linarith [h.hα1]
    have h2 : 0 < 1 - φ := by linarith [h.hφ1]
    have hδ0 := h.hδ0; have hδ1 := h.hδ1; have hα0 := h.hα0; have hφ0 := h.hφ0
    have hφ : φ = 0 := by
      by_contra hne
      have : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm hne)
      have : δ * (1 - α) * (1 - φ) < δ * (1 - α) * 1 := by
        apply mul_lt_mul_of_pos_left _ (mul_pos hδ0 h1); linarith
      nlinarith
    subst hφ
    have hα : α = 0 := by
      by_contra hne
      have : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hne)
      nlinarith
    subst hα
    refine ⟨rfl, hcv.1, hcv.2, rfl, by nlinarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold lamF; norm_num

theorem lam_gt_one_of_ne {φ c v α δ : ℝ} (h : Adm φ c v α δ)
    (hne : ¬ (φ = 0 ∧ c = 0 ∧ v = 0 ∧ α = 0 ∧ δ = 1)) : 1 < lamF φ c v α δ :=
  lt_of_le_of_ne (lam_ge_one h) (fun he => hne ((lam_eq_one_iff h).mp he.symm))

theorem lam_strictMono_fe {φ φ' c v α δ : ℝ} (h : Adm φ' c v α δ) (h0 : 0 ≤ φ) (hlt : φ < φ') :
    lamF φ c v α δ < lamF φ' c v α δ := by
  have hA : Adm φ c v α δ := ⟨h0, by linarith [h.hφ1], h.hc, h.hv, h.hα0, h.hα1, h.hδ0, h.hδ1⟩
  unfold lamF
  rw [div_lt_div_iff₀ (den_pos hA) (den_pos h)]
  have hn : 0 < 1 + c + v := by linarith [h.hc, h.hv]
  have hk : 0 < δ * (1 - α) := mul_pos h.hδ0 (by linarith [h.hα1])
  have : δ * (1 - α) * (1 - φ') < δ * (1 - α) * (1 - φ) := by
    apply mul_lt_mul_of_pos_left _ hk; linarith
  exact mul_lt_mul_of_pos_left this hn

theorem lam_mono_fe {φ φ' c v α δ : ℝ} (h : Adm φ' c v α δ) (h0 : 0 ≤ φ) (hle : φ ≤ φ') :
    lamF φ c v α δ ≤ lamF φ' c v α δ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (lam_strictMono_fe h h0 hlt).le

theorem lam_strictMono_c {φ c c' v α δ : ℝ} (h : Adm φ c v α δ) (hlt : c < c') :
    lamF φ c v α δ < lamF φ c' v α δ := by
  unfold lamF
  exact div_lt_div_of_pos_right (by linarith) (den_pos h)

theorem lam_strictMono_v {φ c v v' α δ : ℝ} (h : Adm φ c v α δ) (hlt : v < v') :
    lamF φ c v α δ < lamF φ c v' α δ := by
  unfold lamF
  exact div_lt_div_of_pos_right (by linarith) (den_pos h)

theorem lam_strictMono_alpha {φ c v α α' δ : ℝ} (h : Adm φ c v α' δ) (h0 : 0 ≤ α) (hlt : α < α') :
    lamF φ c v α δ < lamF φ c v α' δ := by
  have hA : Adm φ c v α δ := ⟨h.hφ0, h.hφ1, h.hc, h.hv, h0, by linarith [h.hα1], h.hδ0, h.hδ1⟩
  unfold lamF
  rw [div_lt_div_iff₀ (den_pos hA) (den_pos h)]
  have hn : 0 < 1 + c + v := by linarith [h.hc, h.hv]
  have h2 : 0 < 1 - φ := by linarith [h.hφ1]
  have : δ * (1 - α') * (1 - φ) < δ * (1 - α) * (1 - φ) := by
    apply mul_lt_mul_of_pos_right _ h2
    apply mul_lt_mul_of_pos_left _ h.hδ0; linarith
  exact mul_lt_mul_of_pos_left this hn

theorem lam_strictAnti_delta {φ c v α δ δ' : ℝ} (h : Adm φ c v α δ) (hlt : δ < δ') (h1 : δ' ≤ 1) :
    lamF φ c v α δ' < lamF φ c v α δ := by
  have hA : Adm φ c v α δ' := ⟨h.hφ0, h.hφ1, h.hc, h.hv, h.hα0, h.hα1, by linarith [h.hδ0], h1⟩
  unfold lamF
  rw [div_lt_div_iff₀ (den_pos hA) (den_pos h)]
  have hn : 0 < 1 + c + v := by linarith [h.hc, h.hv]
  have hk : 0 < (1 - α) * (1 - φ) := mul_pos (by linarith [h.hα1]) (by linarith [h.hφ1])
  have : δ * (1 - α) * (1 - φ) < δ' * (1 - α) * (1 - φ) := by
    have := mul_lt_mul_of_pos_right hlt hk
    simpa [mul_assoc] using this
  exact mul_lt_mul_of_pos_left this hn

theorem lam_mono_tau {τ τ' e a c v α δ : ℝ} (h : Adm (fe τ' e a) c v α δ) (hτ : 0 ≤ τ) (hle : τ ≤ τ')
    (hτ1 : τ' < 1) (he : 0 ≤ e) (ha : 0 ≤ a) :
    lamF (fe τ e a) c v α δ ≤ lamF (fe τ' e a) c v α δ :=
  lam_mono_fe h (fe_nonneg hτ (by linarith) he ha) (fe_mono_tau hτ hle hτ1 (mul_nonneg ha he))

theorem lam_mono_e {τ e e' a c v α δ : ℝ} (h : Adm (fe τ e' a) c v α δ) (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    (he : 0 ≤ e) (hle : e ≤ e') (ha : 0 ≤ a) :
    lamF (fe τ e a) c v α δ ≤ lamF (fe τ e' a) c v α δ :=
  lam_mono_fe h (fe_nonneg hτ hτ1 he ha) (fe_mono_e hτ hτ1 ha hle)

theorem lam_mono_a {τ e a a' c v α δ : ℝ} (h : Adm (fe τ e a') c v α δ) (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hle : a ≤ a') :
    lamF (fe τ e a) c v α δ ≤ lamF (fe τ e a') c v α δ :=
  lam_mono_fe h (fe_nonneg hτ hτ1 he ha) (fe_mono_a hτ hτ1 he hle)

noncomputable def excess (φ c v α : ℝ) : ℝ := (1 + c + v) / ((1 - α) * (1 - φ)) - (1 + c + v)

theorem excess_nonneg {φ c v α δ : ℝ} (h : Adm φ c v α δ) : 0 ≤ excess φ c v α := by
  unfold excess
  have hd : 0 < (1 - α) * (1 - φ) := mul_pos (by linarith [h.hα1]) (by linarith [h.hφ1])
  have hd1 : (1 - α) * (1 - φ) ≤ 1 := by nlinarith [h.hα0, h.hφ0, h.hα1, h.hφ1]
  have hn : 0 ≤ 1 + c + v := by linarith [h.hc, h.hv]
  rw [sub_nonneg, le_div_iff₀ hd]
  nlinarith

theorem lam_as_tcosts {φ c v α δ : ℝ} (h : Adm φ c v α δ) :
    lamF φ c v α δ = (1 + excess φ c v α + c + v) / δ := by
  have := h.hδ0; have : 0 < 1 - α := by linarith [h.hα1]
  have : 0 < 1 - φ := by linarith [h.hφ1]
  unfold lamF excess
  field_simp
  ring

theorem kf_pos {c v α δ : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) (hα1 : α < 1) (hδ : 0 < δ) : 0 < kf c v α δ := by
  unfold kf
  have : 0 < 1 - α := by linarith
  have : 0 < 1 + c + v := by linarith
  positivity

theorem lam_lt_iff_fe {φ c v α δ L : ℝ} (h : Adm φ c v α δ) (hL : 0 < L) :
    lamF φ c v α δ < L ↔ φ < 1 - kf c v α δ / L := by
  rw [lam_eq_kf_mecf h]
  have hk := kf_pos h.hc h.hv h.hα1 h.hδ0
  have h2 : 0 < 1 - φ := by linarith [h.hφ1]
  unfold mecf
  rw [mul_one_div, div_lt_iff₀ h2, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hL]
  constructor <;> intro hh <;> nlinarith

theorem lam_ge_of_k {φ c v α δ L : ℝ} (h : Adm φ c v α δ) (hk : L ≤ kf c v α δ) : L ≤ lamF φ c v α δ := by
  rw [lam_eq_kf_mecf h]
  have := one_le_mecf h.hφ0 h.hφ1
  have hk0 := kf_pos h.hc h.hv h.hα1 h.hδ0
  nlinarith

theorem fe_lt_iff {τ e a X : ℝ} (hτ1 : τ < 1) (hae : 0 ≤ a * e) (hX : 0 < X) :
    fe τ e a < X ↔ τ < X / (X + a * e) := by
  have h1 : 0 < 1 - τ := by linarith
  have h2 : 0 < X + a * e := by linarith
  unfold fe
  rw [div_lt_iff₀ h1, lt_div_iff₀ h2]
  have : τ * a * e = τ * (a * e) := by ring
  constructor <;> intro hh <;> nlinarith

theorem lam_lt_iff_tau {τ e a c v α δ L : ℝ} (h : Adm (fe τ e a) c v α δ) (hτ1 : τ < 1) (hae : 0 ≤ a * e)
    (hL : 0 < L) (hX : 0 < 1 - kf c v α δ / L) :
    lamF (fe τ e a) c v α δ < L ↔ τ < (1 - kf c v α δ / L) / ((1 - kf c v α δ / L) + a * e) := by
  rw [lam_lt_iff_fe h hL, fe_lt_iff hτ1 hae hX]

theorem tau_threshold_k1 {e a L : ℝ} (hL : 1 < L) (hae : 0 ≤ a * e) :
    (1 - 1 / L) / ((1 - 1 / L) + a * e) = (L - 1) / ((L - 1) + L * a * e) := by
  have hL0 : L ≠ 0 := by intro h; linarith
  have h1 : (1 - 1 / L) + a * e ≠ 0 := by
    have : 1 / L < 1 := by rw [div_lt_one (by linarith)]; exact hL
    intro h; linarith
  have h2 : (L - 1) + L * a * e ≠ 0 := by
    have : 0 ≤ L * (a * e) := mul_nonneg (by linarith) hae
    intro h; nlinarith
  rw [div_eq_div_iff h1 h2]
  field_simp

theorem lam_box {φ c v α δ φl φh cl ch vl vh αl αh δl δh : ℝ}
    (hφ : φl ≤ φ ∧ φ ≤ φh) (hc : cl ≤ c ∧ c ≤ ch) (hv : vl ≤ v ∧ v ≤ vh) (hα : αl ≤ α ∧ α ≤ αh)
    (hδ : δl ≤ δ ∧ δ ≤ δh) (hlo : Adm φl cl vl αl δh) (hhi : Adm φh ch vh αh δl) :
    lamF φl cl vl αl δh ≤ lamF φ c v α δ ∧ lamF φ c v α δ ≤ lamF φh ch vh αh δl := by

  have adm : ∀ {x y z w u : ℝ}, φl ≤ x → x ≤ φh → cl ≤ y → vl ≤ z → αl ≤ w → w ≤ αh → δl ≤ u → u ≤ δh →
      Adm x y z w u := by
    intro x y z w u h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨le_trans hlo.hφ0 h1, lt_of_le_of_lt h2 hhi.hφ1, le_trans hlo.hc h3, le_trans hlo.hv h4,
      le_trans hlo.hα0 h5, lt_of_le_of_lt h6 hhi.hα1, lt_of_lt_of_le hhi.hδ0 h7, le_trans h8 hlo.hδ1⟩

  have mc : ∀ {x y y' z w u : ℝ}, Adm x y z w u → y ≤ y' → lamF x y z w u ≤ lamF x y' z w u := by
    intro x y y' z w u h hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (lam_strictMono_c h hlt).le
  have mv : ∀ {x y z z' w u : ℝ}, Adm x y z w u → z ≤ z' → lamF x y z w u ≤ lamF x y z' w u := by
    intro x y z z' w u h hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (lam_strictMono_v h hlt).le
  have ma : ∀ {x y z w w' u : ℝ}, Adm x y z w' u → 0 ≤ w → w ≤ w' → lamF x y z w u ≤ lamF x y z w' u := by
    intro x y z w w' u h h0 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (lam_strictMono_alpha h h0 hlt).le
  have md : ∀ {x y z w u u' : ℝ}, Adm x y z w u → u ≤ u' → u' ≤ 1 → lamF x y z w u' ≤ lamF x y z w u := by
    intro x y z w u u' h hle h1
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (lam_strictAnti_delta h hlt h1).le
  have hαl0 := hlo.hα0
  constructor
  ·
    calc lamF φl cl vl αl δh ≤ lamF φ cl vl αl δh :=
          lam_mono_fe (adm hφ.1 hφ.2 le_rfl le_rfl le_rfl (le_trans hα.1 hα.2) (le_trans hδ.1 hδ.2) le_rfl)
            hlo.hφ0 hφ.1
      _ ≤ lamF φ c vl αl δh := mc (adm hφ.1 hφ.2 le_rfl le_rfl le_rfl (le_trans hα.1 hα.2)
            (le_trans hδ.1 hδ.2) le_rfl) hc.1
      _ ≤ lamF φ c v αl δh := mv (adm hφ.1 hφ.2 hc.1 le_rfl le_rfl (le_trans hα.1 hα.2)
            (le_trans hδ.1 hδ.2) le_rfl) hv.1
      _ ≤ lamF φ c v α δh := ma (adm hφ.1 hφ.2 hc.1 hv.1 hα.1 hα.2 (le_trans hδ.1 hδ.2) le_rfl) hαl0 hα.1
      _ ≤ lamF φ c v α δ := md (adm hφ.1 hφ.2 hc.1 hv.1 hα.1 hα.2 hδ.1 hδ.2) hδ.2 hlo.hδ1
  · calc lamF φ c v α δ ≤ lamF φh c v α δ :=
          lam_mono_fe (adm (le_trans hφ.1 hφ.2) le_rfl hc.1 hv.1 hα.1 hα.2 hδ.1 hδ.2)
            (le_trans hlo.hφ0 hφ.1) hφ.2
      _ ≤ lamF φh ch v α δ := mc (adm (le_trans hφ.1 hφ.2) le_rfl hc.1 hv.1 hα.1 hα.2 hδ.1 hδ.2) hc.2
      _ ≤ lamF φh ch vh α δ := mv (adm (le_trans hφ.1 hφ.2) le_rfl (le_trans hc.1 hc.2) hv.1 hα.1 hα.2
            hδ.1 hδ.2) hv.2
      _ ≤ lamF φh ch vh αh δ := ma (adm (le_trans hφ.1 hφ.2) le_rfl (le_trans hc.1 hc.2)
            (le_trans hv.1 hv.2) (le_trans hα.1 hα.2) le_rfl hδ.1 hδ.2) (le_trans hαl0 hα.1) hα.2
      _ ≤ lamF φh ch vh αh δl := md (adm (le_trans hφ.1 hφ.2) le_rfl (le_trans hc.1 hc.2)
            (le_trans hv.1 hv.2) (le_trans hα.1 hα.2) le_rfl le_rfl (le_trans hδ.1 hδ.2)) hδ.1
            (le_trans hδ.2 hlo.hδ1)

section Fixed

variable {F : ℝ → ℝ}

theorem antitone_comp {Λ Req : ℝ → ℝ} (hΛ : Monotone Λ) (hR : Antitone Req) : Antitone (Λ ∘ Req) :=
  fun _ _ h => hΛ (hR h)

theorem fixed_unique (hF : Antitone F) {x y : ℝ} (hx : F x = x) (hy : F y = y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hF h.le; rw [hx, hy] at this; linarith
  · exact h
  · have := hF h.le; rw [hx, hy] at this; linarith

theorem fixed_exists {lo hi : ℝ} (hle : lo ≤ hi) (hc : ContinuousOn F (Set.Icc lo hi))
    (hlo : lo ≤ F lo) (hhi : F hi ≤ hi) : ∃ x ∈ Set.Icc lo hi, F x = x := by
  have hg : ContinuousOn (fun x => F x - x) (Set.Icc lo hi) := hc.sub continuousOn_id
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x => F x - x) hi) ((fun x => F x - x) lo) := by
    simp only [Set.mem_Icc]; constructor <;> linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle hg h0
  exact ⟨x, hx, by simp only at hx0; linarith⟩

theorem fixed_mem {Λ Req : ℝ → ℝ} (hΛ : Monotone Λ) {Rlo Rhi x : ℝ} (hR : Rlo ≤ Req x ∧ Req x ≤ Rhi)
    (hx : Λ (Req x) = x) : Λ Rlo ≤ x ∧ x ≤ Λ Rhi :=
  ⟨hx ▸ hΛ hR.1, hx ▸ hΛ hR.2⟩

theorem fixed_iterate (hF : Antitone F) {x L U : ℝ} (hx : F x = x) (hL : L ≤ x) (hU : x ≤ U) :
    F U ≤ x ∧ x ≤ F L :=
  ⟨hx ▸ hF hU, hx ▸ hF hL⟩

theorem crossing_downset (hF : Antitone F) {x y : ℝ} (hyx : y ≤ x) (hx : x ≤ F x) : y ≤ F y :=
  le_trans hyx (le_trans hx (hF hyx))

theorem crossing_upset (hF : Antitone F) {x y : ℝ} (hxy : x ≤ y) (hx : F x ≤ x) : F y ≤ y :=
  le_trans (hF hxy) (le_trans hx hxy)

theorem fixed_side {Λ Req : ℝ → ℝ} (hΛ : Monotone Λ) {Rlo Rhi x L : ℝ} (hR : Rlo ≤ Req x ∧ Req x ≤ Rhi)
    (hx : Λ (Req x) = x) : (Λ Rhi < L → x < L) ∧ (L ≤ Λ Rlo → L ≤ x) := by
  obtain ⟨h1, h2⟩ := fixed_mem hΛ hR hx
  exact ⟨fun h => lt_of_le_of_lt h2 h, fun h => le_trans h h1⟩

theorem monotone_many_fixed : ∃ G : ℝ → ℝ, Monotone G ∧ G 1 = 1 ∧ G 2 = 2 :=
  ⟨id, monotone_id, rfl, rfl⟩

end Fixed

theorem corner_example : lamF (fe (2/5) (1/4) 1) 0 0 0 1 = 6/5 := by
  unfold lamF fe; norm_num

theorem corner_central_lo : lamF (fe (2/5) (3/25) 1) 0 0 (1/200) 1 < 11/10 := by
  unfold lamF fe; norm_num

theorem corner_wide_lo : lamF (fe (3/10) (3/25) 1) 0 0 (1/200) 1 < 107/100 := by
  unfold lamF fe; norm_num

theorem corner_central_hi : lamF (fe (1/2) (2/5) 1) (1/10) 0 (9/1000) (95/100) < 2 := by
  unfold lamF fe; norm_num

theorem corner_central_hi_gt : 89/50 < lamF (fe (1/2) (2/5) 1) (1/10) 0 (9/1000) (95/100) := by
  unfold lamF fe; norm_num

theorem corner_wide_hi : lamF (fe (3/5) (2/5) 1) (1/10) 0 (9/1000) (95/100) < 3 := by
  unfold lamF fe; norm_num

theorem corner_wide_hi_nocost : lamF (fe (3/5) (2/5) 1) 0 0 0 1 = 5/2 := by
  unfold lamF fe; norm_num

theorem corner_levy_hi : lamF 0 (1/10) 0 (9/1000) (95/100) < 117/100 := by
  unfold lamF; norm_num

theorem corner_ssg_example : lamF (fe (7/20) (1/2) (8/5)) 0 0 0 1 = 65/37 := by
  unfold lamF fe; norm_num

theorem threshold_e04_three_halves : (3/2 - 1) / ((3/2 - 1) + 3/2 * 1 * (2/5 : ℝ)) = 5/11 := by norm_num
theorem threshold_e04_two : (2 - 1) / ((2 - 1) + 2 * 1 * (2/5 : ℝ)) = 5/9 := by norm_num

noncomputable def cost2 (l1 l2 K L : ℝ) : ℝ := l1 * min L K + l2 * max (L - K) 0

theorem cost2_le {l1 l2 K L x1 x2 : ℝ} (hl : l1 ≤ l2) (hl1 : 0 ≤ l1) (_hx1 : 0 ≤ x1) (hx1K : x1 ≤ K)
    (hx2 : 0 ≤ x2) (hsum : x1 + x2 = L) : cost2 l1 l2 K L ≤ l1 * x1 + l2 * x2 := by
  unfold cost2
  rcases le_total L K with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    nlinarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    nlinarith

theorem cost2_attained {l1 l2 K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ x1 x2, 0 ≤ x1 ∧ x1 ≤ K ∧ 0 ≤ x2 ∧ x1 + x2 = L ∧ l1 * x1 + l2 * x2 = cost2 l1 l2 K L := by
  refine ⟨min L K, max (L - K) 0, le_min hL hK, min_le_right _ _, le_max_right _ _, ?_, rfl⟩
  rcases le_total L K with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem cost2_bounds {l1 l2 K L : ℝ} (hl : l1 ≤ l2) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    l1 * L ≤ cost2 l1 l2 K L ∧ cost2 l1 l2 K L ≤ l2 * L := by
  unfold cost2
  rcases le_total L K with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    constructor <;> nlinarith

theorem cost2_eq_iff {l1 l2 K L : ℝ} (hl : l1 < l2) (_hK : 0 ≤ K) :
    cost2 l1 l2 K L = l1 * L ↔ L ≤ K := by
  unfold cost2
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [min_eq_right hc.le, max_eq_left (by linarith)] at h
    nlinarith
  · intro h
    rw [min_eq_left h, max_eq_right (by linarith)]
    ring

theorem holds_iff_of_capacity {l1 l2 K L G : ℝ} (hl : l1 < l2) (hK : 0 ≤ K) (hLK : L ≤ K) :
    cost2 l1 l2 K L < G ↔ l1 * L < G := by
  rw [(cost2_eq_iff hl hK).mpr hLK]

theorem pooled_le {r1 r2 k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) :
    (r1 + r2) ^ 2 / (2 * (k1 + k2)) ≤ r1 ^ 2 / (2 * k1) + r2 ^ 2 / (2 * k2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (r1 * k2 - r2 * k1) ^ 2 := sq_nonneg _
  nlinarith [mul_pos hk1 hk2, sq_nonneg (r1 * k2 - r2 * k1)]

theorem equal_marginal {R k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2) :
    (k1 * R / (k1 + k2)) / k1 = (k2 * R / (k1 + k2)) / k2 := by
  field_simp

theorem no_cheaper_at_optimum {R L r1 r2 k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hsum : r1 + r2 = R + L) :
    L * (R / (k1 + k2)) ≤ r1 ^ 2 / (2 * k1) + r2 ^ 2 / (2 * k2) - R ^ 2 / (2 * (k1 + k2)) := by
  have hp := pooled_le (r1 := r1) (r2 := r2) hk1 hk2
  rw [hsum] at hp
  have hK : 0 < k1 + k2 := by linarith
  have he : (R + L) ^ 2 / (2 * (k1 + k2)) - R ^ 2 / (2 * (k1 + k2)) - L * (R / (k1 + k2))
      = L ^ 2 / (2 * (k1 + k2)) := by
    field_simp; ring
  have : 0 ≤ L ^ 2 / (2 * (k1 + k2)) := by positivity
  linarith

theorem incidence_blocks {ι : Type} (s g : ι → ℝ) (P : ℝ) (hP : 0 < P) (j : ι) (hs : 0 < s j) (hg : g j ≤ 0) :
    ¬ (∀ i, s i * P ≤ g i) := by
  intro h
  have := h j
  nlinarith [mul_pos hs hP]

theorem levy_feasible_iff {ι : Type} (g : ι → ℝ) (P n : ℝ) :
    (∀ i, (1 / n) * P ≤ g i) ↔ ∀ i, P / n ≤ g i := by
  simp [div_eq_inv_mul, mul_comm]

def lamUp (φ k' : ℝ) : ℝ := (1 - φ) * k'

theorem lam_up_lt_one {φ k' : ℝ} (hφ1 : φ < 1) (hk : k' < 1 / (1 - φ)) : lamUp φ k' < 1 := by
  unfold lamUp
  have h : 0 < 1 - φ := by linarith
  rw [lt_div_iff₀ h] at hk
  linarith

theorem lam_up_mul_down {φ : ℝ} (hφ1 : φ < 1) : lamUp φ 1 * lamF φ 0 0 0 1 = 1 := by
  unfold lamUp lamF
  have h : (1 - φ) ≠ 0 := by intro h; linarith
  field_simp
  ring

theorem lam_up_ge_one_of_undistorted {k' : ℝ} (hk : 1 ≤ k') : 1 ≤ lamUp 0 k' := by
  unfold lamUp; linarith

theorem ssg_pair : lamF (fe (7/20) (1/2) (8/5)) 0 0 0 1 = 65/37 ∧ lamUp (fe (7/20) (1/2) (8/5)) 1 = 37/65 := by
  unfold lamF lamUp fe; norm_num

section Programme

variable {ι : Type}

def MC (Φ lamM : ℝ → ℝ) : Prop :=
  Monotone lamM ∧ ∀ a b, a ≤ b → lamM a * (b - a) ≤ Φ b - Φ a ∧ Φ b - Φ a ≤ lamM b * (b - a)

theorem joint_of_each {Φ lamM : ℝ → ℝ} (hM : MC Φ lamM) (S : Finset ι) (hS : S.Nonempty) (G L : ι → ℝ)
    (R0 : ℝ) (hL : ∀ i ∈ S, 0 ≤ L i) (hG : ∀ i ∈ S, lamM (R0 + ∑ i ∈ S, L i) * L i < G i) :
    Φ (R0 + ∑ i ∈ S, L i) - Φ R0 < ∑ i ∈ S, G i := by
  have hsum : 0 ≤ ∑ i ∈ S, L i := Finset.sum_nonneg hL
  have h1 := (hM.2 R0 (R0 + ∑ i ∈ S, L i) (by linarith)).2
  have h2 : lamM (R0 + ∑ i ∈ S, L i) * (R0 + ∑ i ∈ S, L i - R0)
      = ∑ i ∈ S, lamM (R0 + ∑ i ∈ S, L i) * L i := by
    rw [← Finset.mul_sum]; ring
  have h3 : ∑ i ∈ S, lamM (R0 + ∑ i ∈ S, L i) * L i < ∑ i ∈ S, G i :=
    Finset.sum_lt_sum_of_nonempty hS hG
  linarith

theorem joint_needs_floor {Φ lamM : ℝ → ℝ} (hM : MC Φ lamM) (S : Finset ι) (G L : ι → ℝ) (R0 : ℝ)
    (hL : ∀ i ∈ S, 0 ≤ L i) (hJ : Φ (R0 + ∑ i ∈ S, L i) - Φ R0 < ∑ i ∈ S, G i) :
    lamM R0 * ∑ i ∈ S, L i < ∑ i ∈ S, G i := by
  have hsum : 0 ≤ ∑ i ∈ S, L i := Finset.sum_nonneg hL
  have h1 := (hM.2 R0 (R0 + ∑ i ∈ S, L i) (by linarith)).1
  have : R0 + ∑ i ∈ S, L i - R0 = ∑ i ∈ S, L i := by ring
  rw [this] at h1
  linarith

theorem purse_MC : MC (fun R => R + R ^ 2 / 2) (fun R => 1 + R) := by
  refine ⟨fun a b h => by show 1 + a ≤ 1 + b; linarith, fun a b hab => ⟨?_, ?_⟩⟩ <;> (beta_reduce; nlinarith [sq_nonneg (b - a)])

theorem bundling_example :
    let Φ : ℝ → ℝ := fun R => R + R ^ 2 / 2
    (Φ 1 - Φ 0 < 8/5) ∧ (8/5 + 8/5 < Φ 2 - Φ 0) := by
  norm_num

theorem req_antitone (A : Finset ι) (ρ L : ι → ℝ) (R0 : ℝ) (hL : ∀ i ∈ A, 0 ≤ L i) :
    Antitone (fun lam => R0 + ∑ i ∈ A.filter (fun i => lam < ρ i), L i) := by
  intro x y hxy
  dsimp only
  have hsub : A.filter (fun i => y < ρ i) ⊆ A.filter (fun i => x < ρ i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_le_of_lt hxy hi.2⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hL i (Finset.mem_filter.mp hi).1)
  linarith

theorem programme_justified_at_fixed_point {Φ lamM : ℝ → ℝ} (hM : MC Φ lamM) (A : Finset ι) (ρ L : ι → ℝ)
    (R0 lstar : ℝ) (hL : ∀ i ∈ A, 0 < L i)
    (hfix : lamM (R0 + ∑ i ∈ A.filter (fun i => lstar < ρ i), L i) = lstar)
    (hne : (A.filter (fun i => lstar < ρ i)).Nonempty) :
    Φ (R0 + ∑ i ∈ A.filter (fun i => lstar < ρ i), L i) - Φ R0
      < ∑ i ∈ A.filter (fun i => lstar < ρ i), ρ i * L i := by
  apply joint_of_each hM _ hne (fun i => ρ i * L i) L R0
  · intro i hi; exact (hL i (Finset.mem_filter.mp hi).1).le
  · intro i hi
    rw [hfix]
    have := Finset.mem_filter.mp hi
    exact mul_lt_mul_of_pos_right this.2 (hL i this.1)

theorem outsider_rejected {Φ lamM : ℝ → ℝ} (hM : MC Φ lamM) {Rstar lstar ρj Lj : ℝ} (hfix : lamM Rstar = lstar)
    (hρ : ρj ≤ lstar) (hL : 0 ≤ Lj) : ρj * Lj ≤ Φ (Rstar + Lj) - Φ Rstar := by
  have h1 := (hM.2 Rstar (Rstar + Lj) (by linarith)).1
  have : Rstar + Lj - Rstar = Lj := by ring
  rw [this, hfix] at h1
  nlinarith

end Programme

end Lex.LambdaSize
