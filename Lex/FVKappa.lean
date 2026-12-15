import Mathlib

open Finset

namespace Lex.FVKappa

noncomputable def felt (κ r x : ℝ) : ℝ := x - (κ - 1) * max 0 (r - x)

theorem felt_of_le {κ r x : ℝ} (h : r ≤ x) : felt κ r x = x := by
  unfold felt; rw [max_eq_left (by linarith)]; ring

theorem felt_of_ge {κ r x : ℝ} (h : x ≤ r) : felt κ r x = x - (κ - 1) * (r - x) := by
  unfold felt; rw [max_eq_right (by linarith)]

noncomputable def refUse (α u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => refUse α u n + α * (0 - refUse α u n)

theorem refUse_eq (α u : ℝ) (n : ℕ) : refUse α u n = (1 - α) ^ n * u := by
  induction n with
  | zero => simp [refUse]
  | succ n ih => simp only [refUse, ih]; ring

theorem refUse_nonneg {α u : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ refUse α u n := by
  rw [refUse_eq]; exact mul_nonneg (pow_nonneg (by linarith) n) hu

noncomputable def D (δ : ℝ) (H : ℕ) : ℝ := ∑ t ∈ range H, δ ^ t

noncomputable def P (α δ : ℝ) (H : ℕ) : ℝ := ∑ t ∈ range H, (δ * (1 - α)) ^ t

noncomputable def lossAt (κ α u : ℝ) (t : ℕ) : ℝ := felt κ u u - felt κ (refUse α u t) 0

theorem lossAt_eq {κ α u : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) (t : ℕ) :
    lossAt κ α u t = u + (κ - 1) * ((1 - α) ^ t * u) := by
  unfold lossAt
  rw [felt_of_le le_rfl, felt_of_ge (refUse_nonneg hα hu t), refUse_eq]; ring

noncomputable def feltLoss (κ α δ u : ℝ) (H : ℕ) : ℝ := ∑ t ∈ range H, δ ^ t * lossAt κ α u t

theorem feltLoss_eq {κ α δ u : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) (H : ℕ) :
    feltLoss κ α δ u H = u * D δ H + (κ - 1) * u * P α δ H := by
  unfold feltLoss D P
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [lossAt_eq hα hu, mul_pow]; ring

noncomputable def share (α δ : ℝ) (H : ℕ) : ℝ := P α δ H / D δ H

def mult (κ s : ℝ) : ℝ := 1 + (κ - 1) * s

theorem feltLoss_eq_mult {κ α δ u : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) {H : ℕ} (hD : 0 < D δ H) :
    feltLoss κ α δ u H = (u * D δ H) * mult κ (share α δ H) := by
  rw [feltLoss_eq hα hu, mult, share]; field_simp

theorem award_indiff {κ α δ u A w : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) {H : ℕ} (hD : 0 < D δ H) :
    A - w - feltLoss κ α δ u H = 0 ↔ A = (u * D δ H) * mult κ (share α δ H) + w := by
  rw [feltLoss_eq_mult hα hu hD]; constructor <;> intro h <;> linarith

theorem award_whole_iff {κ α δ u A w : ℝ} (hα : α ≤ 1) (hu : 0 ≤ u) {H : ℕ} (hD : 0 < D δ H) :
    0 ≤ A - w - feltLoss κ α δ u H ↔ (u * D δ H) * mult κ (share α δ H) + w ≤ A := by
  rw [feltLoss_eq_mult hα hu hD]; constructor <;> intro h <;> linarith

theorem D_pos {δ : ℝ} (hδ : 0 ≤ δ) {H : ℕ} (hH : 0 < H) : 0 < D δ H := by
  unfold D
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  rw [sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ t ∈ range k, δ ^ (t + 1) := sum_nonneg fun t _ => pow_nonneg hδ _
  linarith

theorem P_nonneg {α δ : ℝ} (hα : α ≤ 1) (hδ : 0 ≤ δ) (H : ℕ) : 0 ≤ P α δ H :=
  sum_nonneg fun t _ => pow_nonneg (mul_nonneg hδ (by linarith)) _

theorem P_le_D {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hδ : 0 ≤ δ) (H : ℕ) : P α δ H ≤ D δ H := by
  unfold P D
  refine sum_le_sum fun t _ => ?_
  exact pow_le_pow_left₀ (mul_nonneg hδ (by linarith)) (by nlinarith) t

theorem share_nonneg {α δ : ℝ} (hα : α ≤ 1) (hδ : 0 ≤ δ) (H : ℕ) : 0 ≤ share α δ H :=
  div_nonneg (P_nonneg hα hδ H) (sum_nonneg fun t _ => pow_nonneg hδ t)

theorem share_le_one {α δ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hδ : 0 ≤ δ) {H : ℕ} (hD : 0 < D δ H) :
    share α δ H ≤ 1 := by
  unfold share; rw [div_le_one hD]; exact P_le_D hα0 hα hδ H

theorem share_eq_one_of_alpha_zero {δ : ℝ} {H : ℕ} (hD : 0 < D δ H) : share 0 δ H = 1 := by
  unfold share P; simp only [sub_zero, mul_one]; exact div_self hD.ne'

theorem mult_one (s : ℝ) : mult 1 s = 1 := by simp [mult]

theorem one_le_mult {κ s : ℝ} (hκ : 1 ≤ κ) (hs : 0 ≤ s) : 1 ≤ mult κ s := by
  unfold mult; nlinarith

theorem mult_le_kappa {κ s : ℝ} (hκ : 1 ≤ κ) (hs : s ≤ 1) : mult κ s ≤ κ := by
  unfold mult; nlinarith

theorem mult_mono {κ κ' s s' : ℝ} (hκ : 1 ≤ κ) (hκκ' : κ ≤ κ') (hs : 0 ≤ s) (hss' : s ≤ s') :
    mult κ s ≤ mult κ' s' := by
  unfold mult; nlinarith

theorem kappa_award_enough {κ κbar α δ u : ℝ} (hκ : 1 ≤ κ) (hκbar : κ ≤ κbar) (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (hδ : 0 ≤ δ) (hu : 0 ≤ u) {H : ℕ} (hD : 0 < D δ H) :
    feltLoss κ α δ u H ≤ κbar * (u * D δ H) := by
  rw [feltLoss_eq_mult hα hu hD]
  have h1 := mult_le_kappa hκ (share_le_one hα0 hα hδ hD)
  have hm : 0 ≤ u * D δ H := mul_nonneg hu hD.le
  nlinarith

theorem share_undisc_le {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1) {H : ℕ} (hH : 0 < H) :
    share α 1 H ≤ (1 / α) / H := by
  have hD : D 1 H = H := by simp [D]
  have hP : P α 1 H ≤ 1 / α := by
    unfold P
    simp only [one_mul]
    have hq : (1 - α) ≠ 1 := by intro h; linarith
    rw [geom_sum_eq hq]
    have hpow : 0 ≤ (1 - α) ^ H := pow_nonneg (by linarith) H
    have : ((1 - α) ^ H - 1) / (1 - α - 1) = (1 - (1 - α) ^ H) / α := by
      rw [show (1 - α - 1) = -α by ring, div_neg, ← neg_div]; ring_nf
    rw [this, div_le_div_iff_of_pos_right hα0]; linarith
  unfold share; rw [hD]
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  exact div_le_div_of_nonneg_right hP hHpos.le

theorem mult_undisc_le_kappaEff {κ α : ℝ} (hκ : 1 ≤ κ) (hα0 : 0 < α) (hα : α ≤ 1) {H : ℕ} (hH : 0 < H) :
    mult κ (share α 1 H) ≤ 1 + (κ - 1) * ((1 / α) / H) := by
  unfold mult
  have := share_undisc_le hα0 hα hH
  nlinarith

theorem feltLossPerp_hasSum {κ α δ u : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hu : 0 ≤ u) :
    HasSum (fun t => δ ^ t * lossAt κ α u t) (u / (1 - δ) + (κ - 1) * u / (1 - δ * (1 - α))) := by
  have hq0 : 0 ≤ δ * (1 - α) := mul_nonneg hδ0 (by linarith)
  have hq1 : δ * (1 - α) < 1 := by nlinarith
  have h1 := (hasSum_geometric_of_lt_one hδ0 hδ1).mul_left u
  have h2 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((κ - 1) * u)
  have h := h1.add h2
  convert h using 1
  · funext t; rw [lossAt_eq hα hu, mul_pow]; ring
  · rw [div_eq_mul_inv, div_eq_mul_inv]

noncomputable def sharePerp (α δ : ℝ) : ℝ := (1 - δ) / (1 - δ * (1 - α))

theorem sharePerp_eq {α ρ : ℝ} (hρ : 0 < ρ) : sharePerp α (1 / (1 + ρ)) = ρ / (ρ + α) := by
  unfold sharePerp
  have h1 : (1 + ρ) ≠ 0 := by linarith
  have hnum : 1 - 1 / (1 + ρ) = ρ / (1 + ρ) := by field_simp; ring
  have hden : 1 - 1 / (1 + ρ) * (1 - α) = (ρ + α) / (1 + ρ) := by field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1]

theorem sharePerp_eq_mu {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    sharePerp (1 / μ) (1 / (1 + ρ)) = ρ * μ / (1 + ρ * μ) := by
  rw [sharePerp_eq hρ]
  field_simp; ring

theorem award_perp {κ α δ u : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    u / (1 - δ) + (κ - 1) * u / (1 - δ * (1 - α)) = (u / (1 - δ)) * mult κ (sharePerp α δ) := by
  unfold mult sharePerp
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : (1 - δ * (1 - α)) ≠ 0 := by nlinarith
  field_simp

theorem sharePerp_mem {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ sharePerp α δ ∧ sharePerp α δ ≤ 1 := by
  unfold sharePerp
  have hpos : 0 < 1 - δ * (1 - α) := by nlinarith
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  rw [div_le_one hpos]; nlinarith

theorem netting_whole_iff {κ r m A : ℝ} (hκ : 1 ≤ κ) : r ≤ felt κ r (r - m + A) ↔ m ≤ A := by
  constructor
  · intro h
    by_contra hlt'
    have hlt : A < m := lt_of_not_ge hlt'
    rw [felt_of_ge (by linarith)] at h
    nlinarith
  · intro h; rw [felt_of_le (by linarith)]; linarith

theorem netting_market_whole (κ r m : ℝ) : felt κ r (r - m + m) = r := by
  rw [felt_of_le (by linarith)]; ring

theorem netting_below_fails {κ r m A : ℝ} (hκ : 1 ≤ κ) (hA : A < m) : felt κ r (r - m + A) < r := by
  by_contra h'; have h := le_of_not_gt h'; have := (netting_whole_iff hκ).mp h; linarith

theorem market_award_whole_iff {κ s m : ℝ} (hm : 0 < m) (hκ : 1 ≤ κ) (hs : 0 ≤ s) :
    m * mult κ s ≤ m ↔ κ = 1 ∨ s = 0 := by
  unfold mult
  constructor
  · intro h
    have h' : (κ - 1) * s ≤ 0 := by nlinarith
    have h0 : (κ - 1) * s = 0 := le_antisymm h' (mul_nonneg (by linarith) hs)
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; exact h1
  · rintro (rfl | rfl) <;> simp

theorem market_award_fails_use {κ s m : ℝ} (hm : 0 < m) (hκ : 1 < κ) (hs : 0 < s) : m < m * mult κ s := by
  unfold mult; nlinarith [mul_pos (by linarith : (0:ℝ) < κ - 1) hs]

theorem pooled_award_iff {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (loss : ι → ℝ) (A : ℝ) :
    (∀ i ∈ S, loss i ≤ A) ↔ S.sup' hS loss ≤ A :=
  (Finset.sup'_le_iff hS loss).symm

theorem class_multiple_enough {ι : Type*} (S : Finset ι) (κ sh : ι → ℝ) {κbar sbar m : ℝ} (hm : 0 ≤ m)
    (hκ : ∀ i ∈ S, 1 ≤ κ i ∧ κ i ≤ κbar) (hs : ∀ i ∈ S, 0 ≤ sh i ∧ sh i ≤ sbar) :
    ∀ i ∈ S, m * mult (κ i) (sh i) ≤ m * mult κbar sbar := fun i hi =>
  mul_le_mul_of_nonneg_left (mult_mono (hκ i hi).1 (hκ i hi).2 (hs i hi).1 (hs i hi).2) hm

theorem class_multiple_exact {ι : Type*} (S : Finset ι) (κ sh : ι → ℝ) {κbar sbar m A : ℝ}
    {j : ι} (hj : j ∈ S) (hκj : κ j = κbar) (hsj : sh j = sbar)
    (hA : ∀ i ∈ S, m * mult (κ i) (sh i) ≤ A) : m * mult κbar sbar ≤ A := by
  have := hA j hj; rwa [hκj, hsj] at this

theorem example_central : mult 2 ((1 / 20) * 2 / (1 + (1 / 20) * 2)) = 12 / 11 := by
  unfold mult; norm_num

theorem example_top : mult (5 / 2) ((7 / 100) * 5 / (1 + (7 / 100) * 5)) = 25 / 18 := by
  unfold mult; norm_num

end Lex.FVKappa
