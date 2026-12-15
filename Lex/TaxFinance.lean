import Lex.TaxBases
import Lex.SharesGain

open Finset

namespace Lex.TaxFinance

open Contract

section Value

variable {σ : Type*} [Fintype σ]

def valueOf (q : σ → ℝ) (X : σ → ℝ) : ℝ := ∑ s, q s * X s

def excess (R P : ℝ) (X : σ → ℝ) : σ → ℝ := fun s => X s - R * P

theorem valueOf_smul (q X : σ → ℝ) (τ : ℝ) : valueOf q (fun s => τ * X s) = τ * valueOf q X := by
  unfold valueOf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

theorem valueOf_excess {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (P : ℝ) (X : σ → ℝ) :
    valueOf q (excess R P X) = valueOf q X - P := by
  unfold valueOf excess
  have h : ∑ s, q s * (X s - R * P) = ∑ s, q s * X s - (∑ s, q s * R) * P := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [h, hq, one_mul]

theorem excessTax_value {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ P : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * excess R P X s) = τ * (valueOf q X - P) := by
  rw [valueOf_smul, valueOf_excess hq]

theorem risk_premium_untaxed {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * excess R (valueOf q X) X s) = 0 := by
  rw [excessTax_value hq]; ring

theorem incomeTax_value {q : σ → ℝ} {R : ℝ} (hR : R ≠ 0) (hq : ∑ s, q s * R = 1) (τ : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * (X s - valueOf q X)) = τ * valueOf q X * (R - 1) / R := by
  have hs : ∑ s, q s = 1 / R := by
    rw [← Finset.sum_mul] at hq; field_simp; linarith
  have h : valueOf q (fun s => τ * (X s - valueOf q X)) =
      valueOf q (fun s => τ * X s) - τ * valueOf q X * ∑ s, q s := by
    have e : valueOf q (fun s => τ * (X s - valueOf q X)) =
        ∑ s, (q s * (τ * X s) - τ * valueOf q X * q s) := by
      unfold valueOf; exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [h, valueOf_smul, hs]; field_simp

omit [Fintype σ] in

theorem domar_musgrave {τ : ℝ} (hτ : τ ≠ 1) (a : ℝ) (e : σ → ℝ) (s : σ) :
    (1 - τ) * (a / (1 - τ) * e s) = a * e s ∧
      τ * (a / (1 - τ) * e s) = τ / (1 - τ) * a * e s := by
  have h : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  constructor
  · field_simp
  · ring

omit [Fintype σ] in

theorem cap_binds {τ A : ℝ} (hτ : 0 < τ) (hA : A ≠ 0) (e : σ → ℝ) (s : σ) (he : e s ≠ 0) :
    (1 - τ) * (A * e s) ≠ A * e s := by
  intro h
  have : τ * (A * e s) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact (ne_of_gt hτ) h1
  · exact (mul_ne_zero hA he) h1

theorem no_offset_ge {q : σ → ℝ} (hq0 : ∀ s, 0 ≤ q s) {τ : ℝ} (hτ : 0 ≤ τ) (e : σ → ℝ) :
    valueOf q (fun s => τ * e s) ≤ valueOf q (fun s => τ * max (e s) 0) := by
  unfold valueOf
  exact Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ) (hq0 s))

theorem no_offset_taxes_risk {q : σ → ℝ} (hq0 : ∀ s, 0 ≤ q s) {τ : ℝ} (hτ : 0 < τ) (e : σ → ℝ)
    (hl : ∃ s, 0 < q s ∧ e s < 0) :
    valueOf q (fun s => τ * e s) < valueOf q (fun s => τ * max (e s) 0) := by
  unfold valueOf
  obtain ⟨s₀, hq₀, he₀⟩ := hl
  refine Finset.sum_lt_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le) (hq0 s))
    ⟨s₀, Finset.mem_univ _, ?_⟩
  have : e s₀ < max (e s₀) 0 := lt_of_lt_of_le he₀ (le_max_right _ _)
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left this hτ) hq₀

end Value

section Timing

theorem mtm_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) = τ * (P n / R ^ n - P 0) := by
  have h : ∀ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) =
      τ * (P (t + 1) / R ^ (t + 1)) - τ * (P t / R ^ t) := by
    intro t _
    have ht : R ^ t ≠ 0 := pow_ne_zero _ hR
    rw [pow_succ]; field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub (fun t => τ * (P t / R ^ t))]
  simp only [pow_zero, div_one]; ring

theorem realization_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    τ * (P n - R ^ n * P 0) / R ^ n = τ * (P n / R ^ n - P 0) := by
  have h : R ^ n ≠ 0 := pow_ne_zero _ hR
  field_simp

theorem realization_eq_mtm {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    τ * (P n - R ^ n * P 0) / R ^ n = ∑ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) := by
  rw [realization_pv hR, mtm_pv hR]

theorem switch_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (A B : ℕ → ℝ) (k m : ℕ) (hB : B k = A k) :
    τ * (A k - R ^ k * A 0) / R ^ k + τ * (B (k + m) - R ^ m * B k) / R ^ (k + m) =
      τ * (B (k + m) / R ^ (k + m) - A 0) := by
  have h1 : R ^ k ≠ 0 := pow_ne_zero _ hR
  have h2 : R ^ m ≠ 0 := pow_ne_zero _ hR
  rw [hB, pow_add]; field_simp; ring

theorem deferral_advantage {a τ : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (n : ℕ) :
    (1 + a * (1 - τ)) ^ n ≤ (1 - τ) * (1 + a) ^ n + τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
    have hy : 0 ≤ 1 + a * (1 - τ) := by nlinarith
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hy,
      mul_nonneg (mul_nonneg (mul_nonneg ha hτ0) (sub_nonneg.2 hτ1)) (sub_nonneg.2 hx)]

theorem deferral_advantage_strict {a τ : ℝ} (ha : 0 < a) (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 2 ≤ n) :
    (1 + a * (1 - τ)) ^ n < (1 - τ) * (1 + a) ^ n + τ := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [mul_pos (mul_pos (mul_pos ha ha) hτ0) (sub_pos.2 hτ1)]
  | succ n hn ih =>
    have hx : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
    have hy : 0 < 1 + a * (1 - τ) := by nlinarith
    rw [pow_succ, pow_succ]
    nlinarith [mul_lt_mul_of_pos_right ih hy,
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hτ0.le) (sub_nonneg.2 hτ1.le)) (sub_nonneg.2 hx)]

theorem deferral_value {R τ g : ℝ} (hR : 1 < R) (hτg : 0 < τ * g) {k n : ℕ} (hkn : k < n) :
    τ * g / R ^ n < τ * g / R ^ k :=
  div_lt_div_of_pos_left hτg (pow_pos (by linarith) k) (pow_lt_pow_right₀ hR hkn)

theorem timing_option (D : ℕ → ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (h : ∃ j ≤ n, D j < D n) :
    ∃ k ≤ n, (∀ j ≤ n, D k ≤ D j) ∧ τ * (D k - D 0) < τ * (D n - D 0) := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (range (n + 1)) D ⟨n, Finset.mem_range.2 (by omega)⟩
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), fun j hj => hmin j (Finset.mem_range.2 (by omega)), ?_⟩
  obtain ⟨j, hj, hjn⟩ := h
  have : D k < D n := lt_of_le_of_lt (hmin j (Finset.mem_range.2 (by omega))) hjn
  exact mul_lt_mul_of_pos_left (by linarith) hτ

theorem straddle_defers {R τ d : ℝ} (hR : 1 < R) (hτd : 0 < τ * d) {n : ℕ} (hn : 1 ≤ n) :
    0 < τ * d - τ * d / R ^ n := by
  have h1 : 1 < R ^ n := one_lt_pow₀ hR (by omega)
  have : τ * d / R ^ n < τ * d := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

theorem short_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ) :
    τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) = τ * (P k / R ^ k - P (k + m) / R ^ (k + m)) := by
  have h1 : R ^ k ≠ 0 := pow_ne_zero _ hR
  have h2 : R ^ m ≠ 0 := pow_ne_zero _ hR
  rw [pow_add]; field_simp

theorem hedge_equals_sale {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ) :
    τ * (P (k + m) - R ^ (k + m) * P 0) / R ^ (k + m) + τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) =
      τ * (P k - R ^ k * P 0) / R ^ k := by
  rw [realization_pv hR, short_pv hR, realization_pv hR]; ring

end Timing

section Classes

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in

theorem leverage_neutral (R P b : ℝ) (X : σ → ℝ) (s : σ) :
    (X s - R * b) - R * (P - b) = excess R P X s := by
  unfold excess; ring

theorem incomeTax_leverage {q : σ → ℝ} {R : ℝ} (hR : R ≠ 0) (hq : ∑ s, q s * R = 1) (τg τi : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τg * (X s - valueOf q X)) - τi * (R - 1) * valueOf q X / R =
      (τg - τi) * valueOf q X * (R - 1) / R := by
  rw [incomeTax_value hR hq]; ring

theorem incomeTax_leverage_neg {τg τi b R : ℝ} (hτ : τg < τi) (hb : 0 < b) (hR : 1 < R) :
    (τg - τi) * b * (R - 1) / R < 0 := by
  apply div_neg_of_neg_of_pos _ (by linarith)
  have : (τg - τi) * b < 0 := mul_neg_of_neg_of_pos (by linarith) hb
  nlinarith

theorem classes_free {ι : Type*} (I : Finset ι) {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ : ι → ℝ)
    (X : ι → σ → ℝ) :
    ∑ i ∈ I, valueOf q (fun s => τ i * excess R (valueOf q (X i)) (X i) s) = 0 := by
  exact Finset.sum_eq_zero (fun i _ => risk_premium_untaxed hq (τ i) (X i))

end Classes

section Carry

variable {σ : Type*} [Fintype σ]

theorem carry_lex {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (te tg : ℝ) (X : σ → ℝ) :
    valueOf q X - te * valueOf q X - valueOf q (fun s => tg * excess R (valueOf q X) X s) =
      (1 - te) * valueOf q X := by
  rw [risk_premium_untaxed hq]; ring

theorem carry_capital {q : σ → ℝ} {R : ℝ} (tg : ℝ) (X : σ → ℝ) :
    valueOf q X - valueOf q (fun s => tg * excess R 0 X s) = (1 - tg) * valueOf q X := by
  have : (fun s => tg * excess R 0 X s) = fun s => tg * X s := by
    funext s; unfold excess; ring
  rw [this, valueOf_smul]; ring

theorem carry_conversion {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (te tg : ℝ) (X : σ → ℝ) :
    (valueOf q X - valueOf q (fun s => tg * excess R 0 X s)) -
      (valueOf q X - te * valueOf q X - valueOf q (fun s => tg * excess R (valueOf q X) X s)) =
        (te - tg) * valueOf q X := by
  rw [carry_capital (R := R), carry_lex hq]; ring

theorem carry_at_realization (q : σ → ℝ) (te : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => te * X s) = te * valueOf q X :=
  valueOf_smul q X te

end Carry

section Veil

noncomputable def structSurplus (S k sv : ℝ) : ℝ := if k < sv then S - k else S

theorem structures_lowers_surplus {S k sv : ℝ} (hk : 0 < k) (hsv : k < sv) :
    structSurplus S k 0 = S ∧ structSurplus S k sv < S := by
  unfold structSurplus
  refine ⟨by simp only [show ¬ k < 0 by linarith, ite_false], ?_⟩
  simp only [hsv, ite_true]; linarith

variable {W : World} {C : Contract W}

theorem no_costly_structuring_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {S k : ℝ}
    (hk : 0 < k) (hS : Contract.SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (S - k) = Contract.total C G l' s - S) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s]⟩

theorem Justified.no_costly_structuring [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {l l' : C.Law} {S k : ℝ} (hk : 0 < k) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (S - k) = total C G l' s - S) : ¬ C.Justified l :=
  no_costly_structuring_of_sharesGain hk (hTr.sharesGain hl' fun s => by linarith [hacc s]) hout hacc

end Veil

namespace Models

noncomputable def q : Fin 2 → ℝ := fun _ => 1 / 4

noncomputable def stock : Fin 2 → ℝ := ![4, 0]

noncomputable def call : Fin 2 → ℝ := ![3, 0]

noncomputable def put : Fin 2 → ℝ := ![0, 1]

noncomputable def bond : Fin 2 → ℝ := ![1, 1]

theorem q_normal : ∑ s, q s * 2 = 1 := by
  simp [q]; norm_num

theorem stock_fair : valueOf q stock = 1 ∧ valueOf q call = 3 / 4 ∧ valueOf q put = 1 / 4 ∧
    valueOf q bond = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [valueOf, q, stock, call, put, bond, Fin.sum_univ_two] <;> norm_num

theorem parity (s : Fin 2) : stock s + put s - call s = bond s := by
  fin_cases s <;> norm_num [stock, put, call, bond]

theorem rent_taxed : valueOf q (fun s => (1 / 2 : ℝ) * excess 2 (1 / 2) stock s) = 1 / 4 := by
  rw [excessTax_value q_normal, stock_fair.1]; norm_num

theorem no_offset_bites :
    valueOf q (fun s => (1 / 2 : ℝ) * excess 2 1 stock s) = 0 ∧
      valueOf q (fun s => (1 / 2 : ℝ) * max (excess 2 1 stock s) 0) = 1 / 4 := by
  constructor
  · rw [excessTax_value q_normal, stock_fair.1]; norm_num
  · simp [valueOf, q, excess, stock, Fin.sum_univ_two]; norm_num

theorem parity_income_arbitrage :
    (1 / 2 : ℝ) * valueOf q stock * (2 - 1) / 2 + 0 * (valueOf q put - valueOf q call) * (2 - 1) / 2 = 1 / 4 ∧
      (1 / 2 : ℝ) * valueOf q bond * (2 - 1) / 2 = 1 / 8 ∧
      valueOf q stock + valueOf q put - valueOf q call = valueOf q bond := by
  obtain ⟨h1, h2, h3, h4⟩ := stock_fair
  rw [h1, h2, h3, h4]; norm_num

end Models

end Lex.TaxFinance
