import Lex.MarketFailures
import Lex.Tax
import Lex.TaxBases
import Lex.ExportRenewal
import Lex.GlobalGoods
import Lex.TradeII
import Lex.CounterTax
import Lex.NydVatCost
import Lex.LambdaRatios
import Lex.LambdaRatiosII

open Finset

namespace Lex
namespace Clauses
namespace Tax

section X1

open MarketFailures

def X1_3 (t : ℝ) : Prop := t ≤ 1 / 2

theorem exists_ge_avg {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ∃ i, avg x ≤ x i := by
  by_contra h
  push Not at h
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∑ i, x i < ∑ _i : ι, avg x := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold avg at hs
  rw [mul_div_cancel₀ _ hn.ne'] at hs
  exact lt_irrefl _ hs

theorem X1_3_iff {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hX : 0 < avg x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    X1_3 t ↔ ¬ ∀ i, taxWelfare x t i < taxWelfare x (1 / 2) i := by
  constructor
  · intro h hall
    obtain ⟨i, hi⟩ := exists_ge_avg x
    have := hall i
    unfold taxWelfare at this
    unfold X1_3 at h
    have h1 : 0 ≤ 1 / 2 - t := by linarith
    have key : 0 ≤ (1 / 2 - t) * (x i * (3 / 2 - t) / 2 - avg x * (1 / 2 - t)) := by
      apply mul_nonneg h1
      nlinarith
    nlinarith
  · intro h
    by_contra hc
    exact h fun i => laffer x hx hX (lt_of_not_ge hc) ht1 i

def X1_3c (h tp : ℝ) : Prop := tp = h

theorem X1_3c_iff (β h R x τ t tp : ℝ) :
    X1_3c h tp ↔ ∀ tp', Lex.Tax.surplus β h R x tp' τ t ≤ Lex.Tax.surplus β h R x tp τ t := by
  constructor
  · intro htp tp'
    rw [htp]
    have := Lex.Tax.pigou_best β h R x tp' τ t
    nlinarith [sq_nonneg (tp' - h)]
  · intro H
    have e := Lex.Tax.pigou_best β h R x tp τ t
    have := H h
    have : (tp - h) ^ 2 = 0 := by nlinarith [sq_nonneg (tp - h)]
    unfold X1_3c
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

end X1

section X2

def X2_1 (β h R Rev tp τ t : ℝ) : Prop :=
  tp = h ∧ τ ≤ 1 ∧ (t ≠ 0 → τ = 1 ∧ h * (β - h) + R < Rev)

theorem X2_1_iff {β h R x Rev tp τ t : ℝ} (hx : 0 < x) (hRev : Rev ≤ h * (β - h) + R)
    (hraise : Rev ≤ Lex.Tax.revenue β R x tp τ t) :
    X2_1 β h R Rev tp τ t ↔
      τ ≤ 1 ∧ ∀ tp' τ' t', τ' ≤ 1 → Rev ≤ Lex.Tax.revenue β R x tp' τ' t' →
        Lex.Tax.surplus β h R x tp' τ' t' ≤ Lex.Tax.surplus β h R x tp τ t := by
  constructor
  · rintro ⟨htp, hτ, ht⟩
    have ht0 : t = 0 := by
      by_contra hne
      exact absurd hRev (not_le.2 (ht hne).2)
    subst htp ht0
    refine ⟨hτ, fun tp' τ' t' _ _ => ?_⟩
    have h1 := (Lex.Tax.priority β tp R x hx tp' τ' t').1
    unfold Lex.Tax.surplus at h1 ⊢
    linarith
  · rintro ⟨hτ, H⟩
    have hfb := H h 1 0 le_rfl (by
      have : Lex.Tax.revenue β R x h 1 0 = h * (β - h) + R := (Lex.Tax.priority β h R x hx h 1 0).2.2
      linarith)
    have hle := (Lex.Tax.priority β h R x hx tp τ t).1
    have heq : Lex.Tax.surplus β h R x tp τ t = Lex.Tax.surplus β h R x h 1 0 := le_antisymm hle hfb
    have htp : tp = h := by
      by_contra hne; exact absurd heq ((Lex.Tax.priority β h R x hx tp τ t).2.1 (Or.inl hne)).ne
    have ht : t = 0 := by
      by_contra hne; exact absurd heq ((Lex.Tax.priority β h R x hx tp τ t).2.1 (Or.inr hne)).ne
    exact ⟨htp, hτ, fun hne => absurd ht hne⟩

theorem X2_1_lam {lam t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    LambdaRatios.Passes lam (1 ^ 2 / 2 - (1 - t) ^ 2 / 2) (t * (1 - t)) ↔ lam < 1 + t / (2 * (1 - t)) := by
  have hL : 0 < t * (1 - t) := mul_pos ht (by linarith)
  rw [LambdaRatios.passes_iff_lt_ratio hL]
  have e : (1 ^ 2 / 2 - (1 - t) ^ 2 / 2) / (t * (1 - t)) = 1 + t / (2 * (1 - t)) := by
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp; ring
  rw [e]

def X2_2 {ι : Type*} (k r : ι → ℝ) : Prop := ∀ i j, r i / k i = r j / k j

theorem quad_hasDeriv {k : ℝ} (hk : 0 < k) (y : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2 / (2 * k)) (y / k) y := by
  have := (hasDerivAt_pow 2 y).div_const (2 * k)
  convert this using 1
  field_simp
  ring

theorem X2_2_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k r : ι → ℝ} (hk : ∀ i, 0 < k i) :
    X2_2 k r ↔ ∀ r' : ι → ℝ, ∑ i, r' i = ∑ i, r i →
      ∑ i, r i ^ 2 / (2 * k i) ≤ ∑ i, r' i ^ 2 / (2 * k i) := by
  constructor
  · intro h r' hs
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · simp
    have : Nonempty ι := ⟨i₀⟩
    set c := r i₀ / k i₀
    have hr : ∀ i, r i = c * k i := fun i => by
      have := h i i₀; rw [div_eq_iff (hk i).ne'] at this; rw [this]
    have hK : 0 < ∑ i, k i := Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty
    have hge := TaxBases.quad_burden_ge Finset.univ k r' (fun i _ => hk i)
    have hR : ∑ i, r i = c * ∑ i, k i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hr i
    have hL : ∑ i, r i ^ 2 / (2 * k i) = c ^ 2 * (∑ i, k i) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [hr i]; field_simp [(hk i).ne']
    rw [hL]
    rw [hs, hR] at hge
    have : (c * ∑ i, k i) ^ 2 / (2 * ∑ i, k i) = c ^ 2 * (∑ i, k i) / 2 := by field_simp
    linarith
  · intro H i j
    exact TaxBases.equal_marginal_burden (f := fun i z => z ^ 2 / (2 * k i)) (r := r)
      (d := fun i => r i / k i) (fun i => quad_hasDeriv (hk i) (r i)) (fun r' hs => H r' hs) i j

def X2_2p {ι : Type*} (S e r : ι → ℝ) : Prop := ∃ c, ∀ i, r i = c * (S i / e i)

theorem X2_2p_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S e r : ι → ℝ} (hS : ∀ i, 0 < S i)
    (he : ∀ i, 0 < e i) :
    X2_2p S e r ↔ ∀ r' : ι → ℝ, ∑ i, r' i = ∑ i, r i →
      ∑ i, r i ^ 2 / (2 * (S i / e i)) ≤ ∑ i, r' i ^ 2 / (2 * (S i / e i)) := by
  have hk : ∀ i, 0 < S i / e i := fun i => div_pos (hS i) (he i)
  rw [← X2_2_iff hk]
  constructor
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j, mul_div_cancel_right₀ _ (hk i).ne', mul_div_cancel_right₀ _ (hk j).ne']
  · intro h
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => isEmptyElim i⟩
    refine ⟨r i₀ / (S i₀ / e i₀), fun i => ?_⟩
    rw [← h i i₀, div_mul_cancel₀ _ (hk i).ne']

end X2

section X3

def X3_2 (h tp : ℝ) : Prop := tp = h

theorem X3_2_iff (β h R x τ t tp : ℝ) :
    X3_2 h tp ↔ ∀ tp', Lex.Tax.surplus β h R x tp' τ t ≤ Lex.Tax.surplus β h R x tp τ t :=
  X1_3c_iff β h R x τ t tp

theorem X3_2_lam {lam β h tp : ℝ} (hh : h < tp) (hβ : tp < β) :
    LambdaRatios.Passes lam ((β - h) ^ 2 / 2 - (β - tp) ^ 2 / 2) ((tp - h) * (β - tp)) ↔
      lam < 1 + (tp - h) / (2 * (β - tp)) := by
  have hL : 0 < (tp - h) * (β - tp) := mul_pos (by linarith) (by linarith)
  rw [LambdaRatios.passes_iff_lt_ratio hL, (LambdaRatios.excise_split β h tp).1]
  have e : ((tp - h) * (β - tp) + (tp - h) ^ 2 / 2) / ((tp - h) * (β - tp)) = 1 + (tp - h) / (2 * (β - tp)) := by
    have h1 : β - tp ≠ 0 := by linarith
    have h2 : tp - h ≠ 0 := by linarith
    field_simp
  rw [e]

end X3

section X21

def X21_2 (m e : ℝ) : Prop := m = e

theorem X21_2_iff {u : ℝ → ℝ} {m e gm go d : ℝ} (hgm : ∀ g, u g - (1 - m) * g ≤ u gm - (1 - m) * gm)
    (hd : HasDerivAt u d gm) (hgo : ∀ g, g ≠ go → u g - (1 - e) * g < u go - (1 - e) * go) :
    X21_2 m e ↔ u gm - (1 - e) * gm = u go - (1 - e) * go := by
  constructor
  · rintro rfl
    by_cases hg : gm = go
    · rw [hg]
    · exact absurd (hgm go) (not_le.2 (hgo gm hg))
  · intro heq
    by_contra hne
    exact absurd heq (TaxBases.deduction_wrong_rate hgm hd hgo hne).ne

def X21_3 (m : ℝ) : Prop := m = 0

theorem X21_3_iff {u : ℝ → ℝ} {m gm go d : ℝ} (hgm : ∀ g, u g - (1 - m) * g ≤ u gm - (1 - m) * gm)
    (hd : HasDerivAt u d gm) (hgo : ∀ g, g ≠ go → u g - (1 - 0) * g < u go - (1 - 0) * go) :
    X21_3 m ↔ u gm - (1 - 0) * gm = u go - (1 - 0) * go :=
  X21_2_iff hgm hd hgo

end X21

section X33

def X33_1 (h r e x : ℝ) : Prop := x = h * e - r * e

theorem X33_1_iff (h r e x : ℝ) : X33_1 h r e x ↔ r * e + x = h * e := by
  have := GlobalGoods.credit_total h r e
  unfold GlobalGoods.adjustment at this
  unfold X33_1
  constructor <;> intro H <;> linarith

theorem X33_1_clean (h r x : ℝ) : X33_1 h r 0 x ↔ x = 0 := by unfold X33_1; simp

def X33_1w (h b : ℝ) : Prop := b = h

theorem X33_1w_iff (c h b : ℝ) : X33_1w h b ↔ ∀ b', TradeII.mWorld c h h b' ≤ TradeII.mWorld c h h b := by
  simp only [TradeII.border_adjustment]
  constructor
  · intro hb b'; rw [hb]; nlinarith [sq_nonneg (b' - h)]
  · intro H
    have := H h
    have : (b - h) ^ 2 = 0 := by nlinarith [sq_nonneg (b - h)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    unfold X33_1w; linarith

def X33_2a (a b h f g : ℝ) : Prop := g = h - b / (a + b) * (h - f)

theorem X33_2a_iff {A a b c h f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    X33_2a a b h f g ↔ ∀ g', ExportRenewal.lWorld A b c a h g' f ≤ ExportRenewal.lWorld A b c a h g f := by
  have e : h - b / (a + b) * (h - f) = ExportRenewal.exportCharge a b h f := by
    unfold ExportRenewal.exportCharge; field_simp; ring
  unfold X33_2a; rw [e]
  constructor
  · rintro rfl g'; exact ExportRenewal.export_charge_best hb hc ha g'
  · intro H
    by_contra hne
    exact absurd (H _) (not_le.2 (ExportRenewal.export_charge_unique hb hc ha hne))

def X33_2a_fh (a b h f g : ℝ) : Prop := g = h + b / (a + b) * (f - h)

theorem X33_2a_fh_iff {A a b c h f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    X33_2a_fh a b h f g ↔ ∀ g', ExportRenewal.lWorld A b c a h g' f ≤ ExportRenewal.lWorld A b c a h g f := by
  rw [← X33_2a_iff (A := A) ha hb hc]
  unfold X33_2a_fh X33_2a
  constructor <;> intro H <;> rw [H] <;> ring

end X33

section X4

def X4_6 (assessed : Bool) : Prop := assessed = true

noncomputable def X4base (assessed : Bool) : Bool → ℝ :=
  if assessed then fun _ => CounterTax.siteRent true else CounterTax.siteRent

theorem X4_6_iff (assessed : Bool) :
    X4_6 assessed ↔
      ¬ ∀ u, CounterTax.siteRent u - 1 * X4base assessed u ≤
        CounterTax.siteRent false - 1 * X4base assessed false := by
  cases assessed
  · simp only [X4_6, X4base, Bool.false_eq_true, ite_false]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd CounterTax.realized_full_rate_waste.1 h
  · simp only [X4_6, X4base, ite_true, true_iff]
    intro H
    have := H true
    simp [CounterTax.siteRent] at this
    linarith

end X4

section X14

def X14_1b (t τ : ℝ) : Prop := τ ≤ t

theorem X14_1b_iff {t τ D P Wg hw : ℝ} (hh : 0 < hw) :
    X14_1b t τ ↔ ¬ (t * (D - P - (Wg - hw)) + τ * (Wg - hw) < t * (D - P - Wg) + τ * Wg) := by
  rw [NydVatCost.hide_wage_pays_iff hh, not_lt]; rfl

def X14_1v (δ extra : ℝ) : Prop := extra < δ

theorem X14_1v_iff (g lam ω δ : ℝ) (V E : NydVatCost.Instr) (hd : E.d = V.d + δ) (hθ : E.θ = 0) :
    X14_1v δ ((V.θ * g + V.c + lam * V.a + ω * V.f) - (E.c + lam * E.a + ω * E.f)) ↔
      NydVatCost.unitCost g lam ω V < NydVatCost.unitCost g lam ω E :=
  (NydVatCost.vat_beats_schedule_iff g lam ω δ V E hd hθ).symm

end X14

end Tax
end Clauses
end Lex
