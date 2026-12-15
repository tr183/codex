import Lex.Axioms

namespace Lex.NydVatCost

open Finset

theorem vat_firm_split (t D P M Wg : ℝ) :
    t * (D - P - M) + t * M = t * (D - P - Wg) + t * Wg := by ring

theorem vat_total {ι : Type*} (S : Finset ι) (t Cf : ℝ) (D P M : ι → ℝ)
    (hD : ∑ j ∈ S, D j = ∑ j ∈ S, P j + Cf) :
    ∑ j ∈ S, (t * (D j - P j - M j) + t * M j) = t * Cf := by
  have : ∑ j ∈ S, (t * (D j - P j - M j) + t * M j) = t * (∑ j ∈ S, D j - ∑ j ∈ S, P j) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hD]; ring

theorem xtax_total {ι : Type*} (S : Finset ι) (t Cf : ℝ) (D P Wg : ι → ℝ)
    (hD : ∑ j ∈ S, D j = ∑ j ∈ S, P j + Cf) :
    ∑ j ∈ S, (t * (D j - P j - Wg j) + t * Wg j) = t * Cf := by
  have : ∑ j ∈ S, (t * (D j - P j - Wg j) + t * Wg j) = t * (∑ j ∈ S, D j - ∑ j ∈ S, P j) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hD]; ring

theorem hide_wage_gain (t τ D P Wg h : ℝ) :
    (t * (D - P - (Wg - h)) + τ * (Wg - h)) = (t * (D - P - Wg) + τ * Wg) - (τ - t) * h := by ring

theorem hide_wage_pays_iff {t τ D P Wg h : ℝ} (hh : 0 < h) :
    t * (D - P - (Wg - h)) + τ * (Wg - h) < t * (D - P - Wg) + τ * Wg ↔ t < τ := by
  rw [hide_wage_gain]
  constructor
  · intro H; by_contra hc; nlinarith [not_lt.1 hc]
  · intro H; nlinarith

noncomputable def absorbed (T : ℝ → ℝ) (t : ℝ) (y : ℝ) : ℝ := y - (y - T y) / (1 + t)

theorem vat_absorbed (T : ℝ → ℝ) {t : ℝ} (ht : 1 + t ≠ 0) (y : ℝ) :
    y - absorbed T t y = (y - T y) / (1 + t) ∧
      absorbed T t y = T y + t * ((y - T y) / (1 + t)) := by
  unfold absorbed
  refine ⟨by ring, ?_⟩
  field_simp
  ring

structure Instr where

  d : ℝ

  θ : ℝ

  c : ℝ

  a : ℝ

  f : ℝ

def unitCost (g lam ω : ℝ) (I : Instr) : ℝ := I.d + I.θ * g + I.c + lam * I.a + ω * I.f

theorem vat_beats_rst_iff (g lam ω : ℝ) (V R : Instr) (hd : V.d = R.d) :
    unitCost g lam ω V < unitCost g lam ω R ↔
      (V.c + lam * V.a + ω * V.f) - (R.c + lam * R.a + ω * R.f) < (R.θ - V.θ) * g := by
  unfold unitCost; rw [hd]; constructor <;> intro h <;> nlinarith

theorem vat_beats_rst_iff_g (g lam ω : ℝ) (V R : Instr) (hd : V.d = R.d) (hθ : V.θ < R.θ) :
    unitCost g lam ω V < unitCost g lam ω R ↔
      ((V.c + lam * V.a + ω * V.f) - (R.c + lam * R.a + ω * R.f)) / (R.θ - V.θ) < g := by
  rw [vat_beats_rst_iff g lam ω V R hd, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith [mul_comm g (R.θ - V.θ)]

theorem vat_beats_schedule_iff (g lam ω δ : ℝ) (V E : Instr) (hd : E.d = V.d + δ) (hθ : E.θ = 0) :
    unitCost g lam ω V < unitCost g lam ω E ↔
      (V.θ * g + V.c + lam * V.a + ω * V.f) - (E.c + lam * E.a + ω * E.f) < δ := by
  unfold unitCost; rw [hd, hθ]; constructor <;> intro h <;> nlinarith

theorem schedule_wins_of_absorbed (g lam ω : ℝ) (V E : Instr) (hd : E.d = V.d) (hθ : E.θ = 0)
    (hpos : E.c + lam * E.a + ω * E.f < V.θ * g + V.c + lam * V.a + ω * V.f) :
    unitCost g lam ω E < unitCost g lam ω V := by
  unfold unitCost; rw [hd, hθ]; linarith

def xCost (g lam ω s : ℝ) (Wt B : Instr) : ℝ := s * unitCost g lam ω Wt + (1 - s) * unitCost g lam ω B

theorem xtax_beats_vat_iff (g lam ω s : ℝ) (Wt B V : Instr) :
    xCost g lam ω s Wt B < unitCost g lam ω V ↔
      (1 - s) * (unitCost g lam ω B - unitCost g lam ω V) <
        s * (unitCost g lam ω V - unitCost g lam ω Wt) := by
  unfold xCost; constructor <;> intro h <;> nlinarith

theorem xtax_wins_of_business_le (g lam ω s : ℝ) (Wt B V : Instr) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hB : unitCost g lam ω B ≤ unitCost g lam ω V) (hW : unitCost g lam ω Wt < unitCost g lam ω V) :
    xCost g lam ω s Wt B < unitCost g lam ω V := by
  rw [xtax_beats_vat_iff]
  have h1 : (1 - s) * (unitCost g lam ω B - unitCost g lam ω V) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h2 : 0 < s * (unitCost g lam ω V - unitCost g lam ω Wt) := mul_pos hs0 (by linarith)
  linarith

theorem costlier_instrument_not_justified {W : World} {C : Contract W} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    {R K K' : ℝ} (hR : 0 < R) (hK : K' < K) (share : C.State → W.Being → ℝ) (hs : ∀ s b, 0 ≤ share s b)
    (hw : ∀ s b, C.welfare l' s b = C.welfare l s b + share s b * (R * K - R * K'))
    (hpos : ∃ s b, 0 < share s b) : ¬ C.Justified l := by
  have hsave : 0 < R * K - R * K' := by nlinarith
  intro hj
  refine hj.2 l' hl' (Contract.superior_of_paretoBetter (C := C) ⟨fun s b => ?_, ?_⟩)
  · rw [hw]; nlinarith [hs s b]
  · obtain ⟨s, b, hb⟩ := hpos
    exact ⟨s, b, by rw [hw]; nlinarith⟩

structure VatBand (V : Instr) : Prop where
  c_lo : 3 / 100 ≤ V.c
  c_hi : V.c ≤ 93 / 1000
  a_lo : 58 / 10000 ≤ V.a
  a_hi : V.a ≤ 2 / 100
  f_lo : 5 / 100 ≤ V.f
  f_hi : V.f ≤ 1 / 10
  θ_lo : 0 ≤ V.θ
  θ_hi : V.θ ≤ 2 / 100

structure RstBand (R : Instr) : Prop where
  c_lo : 2 / 100 ≤ R.c
  c_hi : R.c ≤ 38 / 1000
  a_lo : 4 / 1000 ≤ R.a
  a_hi : R.a ≤ 1 / 100
  θ_lo : 417 / 1000 ≤ R.θ
  θ_hi : R.θ ≤ 428 / 1000

theorem rst_loses_in_band {g lam ω : ℝ} {V R : Instr} (hV : VatBand V) (hR : RstBand R) (hd : V.d = R.d)
    (hRH : V.f ≤ R.f) (hg : 2 / 5 ≤ g) (hl0 : 0 ≤ lam) (hl4 : lam ≤ 4) (hω : 0 ≤ ω) :
    unitCost g lam ω V < unitCost g lam ω R := by
  rw [vat_beats_rst_iff g lam ω V R hd]
  have e1 : lam * V.a ≤ 4 * (2 / 100) := by nlinarith [hV.a_lo, hV.a_hi]
  have e2 : 0 ≤ lam * R.a := by nlinarith [hR.a_lo]
  have e3 : ω * V.f ≤ ω * R.f := mul_le_mul_of_nonneg_left hRH hω
  have e4 : (397 / 1000) * (2 / 5) ≤ (R.θ - V.θ) * g := by
    have : (397 / 1000 : ℝ) ≤ R.θ - V.θ := by linarith [hR.θ_lo, hV.θ_hi]
    exact mul_le_mul this hg (by norm_num) (by linarith)
  linarith [hV.c_hi, hR.c_lo]

theorem rst_loses_central {g lam ω f : ℝ} (hg : 1 / 40 ≤ g) (hl : 0 ≤ lam) :
    unitCost g lam ω ⟨0, 1 / 100, 4 / 100, 6 / 1000, f⟩ < unitCost g lam ω ⟨0, 418 / 1000, 31 / 1000, 7 / 1000, f⟩ := by
  unfold unitCost; dsimp only; nlinarith

theorem rst_wins_corner :
    unitCost (1 / 10) 4 1 ⟨0, 418 / 1000, 2 / 100, 4 / 1000, 7 / 100⟩ <
      unitCost (1 / 10) 4 1 ⟨0, 0, 93 / 1000, 2 / 100, 7 / 100⟩ := by
  unfold unitCost; dsimp only; norm_num

structure WageBand (E : Instr) : Prop where
  c_lo : 1 / 100 ≤ E.c
  c_hi : E.c ≤ 2 / 100
  a_lo : 33 / 10000 ≤ E.a
  a_hi : E.a ≤ 36 / 10000
  f_lo : 1 / 100 ≤ E.f
  f_hi : E.f ≤ 2 / 100
  θ_zero : E.θ = 0

theorem schedule_wins_in_band {g lam ω : ℝ} {V E : Instr} (hV : VatBand V) (hE : WageBand E) (hd : E.d = V.d)
    (hg : 0 ≤ g) (hl : 0 ≤ lam) (hω : 0 ≤ ω) : unitCost g lam ω E < unitCost g lam ω V := by
  refine schedule_wins_of_absorbed g lam ω V E hd hE.θ_zero ?_
  have e1 : lam * E.a ≤ lam * V.a := mul_le_mul_of_nonneg_left (by linarith [hE.a_hi, hV.a_lo]) hl
  have e2 : ω * E.f ≤ ω * V.f := mul_le_mul_of_nonneg_left (by linarith [hE.f_hi, hV.f_lo]) hω
  have e3 : 0 ≤ V.θ * g := mul_nonneg hV.θ_lo hg
  linarith [hE.c_hi, hV.c_lo]

theorem vat_wins_corner :
    unitCost 0 (11 / 10) (1 / 10) ⟨0, 0, 3 / 100, 58 / 10000, 5 / 100⟩ <
      unitCost 0 (11 / 10) (1 / 10) ⟨3 / 50, 0, 2 / 100, 36 / 10000, 2 / 100⟩ := by
  unfold unitCost; dsimp only; norm_num

theorem schedule_wins_corner :
    unitCost 0 4 4 ⟨1 / 5, 0, 11 / 1000, 33 / 10000, 1 / 100⟩ <
      unitCost 0 4 4 ⟨0, 0, 5 / 100, 6 / 1000, 7 / 100⟩ := by
  unfold unitCost; dsimp only; norm_num

theorem central_extra :
    (0 * 0 + 4 / 100 + 3 / 2 * (6 / 1000) + 1 / 2 * (7 / 100)) -
      ((11 / 1000 : ℝ) + 3 / 2 * (33 / 10000) + 1 / 2 * (15 / 1000)) = 1211 / 20000 := by norm_num

end Lex.NydVatCost
