import Lex.TaxGaps2
import Lex.TaxFinance
import Lex.CostlyTransfers

open Finset

namespace Lex.TaxSchedules

open BequestFinite

section WholeEstates

noncomputable def capWS (θ Amin kmin Ab kb β : ℝ) : ℝ :=
  (Ab - Amin + β * (kb - kmin)) / (β * θ * (2 * kb - (2 - θ) * kmin))

theorem capWS_mul {θ Amin kmin Ab kb β : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hD : 0 < 2 * kb - (2 - θ) * kmin) :
    β * θ * (2 * kb - (2 - θ) * kmin) * capWS θ Amin kmin Ab kb β = Ab - Amin + β * (kb - kmin) := by
  have h : β * θ * (2 * kb - (2 - θ) * kmin) ≠ 0 := (mul_pos (mul_pos hβ hθ) hD).ne'
  unfold capWS
  field_simp

theorem capWS_zero (θ Ab kb β : ℝ) : capWS θ 0 0 Ab kb β = (Ab + β * kb) / (2 * θ * β * kb) := by
  unfold capWS
  congr 1 <;> ring

theorem capWS_sep {θ kmin Ab kb β : ℝ} (hβ : β ≠ 0) : capWS θ Ab kmin Ab kb β = tauUS θ kmin kb := by
  unfold capWS tauUS
  rw [show Ab - Ab + β * (kb - kmin) = β * (kb - kmin) by ring,
    show β * θ * (2 * kb - (2 - θ) * kmin) = β * (θ * (2 * kb - (2 - θ) * kmin)) by ring]
  exact mul_div_mul_left _ _ hβ

theorem heir_whole_sub (θ A k Ab kb β u τ : ℝ) :
    heirE θ A k Ab kb β u u - heirE θ A k Ab kb β τ τ =
      (τ - u) * (A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 + θ - θ * (u + τ)))) := by
  unfold heirE; ring

theorem giver_whole_sub (θ A k Ab kb β u τ : ℝ) :
    giverE θ A k Ab kb β u u - giverE θ A k Ab kb β τ τ =
      β * (τ - u) * (A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2))) := by
  unfold giverE heirE; ring

theorem whole_above_capWS {θ A k Amin kmin Ab kb β τ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hkmin : 0 ≤ kmin) (hD : 0 < 2 * kb - (2 - θ) * kmin) (hA : Amin ≤ A) (hk : kmin ≤ k)
    (h1 : capWS θ Amin kmin Ab kb β < τ) (h2 : τ ≤ 1) :
    heirE θ A k Ab kb β τ τ < heirE θ A k Ab kb β (capWS θ Amin kmin Ab kb β) (capWS θ Amin kmin Ab kb β) ∧
      giverE θ A k Ab kb β τ τ <
        giverE θ A k Ab kb β (capWS θ Amin kmin Ab kb β) (capWS θ Amin kmin Ab kb β) := by
  have hu := capWS_mul (Amin := Amin) (Ab := Ab) hβ hθ hD
  set u := capWS θ Amin kmin Ab kb β
  have hgap : 0 < τ - u := by linarith
  have hs2 : u + τ < 2 := by linarith
  have hq1 : θ * (2 - θ) ≤ 1 := by nlinarith [sq_nonneg (1 - θ)]
  have hq0 : 0 ≤ θ * (2 - θ) := by nlinarith
  have hcG : 0 ≤ 1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2 := by
    have e : 1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2 = 1 - (u + τ) * (θ * (2 - θ)) / 2 := by ring
    rw [e]
    rcases le_total (u + τ) 0 with hs | hs
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs hq0]
    · nlinarith [mul_le_mul_of_nonneg_left hq1 hs]
  have hcH : 0 ≤ θ * (1 - θ * (u + τ) / 2) := by
    apply mul_nonneg hθ.le
    rcases le_total (u + τ) 0 with hs | hs
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.le hs]
    · nlinarith [mul_le_mul_of_nonneg_right hθ1 hs]
  have hBmin : Amin - Ab + β * (θ * (u + τ) * kb - kb + kmin * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2)) =
      β * θ * (2 * kb - (2 - θ) * kmin) * (τ - u) / 2 := by linear_combination hu
  have hDpos : 0 < β * θ * (2 * kb - (2 - θ) * kmin) * (τ - u) / 2 :=
    div_pos (mul_pos (mul_pos (mul_pos hβ hθ) hD) hgap) two_pos
  have hBG : 0 < A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2)) := by
    have e : A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2)) =
        (Amin - Ab + β * (θ * (u + τ) * kb - kb + kmin * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2))) +
          ((A - Amin) + β * ((k - kmin) * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2))) := by ring
    rw [e, hBmin]
    have := mul_nonneg hβ.le (mul_nonneg (sub_nonneg.2 hk) hcG)
    linarith [sub_nonneg.2 hA]
  have hBH : 0 < A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 + θ - θ * (u + τ))) := by
    have e : A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 + θ - θ * (u + τ))) =
        (A - Ab + β * (θ * (u + τ) * kb - kb + k * (1 - θ * (u + τ) + θ ^ 2 * (u + τ) / 2))) +
          β * k * (θ * (1 - θ * (u + τ) / 2)) := by ring
    rw [e]
    have := mul_nonneg (mul_nonneg hβ.le (hkmin.trans hk)) hcH
    linarith
  constructor
  · have e := heir_whole_sub θ A k Ab kb β u τ
    have := mul_pos hgap hBH
    linarith
  · have e := giver_whole_sub θ A k Ab kb β u τ
    have := mul_pos (mul_pos hβ hgap) hBG
    linarith

theorem undominatedWS {θ A0 k0 A1 k1 Ab kb β τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hD : 0 < 2 * kb - (2 - θ) * k0) (hkb : 0 < kb) (hA1 : Ab ≤ A1) (hk1 : kb ≤ k1)
    (hτ : τ ≤ capWS θ A0 k0 Ab kb β) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    giverE θ A0 k0 Ab kb β τ' τ' < giverE θ A0 k0 Ab kb β τ τ ∨
      heirE θ A1 k1 Ab kb β τ' τ' < heirE θ A1 k1 Ab kb β τ τ := by
  have hu := capWS_mul (Amin := A0) (Ab := Ab) hβ hθ hD
  set u := capWS θ A0 k0 Ab kb β
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have e := giver_whole_sub θ A0 k0 Ab kb β τ τ'
    have hB : A0 - Ab + β * (θ * (τ + τ') * kb - kb + k0 * (1 - θ * (τ + τ') + θ ^ 2 * (τ + τ') / 2)) =
        β * θ * (2 * kb - (2 - θ) * k0) * ((τ + τ') / 2 - u) := by linear_combination hu
    have hneg : β * θ * (2 * kb - (2 - θ) * k0) * ((τ + τ') / 2 - u) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hβ hθ) hD) (by linarith)
    rw [hB] at e
    have : 0 < β * (τ' - τ) * (β * θ * (2 * kb - (2 - θ) * k0) * ((τ + τ') / 2 - u)) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hβ (by linarith)) hneg
    linarith
  · right
    have e := heir_whole_sub θ A1 k1 Ab kb β τ τ'
    have hc : 0 ≤ 1 + θ - θ * (τ + τ') := by
      nlinarith [mul_le_mul_of_nonneg_left (show τ + τ' ≤ 2 by linarith) hθ.le]
    have hB : 0 < A1 - Ab + β * (θ * (τ + τ') * kb - kb + k1 * (1 + θ - θ * (τ + τ'))) := by
      have e2 : A1 - Ab + β * (θ * (τ + τ') * kb - kb + k1 * (1 + θ - θ * (τ + τ'))) =
          (A1 - Ab) + β * ((k1 - kb) * (1 + θ - θ * (τ + τ')) + θ * kb) := by ring
      rw [e2]
      have h3 := mul_nonneg (sub_nonneg.2 hk1) hc
      have h4 := mul_pos hθ hkb
      have h5 := mul_pos hβ (show 0 < (k1 - kb) * (1 + θ - θ * (τ + τ')) + θ * kb by linarith)
      linarith [sub_nonneg.2 hA1]
    have := mul_pos (show (0 : ℝ) < τ' - τ by linarith) hB
    linarith

theorem capWS_lt_cap {θ Amin kmin Ab kb β : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hkb : 0 < kb)
    (hA : 0 ≤ Amin) (hk : 0 ≤ kmin) (hpos : 0 < Amin ∨ 0 < kmin) (hD : 0 < 2 * kb - (2 - θ) * kmin)
    (hcap : (Ab + β * kb) / (2 * θ * β * kb) < 1) :
    capWS θ Amin kmin Ab kb β < (Ab + β * kb) / (2 * θ * β * kb) := by
  have hu := capWS_mul (Amin := Amin) (Ab := Ab) hβ hθ hD
  set c := (Ab + β * kb) / (2 * θ * β * kb) with hc_def
  have hc : 2 * θ * β * kb * c = Ab + β * kb := by
    have : 2 * θ * β * kb ≠ 0 := by positivity
    rw [hc_def]; field_simp
  have hq1 : θ * (2 - θ) ≤ 1 := by nlinarith [sq_nonneg (1 - θ)]
  have hq0 : 0 ≤ θ * (2 - θ) := by nlinarith
  have hm : 0 < 1 - θ * (2 - θ) * c := by
    rcases le_total c 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hq0 h]
    · nlinarith [mul_le_mul_of_nonneg_right hq1 h]
  have key : β * θ * (2 * kb - (2 - θ) * kmin) * c - β * θ * (2 * kb - (2 - θ) * kmin) * capWS θ Amin kmin Ab kb β =
      Amin + β * kmin * (1 - θ * (2 - θ) * c) := by linear_combination hc - hu
  have hpos' : 0 < Amin + β * kmin * (1 - θ * (2 - θ) * c) := by
    rcases hpos with h | h
    · have := mul_nonneg (mul_nonneg hβ.le hk) hm.le; linarith
    · have := mul_pos (mul_pos hβ h) hm; linarith
  have hP : 0 < β * θ * (2 * kb - (2 - θ) * kmin) := mul_pos (mul_pos hβ hθ) hD
  exact lt_of_mul_lt_mul_left (by linarith) hP.le

variable {W : World} {C : Contract W} {ι : Type*}

theorem above_capWS_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {θ Ab kb β Amin kmin : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirE θ (A (pos b).2) (k (pos b).2) Ab kb β τ τ
      else giverE θ (A (pos b).2) (k (pos b).2) Ab kb β τ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β) (hkmin : 0 ≤ kmin) (hA : ∀ i, Amin ≤ A i) (hk : ∀ i, kmin ≤ k i)
    (hD : 0 < 2 * kb - (2 - θ) * kmin) (hG : G.Nonempty)
    (hfeas : inhL (capWS θ Amin kmin Ab kb β) ∈ C.feasible) {τ : ℝ} (h1 : capWS θ Amin kmin Ab kb β < τ)
    (h2 : τ ≤ 1) : ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (capWS θ Amin kmin Ab kb β)) s b := by
    intro s b hb
    have key := whole_above_capWS (A := A (pos b).2) (k := k (pos b).2) (Ab := Ab) hθ hθ1 hβ hkmin hD
      (hA (pos b).2) (hk (pos b).2) h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

end WholeEstates

section Alike

theorem heir_alike (θ A k β σ τ : ℝ) : heirE θ A k A k β σ τ = A + β * k * (1 - θ * τ) := by
  unfold heirE; ring

theorem giver_alike (θ A k β σ τ : ℝ) :
    giverE θ A k A k β σ τ = β * A + β ^ 2 * k * (1 - θ * τ) - β ^ 2 * (1 - θ * τ) ^ 2 * k / 2 := by
  unfold giverE heirE; ring

theorem crossing_lower_end {φ : ℝ → ℝ} (hφ : Chooser φ) {θ A k β σ σ' cg ch τ t : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hk : 0 < k) (hτt : τ < t) (ht : β * (θ * t) ≤ -1)
    (hcross : cg + giverE θ A k A k β σ' t ≤ ch + heirE θ A k A k β σ' t) :
    φ (cg + giverE θ A k A k β σ τ) + φ (ch + heirE θ A k A k β σ τ) ≤
      φ (cg + giverE θ A k A k β σ' t) + φ (ch + heirE θ A k A k β σ' t) ∧
    cg + giverE θ A k A k β σ τ + (ch + heirE θ A k A k β σ τ) <
      cg + giverE θ A k A k β σ' t + (ch + heirE θ A k A k β σ' t) := by
  simp only [heir_alike, giver_alike] at hcross ⊢
  have hab : θ * τ < θ * t := mul_lt_mul_of_pos_left hτt hθ
  set x := cg + (β * A + β ^ 2 * k * (1 - θ * τ) - β ^ 2 * (1 - θ * τ) ^ 2 * k / 2) with hx
  set y := ch + (A + β * k * (1 - θ * τ)) with hy
  set d := β * k * (θ * t - θ * τ) with hd
  set G := (β * A + β ^ 2 * k * (1 - θ * t) - β ^ 2 * (1 - θ * t) ^ 2 * k / 2) -
    (β * A + β ^ 2 * k * (1 - θ * τ) - β ^ 2 * (1 - θ * τ) ^ 2 * k / 2) with hG
  have hdpos : 0 < d := mul_pos (mul_pos hβ hk) (by linarith)
  have hGd : G - d = β * k * (θ * t - θ * τ) * (-1 - β * (θ * τ + θ * t) / 2) := by rw [hG, hd]; ring
  have hGd' : d < G := by
    have h1 : 0 < -1 - β * (θ * τ + θ * t) / 2 := by nlinarith [mul_lt_mul_of_pos_left hab hβ]
    have := mul_pos (mul_pos (mul_pos hβ hk) (by linarith : (0 : ℝ) < θ * t - θ * τ)) h1
    linarith
  have ex : cg + (β * A + β ^ 2 * k * (1 - θ * t) - β ^ 2 * (1 - θ * t) ^ 2 * k / 2) = x + G := by
    rw [hx, hG]; ring
  have ey : ch + (A + β * k * (1 - θ * t)) = y - d := by rw [hy, hd]; ring
  rw [ex, ey] at hcross ⊢
  refine ⟨?_, by linarith⟩
  have hgl := Contract.gain_loss hφ (x := x) (g := G) (y := y) (d := d) (by linarith) hdpos.le (by linarith)
    (by linarith)
  have hm : 0 ≤ φ y - φ (y - d) := sub_nonneg.2 (hφ.1 (by linarith))
  have h3 := mul_le_mul_of_nonneg_left hGd'.le hm
  have h4 := le_of_mul_le_mul_right (h3.trans hgl) hdpos
  linarith

theorem crossing_split {θ A k β σ σ' cg ch τ τ' : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hk : 0 < k)
    (hτ : β * (θ * τ) ≤ -1) (hcross : ch + heirE θ A k A k β σ τ ≤ cg + giverE θ A k A k β σ τ)
    (hne : τ' ≠ τ) :
    min (cg + giverE θ A k A k β σ' τ') (ch + heirE θ A k A k β σ' τ') <
        min (cg + giverE θ A k A k β σ τ) (ch + heirE θ A k A k β σ τ) ∨
      cg + giverE θ A k A k β σ' τ' + (ch + heirE θ A k A k β σ' τ') <
        cg + giverE θ A k A k β σ τ + (ch + heirE θ A k A k β σ τ) := by
  rw [min_eq_right hcross]
  simp only [heir_alike, giver_alike]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hab : θ * τ' < θ * τ := mul_lt_mul_of_pos_left hlt hθ
    have e : cg + (β * A + β ^ 2 * k * (1 - θ * τ) - β ^ 2 * (1 - θ * τ) ^ 2 * k / 2) + (ch + (A + β * k * (1 - θ * τ)))
        - (cg + (β * A + β ^ 2 * k * (1 - θ * τ') - β ^ 2 * (1 - θ * τ') ^ 2 * k / 2) +
          (ch + (A + β * k * (1 - θ * τ')))) =
        β * k * (θ * τ - θ * τ') * (-1 - β * (θ * τ' + θ * τ) / 2) := by ring
    have h1 : 0 < -1 - β * (θ * τ' + θ * τ) / 2 := by nlinarith [mul_lt_mul_of_pos_left hab hβ]
    have := mul_pos (mul_pos (mul_pos hβ hk) (by linarith : (0 : ℝ) < θ * τ - θ * τ')) h1
    linarith
  · left
    have hab : θ * τ < θ * τ' := mul_lt_mul_of_pos_left hgt hθ
    have : β * k * (1 - θ * τ') < β * k * (1 - θ * τ) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hβ hk)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem below_band {θ A k β σ lam τ τ' : ℝ} (hk : 0 < k) (hlam : 1 ≤ lam) (hτ : β * (θ * τ) < -lam)
    (hτ' : β * (θ * τ') = -lam) :
    heirE θ A k A k β σ τ' < heirE θ A k A k β σ τ ∧ giverE θ A k A k β σ τ < giverE θ A k A k β σ τ' ∧
      (lam - 1) * (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') <
        (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) := by
  have eH : heirE θ A k A k β σ τ - heirE θ A k A k β σ τ' = k * (β * (θ * τ') - β * (θ * τ)) := by
    simp only [heir_alike]; ring
  have eG : giverE θ A k A k β σ τ' - giverE θ A k A k β σ τ =
      k * (β * (θ * τ') - β * (θ * τ)) * (-(β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [giver_alike]; ring
  have eT : (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) -
      (lam - 1) * (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') =
      k * (β * (θ * τ') - β * (θ * τ)) * (-lam - (β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [heir_alike, giver_alike]; ring
  have hP : 0 < k * (β * (θ * τ') - β * (θ * τ)) := mul_pos hk (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · have := mul_pos hP (show 0 < -(β * (θ * τ) + β * (θ * τ')) / 2 by linarith)
    linarith
  · have := mul_pos hP (show 0 < -lam - (β * (θ * τ) + β * (θ * τ')) / 2 by linarith)
    linarith

theorem above_band {θ A k β σ lam τ τ' : ℝ} (hk : 0 < k) (hlam : 1 ≤ lam) (hτ : -1 < lam * (β * (θ * τ)))
    (hτ' : lam * (β * (θ * τ')) = -1) :
    heirE θ A k A k β σ τ < heirE θ A k A k β σ τ' ∧
      (lam - 1) * max (giverE θ A k A k β σ τ - giverE θ A k A k β σ τ') 0 <
        (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) := by
  have eH : heirE θ A k A k β σ τ' - heirE θ A k A k β σ τ = k * (β * (θ * τ) - β * (θ * τ')) := by
    simp only [heir_alike]; ring
  have eG : giverE θ A k A k β σ τ - giverE θ A k A k β σ τ' =
      k * (β * (θ * τ) - β * (θ * τ')) * (-(β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [giver_alike]; ring
  have eT : (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) =
      k * (β * (θ * τ) - β * (θ * τ')) * (1 + (β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [heir_alike, giver_alike]; ring
  have hd : 0 < β * (θ * τ) - β * (θ * τ') := by
    have h : lam * 0 < lam * (β * (θ * τ) - β * (θ * τ')) := by rw [mul_sub]; linarith
    exact lt_of_mul_lt_mul_left h (by linarith)
  have hP : 0 < k * (β * (θ * τ) - β * (θ * τ')) := mul_pos hk hd
  have hS : 0 < lam * (β * (θ * τ) + β * (θ * τ')) + 2 := by rw [mul_add]; linarith
  have hS1 : 0 < 1 + (β * (θ * τ) + β * (θ * τ')) / 2 := by
    rcases le_total 0 (β * (θ * τ) + β * (θ * τ')) with h | h
    · linarith
    · nlinarith [mul_le_mul_of_nonpos_right hlam h]
  refine ⟨by linarith, ?_⟩
  rw [eT]
  rcases le_total (giverE θ A k A k β σ τ - giverE θ A k A k β σ τ') 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_pos hP hS1
  · rw [max_eq_left h, eG]
    have e : k * (β * (θ * τ) - β * (θ * τ')) * (1 + (β * (θ * τ) + β * (θ * τ')) / 2) -
        (lam - 1) * (k * (β * (θ * τ) - β * (θ * τ')) * (-(β * (θ * τ) + β * (θ * τ')) / 2)) =
        k * (β * (θ * τ) - β * (θ * τ')) * ((lam * (β * (θ * τ) + β * (θ * τ')) + 2) / 2) := by ring
    have := mul_pos hP (show 0 < (lam * (β * (θ * τ) + β * (θ * τ')) + 2) / 2 by linarith)
    linarith

theorem band_exact {θ A k β σ lam τ τ' : ℝ} (hk : 0 < k) (hlam : 1 ≤ lam) (hlo : -lam ≤ β * (θ * τ))
    (hhi : lam * (β * (θ * τ)) ≤ -1) :
    (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) ≤
      (lam - 1) * (max (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') 0 +
        max (giverE θ A k A k β σ τ - giverE θ A k A k β σ τ') 0) := by
  have eH : heirE θ A k A k β σ τ - heirE θ A k A k β σ τ' = k * (β * (θ * τ') - β * (θ * τ)) := by
    simp only [heir_alike]; ring
  have eG : giverE θ A k A k β σ τ - giverE θ A k A k β σ τ' =
      k * (β * (θ * τ) - β * (θ * τ')) * (-(β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [giver_alike]; ring
  have eT : (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ) =
      k * (β * (θ * τ) - β * (θ * τ')) * (1 + (β * (θ * τ) + β * (θ * τ')) / 2) := by
    simp only [heir_alike, giver_alike]; ring
  rw [eH, eG, eT]
  set p := β * (θ * τ)
  set q := β * (θ * τ')
  have hl : 0 ≤ lam - 1 := by linarith
  rcases lt_trichotomy q p with h | h | h
  ·
    have hP : 0 < p - q := by linarith
    have hqp : lam * q ≤ lam * p := mul_le_mul_of_nonneg_left h.le (by linarith)
    have hm : lam * ((p + q) / 2) ≤ -1 := by linarith
    have hp0 : p < 0 := by
      by_contra hc
      have := mul_nonneg (show (0 : ℝ) ≤ lam by linarith) (not_lt.1 hc)
      linarith
    have hpq : p + q < 0 := by linarith
    have h0 : k * (q - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
    have hg : 0 ≤ k * (p - q) * (-(p + q) / 2) :=
      mul_nonneg (mul_pos hk hP).le (by linarith)
    rw [max_eq_right h0, max_eq_left hg]
    have e : (lam - 1) * (0 + k * (p - q) * (-(p + q) / 2)) - k * (p - q) * (1 + (p + q) / 2) =
        k * (p - q) * (-(lam * ((p + q) / 2)) - 1) := by ring
    have := mul_nonneg (mul_pos hk hP).le (show 0 ≤ -(lam * ((p + q) / 2)) - 1 by linarith)
    linarith
  · rw [h]
    simp
  ·
    have hP : 0 < q - p := by linarith
    have h0 : 0 ≤ k * (q - p) := (mul_pos hk hP).le
    rw [max_eq_left h0, mul_add]
    have hM := mul_nonneg hl (le_max_right (k * (p - q) * (-(p + q) / 2)) 0)
    have e : (lam - 1) * (k * (q - p)) - k * (p - q) * (1 + (p + q) / 2) = k * (q - p) * (lam + (p + q) / 2) := by
      ring
    have := mul_nonneg h0 (show 0 ≤ lam + (p + q) / 2 by linarith)
    linarith

variable {W : World} {C : Contract W}

theorem alike_costly_not_justified [Nonempty C.State] [DecidableEq W.Being] {H V : Finset W.Being} (hHV : Disjoint H V)
    (hcard : H.card = V.card) (hH0 : H.Nonempty) {inhL : ℝ → C.Law} {base : W.Being → ℝ}
    {θ A k β σ lam τ τ' : ℝ} (hT : Contract.CostlyTransfers C (H ∪ V) lam) (hlam : 1 ≤ lam)
    (hf : inhL τ' ∈ C.feasible)
    (hH : ∀ t s b, b ∈ H → C.welfare (inhL t) s b = base b + heirE θ A k A k β σ t)
    (hV : ∀ t s b, b ∈ V → C.welfare (inhL t) s b = base b + giverE θ A k A k β σ t)
    (hout : ∀ s b, b ∉ H ∪ V → C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b)
    (hgt : (lam - 1) * (max (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') 0 +
        max (giverE θ A k A k β σ τ - giverE θ A k A k β σ τ') 0) <
      (heirE θ A k A k β σ τ' + giverE θ A k A k β σ τ') - (heirE θ A k A k β σ τ + giverE θ A k A k β σ τ)) :
    ¬ C.Justified (inhL τ) := by
  set h := heirE θ A k A k β σ
  set g := giverE θ A k A k β σ
  have hn : (0 : ℝ) < H.card := by exact_mod_cast hH0.card_pos
  have hL : ∀ s, Contract.lossOf C (H ∪ V) (inhL τ) (inhL τ') s =
      (H.card : ℝ) * (max (h τ - h τ') 0 + max (g τ - g τ') 0) := by
    intro s
    unfold Contract.lossOf
    rw [Finset.sum_union hHV]
    have e1 : ∑ b ∈ H, max (C.welfare (inhL τ) s b - C.welfare (inhL τ') s b) 0 = ∑ _b ∈ H, max (h τ - h τ') 0 :=
      Finset.sum_congr rfl fun b hb => by rw [hH τ s b hb, hH τ' s b hb]; congr 1; ring
    have e2 : ∑ b ∈ V, max (C.welfare (inhL τ) s b - C.welfare (inhL τ') s b) 0 = ∑ _b ∈ V, max (g τ - g τ') 0 :=
      Finset.sum_congr rfl fun b hb => by rw [hV τ s b hb, hV τ' s b hb]; congr 1; ring
    rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hcard]
    ring
  have hTot : ∀ s, Contract.total C (H ∪ V) (inhL τ') s - Contract.total C (H ∪ V) (inhL τ) s =
      (H.card : ℝ) * ((h τ' + g τ') - (h τ + g τ)) := by
    intro s
    unfold Contract.total
    rw [Finset.sum_union hHV, Finset.sum_union hHV]
    have e : ∀ t, ∑ b ∈ H, C.welfare (inhL t) s b + ∑ b ∈ V, C.welfare (inhL t) s b =
        (∑ b ∈ H, base b + ∑ b ∈ V, base b) + (H.card : ℝ) * (h t + g t) := by
      intro t
      rw [Finset.sum_congr rfl fun b hb => hH t s b hb, Finset.sum_congr rfl fun b hb => hV t s b hb,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul, ← hcard]
      ring
    rw [e τ', e τ]
    ring
  have hc : ∀ s, (lam - 1) * Contract.lossOf C (H ∪ V) (inhL τ) (inhL τ') s <
      Contract.total C (H ∪ V) (inhL τ') s - Contract.total C (H ∪ V) (inhL τ) s := by
    intro s
    rw [hL s, hTot s]
    have := mul_lt_mul_of_pos_left hgt hn
    have e : (lam - 1) * ((H.card : ℝ) * (max (h τ - h τ') 0 + max (g τ - g τ') 0)) =
        (H.card : ℝ) * ((lam - 1) * (max (h τ - h τ') 0 + max (g τ - g τ') 0)) := by ring
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Contract.not_justified_of_costly_total hT (by linarith) hf hout (fun s => (hc s).le) ⟨s₀, hc s₀⟩

theorem below_band_not_justified [Nonempty C.State] [DecidableEq W.Being] {H V : Finset W.Being} (hHV : Disjoint H V)
    (hcard : H.card = V.card) (hH0 : H.Nonempty) {inhL : ℝ → C.Law} {base : W.Being → ℝ}
    {θ A k β σ lam τ τ' : ℝ} (hT : Contract.CostlyTransfers C (H ∪ V) lam) (hlam : 1 ≤ lam) (hk : 0 < k)
    (hf : inhL τ' ∈ C.feasible)
    (hH : ∀ t s b, b ∈ H → C.welfare (inhL t) s b = base b + heirE θ A k A k β σ t)
    (hV : ∀ t s b, b ∈ V → C.welfare (inhL t) s b = base b + giverE θ A k A k β σ t)
    (hout : ∀ s b, b ∉ H ∪ V → C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b)
    (hτ : β * (θ * τ) < -lam) (hτ' : β * (θ * τ') = -lam) : ¬ C.Justified (inhL τ) := by
  obtain ⟨h1, h2, h3⟩ := below_band (A := A) (σ := σ) hk hlam hτ hτ'
  refine alike_costly_not_justified hHV hcard hH0 hT hlam hf hH hV hout ?_
  have m1 : max (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') 0 =
      heirE θ A k A k β σ τ - heirE θ A k A k β σ τ' := max_eq_left (by linarith)
  have m2 : max (giverE θ A k A k β σ τ - giverE θ A k A k β σ τ') 0 = 0 := max_eq_right (by linarith)
  rw [m1, m2, add_zero]
  exact h3

theorem above_band_not_justified [Nonempty C.State] [DecidableEq W.Being] {H V : Finset W.Being} (hHV : Disjoint H V)
    (hcard : H.card = V.card) (hH0 : H.Nonempty) {inhL : ℝ → C.Law} {base : W.Being → ℝ}
    {θ A k β σ lam τ τ' : ℝ} (hT : Contract.CostlyTransfers C (H ∪ V) lam) (hlam : 1 ≤ lam) (hk : 0 < k)
    (hf : inhL τ' ∈ C.feasible)
    (hH : ∀ t s b, b ∈ H → C.welfare (inhL t) s b = base b + heirE θ A k A k β σ t)
    (hV : ∀ t s b, b ∈ V → C.welfare (inhL t) s b = base b + giverE θ A k A k β σ t)
    (hout : ∀ s b, b ∉ H ∪ V → C.welfare (inhL τ) s b ≤ C.welfare (inhL τ') s b)
    (hτ : -1 < lam * (β * (θ * τ))) (hτ' : lam * (β * (θ * τ')) = -1) : ¬ C.Justified (inhL τ) := by
  obtain ⟨h1, h2⟩ := above_band (A := A) (σ := σ) hk hlam hτ hτ'
  refine alike_costly_not_justified hHV hcard hH0 hT hlam hf hH hV hout ?_
  have m1 : max (heirE θ A k A k β σ τ - heirE θ A k A k β σ τ') 0 = 0 := max_eq_right (by linarith)
  rw [m1, zero_add]
  exact h2

end Alike

section DiamondSaez

noncomputable def dsR (Z e zb τ : ℝ) : ℝ := τ * (Z * (1 - τ) ^ e - zb)

noncomputable def dsR' (Z e zb τ : ℝ) : ℝ := Z * (1 - τ) ^ e * (1 - e * τ / (1 - τ)) - zb

theorem dsR_hasDerivAt {Z e zb τ : ℝ} (hτ : τ < 1) : HasDerivAt (dsR Z e zb) (dsR' Z e zb τ) τ := by
  have h1τ : 0 < 1 - τ := by linarith
  have hd1 : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub 1
  have hd2 : HasDerivAt (fun τ : ℝ => (1 - τ) ^ e) (-1 * e * (1 - τ) ^ (e - 1)) τ :=
    hd1.rpow_const (Or.inl h1τ.ne')
  have hpow : (1 - τ) ^ (e - 1) = (1 - τ) ^ e / (1 - τ) := Real.rpow_sub_one h1τ.ne' e
  have hd3 : HasDerivAt (fun τ : ℝ => Z * (1 - τ) ^ e - zb) (Z * (-1 * e * (1 - τ) ^ (e - 1))) τ :=
    (hd2.const_mul Z).sub_const zb
  have hd4 := (hasDerivAt_id τ).mul hd3
  unfold dsR dsR'
  refine hd4.congr_deriv ?_
  simp only [id, one_mul]
  rw [hpow]
  ring

theorem dsR'_anti {Z e zb a b : ℝ} (hZ : 0 < Z) (he : 0 < e) (hab : a < b) (hb : b * (1 + e) < 1) :
    dsR' Z e zb b < dsR' Z e zb a := by
  have hb1 : b < 1 := by
    rcases le_or_gt b 0 with h | h
    · linarith
    · nlinarith [mul_pos h he]
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hPa : (1 - b) ^ e < (1 - a) ^ e := Real.rpow_lt_rpow h1b.le (by linarith) he
  have hQ : e * a / (1 - a) ≤ e * b / (1 - b) := by
    rw [div_le_div_iff₀ h1a h1b]
    nlinarith [mul_le_mul_of_nonneg_left hab.le he.le]
  have hQb : 0 < 1 - e * b / (1 - b) := by
    have : e * b / (1 - b) < 1 := by rw [div_lt_one h1b]; nlinarith
    linarith
  have key : (1 - b) ^ e * (1 - e * b / (1 - b)) < (1 - a) ^ e * (1 - e * a / (1 - a)) :=
    calc (1 - b) ^ e * (1 - e * b / (1 - b)) < (1 - a) ^ e * (1 - e * b / (1 - b)) :=
          mul_lt_mul_of_pos_right hPa hQb
      _ ≤ (1 - a) ^ e * (1 - e * a / (1 - a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos h1a e).le
  unfold dsR'
  nlinarith [mul_lt_mul_of_pos_left key hZ]

theorem dsR'_neg {Z e zb τ : ℝ} (hZ : 0 < Z) (he : 0 < e) (hzb : 0 < zb) (hτ : τ < 1) (h : 1 ≤ τ * (1 + e)) :
    dsR' Z e zb τ < 0 := by
  have h1 : 0 < 1 - τ := by linarith
  have hQ : 1 - e * τ / (1 - τ) ≤ 0 := by
    have : 1 ≤ e * τ / (1 - τ) := by rw [le_div_iff₀ h1]; nlinarith
    linarith
  have hP : 0 < Z * (1 - τ) ^ e := mul_pos hZ (Real.rpow_pos_of_pos h1 e)
  unfold dsR'
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hP.le hQ]

theorem ds_max {Z e zb τs τ : ℝ} (hZ : 0 < Z) (he : 0 < e) (hzb : 0 < zb) (hτs : τs < 1)
    (hfoc : dsR' Z e zb τs = 0) (hτ : τ < 1) (hne : τ ≠ τs) : dsR Z e zb τ < dsR Z e zb τs := by
  have hs : τs * (1 + e) < 1 := by
    by_contra hc
    have := dsR'_neg hZ he hzb hτs (not_lt.1 hc)
    linarith
  have hcont : ∀ x, x < 1 → ContinuousAt (dsR Z e zb) x := fun x hx => (dsR_hasDerivAt hx).continuousAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (dsR Z e zb) (Set.Iic τs) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic τs)
        (fun x hx => (hcont x (lt_of_le_of_lt hx hτs)).continuousWithinAt) fun x hx => ?_
      rw [interior_Iic] at hx
      have hx1 : x < 1 := lt_trans hx hτs
      rw [(dsR_hasDerivAt hx1).deriv]
      have := dsR'_anti (zb := zb) hZ he hx hs
      linarith
    exact hmono (Set.mem_Iic.2 hlt.le) (Set.mem_Iic.2 le_rfl) hlt
  · have hanti : StrictAntiOn (dsR Z e zb) (Set.Ico τs 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ico τs 1)
        (fun x hx => (hcont x hx.2).continuousWithinAt) fun x hx => ?_
      rw [interior_Ico] at hx
      rw [(dsR_hasDerivAt hx.2).deriv]
      rcases lt_or_ge (x * (1 + e)) 1 with h | h
      · have := dsR'_anti (zb := zb) hZ he hx.1 h
        linarith
      · exact dsR'_neg hZ he hzb hx.2 h
    exact hanti ⟨le_rfl, hτs⟩ ⟨hgt.le, hτ⟩ hgt

theorem ds_bound_max {Z e zb τs : ℝ} (hZ : 0 < Z) (he : 0 < e) (hzb : 0 < zb) (hτs : τs < 1)
    (hgap : zb < Z * (1 - τs) ^ e)
    (hbound : τs = 1 / (1 + (Z * (1 - τs) ^ e / (Z * (1 - τs) ^ e - zb)) * e)) {τ : ℝ} (hτ : τ < 1) :
    τ * (Z * (1 - τ) ^ e - zb) ≤ τs * (Z * (1 - τs) ^ e - zb) := by
  have h0 := (TaxBases.diamond_saez_foc hZ he hτs hgap).2.2 hbound
  have hfoc : dsR' Z e zb τs = 0 := by
    have : dsR' Z e zb τs = Z * (1 - τs) ^ e - zb - τs * (e * (Z * (1 - τs) ^ e) / (1 - τs)) := by
      unfold dsR'; ring
    rw [this]
    exact h0
  by_cases h : τ = τs
  · rw [h]
  · exact (ds_max hZ he hzb hτs hfoc hτ h).le

end DiamondSaez

section ManyTypes

open TaxBases

theorem cross_slack {v : ℕ → ℝ → ℝ} {n j : ℕ} {c y : ℕ → ℝ} {ε : ℝ} (hsc : SingleCrossing v) (hy0 : ∀ k, 0 ≤ y k)
    (hmono : Monotone y) (hIC : ICn v n c y) (hjn : j < n)
    (hslack : c j - v (j + 1) (y j) + ε ≤ c (j + 1) - v (j + 1) (y (j + 1))) {i m : ℕ} (hi : i ≤ n) (hji : j < i)
    (hmj : m ≤ j) : c m - v i (y m) + ε ≤ c i - v i (y i) := by
  have h1 := hIC j hjn.le m (hmj.trans hjn.le)
  have h2 := hsc j i hji.le (y m) (y j) (hy0 m) (hmono hmj)
  have h3 := hsc (j + 1) i hji (y j) (y (j + 1)) (hy0 j) (hmono (Nat.le_succ j))
  have h4 := hIC i hi (j + 1) hjn
  linarith

theorem cost_le {v : ℕ → ℝ → ℝ} (hsc : SingleCrossing v) (hv0 : ∀ k, v k 0 = 0) {i m : ℕ} (him : i ≤ m) {x : ℝ}
    (hx : 0 ≤ x) : v m x ≤ v i x := by
  have := hsc i m him 0 x le_rfl hx
  rw [hv0, hv0] at this
  linarith

theorem slack_shift {v : ℕ → ℝ → ℝ} {n j : ℕ} {w c y : ℕ → ℝ} {E ε : ℝ} (hsc : SingleCrossing v)
    (hv0 : ∀ k, v k 0 = 0) (hy0 : ∀ k, 0 ≤ y k) (hmono : Monotone y) (hw : ∀ k ≤ n, 0 < w k)
    (hIC : ICn v n c y) (hB : Budn w n E c y) (hjn : j < n) (hε : 0 < ε)
    (hslack : c j - v (j + 1) (y j) + ε ≤ c (j + 1) - v (j + 1) (y (j + 1))) :
    ∃ c' : ℕ → ℝ, ICn v n c' y ∧ Budn w n E c' y ∧
      (∀ φ, Chooser φ → ∑ k ∈ range (n + 1), w k * φ (c k - v k (y k)) ≤
        ∑ k ∈ range (n + 1), w k * φ (c' k - v k (y k))) ∧
      ∑ k ∈ range (n + 1), w k * min (c k - v k (y k)) (c' 0 - v 0 (y 0)) <
        ∑ k ∈ range (n + 1), w k * min (c' k - v k (y k)) (c' 0 - v 0 (y 0)) := by
  set U : ℕ → ℝ := fun k => c k - v k (y k) with hU
  set WL := ∑ k ∈ range (j + 1), w k with hWL
  set WH := ∑ k ∈ Ico (j + 1) (n + 1), w k with hWH
  have hWL0 : 0 < WL := Finset.sum_pos (fun k hk => hw k (by have := Finset.mem_range.1 hk; omega))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩
  have hWH0 : 0 < WH := Finset.sum_pos (fun k hk => hw k (by have := Finset.mem_Ico.1 hk; omega))
    ⟨n, Finset.mem_Ico.2 ⟨hjn, Nat.lt_succ_self n⟩⟩
  set η := ε / (WL + WH) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  set δL := WH * η with hδL
  set δH := WL * η with hδH
  have hδL0 : 0 < δL := mul_pos hWH0 hη0
  have hδH0 : 0 < δH := mul_pos hWL0 hη0
  have hsum : δL + δH = ε := by
    have hW : WL + WH ≠ 0 := (by linarith : (0 : ℝ) < WL + WH).ne'
    rw [hδL, hδH, hη, ← add_mul, add_comm WH WL]
    field_simp
  have hbal : WL * δL = WH * δH := by rw [hδL, hδH]; ring
  set c' : ℕ → ℝ := fun k => if k ≤ j then c k + δL else c k - δH with hc'
  have hlo : ∀ k, k ≤ j → c' k = c k + δL := fun k hk => by simp [hc', hk]
  have hhi : ∀ k, j < k → c' k = c k - δH := fun k hk => by simp [hc', not_le.2 hk]

  have hgap : ∀ i m, i ≤ j → j < m → m ≤ n → U i + ε ≤ U m := by
    intro i m hi hm hmn
    have h1 := cross_slack hsc hy0 hmono hIC hjn hslack hmn hm hi
    have h2 := cost_le hsc hv0 (hi.trans hm.le) (hy0 i)
    simp only [hU]
    linarith
  have hUmono : ∀ i m, i ≤ m → m ≤ n → U i ≤ U m := by
    intro i m him hmn
    have h1 := hIC m hmn i (him.trans hmn)
    have h2 := cost_le hsc hv0 him (hy0 i)
    simp only [hU]
    linarith
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  ·
    intro i hi m hm
    have h0 := hIC i hi m hm
    rcases le_or_gt i j with hij | hij <;> rcases le_or_gt m j with hmj | hmj
    · rw [hlo i hij, hlo m hmj]; linarith
    · rw [hlo i hij, hhi m hmj]; linarith
    · rw [hhi i hij, hlo m hmj]
      have := cross_slack hsc hy0 hmono hIC hjn hslack hi hij hmj
      linarith
    · rw [hhi i hij, hhi m hmj]; linarith
  ·
    unfold Budn at hB ⊢
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hjn.le)] at hB ⊢
    have e1 : ∑ k ∈ range (j + 1), w k * (c' k - y k) = ∑ k ∈ range (j + 1), w k * (c k - y k) + WL * δL := by
      rw [hWL, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hlo k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]; ring
    have e2 : ∑ k ∈ Ico (j + 1) (n + 1), w k * (c' k - y k) =
        ∑ k ∈ Ico (j + 1) (n + 1), w k * (c k - y k) - WH * δH := by
      rw [hWH, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hhi k (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hk).1)]; ring
    rw [e1, e2]
    linarith
  ·
    intro φ hφ
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hjn.le),
      ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hjn.le)]
    set a : ℕ → ℝ := fun i => φ (U i + δL) - φ (U i) with ha
    set bb : ℕ → ℝ := fun m => φ (U m) - φ (U m - δH) with hb
    have hpair : ∀ i ∈ range (j + 1), ∀ m ∈ Ico (j + 1) (n + 1),
        (w i * δL) * (w m * bb m) ≤ (w i * a i) * (w m * δH) := by
      intro i hi m hm
      have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hm1 : j < m := Nat.succ_le_iff.1 (Finset.mem_Ico.1 hm).1
      have hm2 : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hm).2
      have hg := hgap i m hi' hm1 hm2
      have hgl := Contract.gain_loss hφ (x := U i) (g := δL) (y := U m) (d := δH) hδL0.le hδH0.le
        (by linarith) (by linarith)
      have hwi := hw i (hi'.trans hjn.le)
      have hwm := hw m hm2
      have e1 : (w i * δL) * (w m * bb m) = (w i * w m) * ((φ (U m) - φ (U m - δH)) * δL) := by rw [hb]; ring
      have e2 : (w i * a i) * (w m * δH) = (w i * w m) * ((φ (U i + δL) - φ (U i)) * δH) := by rw [ha]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hgl (mul_pos hwi hwm).le
    have hdouble := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm => hpair i hi m hm
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← hWL, ← hWH] at hdouble

    have hK : 0 < WL * δL := mul_pos hWL0 hδL0
    have hAB : ∑ m ∈ Ico (j + 1) (n + 1), w m * bb m ≤ ∑ i ∈ range (j + 1), w i * a i := by
      rw [← hbal] at hdouble
      have e : (∑ i ∈ range (j + 1), w i * a i) * (WL * δL) = (WL * δL) * ∑ i ∈ range (j + 1), w i * a i := by
        ring
      rw [e] at hdouble
      exact le_of_mul_le_mul_left hdouble hK
    have eL : ∑ k ∈ range (j + 1), w k * φ (c' k - v k (y k)) =
        ∑ k ∈ range (j + 1), w k * φ (U k) + ∑ i ∈ range (j + 1), w i * a i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hlo k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
          show c k + δL - v k (y k) = U k + δL by simp only [hU]; ring]
        simp only [ha]
        ring
    have eH : ∑ k ∈ Ico (j + 1) (n + 1), w k * φ (c' k - v k (y k)) =
        ∑ k ∈ Ico (j + 1) (n + 1), w k * φ (U k) - ∑ m ∈ Ico (j + 1) (n + 1), w m * bb m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k hk => by
        rw [hhi k (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hk).1),
          show c k - δH - v k (y k) = U k - δH by simp only [hU]; ring]
        simp only [hb]
        ring
    rw [eL, eH]
    simp only [hU] at hAB ⊢
    linarith
  ·
    have hc0 : c' 0 - v 0 (y 0) = U 0 + δL := by rw [hlo 0 (Nat.zero_le j)]; simp only [hU]; ring
    rw [hc0]
    have hnew : ∀ k ∈ range (n + 1), min (c' k - v k (y k)) (U 0 + δL) = U 0 + δL := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      apply min_eq_right
      rcases le_or_gt k j with hkj | hkj
      · rw [hlo k hkj]
        have := hUmono 0 k (Nat.zero_le k) hkn
        simp only [hU] at this ⊢
        linarith
      · rw [hhi k hkj]
        have := hgap 0 k (Nat.zero_le j) hkj hkn
        simp only [hU] at this ⊢
        linarith
    have hR : ∑ k ∈ range (n + 1), w k * min (c' k - v k (y k)) (U 0 + δL) =
        ∑ k ∈ range (n + 1), w k * (U 0 + δL) := Finset.sum_congr rfl fun k hk => by rw [hnew k hk]
    rw [hR]
    apply Finset.sum_lt_sum
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw k hkn).le
    · refine ⟨0, Finset.mem_range.2 (Nat.succ_pos n), ?_⟩
      have h0 : min (c 0 - v 0 (y 0)) (U 0 + δL) = U 0 := by
        apply min_eq_left; simp only [hU]; linarith
      rw [h0]
      exact mul_lt_mul_of_pos_left (by linarith) (hw 0 (Nat.zero_le n))

variable {W : World} {C : Contract W}

noncomputable def typeWeight (C : Contract W) (G : Finset W.Being) (ty : W.Being → ℕ) (k : ℕ) : ℝ :=
  ∑ b ∈ G with ty b = k, C.chance b

theorem sum_by_type {G : Finset W.Being} {ty : W.Being → ℕ} {n : ℕ} (hty : ∀ b ∈ G, ty b ≤ n) (f : ℕ → ℝ) :
    ∑ b ∈ G, C.chance b * f (ty b) = ∑ k ∈ range (n + 1), typeWeight C G ty k * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := G) (t := range (n + 1)) (g := ty)
    (fun b hb => Finset.mem_range.2 (Nat.lt_succ_iff.2 (hty b hb)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold typeWeight
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]

theorem Justified.downward_binds [Nonempty C.State] {G : Finset W.Being} {ty : W.Being → ℕ} {v : ℕ → ℝ → ℝ}
    {n : ℕ} {w : ℕ → ℝ} {E : ℝ} {sched : C.Law → (ℕ → ℝ) × (ℕ → ℝ)} (P : NTypes C G ty v n w E sched)
    (hsc : SingleCrossing v) (hv0 : ∀ k, v k 0 = 0) {κ : ℝ} (hκ : 0 < κ)
    (hω : ∀ k ≤ n, typeWeight C G ty k = κ * w k) {l : C.Law} (hl : C.Justified l)
    (hIC : ICn v n (sched l).1 (sched l).2) (hB : Budn w n E (sched l).1 (sched l).2)
    (hy0 : ∀ k, 0 ≤ (sched l).2 k) (hmono : Monotone (sched l).2) {j : ℕ} (hjn : j < n) :
    ¬ ((sched l).1 j - v (j + 1) ((sched l).2 j) <
      (sched l).1 (j + 1) - v (j + 1) ((sched l).2 (j + 1))) := by
  intro hlt
  set c := (sched l).1
  set y := (sched l).2
  obtain ⟨c', hIC', hB', hall, hmin⟩ := slack_shift (ε := c (j + 1) - v (j + 1) (y (j + 1)) -
    (c j - v (j + 1) (y j))) hsc hv0 hy0 hmono P.w_pos hIC hB hjn (by linarith) (by linarith)
  obtain ⟨l', hl', hsl'⟩ := P.rich c' y hIC' hB'
  have hval : ∀ (L : C.Law) (cc : ℕ → ℝ), sched L = (cc, y) → ∀ (φ : ℝ → ℝ) s,
      ∑ b ∈ G, C.chance b * φ (C.welfare L s b) = κ * ∑ k ∈ range (n + 1), w k * φ (cc k - v k (y k)) := by
    intro L cc hL φ s
    have e : ∀ b ∈ G, C.chance b * φ (C.welfare L s b) = C.chance b * (fun k => φ (cc k - v k (y k))) (ty b) :=
      fun b hb => by rw [P.inside L s b hb, hL]
    rw [Finset.sum_congr rfl e, sum_by_type P.ty_le (fun k => φ (cc k - v k (y k))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hω k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]; beta_reduce; ring
  have hsl : sched l = (c, y) := rfl
  refine hl.2 l' hl' (Contract.superior_of_groupState (G := G) (fun s b hb => P.outside l' l s b hb)
    (fun φ hφ s => ?_) ⟨fun x => min x (c' 0 - v 0 (y 0)), chooser_min _, Classical.arbitrary _, ?_⟩)
  · rw [hval l c hsl φ s, hval l' c' hsl' φ s]
    exact mul_le_mul_of_nonneg_left (hall φ hφ) hκ.le
  · rw [hval l c hsl (fun x => min x (c' 0 - v 0 (y 0))) _,
      hval l' c' hsl' (fun x => min x (c' 0 - v 0 (y 0))) _]
    exact mul_lt_mul_of_pos_left hmin hκ

end ManyTypes

section LossOffset

theorem no_offset_pool_le {τ : ℝ} (hτ : 0 ≤ τ) (a b : ℝ) : τ * max (a + b) 0 ≤ τ * max a 0 + τ * max b 0 := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))) hτ

theorem no_offset_pool_lt {τ a b : ℝ} (hτ : 0 < τ) (ha : a < 0) (hb : 0 < b) :
    τ * max (a + b) 0 < τ * max a 0 + τ * max b 0 := by
  rw [max_eq_right ha.le, max_eq_left hb.le, mul_zero, zero_add]
  exact mul_lt_mul_of_pos_left (max_lt (by linarith) hb) hτ

theorem offset_pool_eq (τ a b : ℝ) : τ * (a + b) = τ * a + τ * b := mul_add τ a b

theorem no_offset_value_lt {σ : Type*} [Fintype σ] {q : σ → ℝ} (hq : ∀ s, 0 ≤ q s) {τ : ℝ} (hτ : 0 < τ)
    (X Y : σ → ℝ) {s₀ : σ} (hqs : 0 < q s₀) (hX : X s₀ < 0) (hY : 0 < Y s₀) :
    TaxFinance.valueOf q (fun s => τ * max (X s + Y s) 0) <
      TaxFinance.valueOf q (fun s => τ * max (X s) 0 + τ * max (Y s) 0) := by
  unfold TaxFinance.valueOf
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (no_offset_pool_le hτ.le _ _) (hq s))
    ⟨s₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (no_offset_pool_lt hτ hX hY) hqs⟩

end LossOffset

end Lex.TaxSchedules
