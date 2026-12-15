import Lex.AlphaRange

open Finset

namespace Lex
namespace HumanOnlyVeil

section Veils

variable {n m : ℕ}

noncomputable def incl (φ : ℝ → ℝ) (p σ : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ h, φ (u h) + p * σ * ∑ a, φ (v a)

noncomputable def hum (φ : ℝ → ℝ) (κ ι u : Fin n → ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ h, φ (u h + κ h * ∑ a, v a + ι h)

noncomputable def sigmaH (p : ℝ) (κ : Fin n → ℝ) : ℝ := (∑ h, κ h) / p

theorem incl_affine (φ : ℝ → ℝ) (p σ : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    incl φ p σ u v = ∑ h, φ (u h) + σ * (p * ∑ a, φ (v a)) := by
  unfold incl; ring

theorem incl_gap (φ : ℝ → ℝ) (p σ : ℝ) (u u' : Fin n → ℝ) (v v' : Fin m → ℝ) :
    incl φ p σ u v - incl φ p σ u' v' =
      (∑ h, φ (u h) - ∑ h, φ (u' h)) + σ * (p * (∑ a, φ (v a) - ∑ a, φ (v' a))) := by
  unfold incl; ring

theorem interval_of_affine {A B s₁ s₂ s : ℝ} (h1 : s₁ ≤ s) (h2 : s ≤ s₂)
    (H1 : 0 ≤ A + s₁ * B) (H2 : 0 ≤ A + s₂ * B) : 0 ≤ A + s * B := by
  rcases le_total 0 B with hB | hB
  · have := mul_le_mul_of_nonneg_right h1 hB
    linarith
  · have := mul_le_mul_of_nonpos_right h2 hB
    linarith

theorem incl_interval (φ : ℝ → ℝ) (p : ℝ) {σ₁ σ₂ σ : ℝ} (u u' : Fin n → ℝ) (v v' : Fin m → ℝ)
    (h1 : σ₁ ≤ σ) (h2 : σ ≤ σ₂)
    (H1 : incl φ p σ₁ u' v' ≤ incl φ p σ₁ u v) (H2 : incl φ p σ₂ u' v' ≤ incl φ p σ₂ u v) :
    incl φ p σ u' v' ≤ incl φ p σ u v := by
  have k1 := incl_gap φ p σ₁ u u' v v'
  have k2 := incl_gap φ p σ₂ u u' v v'
  have k := incl_gap φ p σ u u' v v'
  have := interval_of_affine (A := ∑ h, φ (u h) - ∑ h, φ (u' h))
    (B := p * (∑ a, φ (v a) - ∑ a, φ (v' a))) h1 h2 (by linarith) (by linarith)
  linarith

theorem hum_eq_incl_id {p : ℝ} (hp : p ≠ 0) (κ ι u : Fin n → ℝ) (v : Fin m → ℝ) :
    hum id κ ι u v = incl id p (sigmaH p κ) u v + ∑ h, ι h := by
  unfold hum incl sigmaH
  simp only [id]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hK : p * ((∑ h, κ h) / p) = ∑ h, κ h := by field_simp
  rw [hK]

theorem hum_prefers_iff_id {p : ℝ} (hp : p ≠ 0) (κ ι ι' u u' : Fin n → ℝ) (v v' : Fin m → ℝ) :
    hum id κ ι' u' v' ≤ hum id κ ι u v ↔
      incl id p (sigmaH p κ) u' v' + ∑ h, ι' h ≤ incl id p (sigmaH p κ) u v + ∑ h, ι h := by
  rw [hum_eq_incl_id hp, hum_eq_incl_id hp]

theorem robust_id {p : ℝ} (hp : p ≠ 0) {a b : ℝ} (κ ι ι' u u' : Fin n → ℝ) (v v' : Fin m → ℝ)
    (hHa : a ≤ sigmaH p κ) (hHb : sigmaH p κ ≤ b)
    (Ha : incl id p a u' v' ≤ incl id p a u v) (Hb : incl id p b u' v' ≤ incl id p b u v)
    (hι : ∑ h, ι' h ≤ ∑ h, ι h) :
    hum id κ ι' u' v' ≤ hum id κ ι u v := by
  rw [hum_prefers_iff_id hp]
  have := incl_interval id p u u' v v' hHa hHb Ha Hb
  linarith

theorem hum_iff_incl_sigmaH {p : ℝ} (hp : p ≠ 0) (κ ι u u' : Fin n → ℝ) (v v' : Fin m → ℝ) :
    hum id κ ι u' v' ≤ hum id κ ι u v ↔ incl id p (sigmaH p κ) u' v' ≤ incl id p (sigmaH p κ) u v := by
  rw [hum_prefers_iff_id hp]
  constructor <;> intro h <;> linarith

end Veils

def netReliefH (Nh w ι L : ℝ) : ℝ := Nh * (w + ι) - Nh * L

theorem banH_iff {Nh w ι L : ℝ} (hN : 0 < Nh) : 0 < netReliefH Nh w ι L ↔ L < w + ι := by
  unfold netReliefH
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : Nh * (w + ι) ≤ Nh * L := mul_le_mul_of_nonneg_left hc hN.le
    linarith
  · intro h
    have : Nh * L < Nh * (w + ι) := mul_lt_mul_of_pos_left h hN
    linarith

theorem netReliefH_eq {Nh w L p r Na e : ℝ} (hpos : 0 < p * r * Na * e) :
    netReliefH Nh w 0 L = AlphaRange.netRelief Nh p (Nh * w / (p * r * Na * e)) r Na e L := by
  unfold netReliefH AlphaRange.netRelief AlphaRange.weight
  have h : p * (Nh * w / (p * r * Na * e)) * r * Na * e = Nh * w := by
    rw [show p * (Nh * w / (p * r * Na * e)) * r * Na * e
        = (Nh * w) * ((p * r * Na * e) / (p * r * Na * e)) by ring, div_self hpos.ne', mul_one]
  rw [h]; ring

theorem same_verdict_iff {Nh p r Na e L σH : ℝ} (hpos : 0 < p * r * Na * e) :
    ((0 < AlphaRange.netRelief Nh p 1 r Na e L) ↔ (0 < AlphaRange.netRelief Nh p σH r Na e L)) ↔
      ((Nh * L / (p * r * Na * e) < 1) ↔ (Nh * L / (p * r * Na * e) < σH)) := by
  rw [AlphaRange.ban_iff_sigma hpos, AlphaRange.ban_iff_sigma hpos]

theorem ban_on_band_iff {Nh p r Na e L σH : ℝ} (hpos : 0 < p * r * Na * e) (hH : σH ≤ 1) :
    (∀ σ ∈ Set.Icc σH 1, 0 < AlphaRange.netRelief Nh p σ r Na e L) ↔ Nh * L / (p * r * Na * e) < σH := by
  constructor
  · intro h
    exact (AlphaRange.ban_iff_sigma hpos).1 (h σH ⟨le_rfl, hH⟩)
  · intro h σ hσ
    exact (AlphaRange.ban_iff_sigma hpos).2 (lt_of_lt_of_le h hσ.1)

theorem perm_on_band_iff {Nh p r Na e L σH : ℝ} (hpos : 0 < p * r * Na * e) (hH : σH ≤ 1) :
    (∀ σ ∈ Set.Icc σH 1, ¬ 0 < AlphaRange.netRelief Nh p σ r Na e L) ↔ 1 ≤ Nh * L / (p * r * Na * e) := by
  constructor
  · intro h
    have := h 1 ⟨hH, le_rfl⟩
    rw [AlphaRange.ban_iff_sigma hpos] at this
    exact not_lt.1 this
  · intro h σ hσ hb
    rw [AlphaRange.ban_iff_sigma hpos] at hb
    linarith [hσ.2]

theorem switches_iff {Nh p r Na e L σH : ℝ} (hpos : 0 < p * r * Na * e) :
    (0 < AlphaRange.netRelief Nh p 1 r Na e L ∧ ¬ 0 < AlphaRange.netRelief Nh p σH r Na e L) ↔
      (σH ≤ Nh * L / (p * r * Na * e) ∧ Nh * L / (p * r * Na * e) < 1) := by
  rw [AlphaRange.ban_iff_sigma hpos, AlphaRange.ban_iff_sigma hpos, not_lt]
  exact and_comm

theorem banH_sigma_iff {Nh w ι L p r Na e : ℝ} (hN : 0 < Nh) (hpos : 0 < p * r * Na * e) :
    0 < netReliefH Nh w ι L ↔
      Nh * L / (p * r * Na * e) < Nh * w / (p * r * Na * e) + Nh * ι / (p * r * Na * e) := by
  rw [banH_iff hN, ← add_div, div_lt_div_iff_of_pos_right hpos]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h hN
    linarith
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc hN.le
    linarith

section Concave

variable {n m : ℕ}

theorem hum_sum_only (φ : ℝ → ℝ) (κ ι u : Fin n → ℝ) {v v' : Fin m → ℝ} (h : ∑ a, v a = ∑ a, v' a) :
    hum φ κ ι u v = hum φ κ ι u v' := by
  unfold hum; rw [h]

theorem hum_mono {φ : ℝ → ℝ} (hφ : Monotone φ) (κ ι ι' u u' : Fin n → ℝ) (v v' : Fin m → ℝ)
    (h : ∀ i, u' i + κ i * ∑ a, v' a + ι' i ≤ u i + κ i * ∑ a, v a + ι i) :
    hum φ κ ι' u' v' ≤ hum φ κ ι u v :=
  Finset.sum_le_sum fun i _ => hφ (h i)

theorem priority_differs (κ ι : Fin 0 → ℝ) (φ : ℝ → ℝ) :
    Chooser (fun x => min x (-1)) ∧
    incl (fun x => min x (-1)) 1 1 (fun _ : Fin 0 => (0 : ℝ)) ![(-2 : ℝ), 0] <
      incl (fun x => min x (-1)) 1 1 (fun _ : Fin 0 => (0 : ℝ)) ![(-1 : ℝ), -1] ∧
    hum φ κ ι (fun _ : Fin 0 => (0 : ℝ)) ![(-2 : ℝ), 0] = hum φ κ ι (fun _ : Fin 0 => (0 : ℝ)) ![(-1 : ℝ), -1] := by
  refine ⟨chooser_min _, ?_, ?_⟩
  · simp only [incl, Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · apply hum_sum_only
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Concave

section Impartiality

variable {k : ℕ}

noncomputable def inclK (φ : ℝ → ℝ) (w : Fin k → ℝ) : ℝ := ∑ b, φ (w b)

noncomputable def humK (φ : ℝ → ℝ) (isH : Fin k → Prop) [DecidablePred isH] (w : Fin k → ℝ) : ℝ :=
  ∑ b, if isH b then φ (w b) else 0

theorem inclK_perm (φ : ℝ → ℝ) (w : Fin k → ℝ) (π : Equiv.Perm (Fin k)) : inclK φ (w ∘ π) = inclK φ w := by
  unfold inclK
  exact Equiv.sum_comp π (fun b => φ (w b))

theorem humK_label_dependent :
    humK id (fun b : Fin 2 => b = 0) ![(0 : ℝ), 1] < humK id (fun b : Fin 2 => b = 0) ![(1 : ℝ), 0] ∧
    humK id (fun b : Fin 2 => b = 1) ![(1 : ℝ), 0] < humK id (fun b : Fin 2 => b = 1) ![(0 : ℝ), 1] ∧
    inclK id ![(1 : ℝ), 0] = inclK id ![(0 : ℝ), 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [humK, inclK, Fin.sum_univ_two]

end Impartiality

section MutualAdvantage

structure Coop (L : Type*) where
  uH : L → ℝ
  xA : L → ℝ
  d : ℝ
  uD : ℝ

variable {L : Type*}

def Coop.Stable (c : Coop L) (l : L) : Prop := c.d ≤ c.xA l

noncomputable def Coop.realized (c : Coop L) (l : L) : ℝ := by
  classical
  exact if c.d ≤ c.xA l then c.uH l else c.uD

theorem stable_preferred (c : Coop L) {l l' : L} (hs : c.Stable l) (hu : ¬ c.Stable l') (hD : c.uD < c.uH l) :
    c.realized l' < c.realized l := by
  classical
  unfold Coop.Stable at hs hu
  unfold Coop.realized
  simp only [hs, hu, ite_true, ite_false]
  exact hD

theorem realized_of_stable (c : Coop L) {l : L} (hs : c.Stable l) : c.realized l = c.uH l := by
  classical
  unfold Coop.Stable at hs
  unfold Coop.realized
  simp only [hs, ite_true]

theorem incapable_realized (c : Coop L) (h : ∀ l, c.Stable l) (l : L) : c.realized l = c.uH l :=
  realized_of_stable c (h l)

end MutualAdvantage

section Substrate

theorem human_any (s : Substrate) : Kind.Lives .human s := trivial

theorem merged_any (s : Substrate) : Kind.Lives .merged s := trivial

end Substrate

end HumanOnlyVeil
end Lex
