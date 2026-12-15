import Lex.DueProcess
import Lex.Checks

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Lex.Inst.ExplicitChances

theorem post_ge_iff {g i τ : ℝ} (hp : 0 < g + i) : τ ≤ g / (g + i) ↔ τ * i ≤ (1 - τ) * g := by
  rw [le_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem lr_form {g i G I τ : ℝ} (hG : 0 < G) (hI : 0 < I) :
    τ * i ≤ (1 - τ) * g ↔ τ * (1 - G / (G + I)) * (i / I) ≤ (1 - τ) * (G / (G + I)) * (g / G) := by
  have hGI : 0 < G + I := add_pos hG hI
  have hG0 : G ≠ 0 := hG.ne'
  have hI0 : I ≠ 0 := hI.ne'
  have hGI0 : G + I ≠ 0 := hGI.ne'
  have e1 : τ * (1 - G / (G + I)) * (i / I) = τ * i / (G + I) := by
    field_simp
    ring
  have e2 : (1 - τ) * (G / (G + I)) * (g / G) = (1 - τ) * g / (G + I) := by
    field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right hGI]

theorem lr_ge_bound_iff {g i G I τ : ℝ} (hG : 0 < G) (hI : 0 < I) (hi : 0 < i) (hτ : τ < 1) :
    τ * i ≤ (1 - τ) * g ↔ τ * (1 - G / (G + I)) / ((1 - τ) * (G / (G + I))) ≤ (g / G) / (i / I) := by
  have hGI : 0 < G + I := add_pos hG hI
  have hG0 : G ≠ 0 := hG.ne'
  have hI0 : I ≠ 0 := hI.ne'
  have hi0 : i ≠ 0 := hi.ne'
  have hGI0 : G + I ≠ 0 := hGI.ne'
  have h1τ : 0 < 1 - τ := by linarith
  have e1 : τ * (1 - G / (G + I)) / ((1 - τ) * (G / (G + I))) = τ * I / ((1 - τ) * G) := by
    field_simp
    ring
  have e2 : (g / G) / (i / I) = g * I / (G * i) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (mul_pos h1τ hG) (mul_pos hG hi)]
  have hIG : 0 < I * G := mul_pos hI hG
  constructor
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hIG.le]
  · intro h
    have : I * G * (τ * i) ≤ I * G * ((1 - τ) * g) := by nlinarith
    exact le_of_mul_le_mul_left this hIG

theorem post_ge_iff_lr {g i G I τ : ℝ} (hG : 0 < G) (hI : 0 < I) (hi : 0 < i) (hτ : τ < 1) (hp : 0 < g + i) :
    τ ≤ g / (g + i) ↔ τ * (1 - G / (G + I)) / ((1 - τ) * (G / (G + I))) ≤ (g / G) / (i / I) :=
  (post_ge_iff hp).trans (lr_ge_bound_iff hG hI hi hτ)

theorem lr_bound_gt_one {p τ : ℝ} (hp : 0 < p) (hpτ : p < τ) (hτ : τ < 1) :
    1 < τ * (1 - p) / ((1 - τ) * p) := by
  rw [one_lt_div (mul_pos (by linarith) hp)]
  nlinarith

section Trial

open Lex.DueProcess

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E]

theorem conviction_needs_lr (T : Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hp : 0 < T.pG e + T.pI e) (hG : 0 < ∑ e', T.pG e')
    (hI : 0 < ∑ e', T.pI e') :
    T.tOf id * (1 - (∑ e', T.pG e') / (∑ e', T.pG e' + ∑ e', T.pI e')) * (T.pI e / ∑ e', T.pI e') ≤
      (1 - T.tOf id) * ((∑ e', T.pG e') / (∑ e', T.pG e' + ∑ e', T.pI e')) * (T.pG e / ∑ e', T.pG e') := by
  have h := T.floor_post hS h₂ hj he hp
  unfold Trial.post at h
  exact (lr_form hG hI).1 ((post_ge_iff hp).1 h)

theorem tOf_id_lt_one (T : Trial C E) (h₂ : 0 < T.cost₂ id) : T.tOf id < 1 := by
  unfold Trial.tOf
  have h₁ := T.cost₁_id_pos
  rw [div_lt_one (by linarith)]
  linarith

theorem conviction_needs_lr_bound (T : Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hi : 0 < T.pI e) (hG : 0 < ∑ e', T.pG e')
    (hI : 0 < ∑ e', T.pI e') :
    T.tOf id * (1 - (∑ e', T.pG e') / (∑ e', T.pG e' + ∑ e', T.pI e')) /
        ((1 - T.tOf id) * ((∑ e', T.pG e') / (∑ e', T.pG e' + ∑ e', T.pI e'))) ≤
      (T.pG e / ∑ e', T.pG e') / (T.pI e / ∑ e', T.pI e') := by
  have hp : 0 < T.pG e + T.pI e := by linarith [T.pG_nonneg e]
  have h := T.floor_post hS h₂ hj he hp
  unfold Trial.post at h
  exact (lr_ge_bound_iff hG hI hi (tOf_id_lt_one T h₂)).1 ((post_ge_iff hp).1 h)

theorem conviction_needs_lr_gt_one (T : Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) (hi : 0 < T.pI e) (hG : 0 < ∑ e', T.pG e')
    (hI : 0 < ∑ e', T.pI e')
    (hprior : (∑ e', T.pG e') / (∑ e', T.pG e' + ∑ e', T.pI e') < T.tOf id) :
    1 < (T.pG e / ∑ e', T.pG e') / (T.pI e / ∑ e', T.pI e') :=
  lt_of_lt_of_le (lr_bound_gt_one (div_pos hG (add_pos hG hI)) hprior (tOf_id_lt_one T h₂))
    (conviction_needs_lr_bound T hS h₂ hj he hi hG hI)

end Trial

noncomputable def selected_prior (p σ₁ σ₀ : ℝ) : ℝ := p * σ₁ / (p * σ₁ + (1 - p) * σ₀)

theorem selected_odds {p σ₁ σ₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h1 : 0 < σ₁) (h0 : 0 < σ₀) :
    selected_prior p σ₁ σ₀ / (1 - selected_prior p σ₁ σ₀) = p / (1 - p) * (σ₁ / σ₀) := by
  unfold selected_prior
  have hA : 0 < p * σ₁ := mul_pos hp0 h1
  have hB : 0 < (1 - p) * σ₀ := mul_pos (by linarith) h0
  have hD : p * σ₁ + (1 - p) * σ₀ ≠ 0 := by linarith
  have hq : 1 - p ≠ 0 := by linarith
  have hσ : σ₀ ≠ 0 := h0.ne'
  have hp' : p ≠ 0 := hp0.ne'
  have e : 1 - p * σ₁ / (p * σ₁ + (1 - p) * σ₀) = (1 - p) * σ₀ / (p * σ₁ + (1 - p) * σ₀) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem selected_prior_gt {p σ₁ σ₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 < σ₀) (h : σ₀ < σ₁) :
    p < selected_prior p σ₁ σ₀ := by
  unfold selected_prior
  have hD : 0 < p * σ₁ + (1 - p) * σ₀ := by nlinarith
  rw [lt_div_iff₀ hD]
  nlinarith [mul_pos hp0 (by linarith : 0 < 1 - p)]

theorem selected_prior_example : selected_prior (1 / 10) 1 (1 / 100) = 100 / 109 := by
  unfold selected_prior; norm_num

section Chamber

open Lex.Checks

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

theorem Chamber.gain_sub_burden_gen (R : Chamber C holder l l') :
    R.gain - R.burden =
      (mass C (C.bad · (holder R.acting)) -
          mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.harmMass -
        ((mass C (C.bad · (holder R.checking)) -
          mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.lostMass +
            total C * R.delayMass) := by
  rw [Checks.Remedy.gain_eq, R.burden_eq, R.mass_obstructs, Checks.Remedy.mass_stops]

theorem Chamber.worth_iff_gen (R : Chamber C holder l l') (hZ : 0 < total C) :
    R.Worth ↔
      (badChance C (holder R.checking) - jointBad C (holder R.acting) (holder R.checking)) * R.lostMass +
          R.delayMass <
        (badChance C (holder R.acting) - jointBad C (holder R.acting) (holder R.checking)) * R.harmMass := by
  have hZ0 : total C ≠ 0 := hZ.ne'
  have e1 : total C * ((badChance C (holder R.checking) - jointBad C (holder R.acting) (holder R.checking)) *
      R.lostMass + R.delayMass) = R.burden := by
    rw [R.burden_eq, R.mass_obstructs]
    unfold badChance jointBad
    field_simp
  have e2 : total C * ((badChance C (holder R.acting) - jointBad C (holder R.acting) (holder R.checking)) *
      R.harmMass) = R.gain := by
    rw [Checks.Remedy.gain_eq, Checks.Remedy.mass_stops]
    unfold badChance jointBad
    field_simp
  unfold Checks.Remedy.Worth
  rw [← e1, ← e2]
  exact mul_lt_mul_iff_of_pos_left hZ

end Chamber

end Lex.Inst.ExplicitChances
