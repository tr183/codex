import Lex.Step1Veiled
import Lex.CareErrors

open Finset Filter

namespace Lex.ResidueMarkets

open Contract hiding VPrefers VSuperior VeiledProtects exists_veiledProtects negS not_vSuperior_of_eq vSuperior_asymm vSuperior_irrefl
  vSuperior_trans veiled_pair
open Step1Veiled

section Adds

variable {W : World} {C : Contract W}

def AddsSuffering (C : Contract W) (lX lY : C.Law) (A : Finset W.Being) : Prop :=
  (∀ s b, b ∉ A → C.suffering lX s b = C.suffering lY s b) ∧ (∀ s b, C.suffering lY s b ≤ C.suffering lX s b) ∧
    ∃ s x, C.suffering lY s x < C.suffering lX s x

theorem adds_vSuperior {lX lY : C.Law} {A : Finset W.Being} (h : AddsSuffering C lX lY A) : VSuperior C lY lX := by
  obtain ⟨hA, hle, s, x, hx⟩ := h
  exact vSuperior_of_le hA hle hx

theorem adds_not_protects {lX lY : C.Law} {A : Finset W.Being} (h : AddsSuffering C lX lY A)
    (hY : lY ∈ C.feasible) : ¬ VeiledProtects C lX :=
  fun hp => hp lY hY (adds_vSuperior h)

theorem adds_protects_other {lX lY : C.Law} {A : Finset W.Being} (h : AddsSuffering C lX lY A)
    (hf : ∀ k ∈ C.feasible, k = lX ∨ k = lY) : VeiledProtects C lY :=
  General.Cascade.not_rel_of_pair vSuperior_irrefl vSuperior_asymm (fun k hk => (hf k hk).symm) (adds_vSuperior h)

theorem adds_stepVeiled {lX lY : C.Law} {A : Finset W.Being} (h : AddsSuffering C lX lY A)
    (hf : ∀ k ∈ C.feasible, k = lX ∨ k = lY) (hJ : {l | C.Justified l} = {lX, lY}) :
    stepVeiled C {l | C.Justified l} = {lY} := by
  have hY : lY ∈ C.feasible := by
    have : lY ∈ {l | C.Justified l} := by rw [hJ]; exact Or.inr rfl
    exact this.1
  rw [hJ]
  exact General.Cascade.filterOr_eq_of_cover (P := VeiledProtects C) (Or.inr rfl) (fun k hk => Or.symm hk)
    (adds_protects_other h hf) (adds_not_protects h hY)

theorem adds_cascadeV {lX lY : C.Law} {A : Finset W.Being} (h : AddsSuffering C lX lY A)
    (hf : ∀ k ∈ C.feasible, k = lX ∨ k = lY) (hJ : {l | C.Justified l} = {lX, lY}) (I : Institutions C) (t : ℝ) :
    CascadeV C I t = {lY} := by
  unfold CascadeV
  rw [adds_stepVeiled h hf hJ, stepsAfter_singleton]

theorem single_cascadeV {lY : C.Law} (hJ : {l | C.Justified l} = {lY}) (I : Institutions C) (t : ℝ) :
    CascadeV C I t = {lY} := by
  unfold CascadeV stepVeiled
  rw [hJ, StepOrder.filterOr_singleton, stepsAfter_singleton]

theorem same_stepVeiled {lX lY : C.Law} (hs : ∀ s b, C.suffering lX s b = C.suffering lY s b)
    (hf : ∀ k ∈ C.feasible, k = lX ∨ k = lY) (hJ : {l | C.Justified l} = {lX, lY}) :
    stepVeiled C {l | C.Justified l} = {lX, lY} := by
  have hp : ∀ l ∈ ({lX, lY} : Set C.Law), VeiledProtects C l := by
    intro l hl k hk
    rcases hf k hk with rfl | rfl <;> rcases hl with rfl | hl
    · exact vSuperior_irrefl _
    · rw [Set.mem_singleton_iff] at hl; subst hl; exact not_vSuperior_of_eq hs
    · exact not_vSuperior_of_eq fun s b => (hs s b).symm
    · rw [Set.mem_singleton_iff] at hl; subst hl; exact vSuperior_irrefl _
  rw [hJ]
  exact General.Cascade.filterOr_of_all (P := VeiledProtects C) hp

end Adds

section Tests

def deterredDeaths (n δ κ r : ℝ) : ℝ := n * δ * κ * r

theorem deterredDeaths_pos_iff {n δ κ r : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    0 < deterredDeaths n δ κ r ↔ 0 < n ∧ 0 < δ ∧ 0 < κ ∧ 0 < r := by
  unfold deterredDeaths
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hn ?_, lt_of_le_of_ne hδ ?_, lt_of_le_of_ne hκ ?_, lt_of_le_of_ne hr ?_⟩ <;>
    · rintro rfl; simp at h
  · rintro ⟨a, b, c, d⟩
    positivity

theorem deterredDeaths_untreatable (n δ κ : ℝ) : deterredDeaths n δ κ 0 = 0 := by
  simp [deterredDeaths]

theorem deterredDeaths_undeterred (n κ r : ℝ) : deterredDeaths n 0 κ r = 0 := by
  simp [deterredDeaths]

theorem deterredDeaths_mono {n κ r δ δ' : ℝ} (hn : 0 ≤ n) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (h : δ ≤ δ') :
    deterredDeaths n δ κ r ≤ deterredDeaths n δ' κ r := by
  unfold deterredDeaths
  have := mul_le_mul_of_nonneg_left h hn
  have h2 : 0 ≤ κ * r := mul_nonneg hκ hr
  nlinarith

end Tests

section Strike

theorem deep_harm_le {φ : ℝ → ℝ} (hφ : Chooser φ) {o g t d mo mt : ℝ} (hg : 0 < g) (hd : d ≤ o) (hdt : d ≤ t)
    (hmt : 0 ≤ mt) (hc : mo * g ≤ mt * (min t (o + g) - d)) :
    mo * (φ (o + g) - φ o) ≤ mt * (φ t - φ d) := by
  set k := chordSlope φ o (o + g) with hk
  have hlh : o < o + g := by linarith
  have hk0 : 0 ≤ k := chordSlope_nonneg hφ hlh
  have hgain : φ (o + g) - φ o = k * g := by
    rw [hk, chordSlope]
    field_simp
    ring
  set x' := min t (o + g) with hx'
  have hx'd : d ≤ x' := le_min hdt (by linarith)
  have hstep := banded_step hφ hlh (x := d) (x' := x') (fun _ => ⟨hd, min_le_right _ _⟩)
    (fun h => absurd h (not_lt.2 hx'd))
  have hmono : φ x' ≤ φ t := hφ.1 (min_le_left _ _)
  have h1 : k * (mo * g) ≤ k * (mt * (x' - d)) := mul_le_mul_of_nonneg_left hc hk0
  rw [hgain]
  nlinarith

theorem strike_le_ban {φ : ℝ → ℝ} (hφ : Chooser φ) {o g p g' t d mo mp mt : ℝ} (hg : 0 < g) (hg' : 0 ≤ g')
    (hd : d ≤ o) (hdt : d ≤ t) (hmp : 0 ≤ mp) (hmt : 0 ≤ mt)
    (hc : mo * g ≤ mt * (min t (o + g) - d)) :
    mo * φ (o + g) + mp * φ (p - g') + mt * φ d ≤ mo * φ o + mp * φ p + mt * φ t := by
  have h1 := deep_harm_le hφ hg hd hdt hmt hc
  have h2 : φ (p - g') ≤ φ p := hφ.1 (by linarith)
  have h3 : mp * φ (p - g') ≤ mp * φ p := mul_le_mul_of_nonneg_left h2 hmp
  nlinarith

theorem strike_util_lt {o g p g' t d mo mp mt : ℝ} (htr : mo * g = mp * g') (hh : 0 < mt * (t - d)) :
    mo * (o + g) + mp * (p - g') + mt * d < mo * o + mp * p + mt * t := by
  nlinarith

end Strike

section Regressive

theorem costly_regressive_le {φ : ℝ → ℝ} (hφ : Chooser φ) {p r c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (hc' : 0 < c') (hpr : p ≤ r) : φ (r + c) - φ r ≤ φ p - φ (p - c') := by
  have hs := Chooser.secant_le' hφ (x₁ := p - c') (y₁ := p) (x₂ := r) (y₂ := r + c) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h1 : 0 ≤ φ p - φ (p - c') := sub_nonneg.2 (hφ.1 (by linarith))
  have k : c' * (φ (r + c) - φ r) ≤ c' * (φ p - φ (p - c')) := by
    nlinarith [mul_le_mul_of_nonneg_left hcc h1]
  exact le_of_mul_le_mul_left k hc'

theorem costly_regressive_util_lt {p r c c' : ℝ} (hcc : c < c') : (r + c) + (p - c') < r + p := by
  linarith

theorem fund_cost_ge {lam a c : ℝ} (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hc : 0 ≤ c) : c ≤ lam * c + a := by
  nlinarith

theorem fund_cost_gt {lam a c : ℝ} (hlam : 1 ≤ lam) (ha : 0 ≤ a) (hc : 0 < c) (hstrict : 1 < lam ∨ 0 < a) :
    c < lam * c + a := by
  rcases hstrict with h | h <;> nlinarith

end Regressive

section Gap

theorem gap_full_comp_neg {G L lam : ℝ} (hG : G < lam * L) : G - L - (lam - 1) * L < 0 := by
  nlinarith

theorem passage_util_iff {q0 qθ S lam θ L : ℝ} :
    q0 * S ≤ qθ * (S - (lam - 1) * θ * L) ↔ q0 * S + qθ * ((lam - 1) * θ * L) ≤ qθ * S := by
  constructor <;> intro h <;> nlinarith

theorem no_effect_gap {q S lam θ L : ℝ} (hq : 0 < q) (hlam : 1 < lam) (hθ : 0 < θ) (hL : 0 < L) :
    q * (S - (lam - 1) * θ * L) < q * S := by
  have : 0 < (lam - 1) * θ * L := by positivity
  nlinarith

theorem induced_pd {φ : ℝ → ℝ} (hφ : Chooser φ) {ℓ p u lam E : ℝ} (hu : 0 ≤ u) (hE : lam * u - E ≤ u)
    (hlp : ℓ ≤ p - u) : φ ℓ + φ p ≤ φ (ℓ + u) + φ (p - (lam * u - E)) := by
  have h1 := CareErrors.pd_le hφ.2 hu hlp
  have h2 : φ (p - u) ≤ φ (p - (lam * u - E)) := hφ.1 (by linarith)
  linarith

theorem induced_iff {lam u E : ℝ} : lam * u - E ≤ u ↔ (lam - 1) * u ≤ E := by
  constructor <;> intro h <;> linarith

theorem passage_raises_loss {L : ℝ} (hL : 0 < L) : (1 / 2 : ℝ) * L < 1 * ((1 - 3 / 10) * L) := by
  nlinarith

end Gap

end Lex.ResidueMarkets
