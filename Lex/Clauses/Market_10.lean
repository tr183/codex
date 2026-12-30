import Lex.Employment
import Lex.LambdaRatios
import Lex.JointTaxLabour
import Lex.Associations
import Lex.PremisesDerived

open Finset

namespace Lex
namespace Clauses
namespace Market

variable {W : World}

section M65

def M65_1 (a b c p Ls Ld m : ℝ) : Prop :=
  0 < b → 0 < c → p - c * Ls = a + b * Ls → a + b * Ls < m → p - c * Ld = m →
    Ld < Ls ∧ (p - a) * Ld - (b + c) * Ld ^ 2 / 2 < (p - a) * Ls - (b + c) * Ls ^ 2 / 2

theorem M65_1_iff (a b c p Ls Ld m : ℝ) : M65_1 a b c p Ls Ld m ↔ True :=
  iff_true_intro fun hb hc hs hm hd => Employment.competitive_minimum_wage hb hc hs hm hd

noncomputable def M65_place (a p m : ℝ) : ℝ := (m - (a + p) / 2) / (p - (a + p) / 2)

theorem M65_place_eq {a p m : ℝ} (hap : a < p) : M65_place a p m = 2 * ((m - a) / (p - a)) - 1 := by
  have hpa : 0 < p - a := sub_pos.2 hap
  have h2 : p - (a + p) / 2 = (p - a) / 2 := by ring
  unfold M65_place
  have h := hpa.ne'
  rw [h2]
  field_simp
  ring

def M65_2 (lam y : ℝ) : Prop := y < 2 / (2 * lam - 1)

theorem M65_2_iff {lam y : ℝ} (hlam : 1 / 2 < lam) (hy : 0 < y) :
    M65_2 lam y ↔
      LambdaRatios.Passes lam (((1 + y) / 2) ^ 2 / 2 - 1 / 8) (((1 + y) / 2 - 1 / 2) ^ 2) := by
  rw [LambdaRatios.monopsony_passes_iff hlam (by linarith), M65_2]
  have h1 : 0 < 2 * lam - 1 := by linarith
  rw [div_lt_div_iff₀ (by norm_num) (show (0 : ℝ) < 2 * (2 * lam - 1) by linarith), lt_div_iff₀ h1]
  constructor <;> intro h <;> nlinarith

def M65_2_fix (lam y : ℝ) : Prop := y < 2 / (2 * lam - 1)

theorem M65_2_fix_iff {lam y : ℝ} (hlam : 1 / 2 < lam) (hy : 0 < y) :
    M65_2_fix lam y ↔
      LambdaRatios.Passes lam (((1 + y) / 2) ^ 2 / 2 - 1 / 8) (((1 + y) / 2 - 1 / 2) ^ 2) :=
  M65_2_iff hlam hy

theorem M65_2_gap (lam y : ℝ) : M65_2 lam y ↔ M65_2_fix lam y :=
  Iff.rfl

theorem M65_2_gap_four (y : ℝ) : M65_2 4 y ↔ y < 2 / 7 := by
  unfold M65_2; norm_num

def M65_2c (lam : ℝ) : Prop := lam < 3 / 2

theorem M65_2c_iff {lam : ℝ} (hlam : 1 / 2 < lam) :
    M65_2c lam ↔ LambdaRatios.Passes lam ((1 : ℝ) ^ 2 / 2 - 1 / 8) (((1 : ℝ) - 1 / 2) ^ 2) := by
  rw [LambdaRatios.monopsony_passes_iff hlam (by norm_num), M65_2c]
  have h1 : 0 < 2 * lam - 1 := by linarith
  rw [lt_div_iff₀ (show (0 : ℝ) < 2 * (2 * lam - 1) by linarith)]
  constructor <;> intro h <;> linarith

def M65_3 (lam κ b' c d Ld : ℝ) : Prop := lam * κ * (c * d * Ld) < (b' + c) * d ^ 2 / 2 + c * d * Ld

theorem M65_3_iff {lam κ b' c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) :
    M65_3 lam κ b' c d Ld ↔ lam * κ < 1 + (b' + c) * d / (2 * c * Ld) :=
  JointTaxLabour.minwage_joint_iff hc hd hLd

end M65

section M66

def M66_1 (C : Contract W) (lM lF : C.Law) (u : W.Being) : Prop :=
  lF ∈ C.feasible → (∀ s b, C.welfare lM s b ≤ C.welfare lF s b) → (∃ s, C.welfare lM s u < C.welfare lF s u) →
    ¬ C.Justified lM

theorem M66_1_iff (C : Contract W) (lM lF : C.Law) (u : W.Being) : M66_1 C lM lF u ↔ True :=
  iff_true_intro fun hF hle hlt => Employment.membership_not_justified hF hle hlt

def M66_2 (a c p LU Lstar : ℝ) : Prop :=
  0 < c → a < p → 2 * c * LU = p - a → c * Lstar = p - a → LU < Lstar ∧ 0 < (p - a) ^ 2 / (8 * c)

theorem M66_2_iff (a c p LU Lstar : ℝ) : M66_2 a c p LU Lstar ↔ True :=
  iff_true_intro fun hc hap hLU hL =>
    let h := Employment.union_cartel hc hap hLU hL
    ⟨h.2.2.1, h.2.2.2.2.2⟩

def M66_5 (C : Contract W) (lX lD : C.Law) (u : W.Being) : Prop :=
  lD ∈ C.feasible → (∀ s b, C.welfare lX s b ≤ C.welfare lD s b) → (∃ s, C.welfare lX s u < C.welfare lD s u) →
    ¬ C.Justified lX

theorem M66_5_iff (C : Contract W) (lX lD : C.Law) (u : W.Being) : M66_5 C lX lD u ↔ True :=
  iff_true_intro fun hD hle hlt => Associations.arbitrary_not_justified hD hle hlt

def M66_5f (C : Contract W) (lX lD : C.Law) (t : ℝ) : Prop :=
  (∀ s b, t ≤ C.welfare lD s b) → (∃ s b, C.welfare lX s b < t) → ¬ C.Superior lX lD

theorem M66_5f_iff (C : Contract W) (lX lD : C.Law) (t : ℝ) : M66_5f C lX lD t ↔ True :=
  iff_true_intro fun hfl hlow => Associations.dfr_floor hfl hlow

end M66

section M135

def M135_2_fix (e₀ e₁ V h : ℝ) : Prop := h < (e₀ - e₁) * V

theorem M135_2_fix_iff (e₀ e₁ V h : ℝ) : M135_2_fix e₀ e₁ V h ↔ e₁ * V + h < e₀ * V :=
  (Associations.expelHearing_iff e₀ e₁ V h).symm

def M135_2 (e₀ e₁ V h : ℝ) : Prop := M135_2_fix e₀ e₁ V h

theorem M135_2_iff (e₀ e₁ V h : ℝ) : M135_2 e₀ e₁ V h ↔ e₁ * V + h < e₀ * V := M135_2_fix_iff e₀ e₁ V h

theorem M135_2_gap (e₀ e₁ V h : ℝ) : ¬ e₁ * V + h < e₀ * V ↔ (e₀ - e₁) * V ≤ h := by
  rw [← M135_2_fix_iff]
  exact not_lt

def M135_3 (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ) :
    Prop :=
  Contract.ExitCap C lN lE R e base loss → lE ∈ C.feasible → (∃ s, ∃ r ∈ R, e < loss s r) → ¬ C.Justified lN

theorem M135_3_iff (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ) :
    M135_3 C lN lE R e base loss ↔ True :=
  iff_true_intro fun h hE hgap => Associations.noResignation_not_justified h hE hgap

end M135

section M67

def M67_5 (C : Contract W) (e u : W.Being) (lB lM : C.Law) : Prop :=
  e ≠ u → C.chance e = C.chance u →
    (∀ s, C.welfare lB s u ≤ C.welfare lM s e ∧ C.welfare lB s u ≤ C.welfare lM s u) →
    (∀ s, C.welfare lB s e + C.welfare lB s u ≤ C.welfare lM s e + C.welfare lM s u) →
    (∀ s b, b ≠ e → b ≠ u → C.welfare lB s b ≤ C.welfare lM s b) →
    (∃ s, C.welfare lB s e + C.welfare lB s u < C.welfare lM s e + C.welfare lM s u) → lM ∈ C.feasible →
    C.Superior lM lB ∧ ¬ C.Justified lB

theorem M67_5_iff (C : Contract W) (e u : W.Being) (lB lM : C.Law) : M67_5 C e u lB lM ↔ True :=
  iff_true_intro fun hne hch hlow htot hrest hlt hM =>
    Employment.strikeBan_not_justified hne hch hlow htot hrest hlt hM

def M67_2 (C : Contract W) (lU lM : C.Law) (t : ℝ) : Prop :=
  (∀ s b, t ≤ C.welfare lM s b) → (∃ s b, C.welfare lU s b < t) → ¬ C.Superior lU lM

theorem M67_2_iff (C : Contract W) (lU lM : C.Law) (t : ℝ) : M67_2 C lU lM t ↔ True :=
  iff_true_intro fun hfl hlow => Employment.unlimitedStrike_not_superior hfl hlow

def M67_6 {Ω : Type*} [Fintype Ω] (p g k h : Ω → ℝ) (o y z ga kb a b e : ℝ) : Prop :=
  (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → (∀ s, 0 ≤ h s) → 0 ≤ a → 0 ≤ b → 0 ≤ e → ∑ s, p s * g s ≤ ga →
    kb ≤ ∑ s, p s * k s → ∀ φ, Chooser φ →
      a * ∑ s, p s * φ (o + g s) + b * ∑ s, p s * φ (y - k s) + e * ∑ s, p s * φ (z - h s) ≤
        a * φ (o + ga) + b * φ (y - kb) + e * φ z

theorem M67_6_iff {Ω : Type*} [Fintype Ω] (p g k h : Ω → ℝ) (o y z ga kb a b e : ℝ) :
    M67_6 p g k h o y z ga kb a b e ↔ True :=
  iff_true_intro fun hp hp1 hh ha hb he hga hkb _ hφ =>
    PremisesDerived.arbitration_beats_strike hp hp1 hh ha hb he hga hkb hφ

end M67

end Market
end Clauses
end Lex
