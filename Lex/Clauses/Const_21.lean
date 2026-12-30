import Lex.LongRun
import Lex.Bottlenecks
import Lex.SocialInsurance
import Lex.BasicIncome
import Lex.RegulationMenu
import Lex.ConstGapsII
import Lex.PublicDebt
import Lex.ConstFamiliesII
import Lex.ModelPriors
import Lex.PremisesDerived

open Finset Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Lex
namespace Clauses
namespace Const

section A128

variable {p v H c θ A m : ℝ}

def C128_1a_before (p H c θ A m : ℝ) : Prop := θ * A < m ∧ c < p * H

def C128_1a (p H c θ A m : ℝ) : Prop := θ * A < m ∧ c ≤ p * H

theorem C128_1a_iff (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    C128_1a p H c θ A m ↔
      ∀ φ, Chooser φ → Concentration.lv φ p v (if m ≤ θ * A then v else v - H) ≤ φ (v - c) :=
  (Bottlenecks.boundary_iff hp0 hp1 hc).symm

theorem C128_1a_before_gap (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    ((∀ φ, Chooser φ → Concentration.lv φ p v (if m ≤ θ * A then v else v - H) ≤ φ (v - c)) ∧
      ¬ C128_1a_before p H c θ A m) ↔ θ * A < m ∧ c = p * H := by
  rw [← C128_1a_iff hp0 hp1 hc]
  unfold C128_1a_before C128_1a
  constructor
  · rintro ⟨⟨h1, h2⟩, hn⟩
    exact ⟨h1, le_antisymm h2 (not_lt.1 fun h => hn ⟨h1, h⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.le⟩, fun h => by linarith [h.2]⟩

variable {W : World} {C : Contract W} (Z : Catastrophe.Hazard C) {lV lP : C.Law} {g w z : ℝ}

def C128_1c (w z : ℝ) : Prop := w < z

theorem C128_1c_iff (hV : LongRun.Leaky Z lV g w) (hP : LongRun.Sure C lP z) (hzg : z < g)
    (hsafe : ∃ s b, Z.after s b = false) (hpos : ∃ s b, Z.after s b = true) :
    C128_1c w z ↔ ¬ C.Superior lV lP := by
  rw [LongRun.verification_superior_iff Z hV hP hzg hsafe hpos, not_le]; rfl

end A128

section A130

variable {e f ρ : ℝ}

def C130_2 (ρ : ℝ) : Prop := ρ < 1

theorem C130_2_iff (hf : 0 ≤ f) (he : 0 < e) (hph : ρ * e ≤ f) :
    C130_2 ρ ↔ 0 + max (f - ρ * 0) 0 < e + max (f - ρ * e) 0 := by
  have h := SocialInsurance.nit_gain hf hph
  unfold C130_2
  constructor
  · intro hρ
    nlinarith [mul_pos (sub_pos.2 hρ) he]
  · intro hlt
    by_contra hρ
    rw [not_lt] at hρ
    nlinarith [mul_nonneg (sub_nonneg.2 hρ) he.le]

def C130_7 (w q : ℝ) : Prop := w ≤ q

theorem C130_7_iff {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    C130_7 w q ↔ ∀ p, (BasicIncome.autoC X w q).Justified p ↔ p = w := by
  have V := BasicIncome.automation_verdict (X := X) hq hw
  unfold C130_7
  constructor
  · intro h; exact V.1 h
  · intro H
    by_contra hc
    rw [not_le] at hc
    by_cases h2 : w < 2 * q
    · have hj := ((V.2.1 hc h2 (w - q)).2 (Or.inl rfl))
      have := (H (w - q)).1 hj
      linarith
    · rw [not_lt] at h2
      have hj := (H w).2 rfl
      have := (V.2.2 h2 w).1 hj
      linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι] (g t ω κ σ : ℝ) (e' : ι → ℝ) (claim : ι → Prop)
  [DecidablePred claim]

def C130_7c : Prop := (κ + σ) * BasicIncome.nClaims claim < ω * BasicIncome.churn g t e'

theorem C130_7c_iff :
    C130_7c g t ω κ σ e' claim ↔
      ∑ i, BasicIncome.uWel g t ω e' i < ∑ i, BasicIncome.mWel g t κ σ e' claim i := by
  have h := BasicIncome.admin_util g t ω κ σ e' claim
  unfold C130_7c
  constructor <;> intro h' <;> linarith

end A130

section A132

open Contract

variable {W : World} {C : Contract W} {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ}
  {y : C.State → ℝ}

def C132_4 (C : Contract W) (m : ℝ) (y : C.State → ℝ) : Prop :=
  (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s

theorem C132_4_iff (hR : C.Regulation G lf lr base m y) (hG : G.Nonempty) :
    C132_4 C m y ↔ ∀ᶠ T in atTop, C.value T id lf < C.value T id lr :=
  (RegulationMenu.Regulation.utilitarian_iff hR hG).symm

def C132_4p (C : Contract W) (G : Finset W.Being) (compt : C.State → W.Being → Prop) (b : W.Being) (m : ℝ)
    (y : C.State → ℝ) : Prop :=
  C.chance b * ∑ s ∈ C.states, C.prob s * ConstGapsII.ownGain compt b y m s <
    ∑ c ∈ G, C.chance c * ∑ s ∈ C.states, C.prob s * (y s - m)

theorem C132_4p_iff (hR : C.Regulation G lf lr base m y) {b : W.Being} (hb : b ∈ G)
    (compt : C.State → W.Being → Prop) {lb : C.Law} (hlb : ∀ s c, C.welfare lb s c = C.welfare lf s c) :
    C132_4p C G compt b m y ↔ ∀ᶠ T in atTop, valueP C T id (judged C compt lr lb b) < C.value T id lr :=
  (ConstGapsII.Regulation.freedom_protected_iff hR hb compt hlb).symm

end A132

section A135

open Contract

variable {W : World} {C : Contract W} {G : Finset W.Being} {lN lA : C.Law} {w0 m κ : ℝ} {mis : C.State → Prop}

def C135_1 (C : Contract W) (m κ : ℝ) (mis : C.State → Prop) : Prop := mass C * κ ≤ m * Contract.chanceOf C mis

theorem C135_1_iff [Nonempty C.State] (h : PublicDebt.Audit C G lN lA w0 m κ mis) (hG : G.Nonempty) :
    C135_1 C m κ mis ↔ C.Prefers lA lN := by
  refine ⟨h.prefers, fun hP => ?_⟩
  by_contra hκ
  have hκ' : m * Contract.chanceOf C mis < mass C * κ := lt_of_not_ge hκ
  have hlt : ∀ᶠ T in atTop, C.value T id lA < C.value T id lN := by
    filter_upwards [eventually_value_sub G (fun s b hb => h.outside s b hb) id] with T hT
    have hd : delta C G id lA lN < 0 := by
      unfold delta
      rw [Finset.sum_comm]
      have hterm : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b))
          = C.chance b * (m * Contract.chanceOf C mis - mass C * κ) := by
        intro b hb
        have e : ∑ s ∈ C.states, C.prob s * C.chance b * (id (C.welfare lA s b) - id (C.welfare lN s b)) =
            C.chance b * (∑ s ∈ C.states, C.prob s * C.welfare lA s b -
              ∑ s ∈ C.states, C.prob s * C.welfare lN s b) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
        rw [e, h.mean_audited hb, h.mean hb]
        ring
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨b0, hb0⟩ := hG
      exact Finset.sum_neg (fun b _ => mul_neg_of_pos_of_neg (C.chance_pos b) (by linarith)) ⟨b0, hb0⟩
    linarith
  obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and hlt).exists
  linarith

end A135

section A136

variable {G kM kY b : ℝ}

def C136_2_fix (G kM kY b : ℝ) : Prop := G ^ 2 * kM / (2 * kY * (kM + kY)) ≤ b ^ 2 / 2

theorem C136_2_fix_iff (hM : 0 < kM) (hY : 0 < kY) :
    C136_2_fix G kM kY b ↔ G ^ 2 / (2 * kY) ≤ G ^ 2 / (2 * (kM + kY)) + b ^ 2 / 2 :=
  (ConstFamiliesII.ban_better_iff hM hY).symm

def C136_2 (G kM kY b : ℝ) : Prop := C136_2_fix G kM kY b

theorem C136_2_iff (hM : 0 < kM) (hY : 0 < kY) :
    C136_2 G kM kY b ↔ G ^ 2 / (2 * kY) ≤ G ^ 2 / (2 * (kM + kY)) + b ^ 2 / 2 := C136_2_fix_iff hM hY

theorem C136_2_gap (hM : 0 < kM) (hY : 0 < kY) :
    ¬ G ^ 2 / (2 * kY) ≤ G ^ 2 / (2 * (kM + kY)) + b ^ 2 / 2 ↔
      b ^ 2 / 2 < G ^ 2 * kM / (2 * kY * (kM + kY)) := by
  rw [ConstFamiliesII.ban_better_iff hM hY, not_le]

end A136

section A138

variable {Θ : Type*} (S : Finset Θ) (p : Θ → ℝ) (uA uB : Θ → ℝ) (k : ℝ)

def C138_3 : Prop :=
  max (∑ θ ∈ S, p θ * uA θ) (∑ θ ∈ S, p θ * uB θ) ≤ (∑ θ ∈ S, p θ * max (uA θ) (uB θ)) - k

theorem C138_3_iff :
    C138_3 S p uA uB k ↔
      k ≤ (∑ θ ∈ S, p θ * max (uA θ) (uB θ)) - max (∑ θ ∈ S, p θ * uA θ) (∑ θ ∈ S, p θ * uB θ) :=
  ConstFamiliesII.contingent_iff S p uA uB k

end A138

section A140

variable {n : ℕ}

def C140_3 (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  ModelCertify.WeakEvery a b ∧ ∃ m φ, Chooser φ ∧ b m φ < a m φ

theorem C140_3_iff (hn : 0 < n) (a b : Fin n → (ℝ → ℝ) → ℝ) :
    C140_3 a b ↔ ∀ π, ModelCertify.IsPrior π → (∀ m, 0 < π m) → ModelPriors.SuperiorAt π a b := by
  rw [← ModelPriors.certified_iff_fullSupport hn a b, ModelCertify.certified_iff]
  rfl

variable {Θ X : Type*} [Fintype Θ] [Fintype X] [DecidableEq X]

def C140_6 (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) : Prop :=
  k * ∑ x ∈ T, ∑ θ, pq θ x < ∑ x ∈ T, ∑ θ, pq θ x * (uB θ - uA θ)

theorem C140_6_iff (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) :
    C140_6 pq uA uB k T ↔ PremisesDerived.vFixed pq uA < PremisesDerived.vReview pq uA uB k T := by
  rw [PremisesDerived.review_eq]
  have e : ∑ x ∈ T, PremisesDerived.gain pq uA uB k x =
      ∑ x ∈ T, ∑ θ, pq θ x * (uB θ - uA θ) - k * ∑ x ∈ T, ∑ θ, pq θ x := by
    unfold PremisesDerived.gain
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [e]
  unfold C140_6
  constructor <;> intro h <;> linarith

end A140

end Const
end Clauses
end Lex
