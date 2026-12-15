import Lex.JointCrimeCourts

namespace Lex.EpsMeasure

open Lex.JointCrimeCourts

theorem background_cancels {g p w s : ℝ} : Deterred g (p + w) w s ↔ g ≤ p * s := by
  rw [deterred_iff]; ring_nf

noncomputable def share (p ε No Ni : ℝ) : ℝ := ε * Ni / (ε * Ni + p * No)

theorem one_sub_share {p ε No Ni : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hNo : 0 < No) (hNi : 0 < Ni) :
    1 - share p ε No Ni = p * No / (ε * Ni + p * No) := by
  unfold share
  have : 0 < ε * Ni + p * No := by positivity
  field_simp; ring

theorem ratio_eq {p ε No Ni : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hNo : 0 < No) (hNi : 0 < Ni) :
    ε / p = (share p ε No Ni / (1 - share p ε No Ni)) * (No / Ni) := by
  rw [one_sub_share hp hε hNo hNi]
  unfold share
  have h1 : 0 < ε * Ni + p * No := by positivity
  field_simp

def MIN (No Ni : ℝ) : Prop := No ≤ Ni

theorem ratio_le_of_minority {p ε No Ni : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hNo : 0 < No) (hNi : 0 < Ni)
    (hmin : MIN No Ni) :
    ε / p ≤ share p ε No Ni / (1 - share p ε No Ni) := by
  rw [ratio_eq hp hε hNo hNi]
  have hs : 0 ≤ share p ε No Ni / (1 - share p ε No Ni) := by
    rw [one_sub_share hp hε hNo hNi]; unfold share
    have : 0 < ε * Ni + p * No := by positivity
    apply div_nonneg (div_nonneg (by positivity) this.le) (div_nonneg (by positivity) this.le)
  have hm : No / Ni ≤ 1 := (div_le_one hNi).mpr hmin
  calc share p ε No Ni / (1 - share p ε No Ni) * (No / Ni)
      ≤ share p ε No Ni / (1 - share p ε No Ni) * 1 := mul_le_mul_of_nonneg_left hm hs
    _ = _ := mul_one _

theorem factor_le_of_minority {p ε No Ni : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hNo : 0 < No) (hNi : 0 < Ni)
    (hmin : MIN No Ni) (hf : share p ε No Ni < 1 / 2) :
    ε < p ∧ p / (p - ε) ≤ (1 - share p ε No Ni) / (1 - 2 * share p ε No Ni) := by
  set f := share p ε No Ni with hfdef
  have hf0 : 0 ≤ f := by
    rw [hfdef]; unfold share
    have : 0 < ε * Ni + p * No := by positivity
    exact div_nonneg (by positivity) this.le
  have hr := ratio_le_of_minority hp hε hNo hNi hmin
  rw [← hfdef] at hr
  have h1f : 0 < 1 - f := by linarith
  have h12 : 0 < 1 - 2 * f := by linarith

  have hεle : ε ≤ f / (1 - f) * p := by
    have := (div_le_iff₀ hp).mp hr; linarith
  have hfr : f / (1 - f) < 1 := by rw [div_lt_one h1f]; linarith
  have hεp : ε < p := by nlinarith
  refine ⟨hεp, ?_⟩
  have hpe : 0 < p - ε := by linarith
  rw [div_le_div_iff₀ hpe h12]

  have hk : ε * (1 - f) ≤ f * p := by
    have := mul_le_mul_of_nonneg_right hεle h1f.le
    have e : f / (1 - f) * p * (1 - f) = f * p := by field_simp
    linarith
  nlinarith

theorem printed_deters_iff {g g' p ε : ℝ} (hp : 0 < p) :
    Deterred g' p ε (g / p) ↔ g' ≤ (1 - ε / p) * g := by
  rw [deterred_iff]
  have e : (p - ε) * (g / p) = (1 - ε / p) * g := by field_simp
  rw [e]

end Lex.EpsMeasure
