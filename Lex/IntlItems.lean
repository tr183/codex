import Lex.Evidence
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace IntlItems

section Rents

open Contract

variable {W : World} {C : Contract W}

theorem X43_2 {lT lN : C.Law} {m lam R c : ℝ} (hRS : Regressive C lN lT m)
    (hloss : ∃ s b, C.welfare lN s b < C.welfare lT s b) (κ : ℕ → ℝ) (hκ : ∀ T, 0 ≤ κ T)
    (hACC : ∀ T, netGain C lN lT T = κ T * (c - (lam - 1) * R)) (hlam : c ≤ (lam - 1) * R) :
    C.Superior lT lN ∧ (lT ∈ C.feasible → ¬ C.Justified lN) := by
  have hnet : ∀ᶠ T in atTop, netGain C lN lT T ≤ 0 :=
    Eventually.of_forall fun T => by
      rw [hACC T]; exact mul_nonpos_of_nonneg_of_nonpos (hκ T) (by linarith)
  exact ⟨(superior_iff_of_regressive hRS hloss).2 hnet,
    fun hT => not_justified_of_regressive hT hRS hloss hnet⟩

theorem X43_2_converse {lT lN : C.Law} {m lam R c : ℝ} (hRS : Regressive C lN lT m)
    (hloss : ∃ s b, C.welfare lN s b < C.welfare lT s b) (κ : ℕ → ℝ) (hκ : ∀ᶠ T in atTop, 0 < κ T)
    (hACC : ∀ T, netGain C lN lT T = κ T * (c - (lam - 1) * R)) (hS : C.Superior lT lN) :
    c ≤ (lam - 1) * R := by
  have h := (superior_iff_of_regressive hRS hloss).1 hS
  obtain ⟨T, hT1, hT2⟩ := (h.and hκ).exists
  rw [hACC T] at hT1
  by_contra hc
  have : 0 < κ T * (c - (lam - 1) * R) := mul_pos hT2 (by linarith)
  linarith

theorem X43_2_band {lam R c : ℝ} (hlam : 103 / 100 ≤ lam) (hR : 0 ≤ R) (hc : c ≤ 3 * R / 100) :
    c ≤ (lam - 1) * R := by
  nlinarith

end Rents

section Exchange

open Contract

variable {W : World} {C : Contract W}

theorem X47_2 {l0 lE : C.Law} {lam V K : ℝ} (share : C.State → W.Being → ℝ) (hsh : ∀ s b, 0 ≤ share s b)
    (hpos : ∃ s b, 0 < share s b)
    (hMR : ∀ s b, C.welfare lE s b - C.welfare l0 s b = share s b * (lam * V - K)) (hK : K < lam * V) :
    C.Superior lE l0 ∧ (lE ∈ C.feasible → ¬ C.Justified l0) := by
  have hle : ∀ s b, C.welfare l0 s b ≤ C.welfare lE s b := fun s b => by
    have := mul_nonneg (hsh s b) (sub_nonneg.2 hK.le)
    linarith [hMR s b]
  have hlt : ∃ s b, C.welfare l0 s b < C.welfare lE s b := by
    obtain ⟨s, b, hb⟩ := hpos
    exact ⟨s, b, by have := mul_pos hb (sub_pos.2 hK); linarith [hMR s b]⟩
  exact ⟨superior_of_paretoBetter ⟨hle, hlt⟩, fun hE => not_justified_of_better hE hle hlt⟩

end Exchange

section Assurance

noncomputable def post (p LB LG : ℝ) : ℝ := p * LB / (p * LB + (1 - p) * LG)

theorem cheap_assurance_post {p L : ℝ} (hL : 0 < L) : post p L L = p := by
  unfold post
  have : p * L + (1 - p) * L = L := by ring
  rw [this, mul_div_assoc, div_self hL.ne', mul_one]

theorem cheap_assurance_reportPost {p a : ℝ} (ha : 0 < a) : Evidence.reportPost p (1 - p) a (1 - a) = p := by
  unfold Evidence.reportPost
  have h := cheap_assurance_post (p := p) ha
  unfold post at h
  rw [show (1 : ℝ) - (1 - a) = a by ring]
  rw [show p * a + (1 - p) * a = a by ring] at h
  rw [show p * a + (1 - p) * a = a by ring]
  exact h

theorem verified_record_lowers {p d : ℝ} {n : ℕ} (hp0 : 0 < p) (hp1 : p < 1) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hn : 1 ≤ n) : post p ((1 - d) ^ n) 1 < p := by
  unfold post
  have hx0 : 0 ≤ (1 - d) ^ n := pow_nonneg (by linarith) n
  have hx1 : (1 - d) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hden : 0 < p * (1 - d) ^ n + (1 - p) * 1 := by nlinarith
  rw [div_lt_iff₀ hden]
  nlinarith [mul_pos hp0 (sub_pos.2 hp1), mul_pos (mul_pos hp0 (sub_pos.2 hp1)) (sub_pos.2 hx1)]

theorem unverified_record_post (p : ℝ) (n : ℕ) : post p ((1 - 0) ^ n) 1 = p := by
  rw [sub_zero, one_pow]
  exact cheap_assurance_post one_pos

theorem missing_element_no_detection {dA dP dD dR : ℝ} (h : dA = 0 ∨ dP = 0 ∨ dD = 0 ∨ dR = 0) :
    dA * dP * dD * dR = 0 := by
  rcases h with h | h | h | h <;> simp [h]

open VeilRanked ChoicesSettled

theorem I49_4 {w p c H dA dP dD dR : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hH : 0 < H)
    (hA : 0 ≤ dA) (hA1 : dA ≤ 1) (hP : 0 ≤ dP) (hP1 : dP ≤ 1) (hD : 0 ≤ dD) (hD1 : dD ≤ 1)
    (hR : 0 ≤ dR) (hR1 : dR ≤ 1) :
    ((∀ φ : ℝ → ℝ, Chooser φ → valFines φ w (p * (1 - dA * dP * dD * dR)) H ≤ valConf φ w c) ↔
        c / H ≤ p * (1 - dA * dP * dD * dR)) ∧
    ((dA = 0 ∨ dP = 0 ∨ dD = 0 ∨ dR = 0) →
      ((∀ φ : ℝ → ℝ, Chooser φ → valFines φ w (p * (1 - dA * dP * dD * dR)) H ≤ valConf φ w c) ↔
        c / H ≤ p)) := by
  have hd0 : 0 ≤ dA * dP * dD * dR := by positivity
  have hd1 : dA * dP * dD * dR ≤ 1 := by
    have h1 : dA * dP ≤ 1 := by nlinarith
    have h2 : dA * dP * dD ≤ 1 := by nlinarith [mul_nonneg hA hP]
    nlinarith [mul_nonneg (mul_nonneg hA hP) hD]
  have hq0 : 0 ≤ p * (1 - dA * dP * dD * dR) := mul_nonneg hp0 (by linarith)
  have hq1 : p * (1 - dA * dP * dD * dR) ≤ 1 := by nlinarith
  refine ⟨threshold_iff hq0 hq1 hH, fun hm => ?_⟩
  rw [threshold_iff hq0 hq1 hH, missing_element_no_detection hm, sub_zero, mul_one]

end Assurance

end IntlItems
end Lex
