import Lex.Interpretation

namespace Lex.CoreExtSilence

def expressRate (ρ m : ℝ) : ℝ := ρ * m

def silenceRate (ρ : ℝ) : ℝ := 1 - ρ

theorem expressRate_mono {ρ m m' : ℝ} (hρ : 0 ≤ ρ) (h : m' ≤ m) : expressRate ρ m' ≤ expressRate ρ m :=
  mul_le_mul_of_nonneg_left h hρ

theorem express_lower_iff (ρ m : ℝ) : expressRate ρ m < silenceRate ρ ↔ ρ * m < 1 - ρ := Iff.rfl

theorem express_lower_iff_posterior {ρ m : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) :
    expressRate ρ m < silenceRate ρ ↔ ρ * m / (ρ * m + (1 - ρ)) < 1 / 2 :=
  (Interpretation.silence_posterior_lt_half hρ0 hρ1 hm).symm

theorem breakpoint {ρ m : ℝ} (hm : 0 ≤ m) : ρ * m < 1 - ρ ↔ ρ < 1 / (1 + m) := by
  have := Chooser.lt_ratio_iff (A := 1) (B := m) (q := ρ) (by linarith)
  rwa [mul_one] at this

theorem express_lower_of_lt_half {ρ m : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hm1 : m ≤ 1) :
    expressRate ρ m < silenceRate ρ := by
  unfold expressRate silenceRate
  nlinarith [mul_le_mul_of_nonneg_left hm1 hρ0]

theorem express_loss_lower_iff (ρ m La Lb : ℝ) :
    expressRate ρ m * La < silenceRate ρ * Lb ↔ ρ * m * La < (1 - ρ) * Lb := Iff.rfl

variable {W : World} {C : Contract W}

theorem express_superior {lS lE : C.Law} (R : Courts.Reform C lS lE) (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {ρ m : ℝ} (hlow : ρ * m ≤ 1 - ρ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = silenceRate ρ * case b ∧
      Courts.mass C R.wrong' b = expressRate ρ m * case b)
    (hlt : R.burden < (silenceRate ρ - expressRate ρ m) * R.stake case) : C.Superior lE lS :=
  Interpretation.canon_superior R hp hc rfl (by unfold silenceRate expressRate; linarith) h hlt

theorem express_not_superior {lS lE : C.Law} (R : Courts.Reform C lS lE) {case : W.Being → ℝ} {ρ m : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = silenceRate ρ * case b ∧
      Courts.mass C R.wrong' b = expressRate ρ m * case b)
    (hhigh : 1 - ρ < ρ * m) (hs : 0 < R.stake case) : ¬ C.Superior lE lS :=
  Interpretation.canon_not_superior R h hhigh hs

end Lex.CoreExtSilence
