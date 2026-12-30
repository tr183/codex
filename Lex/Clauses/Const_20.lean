import Lex.Defence
import Lex.Elections
import Lex.CoreExtSilence
import Lex.FederalCourts
import Lex.LambdaRatios
import Lex.Polities

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Lex
namespace Clauses
namespace Const

section A104

variable {p θ aR H D : ℝ}

def C104_1_fix (p θ aR H D : ℝ) : Prop := D < p * (1 - p) * θ * (H - aR)

theorem C104_1_fix_iff : C104_1_fix p θ aR H D ↔ Defence.expost p θ aR H < Defence.prior p aR H D :=
  Defence.prior_beats_expost_iff.symm

def C104_1 (p θ aR H D : ℝ) : Prop := C104_1_fix p θ aR H D

theorem C104_1_iff : C104_1 p θ aR H D ↔ Defence.expost p θ aR H < Defence.prior p aR H D := C104_1_fix_iff

theorem C104_1_gap :
    ¬ Defence.expost p θ aR H < Defence.prior p aR H D ↔ p * (1 - p) * θ * (H - aR) ≤ D := by
  rw [Defence.prior_beats_expost_iff, not_lt]

end A104

section A112

variable {K : Type*}

def C112_1 (Q : Elections.Council K) : Prop := ∃ c, 0 < c ∧ ∀ k, Q.beta k = c / Elections.psi (Q.m k)

theorem C112_1_iff [Nonempty K] (Q : Elections.Council K) : C112_1 Q ↔ ∀ k k', Q.power k = Q.power k' :=
  Q.equal_power_iff.symm

end A112

section A115

variable {ρ m : ℝ}

def C115_3b_fix (ρ m : ℝ) : Prop := ρ * m < 1 - ρ

theorem C115_3b_fix_iff :
    C115_3b_fix ρ m ↔ CoreExtSilence.expressRate ρ m < CoreExtSilence.silenceRate ρ :=
  (CoreExtSilence.express_lower_iff ρ m).symm

def C115_3b (ρ m : ℝ) : Prop := ρ < 1 / (1 + m)

theorem C115_3b_iff (hm : 0 ≤ m) : C115_3b ρ m ↔ CoreExtSilence.expressRate ρ m < CoreExtSilence.silenceRate ρ :=
  (CoreExtSilence.breakpoint hm).symm.trans C115_3b_fix_iff

theorem C115_3b_gap :
    ¬ CoreExtSilence.expressRate ρ m < CoreExtSilence.silenceRate ρ ↔ 1 - ρ ≤ ρ * m := by
  rw [CoreExtSilence.express_lower_iff, not_lt]

end A115

section A116

open FederalCourts (pay)

variable {Δ γ σ : ℝ}

def C116_1_before (_Δ _γ σ : ℝ) : Prop := 0 < σ

def C116_1 (Δ γ σ : ℝ) : Prop := Δ < γ ∧ γ < Δ + σ

theorem C116_1_iff : C116_1 Δ γ σ ↔
    (∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ∧ pay Δ γ σ false false < pay Δ γ σ true true := by
  rw [FederalCourts.low_dominant_iff, FederalCourts.floor_beats_race_iff]
  unfold C116_1
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

theorem C116_1_before_gap : (C116_1_before Δ γ σ ∧
    ¬ ((∀ y, pay Δ γ σ true y < pay Δ γ σ false y) ∧ pay Δ γ σ false false < pay Δ γ σ true true)) ↔
      0 < σ ∧ (γ ≤ Δ ∨ Δ + σ ≤ γ) := by
  rw [← C116_1_iff]
  unfold C116_1_before C116_1
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hn hc
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rintro ⟨h1, h2⟩
    rcases hc with hc | hc <;> linarith

theorem C116_1_before_of (h : C116_1 Δ γ σ) : C116_1_before Δ γ σ := by
  unfold C116_1 at h; unfold C116_1_before; linarith [h.1, h.2]

end A116

section A119

variable {lam G A : ℝ}

def C119_2_before (lam G A : ℝ) : Prop := lam * A ≤ G

def C119_2 (lam G A : ℝ) : Prop := lam * A < G

theorem C119_2_iff (hA : 0 < A) : C119_2 lam G A ↔ lam < G / A :=
  LambdaRatios.passes_iff_lt_ratio (lam := lam) (g := G) hA

theorem C119_2_before_gap (hA : 0 < A) : (C119_2_before lam G A ∧ ¬ lam < G / A) ↔ G = lam * A := by
  rw [← C119_2_iff hA]
  unfold C119_2_before C119_2
  constructor
  · rintro ⟨h1, h2⟩; rw [not_lt] at h2; linarith
  · intro h; exact ⟨by linarith, by rw [not_lt]; linarith⟩

end A119

section A123

variable {lam G L K τ N f : ℝ}

def C123_2_before (_lam G L : ℝ) : Prop := L < G

def C123_2 (lam G L : ℝ) : Prop := lam * L < G

theorem C123_2_iff (hL : 0 < L) : C123_2 lam G L ↔ lam < G / L :=
  LambdaRatios.passes_iff_lt_ratio (lam := lam) (g := G) hL

theorem C123_2_before_gap (hL : 0 < L) : (C123_2_before lam G L ∧ ¬ lam < G / L) ↔ L < G ∧ G ≤ lam * L := by
  rw [← C123_2_iff hL]
  unfold C123_2_before C123_2
  rw [not_lt]

def C123_2r (_lam G L : ℝ) : Prop := G < L

def C123_2r_fix (lam G L : ℝ) : Prop := lam * G < L

theorem C123_2r_fix_iff (hG : 0 < G) : C123_2r_fix lam G L ↔ lam < L / G :=
  LambdaRatios.passes_iff_lt_ratio (lam := lam) (g := L) hG

theorem C123_2r_gap (hG : 0 < G) : (C123_2r lam G L ∧ ¬ lam < L / G) ↔ G < L ∧ L ≤ lam * G := by
  rw [← C123_2r_fix_iff hG]
  unfold C123_2r C123_2r_fix
  rw [not_lt]

def C123_3 (K τ N f : ℝ) : Prop := (1 - f) * N * τ < K

theorem C123_3_iff (hτ : 0 < τ) (hN : 0 < N) : C123_3 K τ N f ↔ 1 - K / (τ * N) < f :=
  Polities.independence_iff hτ hN

end A123

end Const
end Clauses
end Lex
