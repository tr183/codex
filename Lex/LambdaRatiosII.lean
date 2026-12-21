import Lex.LambdaRatios

namespace Lex.LambdaRatios

section Wedge

theorem wedge_split (A t : ℝ) : A ^ 2 / 2 - (A - t) ^ 2 / 2 = (t * (A - t)) + t ^ 2 / 2 := by ring

theorem wedge_ratio {A t : ℝ} (ht : 0 < t) (hA : t < A) :
    (A ^ 2 / 2 - (A - t) ^ 2 / 2) / (t * (A - t)) = 1 + t / (2 * (A - t)) := by
  have h1 : A - t ≠ 0 := by linarith
  have h2 : t ≠ 0 := ht.ne'
  field_simp
  ring

theorem wedge_fails_iff {A t : ℝ} (ht : 0 < t) (hA : t < A) :
    (∀ lam, Admitted lam → ¬ Passes lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t))) ↔ t ≤ 3 * A / 53 := by
  have hL : 0 < t * (A - t) := mul_pos ht (by linarith)
  rw [fails_iff hL, div_le_iff₀ hL]
  constructor <;> intro h <;> nlinarith

theorem wedge_holds_iff {A t : ℝ} (ht : 0 < t) (hA : t < A) :
    (∀ lam, Admitted lam → Passes lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t))) ↔ 6 * A / 7 < t := by
  have hL : 0 < t * (A - t) := mul_pos ht (by linarith)
  rw [holds_iff hL, lt_div_iff₀ hL]
  constructor <;> intro h <;> nlinarith

theorem useTax_split (a t : ℝ) :
    ((a - t) * (a - t) - (a - t) ^ 2 / 2) + t * (a - t) = a * (a - t) - (a - t) ^ 2 / 2 := by ring

theorem effortTax_split (x t : ℝ) : x * (1 - t) ^ 2 / 2 + t * (1 - t) * x = x * (1 - t ^ 2) / 2 := by ring

theorem effortTax_fails_iff {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∀ lam, Admitted lam → ¬ Passes lam (1 ^ 2 / 2 - (1 - t) ^ 2 / 2) (t * (1 - t))) ↔ t ≤ 3 / 53 := by
  rw [wedge_fails_iff ht ht1]; norm_num

theorem excise_split (β h tp : ℝ) :
    (β - h) ^ 2 / 2 - (β - tp) ^ 2 / 2 = (tp - h) * (β - tp) + (tp - h) ^ 2 / 2 ∧
    (tp * (β - tp) - h * (β - h)) + (h * (β - h) - h * (β - tp)) = (tp - h) * (β - tp) ∧
    (β - h) ^ 2 / 2 - (β - tp) ^ 2 / 2 = ((β - h) ^ 2 / 2 - ((β - h) - (tp - h)) ^ 2 / 2) ∧
    (tp - h) * (β - tp) = (tp - h) * ((β - h) - (tp - h)) := by
  refine ⟨by ring, by ring, by ring, by ring⟩

end Wedge

section Duty

noncomputable def tariffSurplus (α pw t : ℝ) : ℝ :=
  (α - (pw + t)) ^ 2 / 2 + (pw + t) ^ 2 / 2 + t * ((α - (pw + t)) - (pw + t))

theorem duty_split (α pw t : ℝ) :
    (α - pw) ^ 2 / 2 - (α - (pw + t)) ^ 2 / 2 = t * (α - pw) - t ^ 2 / 2 ∧
    ((pw + t) ^ 2 / 2 - pw ^ 2 / 2) + t * ((α - (pw + t)) - (pw + t)) = t * (α - pw) - 3 * t ^ 2 / 2 ∧
    tariffSurplus α pw 0 - tariffSurplus α pw t = t ^ 2 := by
  unfold tariffSurplus; refine ⟨by ring, by ring, by ring⟩

theorem duty_ratio {A t : ℝ} (ht : 0 < t) (hA : 3 * t < 2 * A) :
    (t * A - t ^ 2 / 2) / (t * A - 3 * t ^ 2 / 2) = (2 * A - t) / (2 * A - 3 * t) := by
  have h1 : t * A - 3 * t ^ 2 / 2 ≠ 0 := by nlinarith
  have h2 : 2 * A - 3 * t ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2]; ring

theorem duty_fails_iff {A t : ℝ} (ht : 0 < t) (hA : 3 * t < 2 * A) :
    (∀ lam, Admitted lam → ¬ Passes lam (t * A - t ^ 2 / 2) (t * A - 3 * t ^ 2 / 2)) ↔ t ≤ 6 * A / 209 := by
  have hL : 0 < t * A - 3 * t ^ 2 / 2 := by nlinarith
  rw [fails_iff hL, div_le_iff₀ hL]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem duty_lt_three {α pw t : ℝ} (ht : 0 < t) (hpw : 0 ≤ pw) (himp : 0 < α - 2 * pw - 2 * t) :
    (t * (α - pw) - t ^ 2 / 2) / (t * (α - pw) - 3 * t ^ 2 / 2) < 3 := by
  have hL : 0 < t * (α - pw) - 3 * t ^ 2 / 2 := by nlinarith
  rw [div_lt_iff₀ hL]; nlinarith

theorem duty_not_holds {α pw t : ℝ} (ht : 0 < t) (hpw : 0 ≤ pw) (himp : 0 < α - 2 * pw - 2 * t) :
    ¬ ∀ lam, Admitted lam →
      Passes lam (t * (α - pw) - t ^ 2 / 2) (t * (α - pw) - 3 * t ^ 2 / 2) := by
  have hL : 0 < t * (α - pw) - 3 * t ^ 2 / 2 := by nlinarith
  rw [holds_iff hL]
  have := duty_lt_three ht hpw himp
  linarith

end Duty

section MinWage

theorem minwage_split {a b c p Ls d : ℝ} (hs : p - c * Ls = a + b * Ls) :
    (p - c * (Ls - d)) - (a + b * Ls) = c * d ∧
    ((p - a) * Ls - (b + c) * Ls ^ 2 / 2) - ((p - a) * (Ls - d) - (b + c) * (Ls - d) ^ 2 / 2) =
      (b + c) * d ^ 2 / 2 := by
  have hp : p = a + (b + c) * Ls := by linarith
  subst hp
  constructor <;> ring

theorem minwage_ratio {b c d Ld : ℝ} (hc : 0 < c) (hd : 0 < d) (hLd : 0 < Ld) {lam : ℝ} :
    Passes lam ((b + c) * d ^ 2 / 2 + c * d * Ld) (c * d * Ld) ↔ lam < 1 + (b + c) * d / (2 * c * Ld) := by
  rw [passes_total_iff (by positivity)]
  have e : (b + c) * d ^ 2 / 2 / (c * d * Ld) = (b + c) * d / (2 * c * Ld) := by
    field_simp
  rw [e]

theorem minwage_small_fails {b c d Ld lam : ℝ} (hlam : 1 ≤ lam) (hd : 0 ≤ d)
    (hsmall : (b + c) * d / 2 ≤ (lam - 1) * (c * Ld)) :
    ¬ Passes lam ((b + c) * d ^ 2 / 2 + c * d * Ld) (c * d * Ld) :=
  small_distortion_fails (Q := (b + c) / 2) (K := c * Ld) hlam hd (le_of_eq (by ring)) (le_of_eq (by ring))
    (by linarith)

end MinWage

section Pairs

theorem deviation_fails_iff {d κ : ℝ} (hκ : κ < d) :
    (∀ lam, Admitted lam → ¬ Passes lam d (d - κ)) ↔ κ ≤ 3 * d / 103 := by
  have hL : 0 < d - κ := by linarith
  rw [fails_iff hL, div_le_iff₀ hL]
  constructor <;> intro h <;> linarith

theorem deviation_holds_iff {d κ : ℝ} (hκ : κ < d) :
    (∀ lam, Admitted lam → Passes lam d (d - κ)) ↔ 3 * d / 4 < κ := by
  have hL : 0 < d - κ := by linarith
  rw [holds_iff hL, lt_div_iff₀ hL]
  constructor <;> intro h <;> linarith

theorem structuring_fails_iff {T k : ℝ} (hk : k < T) :
    (∀ lam, Admitted lam → ¬ Passes lam T (T - k)) ↔ k ≤ 3 * T / 103 :=
  deviation_fails_iff hk

theorem forcedShare_passes_iff {F d lam : ℝ} (hF : 0 < F) : Passes lam (d + F) F ↔ lam < 1 + d / F :=
  passes_total_iff hF

end Pairs

end Lex.LambdaRatios
