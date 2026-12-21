import Lex.Basic

namespace Lex.JointInsuranceLiability

def Admitted (lam : ℝ) : Prop := 103 / 100 ≤ lam ∧ lam ≤ 4

noncomputable def priv (a L κ f : ℝ) : ℝ := a * f - f ^ 2 / 2 - κ * L * f

noncomputable def social (a L f : ℝ) : ℝ := a * f - f ^ 2 / 2 - L * f

theorem best_response (a L κ f : ℝ) : priv a L κ f ≤ priv a L κ (a - κ * L) := by
  have e : priv a L κ (a - κ * L) - priv a L κ f = (f - (a - κ * L)) ^ 2 / 2 := by unfold priv; ring
  have : 0 ≤ (f - (a - κ * L)) ^ 2 / 2 := by positivity
  linarith

noncomputable def careLoss (L κ : ℝ) : ℝ := (1 - κ) ^ 2 * L ^ 2 / 2

theorem care_loss_eq (a L κ : ℝ) : social a L (a - L) - social a L (a - κ * L) = careLoss L κ := by
  unfold social careLoss; ring

theorem care_loss_zero_iff {L κ : ℝ} (hL : L ≠ 0) : careLoss L κ = 0 ↔ κ = 1 := by
  unfold careLoss
  constructor
  · intro h
    have : (1 - κ) ^ 2 * L ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1; linarith
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hL
  · intro h; rw [h]; ring

theorem care_loss_anti {L κ κ' : ℝ} (_h0 : 0 ≤ κ) (hle : κ ≤ κ') (h1 : κ' ≤ 1) : careLoss L κ' ≤ careLoss L κ := by
  unfold careLoss
  have a : (1 - κ') ^ 2 ≤ (1 - κ) ^ 2 := by nlinarith
  have : (1 - κ') ^ 2 * L ^ 2 ≤ (1 - κ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right a (by positivity)
  linarith

def kappa (ϖ c σ : ℝ) : ℝ := ϖ * ((1 - c) + σ * c)

theorem kappa_eq_rating_iff {ϖ c σ : ℝ} : kappa ϖ c σ = ϖ ↔ ϖ = 0 ∨ c = 0 ∨ σ = 1 := by
  unfold kappa
  have e : ϖ * ((1 - c) + σ * c) - ϖ = -(ϖ * c * (1 - σ)) := by ring
  constructor
  · intro h
    have : ϖ * c * (1 - σ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h) <;> subst h <;> ring

theorem community_no_recourse (ϖ L : ℝ) : kappa ϖ 1 0 = 0 ∧ careLoss L (kappa ϖ 1 0) = L ^ 2 / 2 := by
  unfold kappa careLoss; constructor <;> ring

theorem subrogation_keeps (ϖ c : ℝ) : kappa ϖ c 1 = ϖ := by unfold kappa; ring

theorem v11_full_care_iff {L ϖ c : ℝ} (hL : L ≠ 0) : careLoss L (kappa ϖ c 1) = 0 ↔ ϖ = 1 := by
  rw [subrogation_keeps]; exact care_loss_zero_iff hL

def Passes (lam G Lo : ℝ) : Prop := lam * Lo < G

noncomputable def saving (D b fL fF : ℝ) : ℝ := D / fL - b * D / fF

def injLoss (D b e : ℝ) : ℝ := (1 - b) * D + e

noncomputable def careCost (L κT κF : ℝ) : ℝ := careLoss L κF - careLoss L κT

theorem nofault_passes_iff {lam G Lo : ℝ} (hL : 0 < Lo) : Passes lam G Lo ↔ lam < G / Lo := by
  unfold Passes; rw [lt_div_iff₀ hL]

theorem nofault_better_rated {lam G D b L κT κF : ℝ} (hlam : 0 ≤ lam) (h0 : 0 ≤ κT) (hle : κT ≤ κF) (h1 : κF ≤ 1)
    (h : Passes lam G (injLoss D b 0)) : Passes lam G (injLoss D b (careCost L κT κF)) := by
  unfold Passes injLoss careCost at *
  have := care_loss_anti (L := L) h0 hle h1
  nlinarith

theorem holds_all_iff {G Lo : ℝ} (hL : 0 ≤ Lo) : (∀ lam, Admitted lam → Passes lam G Lo) ↔ 4 * Lo < G := by
  constructor
  · intro h; exact h 4 ⟨by norm_num, le_rfl⟩
  · intro h lam hl; unfold Passes; nlinarith [hl.2]

theorem fails_all_iff {G Lo : ℝ} (hL : 0 ≤ Lo) : (∀ lam, Admitted lam → ¬ Passes lam G Lo) ↔ G ≤ 103 / 100 * Lo := by
  constructor
  · intro h; by_contra hc; exact h (103 / 100) ⟨le_rfl, by norm_num⟩ (by unfold Passes; linarith)
  · intro h lam hl hp; unfold Passes at hp; nlinarith [hl.1]

theorem central_holds_iff {D b E : ℝ} (hD : 0 < D) :
    4 * injLoss D b (E * D) < saving D b (23 / 50) (89 / 100) ↔ 1869 / 2944 + 89 / 64 * E < b := by
  unfold injLoss saving
  have key : 4 * ((1 - b) * D + E * D) - (D / (23 / 50) - b * D / (89 / 100)) =
      D * (42 / 23 + 4 * E - 256 / 89 * b) := by ring
  constructor
  · intro h
    have h2 : D * (42 / 23 + 4 * E - 256 / 89 * b) < 0 := by linarith
    have h3 := neg_of_mul_neg_right h2 hD.le
    linarith
  · intro h
    have h3 : 42 / 23 + 4 * E - 256 / 89 * b < 0 := by linarith
    have h2 := mul_neg_of_pos_of_neg hD h3
    linarith

theorem central_never_holds {D b E : ℝ} (hD : 0 < D) (hb : b ≤ 1) (hE : 1075 / 4094 ≤ E) :
    ¬ 4 * injLoss D b (E * D) < saving D b (23 / 50) (89 / 100) := by
  rw [central_holds_iff hD]; linarith

theorem central_fails_all {D b E : ℝ} (hD : 0 < D) (hb0 : 0 ≤ b) (hb : b ≤ 1) (hE : 2631 / 2369 ≤ E) :
    ∀ lam, Admitted lam → ¬ Passes lam (saving D b (23 / 50) (89 / 100)) (injLoss D b (E * D)) := by
  have hL : 0 ≤ injLoss D b (E * D) := by unfold injLoss; nlinarith
  rw [fails_all_iff hL]
  unfold saving injLoss
  have key : 103 / 100 * ((1 - b) * D + E * D) - (D / (23 / 50) - b * D / (89 / 100)) =
      D * (103 / 100 * (1 - b + E) - 50 / 23 + 100 / 89 * b) := by ring
  have h3 : 0 ≤ 103 / 100 * (1 - b + E) - 50 / 23 + 100 / 89 * b := by linarith
  have := mul_nonneg hD.le h3
  linarith

theorem central_lambda_star {D b E lam : ℝ} (hD : 0 < D) (hpos : 0 < 1 - b + E) :
    Passes lam (saving D b (23 / 50) (89 / 100)) (injLoss D b (E * D)) ↔
      lam < (50 / 23 - 100 / 89 * b) / (1 - b + E) := by
  have hL : 0 < injLoss D b (E * D) := by unfold injLoss; nlinarith
  rw [nofault_passes_iff hL]
  unfold saving injLoss
  have e1 : (D / (23 / 50) - b * D / (89 / 100)) / ((1 - b) * D + E * D) =
      (50 / 23 - 100 / 89 * b) / (1 - b + E) := by
    have : (1 - b) * D + E * D = (1 - b + E) * D := by ring
    rw [this]
    field_simp
  rw [e1]

end Lex.JointInsuranceLiability
