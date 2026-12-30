import Lex.LambdaRatios
import Lex.OneGainsOneLoses
import Lex.Succession
import Lex.TermsEmergencies

namespace Lex.GoodsCases

open Finset Contract OneGainsOneLoses

theorem charge_raised {N : ℕ} {s g F x : ℝ} (hN : 0 < N) (hg1 : x - F < g) (hg0 : g < 0) :
    let v := fun (φ : ℝ → ℝ) (c : ℝ) => N * φ (s + LambdaRatios.exitOthers g F c / N) + 1 * φ (s + LambdaRatios.exitLeaver g F c)
    (∀ φ, Chooser φ → v φ x ≤ v φ F) ∧ ∃ φ, Chooser φ ∧ v φ x < v φ F := by
  intro v
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : x ≤ g + F := by linarith
  have hF : ¬ F ≤ g + F := by linarith
  have e1 : ∀ φ, v φ F = N * φ (s - (F - x) / N + (F - x) / N) + 1 * φ s := fun φ => by
    simp only [v, LambdaRatios.exitOthers, LambdaRatios.exitLeaver, ite_eq_right hF, zero_div, add_zero, sub_add_cancel]
  have e2 : ∀ φ, v φ x = N * φ (s - (F - x) / N) + 1 * φ (s + (g + F - x)) := fun φ => by
    simp only [v, LambdaRatios.exitOthers, LambdaRatios.exitLeaver, ite_eq_left hx]
    rw [show s + (x - F) / N = s - (F - x) / N by ring]
  simp only [e1, e2]
  have hq : 0 < (F - x) / N := div_pos (by linarith) hN0
  have hmul : N * ((F - x) / N) = F - x := mul_div_cancel₀ _ hN0.ne'
  refine (trade_sup_iff hN0.le one_pos hq.le (by linarith)).2 ⟨⟨by linarith, ?_⟩, fun h => ?_⟩
  · rcases min_cases ((F - x) / N) (s + (g + F - x) - (s - (F - x) / N)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e, hmul]; linarith
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [e]; nlinarith
  · linarith [h.1]

theorem leaver_below : (¬ ∀ φ, Chooser φ → φ (-1) + φ (-2 + 19 / 20) ≤ φ 0 + φ (-2)) ∧ ¬ ∀ φ, Chooser φ → φ 0 + φ (-2) ≤ φ (-1) + φ (-2 + 19 / 20) := by
  constructor
  · intro h
    have := h _ (chooser_min (-2 + 19 / 20))
    norm_num at this
  · intro h
    have := h id chooser_id
    norm_num at this

theorem users_gain {V p d x : ℝ} (hV : p + d ≤ V) (hx : 0 ≤ x) : (1 - x) * V ≤ V - x * (p + d) := by nlinarith

theorem repayment_iff {e r y : ℝ} : e ≤ e + r - y ↔ y ≤ r := by constructor <;> intro h <;> linarith

noncomputable def good (t : ℝ) : ℝ := 6 * t - t ^ 2 / 2

noncomputable def bad (t : ℝ) : ℝ := -(2 * t + t ^ 2 / 2)

theorem period_best {t : ℝ} (ht : t ≠ 2) : 1 / 2 * good t + 1 / 2 * bad t < 1 / 2 * good 2 + 1 / 2 * bad 2 := by
  have : 0 < (t - 2) ^ 2 := by have := sub_ne_zero.2 ht; positivity
  unfold good bad; nlinarith

theorem periods_two_and_one : good 2 = 10 ∧ bad 2 = -6 ∧ good 1 = 11 / 2 ∧ bad 1 = -(5 / 2) ∧
    (¬ ∀ φ, Chooser φ → 1 / 2 * φ (good 1) + 1 / 2 * φ (bad 1) ≤ 1 / 2 * φ (good 2) + 1 / 2 * φ (bad 2)) ∧
    ¬ ∀ φ, Chooser φ → 1 / 2 * φ (good 2) + 1 / 2 * φ (bad 2) ≤ 1 / 2 * φ (good 1) + 1 / 2 * φ (bad 1) := by
  have g2 : good 2 = 10 := by norm_num [good]
  have b2 : bad 2 = -6 := by norm_num [bad]
  have g1 : good 1 = 11 / 2 := by norm_num [good]
  have b1 : bad 1 = -(5 / 2) := by norm_num [bad]
  refine ⟨g2, b2, g1, b1, fun h => ?_, fun h => ?_⟩
  · have := h _ (chooser_min 0)
    rw [g1, g2, b1, b2] at this
    norm_num at this
  · have := h id chooser_id
    rw [g1, g2, b1, b2] at this
    norm_num at this

theorem priced_shield {p ρ S O L : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 < L)
    (hO : (1 - ρ) * ((1 + Succession.pricedRate 0 p ρ) * L) ≤ O) :
    let D := (1 + Succession.pricedRate 0 p ρ) * L
    (∀ φ, Chooser φ → p * φ (S - L) + (1 - p) * φ (S + O - L) ≤ p * φ (S - ρ * D) + (1 - p) * φ (S + O - D)) ∧
      ∃ φ, Chooser φ ∧ p * φ (S - L) + (1 - p) * φ (S + O - L) < p * φ (S - ρ * D) + (1 - p) * φ (S + O - D) := by
  intro D
  have hd : 0 < (1 - p) + p * ρ := by nlinarith
  have hD : D * ((1 - p) + p * ρ) = L := by
    have := Succession.priced_return (r := 0) hd
    simp only [D]
    linear_combination L * this
  have hD0 : 0 < D := pos_of_mul_pos_left (by rw [hD]; exact hL) hd.le
  have h1 : ρ * D < L := by
    rw [← hD]
    nlinarith [mul_pos hD0 (mul_pos (sub_pos.2 hp1) (sub_pos.2 hρ1))]
  have h2 : L ≤ D := by
    rw [← hD]
    nlinarith [mul_pos hD0 (mul_pos hp0 (sub_pos.2 hρ1))]
  have h3 : S - ρ * D ≤ S + O - D := by
    change (1 - ρ) * D ≤ O at hO
    linarith
  refine ⟨fun φ hφ => TermsEmergencies.two_state hφ hp0.le (sub_pos.2 hp1).le (by linarith) h3 ?_, _, chooser_min (S - ρ * D), ?_⟩
  · have e : p * (S - ρ * D) + (1 - p) * (S + O - D) = p * (S - L) + (1 - p) * (S + O - L) := by linear_combination (-1 : ℝ) * hD
    exact e.ge
  · rw [min_self, min_eq_left (by linarith : S - L ≤ S - ρ * D), min_eq_right h3, min_eq_right (by linarith : S - ρ * D ≤ S + O - L)]
    nlinarith

noncomputable def ban (s c O : ℝ) : Fin 4 → ℝ := ![s + O, c + 100, s, c + 100]

noncomputable def shield (s c O : ℝ) : Fin 4 → ℝ := ![s + O - 25, c + 125, s + 100, c]

noncomputable def wt : Fin 4 → ℝ := ![4 / 5, 4 / 5, 1 / 5, 1 / 5]

theorem ban_example : FiniteLots.Sup univ wt (ban 110 40 50) (shield 110 40 50) := by
  refine ⟨FiniteLots.weak_iff_caps.2 fun k => ?_, _, chooser_min 140, ?_⟩
  · simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val]
    simp only [min_def]
    split_ifs <;> linarith
  · simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val]
    norm_num

theorem shield_example : FiniteLots.Sup univ wt (shield 20 40 200) (ban 20 40 200) := by
  refine ⟨FiniteLots.weak_iff_caps.2 fun k => ?_, _, chooser_min 40, ?_⟩
  · simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val]
    simp only [min_def]
    split_ifs <;> linarith
  · simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val]
    norm_num

theorem amount_decides : ¬ FiniteLots.Weak univ wt (ban 110 40 200) (shield 110 40 200) ∧ ¬ FiniteLots.Weak univ wt (shield 110 40 200) (ban 110 40 200) ∧
    ¬ FiniteLots.Weak univ wt (shield 20 40 50) (ban 20 40 50) ∧ ¬ FiniteLots.Weak univ wt (ban 20 40 50) (shield 20 40 50) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := FiniteLots.weak_iff_caps.1 h 210
    simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val] at this
    norm_num at this
  · have := FiniteLots.weak_iff_caps.1 h 140
    simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val] at this
    norm_num at this
  · have := FiniteLots.weak_iff_caps.1 h 70
    simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val] at this
    norm_num at this
  · have := FiniteLots.weak_iff_caps.1 h 40
    simp only [Fin.sum_univ_four, wt, ban, shield, Matrix.cons_val] at this
    norm_num at this

end Lex.GoodsCases
