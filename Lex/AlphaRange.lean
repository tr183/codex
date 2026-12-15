import Lex.Basic

namespace Lex
namespace AlphaRange

theorem scale_le_chance {φ : ℝ → ℝ} (hφ : Chooser φ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (e : ℝ) :
    φ 0 - φ (-(r * e)) ≤ r * (φ 0 - φ (-e)) := by
  have := hφ.2.2 (Set.mem_univ (-e)) (Set.mem_univ (0 : ℝ)) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at this
  have e1 : r * -e = -(r * e) := by ring
  rw [e1] at this
  nlinarith

theorem scale_eq_chance_id (r e : ℝ) : (id (0 : ℝ) - id (-(r * e))) = r * (id (0 : ℝ) - id (-e)) := by
  simp only [id]; ring

theorem chance_scale_differ {r e : ℝ} (h0 : 0 < r) (h1 : r < 1) (he : 0 < e) :
    let φ : ℝ → ℝ := fun x => min x (-(r * e))
    Chooser φ ∧ φ 0 - φ (-(r * e)) = 0 ∧ r * (φ 0 - φ (-e)) = r * ((1 - r) * e) ∧ 0 < r * ((1 - r) * e) := by
  intro φ
  have hre : 0 < r * e := mul_pos h0 he
  refine ⟨chooser_min _, ?_, ?_, by have : 0 < 1 - r := by linarith
                                    positivity⟩
  · simp only [φ, min_eq_right (by linarith : -(r * e) ≤ (0 : ℝ)), min_self, sub_self]
  · have h2 : -e ≤ -(r * e) := by nlinarith
    simp only [φ, min_eq_right (by linarith : -(r * e) ≤ (0 : ℝ)), min_eq_left h2]
    ring

def weight (p σ r : ℝ) : ℝ := p * σ * r

theorem weight_eq (p σ r e : ℝ) : (p * σ) * (r * e) = weight p σ r * e := by unfold weight; ring

theorem no_free_alpha (p r : ℝ) : weight p 1 r = p * r := by unfold weight; ring

theorem double_count {p r : ℝ} (hp : 0 < p) (h0 : 0 < r) (h1 : r < 1) :
    weight p r r = p * r ^ 2 ∧ weight p r r < p * r := by
  unfold weight
  refine ⟨by ring, ?_⟩
  have : r * r < r := by nlinarith
  nlinarith

theorem sigma_of_alpha {p r α : ℝ} (hpr : 0 < p * r) : weight p (α / (p * r)) r = α := by
  unfold weight
  rw [show p * (α / (p * r)) * r = α * (p * r) / (p * r) by ring, mul_div_assoc, div_self hpr.ne', mul_one]

def netRelief (Nh p σ r Na e L : ℝ) : ℝ := weight p σ r * Na * e - Nh * L

theorem ban_iff_sigma {Nh p σ r Na e L : ℝ} (hpos : 0 < p * r * Na * e) :
    0 < netRelief Nh p σ r Na e L ↔ Nh * L / (p * r * Na * e) < σ := by
  unfold netRelief weight
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

theorem ban_of_sigma_one {Nh p r Na e L : ℝ} :
    0 < netRelief Nh p 1 r Na e L ↔ Nh * L < p * r * Na * e := by
  unfold netRelief weight
  constructor <;> intro h <;> linarith

theorem perm_of_nonpos {Nh p σ r Na e L : ℝ} (hw : 0 ≤ weight p σ r) (hN : 0 ≤ Na) (he : e ≤ 0) (hL : 0 ≤ Nh * L) :
    netRelief Nh p σ r Na e L ≤ 0 := by
  unfold netRelief
  have : weight p σ r * Na * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hN) he
  linarith

theorem perm_of_sigma_one {Nh p σ r Na e L : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hN : 0 ≤ Na) (he : 0 ≤ e)
    (hσ : σ ≤ 1) (h : netRelief Nh p 1 r Na e L ≤ 0) : netRelief Nh p σ r Na e L ≤ 0 := by
  unfold netRelief weight at *
  have : p * σ * r * Na * e ≤ p * 1 * r * Na * e := by
    have hk : 0 ≤ p * r * Na * e := by positivity
    nlinarith
  linarith

end AlphaRange
end Lex
