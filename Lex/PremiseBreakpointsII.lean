import Lex.Criminal
import Lex.Bottlenecks

namespace Lex
namespace PremiseBreakpointsII

section TPlus

noncomputable def expHarm (p a c : ℝ) (k : ℝ) : ℝ := k * (p * (a * (1 / k) + c * (1 / k) ^ 2))

theorem expHarm_eq {p a c k : ℝ} (hk : 0 < k) : expHarm p a c k = p * (a + c / k) := by
  unfold expHarm
  field_simp

theorem spread_lowers_iff {p a c k k' : ℝ} (hp : 0 < p) (hk : 0 < k) (hkk : k < k') :
    expHarm p a c k' < expHarm p a c k ↔ 0 < c := by
  have hk' : 0 < k' := hk.trans hkk
  rw [expHarm_eq hk, expHarm_eq hk']
  have hinv : 1 / k' < 1 / k := one_div_lt_one_div_of_lt hk hkk
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : c / k ≤ c / k' := by
      rw [div_eq_mul_one_div c k, div_eq_mul_one_div c k']
      exact mul_le_mul_of_nonpos_left hinv.le hc
    nlinarith
  · intro hc
    have : c / k' < c / k := div_lt_div_of_pos_left hc hk hkk
    nlinarith

theorem spread_idle_iff {p a c k k' : ℝ} (hp : 0 < p) (hk : 0 < k) (hkk : k < k') :
    expHarm p a c k' = expHarm p a c k ↔ c = 0 := by
  have hk' : 0 < k' := hk.trans hkk
  rw [expHarm_eq hk, expHarm_eq hk']
  constructor
  · intro h
    have h2 : c / k' = c / k := by
      have := mul_left_cancel₀ hp.ne' h
      linarith
    rw [div_eq_div_iff hk'.ne' hk.ne'] at h2
    have : c * (k' - k) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  · rintro rfl
    simp

end TPlus

section Malice

theorem deters_all_mu_iff {μ H L : ℝ} (h0 : 0 ≤ μ * H) :
    (∀ m : ℝ, 0 ≤ m → m ≤ μ * H → m ≤ L) ↔ μ * H ≤ L :=
  ⟨fun h => h _ h0 le_rfl, fun h _ _ hm => hm.trans h⟩

theorem mu_breakpoint {μ H L : ℝ} (hH : 0 < H) : μ * H ≤ L ↔ μ ≤ L / H := (le_div_iff₀ hH).symm

theorem premiseM_case {H L : ℝ} (h0 : 0 ≤ H) : (∀ m : ℝ, 0 ≤ m → m ≤ 1 * H → m ≤ L) ↔ H ≤ L := by
  rw [deters_all_mu_iff (by linarith), one_mul]

end Malice

section Capital

def capCost (E : ℝ → ℝ) (γ k : ℝ) : ℝ := E k + γ * k

theorem mm_band {E : ℝ → ℝ} {ks k : ℝ} (hE : ∀ k, ks ≤ k → E k = 0) (hk : ks ≤ k) :
    capCost E 0 k = capCost E 0 ks := by
  simp [capCost, hE k hk, hE ks le_rfl]

theorem costly_equity_point {E : ℝ → ℝ} {γ ks k : ℝ} (hE : ∀ k, ks ≤ k → E k = 0) (hγ : 0 < γ) (hk : ks < k) :
    capCost E γ ks < capCost E γ k := by
  simp only [capCost, hE k hk.le, hE ks le_rfl]
  nlinarith

theorem below_rejected_iff {E : ℝ → ℝ} {γ ks k : ℝ} (hE : ∀ k, ks ≤ k → E k = 0) :
    capCost E γ ks < capCost E γ k ↔ γ * (ks - k) < E k := by
  simp only [capCost, hE ks le_rfl]
  constructor <;> intro h <;> linarith

end Capital

section Threshold

noncomputable def tDa (c₁ c₂ δ a b : ℝ) : ℝ := (c₁ + δ * a) / (c₁ + δ * a + (c₂ + δ * b))

theorem tDa_eq (c₁ c₂ δ PG PI : ℝ) : Criminal.tD c₁ c₂ δ PG PI = tDa c₁ c₂ δ (1 / PI) (1 / PG) := by
  unfold Criminal.tD tDa
  ring

theorem tDa_zero (c₁ c₂ a b : ℝ) : tDa c₁ c₂ 0 a b = c₁ / (c₁ + c₂) := by
  simp [tDa]

theorem tDa_anti {c₁ c₂ a b δ δ' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hδδ : δ ≤ δ') (hp : a * c₂ ≤ b * c₁) : tDa c₁ c₂ δ' a b ≤ tDa c₁ c₂ δ a b := by
  unfold tDa
  have hδ' : 0 ≤ δ' := hδ.trans hδδ
  have d1 : 0 < c₁ + δ * a + (c₂ + δ * b) := by positivity
  have d2 : 0 < c₁ + δ' * a + (c₂ + δ' * b) := by positivity
  rw [div_le_div_iff₀ d2 d1]
  have key : (c₁ + δ' * a) * (c₁ + δ * a + (c₂ + δ * b)) - (c₁ + δ * a) * (c₁ + δ' * a + (c₂ + δ' * b)) =
      (δ' - δ) * (a * c₂ - b * c₁) := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hδδ) (sub_nonneg.2 hp)]

theorem tDa_le_iff {c₁ c₂ a b δ τ : ℝ} (hd : 0 < c₁ + δ * a + (c₂ + δ * b)) :
    tDa c₁ c₂ δ a b ≤ τ ↔ c₁ + δ * a ≤ τ * (c₁ + c₂ + δ * (a + b)) := by
  unfold tDa
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

theorem tD_below {c₁ c₂ δ PG PI : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ : 0 < δ) (hG : 0 < PG) (hI : 0 < PI)
    (hp : c₂ * PG < c₁ * PI) : Criminal.tD c₁ c₂ δ PG PI < c₁ / (c₁ + c₂) :=
  Criminal.tD_lt hc₁ hc₂ hδ hG hI hp

end Threshold

end PremiseBreakpointsII
end Lex
