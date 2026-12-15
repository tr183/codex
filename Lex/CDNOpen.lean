import Lex.CompelledDonation

namespace Lex
namespace CDNOpen

open Classical HybridRisk

structure Added where
  u : ℝ
  w : ℝ
  g : ℝ
  K : ℝ
  kS : ℝ
  F : ℝ

namespace Added

def gain (A : Added) : ℝ := A.u * (A.g - A.K) - A.w * (A.K - A.kS) - A.F

theorem gain_le (A : Added) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) : A.gain ≤ A.u * (A.g - A.K) - A.F := by
  unfold gain
  have : 0 ≤ A.w * (A.K - A.kS) := mul_nonneg hw (by linarith)
  linarith

theorem gain_nonpos_of_no_shortfall (A : Added) (hu : A.u = 0) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hF : 0 ≤ A.F) :
    A.gain ≤ 0 := by
  have := A.gain_le hw hk
  rw [hu, zero_mul] at this
  linarith

theorem gain_neg_of_no_shortfall (A : Added) (hu : A.u = 0) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hF : 0 < A.F) :
    A.gain < 0 := by
  have := A.gain_le hw hk
  rw [hu, zero_mul] at this
  linarith

theorem gain_neg_of_displacement (A : Added) (hu : A.u = 0) (hw : 0 < A.w) (hk : A.kS < A.K) (hF : 0 ≤ A.F) :
    A.gain < 0 := by
  unfold gain
  rw [hu, zero_mul]
  have : 0 < A.w * (A.K - A.kS) := mul_pos hw (by linarith)
  linarith

theorem gain_nonpos_of_small (A : Added) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hsmall : A.u * (A.g - A.K) ≤ A.F) :
    A.gain ≤ 0 := by
  have := A.gain_le hw hk
  linarith

theorem linear_iff (A : Added) (hF : A.F = 0) (hw : A.w = 0) (hu : 0 < A.u) : A.gain ≤ 0 ↔ A.g ≤ A.K := by
  unfold gain
  rw [hF, hw, zero_mul, sub_zero, sub_zero]
  constructor
  · intro h
    by_contra hc
    have : 0 < A.u * (A.g - A.K) := mul_pos hu (by linarith)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hu.le (by linarith)

theorem fixed_iff (A : Added) (hw : A.w = 0) (hgK : A.K < A.g) : A.gain ≤ 0 ↔ A.u ≤ A.F / (A.g - A.K) := by
  unfold gain
  rw [hw, zero_mul, sub_zero]
  have hpos : 0 < A.g - A.K := by linarith
  rw [le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

end Added

def perTaking (c b m η a : ℝ) : ℝ := (1 + b) * c + m * c + η + a

theorem perTaking_eq (c b m η a : ℝ) : perTaking c b m η a = (1 + b + m) * c + η + a := by
  unfold perTaking; ring

theorem kidney_central_compels : perTaking 0.09 0 30 1 0 < 5 := by
  unfold perTaking; norm_num

theorem kidney_top_bans : (10 : ℝ) ≤ perTaking 0.13 0 80 9 0 := by
  unfold perTaking; norm_num

theorem kidney_morbidity_bans : (7.2 : ℝ) ≤ perTaking 0.5 0 20 0.1 0 := by
  unfold perTaking; norm_num

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem sales_preferred_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added) {wS wC : C.State → W.Being → ℝ}
    {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain) :
    PrefersH C cap wS wC ↔ A.gain ≤ 0 := by
  rw [CompelledDonation.alike_iff hcap b₀ hS hC]
  constructor <;> intro h <;> linarith

theorem sales_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added) {wS wC : C.State → W.Being → ℝ}
    {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain) :
    SuperiorH C cap wS wC ↔ A.gain < 0 := by
  rw [CompelledDonation.alike_superior_iff hcap b₀ hS hC]
  constructor <;> intro h <;> linarith

theorem compel_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added) {wS wC : C.State → W.Being → ℝ}
    {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain) :
    SuperiorH C cap wC wS ↔ 0 < A.gain := by
  rw [CompelledDonation.alike_superior_iff hcap b₀ hC hS]
  constructor <;> intro h <;> linarith

theorem sales_preferred_of_no_shortfall (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added)
    {wS wC : C.State → W.Being → ℝ} {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain)
    (hu : A.u = 0) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hF : 0 ≤ A.F) : PrefersH C cap wS wC :=
  (sales_preferred_iff hcap b₀ A hS hC).2 (A.gain_nonpos_of_no_shortfall hu hw hk hF)

theorem sales_superior_of_no_shortfall (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added)
    {wS wC : C.State → W.Being → ℝ} {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain)
    (hu : A.u = 0) (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hF : 0 < A.F) : SuperiorH C cap wS wC :=
  (sales_superior_iff hcap b₀ A hS hC).2 (A.gain_neg_of_no_shortfall hu hw hk hF)

theorem sales_preferred_of_small_shortfall (hcap : ∀ b, cap b) (b₀ : W.Being) (A : Added)
    {wS wC : C.State → W.Being → ℝ} {M : ℝ} (hS : ∀ b, ex C wS b = M) (hC : ∀ b, ex C wC b = M + A.gain)
    (hw : 0 ≤ A.w) (hk : A.kS ≤ A.K) (hsmall : A.u * (A.g - A.K) ≤ A.F) : PrefersH C cap wS wC :=
  (sales_preferred_iff hcap b₀ A hS hC).2 (A.gain_nonpos_of_small hw hk hsmall)

end CDNOpen
end Lex
