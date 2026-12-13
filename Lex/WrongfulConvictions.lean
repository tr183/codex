/-
Lex.WrongfulConvictions: what wrongful convictions do to the least deterring fine (Criminal Chapter, Articles R3, R4(8)).

An offender gains `G`, is convicted with chance `π`, and then loses the proceeds `K` and pays the share `c` of the fine `F`.
A being that does not offend is still convicted of the offence with chance `π₀`, and then pays `c F`; it has no proceeds to
lose. So offending costs only the difference of the two, and the fine that deters depends on `π - π₀`, not on `π`.

1. `deters_iff`: where `π₀ < π`, the fine deters exactly when it is at least `(G - π K) / (c (π - π₀))`. With `π₀ = 0` this
   is the formula `(G / π - K) / c` (`fine_zero`).
2. `fine_mono`: the fine needed rises with the chance of a wrongful conviction, if confiscation alone does not deter.
3. `no_fine_deters`: where a being is as likely to be convicted without offending as with it, and confiscation alone does
   not deter, no fine does.
-/
import Mathlib

namespace Lex.WrongfulConvictions

/-- What offending costs in expectation, beyond what not offending costs. -/
def extraCost (π π₀ K c F : ℝ) : ℝ := π * (K + c * F) - π₀ * (c * F)

/-- The least fine that deters. -/
noncomputable def fine (G π π₀ K c : ℝ) : ℝ := (G - π * K) / (c * (π - π₀))

variable {G π π₀ K c : ℝ}

/-- **The fine depends on the difference a crime makes to the chance of conviction.** -/
theorem deters_iff (hc : 0 < c) (h : π₀ < π) {F : ℝ} : G ≤ extraCost π π₀ K c F ↔ fine G π π₀ K c ≤ F := by
  unfold extraCost fine
  rw [div_le_iff₀ (mul_pos hc (sub_pos.2 h))]
  constructor <;> intro h <;> linarith

/-- Without wrongful convictions it is the formula of Article R4(8). -/
theorem fine_zero (hπ : 0 < π) (hc : 0 < c) : fine G π 0 K c = (G / π - K) / c := by
  unfold fine
  rw [sub_zero]
  field_simp

/-- **Wrongful convictions raise the fine that deters.** -/
theorem fine_mono (hc : 0 < c) (hG : π * K < G) {π₁ : ℝ} (h01 : π₀ < π₁) (h1 : π₁ < π) :
    fine G π π₀ K c < fine G π π₁ K c := by
  unfold fine
  exact div_lt_div_of_pos_left (sub_pos.2 hG) (mul_pos hc (sub_pos.2 h1)) (mul_lt_mul_of_pos_left (by linarith) hc)

/-- **Where guilt makes no difference to the chance of conviction, no fine deters.** -/
theorem no_fine_deters (hc : 0 ≤ c) (h : π ≤ π₀) (hG : π * K < G) {F : ℝ} (hF : 0 ≤ F) :
    extraCost π π₀ K c F < G := by
  unfold extraCost
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hc hF)]

/-- An example: gain and proceeds 100, conviction 1/5 if guilty and 1/25 if not, full collection. The fine that deters is
500, against 400 without wrongful convictions. -/
theorem example_500 : fine 100 (1 / 5) (1 / 25) 100 1 = 500 ∧ fine 100 (1 / 5) 0 100 1 = 400 := by
  constructor <;> norm_num [fine]

end Lex.WrongfulConvictions
