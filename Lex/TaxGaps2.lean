/-
Lex.TaxGaps2: the lower end of the inheritance rate with a finite balanced rebate and unequal families (Article
X8(2)(d)).

"Clean" means a model without the veil. The model is Lex.BequestFinite's finite-family equilibrium (`heirE`), with
`N` families, `θ = 1 − 1/N`, the rebate shared equally, and the mean responsive capacity `k̄`.

**The lower end is not derivable without transfers where families are unequal.** An heir's welfare changes with the
rate by `β (τ' − τ) ((k̄ − k)(1 − θ (τ + τ')) − θ k)` (`heirE_diff`), whether the rate applies to the responsive part
alone (any fixed rate on the rest) or, for an heir whose non-responsive part is the mean, to the whole estate
(`heirE_diff_whole`). An heir of a family with more than the mean capacity (`k > k̄`) prefers every rate at or below
zero to every higher rate up to one (`high_heir_prefers_lower`): its welfare is convex in the rate, and a deeper
subsidy, financed by the rebate of the others, pays it more. An heir of a family below the mean prefers a rate to
every lower one, below its own peak (`low_heir_prefers_higher`). So with any two families on either side of the mean,
every rate at or below zero and below the poorer heir's peak is undominated among rates up to one
(`undominated_low_rates`), for the separate rate and for one rate on whole estates (`undominated_low_rates_whole`): no
Pareto argument fixes a lower end. The lower end `−1/(θβ)` stays a DEFAULT, as the article says; with transfers it is
derived (`BequestFinite.total_lt_strat`). Adding the givers to the comparison only adds beings who may lose, so
undominated among heirs is undominated among all. Example: `N = 2`, `β = 1`, capacities `0` and `2`, so `k̄ = 1`: the rates
`−10` and `−1` are both undominated (`two_families_example`).
-/
import Lex.BequestFinite

namespace Lex.TaxGaps2

open BequestFinite

/-- **How an heir's welfare changes with the rate** (clean): from `τ` to `τ'`, by
`β (τ' − τ) ((k̄ − k)(1 − θ (τ + τ')) − θ k)`, the fixed rate `σ` on the rest held. -/
theorem heirE_diff (θ A k Ab kb β σ τ τ' : ℝ) :
    heirE θ A k Ab kb β σ τ' - heirE θ A k Ab kb β σ τ =
      β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) := by
  unfold heirE; ring

/-- **The same with one rate on the whole estate** (clean): an extra `(τ' − τ)(Ā − A)`, nil for an heir whose
non-responsive part is the mean. -/
theorem heirE_diff_whole (θ A k Ab kb β τ τ' : ℝ) :
    heirE θ A k Ab kb β τ' τ' - heirE θ A k Ab kb β τ τ =
      β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) + (τ' - τ) * (Ab - A) := by
  unfold heirE; ring

/-- **An heir of a family above the mean capacity prefers lower rates** (clean). With `0 < θ ≤ 1`, `β > 0` and
`k > k̄`, `k > 0`, every rate `τ ≤ 0` gives it strictly more than every higher rate `τ' ≤ 1`. -/
theorem high_heir_prefers_lower {θ A k Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk : kb < k) (hk0 : 0 < k) (hτ : τ ≤ 0) (hlt : τ < τ') (hτ' : τ' ≤ 1) :
    heirE θ A k Ab kb β σ τ' < heirE θ A k Ab kb β σ τ := by
  have e := heirE_diff θ A k Ab kb β σ τ τ'
  have h1 : 0 ≤ 1 - θ * (τ + τ') := by nlinarith
  have h2 : (kb - k) * (1 - θ * (τ + τ')) - θ * k < 0 := by nlinarith [mul_pos hθ hk0]
  have h3 : β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hβ (by linarith)) h2
  linarith

/-- **An heir of a family below the mean prefers its rate to every lower one, below its peak** (clean). With `θ > 0`,
`β > 0`, `k < k̄`, and `τ` at or below the heir's peak (`(k̄ − k)(1 − 2θτ) ≥ θ k`), every lower rate gives it strictly
less. -/
theorem low_heir_prefers_higher {θ A k Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hk : k < kb)
    (hpeak : θ * k ≤ (kb - k) * (1 - 2 * θ * τ)) (hlt : τ' < τ) :
    heirE θ A k Ab kb β σ τ' < heirE θ A k Ab kb β σ τ := by
  have e := heirE_diff θ A k Ab kb β σ τ τ'
  have h1 : (kb - k) * (1 - 2 * θ * τ) < (kb - k) * (1 - θ * (τ + τ')) :=
    mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  have h3 : β * (τ' - τ) * ((kb - k) * (1 - θ * (τ + τ')) - θ * k) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (by linarith)) (by linarith)
  linarith

/-- **No Pareto lower end for the separate rate** (clean; Article X8(2)(d)). With an heir of a family above the mean
capacity (`k₁`) and one below (`k₀`), every rate `τ ≤ 0` at or below the poorer heir's peak is undominated among the
rates up to one: any other rate makes one of the two heirs strictly worse off. -/
theorem undominated_low_rates {θ A₀ A₁ k₀ k₁ Ab kb β σ τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk₁ : kb < k₁) (hk₁0 : 0 < k₁) (hk₀ : k₀ < kb) (hτ : τ ≤ 0)
    (hpeak : θ * k₀ ≤ (kb - k₀) * (1 - 2 * θ * τ)) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    heirE θ A₁ k₁ Ab kb β σ τ' < heirE θ A₁ k₁ Ab kb β σ τ ∨
      heirE θ A₀ k₀ Ab kb β σ τ' < heirE θ A₀ k₀ Ab kb β σ τ := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (low_heir_prefers_higher hθ hβ hk₀ hpeak h)
  · exact Or.inl (high_heir_prefers_lower hθ hθ1 hβ hk₁ hk₁0 hτ h hτ')

/-- **No Pareto lower end for one rate on whole estates** (clean; Article X8(2)(d)). The same, where the rate applies
to the whole estate, for an heir above the mean capacity whose non-responsive part is at least the mean and one below
whose non-responsive part is at most the mean. -/
theorem undominated_low_rates_whole {θ A₀ A₁ k₀ k₁ Ab kb β τ τ' : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hβ : 0 < β)
    (hk₁ : kb < k₁) (hk₁0 : 0 < k₁) (hA₁ : Ab ≤ A₁) (hk₀ : k₀ < kb) (hA₀ : A₀ ≤ Ab) (hτ : τ ≤ 0)
    (hpeak : θ * k₀ ≤ (kb - k₀) * (1 - 2 * θ * τ)) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    heirE θ A₁ k₁ Ab kb β τ' τ' < heirE θ A₁ k₁ Ab kb β τ τ ∨
      heirE θ A₀ k₀ Ab kb β τ' τ' < heirE θ A₀ k₀ Ab kb β τ τ := by
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have e := heirE_diff_whole θ A₀ k₀ Ab kb β τ τ'
    have e' := heirE_diff θ A₀ k₀ Ab kb β τ τ τ'
    have hl := low_heir_prefers_higher (A := A₀) (Ab := Ab) (σ := τ) hθ hβ hk₀ hpeak h
    have : (τ' - τ) * (Ab - A₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · left
    have e := heirE_diff_whole θ A₁ k₁ Ab kb β τ τ'
    have e' := heirE_diff θ A₁ k₁ Ab kb β τ τ τ'
    have hl := high_heir_prefers_lower (A := A₁) (Ab := Ab) (σ := τ) hθ hθ1 hβ hk₁ hk₁0 hτ h hτ'
    have : (τ' - τ) * (Ab - A₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- **Two families** (clean): `N = 2` (`θ = 1/2`), `β = 1`, capacities `0` and `2` (mean `1`). The rates `−10` and
`−1` are both undominated among rates up to one, one below and one above the default lower end `−1/(θβ) = −2`. -/
theorem two_families_example {A₀ A₁ Ab σ τ' : ℝ} (hτ' : τ' ≤ 1) :
    (τ' ≠ -10 → heirE (1 / 2) A₁ 2 Ab 1 1 σ τ' < heirE (1 / 2) A₁ 2 Ab 1 1 σ (-10) ∨
      heirE (1 / 2) A₀ 0 Ab 1 1 σ τ' < heirE (1 / 2) A₀ 0 Ab 1 1 σ (-10)) ∧
    (τ' ≠ -1 → heirE (1 / 2) A₁ 2 Ab 1 1 σ τ' < heirE (1 / 2) A₁ 2 Ab 1 1 σ (-1) ∨
      heirE (1 / 2) A₀ 0 Ab 1 1 σ τ' < heirE (1 / 2) A₀ 0 Ab 1 1 σ (-1)) :=
  ⟨fun hne => undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ' hne,
    fun hne => undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hτ' hne⟩

end Lex.TaxGaps2
