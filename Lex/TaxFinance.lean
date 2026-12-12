/-
Lex.TaxFinance: the taxation of financial instruments and of carried interest (Article 007.44).
The deadweight step is cited by its core name `MarketFailures.not_justified_of_deadweight`. Imports `Lex.TaxBases`
(with `Lex.DoubleDistortion` and `Lex.Lineages`). `Lex.Transitions` is cited, not imported: its `deferral_neutral` and `x18_transition_basis_free` are the two-date special cases of
section 2 here.

"Every chooser": every increasing concave valuation (Rawls and Harsanyi at once). "Clean": an economic model without
the veil. "Given transfers": under the core's one transfers premise `Contract.Transfers`. "Every investor": a
state-by-state identity of payoffs, so it holds whatever the investor's tastes over risk.

THE SETTING
A finite set of states with state prices `q` (the value today of one unit paid in a state). The normal return is the
risk-free gross return `R`: one unit paid in every state is worth `1/R` (premise NORMAL: `∑ q s * R = 1`). An
instrument is a payoff `X` bought at the price `P`; it is fairly priced when `P = valueOf q X` (premise FAIR), and it
earns a rent when it is bought below its value. Article X18's base, "the gain above the normal return on the basis",
is the excess payoff `X - R P` (`excess`).

WHAT IS DERIVED
1. The risk-free return and the risk premium (Domar–Musgrave 1944; Kaplow 1994; Weisbach 2004).
   `valueOf_excess`, `excessTax_value` (the value of a tax on the excess payoff is the rate times the rent),
   `risk_premium_untaxed` (on a fairly priced instrument it is worth nothing: the risk premium is not taxed in value),
   `incomeTax_value` (a tax on the whole gain is worth exactly the tax on the risk-free return, `τ P (R - 1)/R`),
   `domar_musgrave` (with full loss offset an investor who scales its position by `1/(1 - τ)` holds exactly the
   pre-tax excess payoff in every state: every investor), `no_offset_ge`, `no_offset_taxes_risk` (without loss
   offset the tax is worth more than the rent; on a fair risky instrument it is a tax on risk-taking).
2. Realization and mark-to-market (Shakow 1986; Auerbach 1991). `mtm_pv` (marking the excess to market every period
   is worth `τ (P n / Rⁿ - P 0)` for EVERY price path), `realization_pv`, `realization_eq_mtm` (realization at any
   date with the basis compounded at the normal return is worth exactly the same: no deferral advantage, no
   lock-in in value), `switch_pv` (selling one asset and buying another at the same date changes the tax's value
   only through the payoffs).
   Without the compounding (US, German and French law): `deferral_advantage`, `deferral_advantage_strict` (a tax on
   the whole gain at realization leaves more than accrual taxation, strictly from the second period on: deferral is
   an interest-free loan), `deferral_value` (the value of postponing a given tax).
3. The timing option, straddles and constructive sales. `timing_option` (where the holder chooses when to realize, it
   realizes when the discounted price is lowest; strictly below mark-to-market whenever the path dips below its end;
   Constantinides 1983), `straddle_defers` (offsetting positions under realization without interest: realizing the
   losing leg first is worth `τ d (1 - 1/Rⁿ) > 0` with no economic income), `short_pv`, `hedge_equals_sale` (with the
   compounded basis, hedging an appreciated position is worth, in tax, exactly a sale at that date: no
   constructive-sale rule is needed).
4. Debt–equity and derivatives (Weisbach 1999; Schizer 2001). `leverage_neutral` (the excess base of a
   debt-financed position equals the unlevered one's: interest is the normal return, neither taxed nor deducted),
   `incomeTax_leverage` (under an income tax with interest deducted at a higher rate than gains are taxed, a fully
   borrowed fair position has a tax of negative value, `(τg - τi) b (R - 1)/R`, unbounded in `b`), `classes_free`
   (with the excess base, any rates by class on fairly priced instruments are worth nothing in total: classification
   cannot be exploited in value), `Models.parity` and `Models.parity_income_arbitrage` (put–call parity in a two-state
   model: under an income tax with options taxed at another rate a synthetic bond bears a different tax than a bond).
5. Carried interest (Fleischer 2008). `carry_lex` (under the Lex rule, the value of the profit share at grant is
   earnings and only the excess over it is a gain: after tax the manager holds `(1 - te) v`, as with a salary of `v`),
   `carry_capital` (taxed as a gain on a zero basis: `(1 - tg) v`), `carry_conversion` (the difference
   `(te - tg) v`), `carry_at_realization` (taxing the share as earnings when paid, with interest at the normal return,
   is worth the same as taxing its value at grant).
6. From the veil. `structSurplus`, `structures_lowers_surplus` (a rate difference that pays a being to restructure at
   a real cost destroys that cost; the tax saved is a transfer), `Justified.no_costly_structuring` (a law under which
   beings spend real resources to change the tax treatment of an economically identical position is not justified,
   when the neutral base is feasible: every chooser, given transfers, by `MarketFailures.not_justified_of_deadweight`).

PREMISES (each shown consistent; needed where stated)
- NORMAL (`∑ q s * R = 1`): consistent (`Models.q_normal`).
- FAIR (`P = valueOf q X`): consistent (`Models.stock_fair`); needed for `risk_premium_untaxed`: an instrument bought
  below its value bears a tax worth `τ` times the rent (`Models.rent_taxed`).
- FULL LOSS OFFSET: needed (`Models.no_offset_bites`: without it a fair instrument's tax is worth `1/8 > 0`).
- SCALABILITY (the investor can scale its position by `1/(1 - τ)`): needed for `domar_musgrave` (`cap_binds`: at a
  binding cap the after-tax excess is `(1 - τ)` times the pre-tax one).
- `Contract.Transfers` (core), for `Justified.no_costly_structuring`: consistent
  (`CostBenefit.Models.allocC_transfers`, G3); needed (`Tax.Models.tu_needed`), both cited through TaxBases.

NOT DERIVABLE, AND THE SUGGESTED RANK (all below the veil; no rule is added above it)
1. The ex post risk the state takes on (the revenue `τ (X - R P)` is risky): whether the state should hold it or
   sell it on is a question of public debt management (Lex.PublicDebt), not of the base.
2. Valuation of untraded instruments at grant: where no price exists, the code taxes at realization with the
   compounded basis (equal in value, `carry_at_realization`, `realization_eq_mtm`), so no valuation is needed.
3. The rates themselves (X5's schedule, X18's rate): the legislature, within Articles X5 and X18.

CHOICES MADE
TF1 the normal return of X7 and X18 is the risk-free return (the yield on the state's own short debt), not a
risk-adjusted return; TF2 full loss offset: a loss on the excess base is credited against any tax, refunded or
carried forward with interest at the normal return; TF3 positions with a market price are marked to market every
year on the excess base; others are taxed on realization with the basis compounded at the normal return (X18(2)'s
interest charge in its exact form); TF4 while an untraded position is held, a loss realized on a position that
offsets it is deferred until the offset is closed, with the compounding (straddles and wash sales); TF5 every
instrument, derivatives included, is taxed by the same base whatever its form; no constructive-sale rule; TF6 a
profit share received for services is earnings under X5: DEFAULT taxed as earnings when paid, with interest at the
normal return from the grant; TF7 no limit on deducting interest (no §163(j) or Zinsschranke): under the excess base
interest is neither taxed nor deducted by beings, and entities are taxed under X17.
-/
import Lex.TaxBases

open Finset

namespace Lex.TaxFinance

open Contract

/-! ## 1. The risk-free return and the risk premium -/

section Value

variable {σ : Type*} [Fintype σ]

/-- The value today of a payoff `X` (one amount in each state) at the state prices `q`. -/
def valueOf (q : σ → ℝ) (X : σ → ℝ) : ℝ := ∑ s, q s * X s

/-- Article X18's base for an instrument bought at `P` and paying `X`: the payoff above the normal return on the
basis, `X - R P`. -/
def excess (R P : ℝ) (X : σ → ℝ) : σ → ℝ := fun s => X s - R * P

/-- Value is linear in a scalar: a share `τ` of a payoff is worth `τ` times its value. -/
theorem valueOf_smul (q X : σ → ℝ) (τ : ℝ) : valueOf q (fun s => τ * X s) = τ * valueOf q X := by
  unfold valueOf
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => by ring)

/-- Under NORMAL (one unit in every state is worth `1/R`), the excess payoff of an instrument bought at `P` is worth
its value less its price. -/
theorem valueOf_excess {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (P : ℝ) (X : σ → ℝ) :
    valueOf q (excess R P X) = valueOf q X - P := by
  unfold valueOf excess
  have h : ∑ s, q s * (X s - R * P) = ∑ s, q s * X s - (∑ s, q s * R) * P := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [h, hq, one_mul]

/-- **A tax on the excess base taxes rents (clean).** With full loss offset, a tax at `τ` on the payoff above the
normal return is worth `τ` times the instrument's rent (its value less its price). -/
theorem excessTax_value {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ P : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * excess R P X s) = τ * (valueOf q X - P) := by
  rw [valueOf_smul, valueOf_excess hq]

/-- **The risk premium is not taxed in value (clean; Domar–Musgrave, Kaplow).** On a fairly priced instrument, however
risky, a tax with full loss offset on the payoff above the risk-free return is worth nothing: Article X18 taxes only
rents, and the risk premium escapes in value. -/
theorem risk_premium_untaxed {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * excess R (valueOf q X) X s) = 0 := by
  rw [excessTax_value hq]; ring

/-- **An income tax taxes only the risk-free return, in value (clean; Kaplow 1994).** A tax at `τ` with full loss
offset on the whole gain `X - P` of a fairly priced instrument is worth `τ P (R - 1)/R`: exactly a tax on the
risk-free return on the price, whatever the instrument's risk. -/
theorem incomeTax_value {q : σ → ℝ} {R : ℝ} (hR : R ≠ 0) (hq : ∑ s, q s * R = 1) (τ : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τ * (X s - valueOf q X)) = τ * valueOf q X * (R - 1) / R := by
  have hs : ∑ s, q s = 1 / R := by
    rw [← Finset.sum_mul] at hq; field_simp; linarith
  have h : valueOf q (fun s => τ * (X s - valueOf q X)) =
      valueOf q (fun s => τ * X s) - τ * valueOf q X * ∑ s, q s := by
    have e : valueOf q (fun s => τ * (X s - valueOf q X)) =
        ∑ s, (q s * (τ * X s) - τ * valueOf q X * q s) := by
      unfold valueOf; exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [h, valueOf_smul, hs]; field_simp

omit [Fintype σ] in
/-- **Domar–Musgrave (every investor).** With full loss offset, an investor who takes a position `a / (1 - τ)` in an
instrument's excess payoff `e` holds after tax exactly `a e` in every state, and the state holds `τ a e / (1 - τ)`. So
whatever its tastes over risk, an investor able to scale its position is as well off as untaxed: the tax on the risky
part of the return only moves risk to the state. -/
theorem domar_musgrave {τ : ℝ} (hτ : τ ≠ 1) (a : ℝ) (e : σ → ℝ) (s : σ) :
    (1 - τ) * (a / (1 - τ) * e s) = a * e s ∧
      τ * (a / (1 - τ) * e s) = τ / (1 - τ) * a * e s := by
  have h : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  constructor
  · field_simp
  · ring

omit [Fintype σ] in
/-- **Scalability is needed for Domar–Musgrave.** An investor capped at the position `A` (it cannot borrow to scale up)
holds after tax only `(1 - τ) A e` in each state: strictly less exposure than the `A e` it chose untaxed, whenever
`0 < τ` and `e ≠ 0`. -/
theorem cap_binds {τ A : ℝ} (hτ : 0 < τ) (hA : A ≠ 0) (e : σ → ℝ) (s : σ) (he : e s ≠ 0) :
    (1 - τ) * (A * e s) ≠ A * e s := by
  intro h
  have : τ * (A * e s) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact (ne_of_gt hτ) h1
  · exact (mul_ne_zero hA he) h1

/-- **Without loss offset the tax is worth at least the offset tax (clean).** With nonnegative state prices, taxing
only gains (`max e 0`) is worth at least taxing the excess payoff with full loss offset. -/
theorem no_offset_ge {q : σ → ℝ} (hq0 : ∀ s, 0 ≤ q s) {τ : ℝ} (hτ : 0 ≤ τ) (e : σ → ℝ) :
    valueOf q (fun s => τ * e s) ≤ valueOf q (fun s => τ * max (e s) 0) := by
  unfold valueOf
  exact Finset.sum_le_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ) (hq0 s))

/-- **Without loss offset the tax falls on risk-taking (clean).** If some state with a positive price has a loss,
taxing gains without offsetting losses is worth strictly more than the offset tax. On a fairly priced instrument the
offset tax is worth nothing (`risk_premium_untaxed`), so the tax without offset is a tax on bearing risk. -/
theorem no_offset_taxes_risk {q : σ → ℝ} (hq0 : ∀ s, 0 ≤ q s) {τ : ℝ} (hτ : 0 < τ) (e : σ → ℝ)
    (hl : ∃ s, 0 < q s ∧ e s < 0) :
    valueOf q (fun s => τ * e s) < valueOf q (fun s => τ * max (e s) 0) := by
  unfold valueOf
  obtain ⟨s₀, hq₀, he₀⟩ := hl
  refine Finset.sum_lt_sum (fun s _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le) (hq0 s))
    ⟨s₀, Finset.mem_univ _, ?_⟩
  have : e s₀ < max (e s₀) 0 := lt_of_lt_of_le he₀ (le_max_right _ _)
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left this hτ) hq₀

end Value

/-! ## 2. Realization and mark-to-market

Dates `0, 1, …, n`; `P t` is the price of a position at date `t`, `R` the normal gross return per period. Values are
discounted to date 0 by `Rᵗ`. -/

section Timing

/-- **Mark-to-market on the excess base is worth the end value less the start, for every path (clean).** Taxing each
period the change in price above the normal return, `τ (P (t+1) - R P t)`, paid at `t + 1`, is worth
`τ (P n / Rⁿ - P 0)` in total: the sum telescopes, whatever the prices in between. -/
theorem mtm_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) = τ * (P n / R ^ n - P 0) := by
  have h : ∀ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) =
      τ * (P (t + 1) / R ^ (t + 1)) - τ * (P t / R ^ t) := by
    intro t _
    have ht : R ^ t ≠ 0 := pow_ne_zero _ hR
    rw [pow_succ]; field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_range_sub (fun t => τ * (P t / R ^ t))]
  simp only [pow_zero, div_one]; ring

/-- Realization at date `n` with the basis compounded at the normal return (`Rⁿ P 0`): its tax
`τ (P n - Rⁿ P 0)`, paid at `n`, is worth `τ (P n / Rⁿ - P 0)` today. -/
theorem realization_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    τ * (P n - R ^ n * P 0) / R ^ n = τ * (P n / R ^ n - P 0) := by
  have h : R ^ n ≠ 0 := pow_ne_zero _ hR
  field_simp

/-- **Realization with the compounded basis equals mark-to-market (clean; Auerbach 1991, in its exact form).** For
every price path and every date of sale, the tax on realization with the basis compounded at the normal return is
worth exactly the tax of marking to market every period. Deferral gains nothing in value: X18(2)'s interest charge,
in this form, removes the deferral advantage and the lock-in (with `TaxBases.retrospective_neutral`,
`Transitions.deferral_neutral`). -/
theorem realization_eq_mtm {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    τ * (P n - R ^ n * P 0) / R ^ n = ∑ t ∈ range n, τ * (P (t + 1) - R * P t) / R ^ (t + 1) := by
  rw [realization_pv hR, mtm_pv hR]

/-- **Switching assets changes the tax only through the payoffs (clean).** Sell asset `A` at date `k` (bought at
`A 0`) and put the whole proceeds into asset `B` (so `B k = A k`) held to `k + m`: the two taxes on the compounded
basis are worth `τ (B (k+m) / R^(k+m) - A 0)`, the tax of holding a single asset that ends at `B (k+m)`. With
`B = A` from `k` on this is the tax of keeping: there is no lock-in in value. -/
theorem switch_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (A B : ℕ → ℝ) (k m : ℕ) (hB : B k = A k) :
    τ * (A k - R ^ k * A 0) / R ^ k + τ * (B (k + m) - R ^ m * B k) / R ^ (k + m) =
      τ * (B (k + m) / R ^ (k + m) - A 0) := by
  have h1 : R ^ k ≠ 0 := pow_ne_zero _ hR
  have h2 : R ^ m ≠ 0 := pow_ne_zero _ hR
  rw [hB, pow_add]; field_simp; ring

/-- **Deferral is an interest-free loan (clean).** Without the compounding (a tax at `τ` on the whole gain at
realization), an asset growing at `a` per period and sold after `n` periods leaves at least what yearly taxation of
the accrued gain leaves: `(1 + a (1 - τ))ⁿ ≤ (1 - τ)(1 + a)ⁿ + τ` per unit invested. -/
theorem deferral_advantage {a τ : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (n : ℕ) :
    (1 + a * (1 - τ)) ^ n ≤ (1 - τ) * (1 + a) ^ n + τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
    have hy : 0 ≤ 1 + a * (1 - τ) := by nlinarith
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih hy,
      mul_nonneg (mul_nonneg (mul_nonneg ha hτ0) (sub_nonneg.2 hτ1)) (sub_nonneg.2 hx)]

/-- **The deferral advantage is strict from the second period (clean).** With a positive return and a rate strictly
between 0 and 1, realization without interest leaves strictly more than accrual taxation after two or more periods. -/
theorem deferral_advantage_strict {a τ : ℝ} (ha : 0 < a) (hτ0 : 0 < τ) (hτ1 : τ < 1) {n : ℕ} (hn : 2 ≤ n) :
    (1 + a * (1 - τ)) ^ n < (1 - τ) * (1 + a) ^ n + τ := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [mul_pos (mul_pos (mul_pos ha ha) hτ0) (sub_pos.2 hτ1)]
  | succ n hn ih =>
    have hx : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
    have hy : 0 < 1 + a * (1 - τ) := by nlinarith
    rw [pow_succ, pow_succ]
    nlinarith [mul_lt_mul_of_pos_right ih hy,
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hτ0.le) (sub_nonneg.2 hτ1.le)) (sub_nonneg.2 hx)]

/-- **The value of postponing a tax (clean).** A tax `τ g` paid at date `n` instead of `k < n` is worth strictly less
when the normal return is positive. -/
theorem deferral_value {R τ g : ℝ} (hR : 1 < R) (hτg : 0 < τ * g) {k n : ℕ} (hkn : k < n) :
    τ * g / R ^ n < τ * g / R ^ k :=
  div_lt_div_of_pos_left hτg (pow_pos (by linarith) k) (pow_lt_pow_right₀ hR hkn)

/-- **The timing option (clean; Constantinides 1983).** Where the holder chooses when to realize, it realizes at the
date `k ≤ n` at which the discounted price `D` is lowest. If the path dips anywhere below its end value, the tax so
chosen is worth strictly less than the tax of marking to market to date `n`. Selective realization is a tax-timing
option that marking to market removes. -/
theorem timing_option (D : ℕ → ℝ) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (h : ∃ j ≤ n, D j < D n) :
    ∃ k ≤ n, (∀ j ≤ n, D k ≤ D j) ∧ τ * (D k - D 0) < τ * (D n - D 0) := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (range (n + 1)) D ⟨n, Finset.mem_range.2 (by omega)⟩
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), fun j hj => hmin j (Finset.mem_range.2 (by omega)), ?_⟩
  obtain ⟨j, hj, hjn⟩ := h
  have : D k < D n := lt_of_le_of_lt (hmin j (Finset.mem_range.2 (by omega))) hjn
  exact mul_lt_mul_of_pos_left (by linarith) hτ

/-- **Straddles (clean).** Two offsetting positions, one ending with a loss `d` and one with a gain `d`: no economic
income. Under realization of the whole gain without interest, realizing the losing leg now and the winning leg after
`n` periods is worth `τ d (1 - 1/Rⁿ)` to the holder, strictly positive when `R > 1`, `n ≥ 1`, `τ d > 0`. -/
theorem straddle_defers {R τ d : ℝ} (hR : 1 < R) (hτd : 0 < τ * d) {n : ℕ} (hn : 1 ≤ n) :
    0 < τ * d - τ * d / R ^ n := by
  have h1 : 1 < R ^ n := one_lt_pow₀ hR (by omega)
  have : τ * d / R ^ n < τ * d := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- The tax on a short position opened at date `k` (receiving `P k`) and closed at `k + m` (paying `P (k+m)`), on the
compounded basis: `τ (R^m P k - P (k+m))`, paid at `k + m`, is worth `τ (P k / R^k - P (k+m) / R^(k+m))`. -/
theorem short_pv {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ) :
    τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) = τ * (P k / R ^ k - P (k + m) / R ^ (k + m)) := by
  have h1 : R ^ k ≠ 0 := pow_ne_zero _ hR
  have h2 : R ^ m ≠ 0 := pow_ne_zero _ hR
  rw [pow_add]; field_simp

/-- **A hedge is worth, in tax, a sale (clean).** With the compounded basis, holding an asset bought at date 0 to
`k + m` and shorting it from `k` to `k + m` (a constructive sale, "short against the box") bears tax worth exactly
`τ (P k / R^k - P 0)`, the tax of selling at `k`. No constructive-sale rule is needed. -/
theorem hedge_equals_sale {R : ℝ} (hR : R ≠ 0) (τ : ℝ) (P : ℕ → ℝ) (k m : ℕ) :
    τ * (P (k + m) - R ^ (k + m) * P 0) / R ^ (k + m) + τ * (R ^ m * P k - P (k + m)) / R ^ (k + m) =
      τ * (P k - R ^ k * P 0) / R ^ k := by
  rw [realization_pv hR, short_pv hR, realization_pv hR]; ring

end Timing

/-! ## 3. Debt, equity and derivatives -/

section Classes

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
/-- **Leverage is neutral under the excess base (every investor).** A position of price `P` financed with `b` borrowed
at the normal return has the excess base `(X - R b) - R (P - b)`, equal in every state to the unlevered position's
`X - R P`: interest is the normal return and is neither taxed to the lender nor deducted by the borrower. -/
theorem leverage_neutral (R P b : ℝ) (X : σ → ℝ) (s : σ) :
    (X s - R * b) - R * (P - b) = excess R P X s := by
  unfold excess; ring

/-- **Leverage arbitrage under an income tax (clean).** Gains taxed at `τg` with full offset, interest deducted at
`τi`. A fair position of price `b` fully borrowed at the normal return bears a tax worth
`(τg - τi) b (R - 1)/R`: negative when `τg < τi`, `b > 0`, `R > 1`, and as large as the borrowing. This is the
arbitrage that interest-limitation rules (IRC § 163(j), EStG § 4h) patch. -/
theorem incomeTax_leverage {q : σ → ℝ} {R : ℝ} (hR : R ≠ 0) (hq : ∑ s, q s * R = 1) (τg τi : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => τg * (X s - valueOf q X)) - τi * (R - 1) * valueOf q X / R =
      (τg - τi) * valueOf q X * (R - 1) / R := by
  rw [incomeTax_value hR hq]; ring

/-- The arbitrage is strict: with `τg < τi`, `R > 1` and a positive price, the levered position's tax is worth less
than nothing. -/
theorem incomeTax_leverage_neg {τg τi b R : ℝ} (hτ : τg < τi) (hb : 0 < b) (hR : 1 < R) :
    (τg - τi) * b * (R - 1) / R < 0 := by
  apply div_neg_of_neg_of_pos _ (by linarith)
  have : (τg - τi) * b < 0 := mul_neg_of_neg_of_pos (by linarith) hb
  nlinarith

/-- **Classification cannot be exploited in value under the excess base (clean).** A portfolio of fairly priced
instruments `X i`, each taxed on its excess payoff at a rate `τ i` set by its legal class (debt, equity, option,
swap), bears a tax worth nothing in total, whatever the rates: the legal form of a fair instrument does not change
the value of its tax. -/
theorem classes_free {ι : Type*} (I : Finset ι) {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (τ : ι → ℝ)
    (X : ι → σ → ℝ) :
    ∑ i ∈ I, valueOf q (fun s => τ i * excess R (valueOf q (X i)) (X i) s) = 0 := by
  exact Finset.sum_eq_zero (fun i _ => risk_premium_untaxed hq (τ i) (X i))

end Classes

/-! ## 4. Carried interest -/

section Carry

variable {σ : Type*} [Fintype σ]

/-- **The Lex rule for a profit share received for services (clean; Fleischer 2008).** The share pays `X` and is worth
`v = valueOf q X` at grant. Under the Lex rule its value is earnings, taxed at the marginal earnings rate `te`, and the
basis is `v`; only the excess over the normal return on `v` is a gain, taxed at `tg`. The manager's position after tax
is worth `(1 - te) v`: what a salary of `v` leaves. The form of the pay does not change its tax. -/
theorem carry_lex {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (te tg : ℝ) (X : σ → ℝ) :
    valueOf q X - te * valueOf q X - valueOf q (fun s => tg * excess R (valueOf q X) X s) =
      (1 - te) * valueOf q X := by
  rw [risk_premium_untaxed hq]; ring

/-- Taxed as a capital gain on a zero basis (the US, German and French treatment of carried interest in substance), the
share is worth `(1 - tg) v` after tax. -/
theorem carry_capital {q : σ → ℝ} {R : ℝ} (tg : ℝ) (X : σ → ℝ) :
    valueOf q X - valueOf q (fun s => tg * excess R 0 X s) = (1 - tg) * valueOf q X := by
  have : (fun s => tg * excess R 0 X s) = fun s => tg * X s := by
    funext s; unfold excess; ring
  rw [this, valueOf_smul]; ring

/-- **Conversion (clean).** The gain from receiving pay as a profit share taxed as a capital gain rather than as
earnings is `(te - tg) v`: positive exactly when gains are taxed below earnings. -/
theorem carry_conversion {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (te tg : ℝ) (X : σ → ℝ) :
    (valueOf q X - valueOf q (fun s => tg * excess R 0 X s)) -
      (valueOf q X - te * valueOf q X - valueOf q (fun s => tg * excess R (valueOf q X) X s)) =
        (te - tg) * valueOf q X := by
  rw [carry_capital (R := R), carry_lex hq]; ring

/-- **Taxing the share when paid equals taxing its value at grant (clean).** Earnings tax at `te` on the payoff when it
is paid, with interest at the normal return from the grant, is worth `te v`, the tax on the value at grant: no
valuation at grant is needed. -/
theorem carry_at_realization (q : σ → ℝ) (te : ℝ) (X : σ → ℝ) :
    valueOf q (fun s => te * X s) = te * valueOf q X :=
  valueOf_smul q X te

end Carry

/-! ## 5. From the veil -/

section Veil

/-- The group surplus when a being can save the tax `sv` by restructuring at a real cost `k`: it restructures exactly
when the saving exceeds the cost (I1), and then the group loses `k` (the tax saved is a transfer). -/
noncomputable def structSurplus (S k sv : ℝ) : ℝ := if k < sv then S - k else S

/-- **A rate difference that pays a being to restructure destroys the cost of restructuring (clean).** With a neutral
base (no saving, `sv = 0`) the surplus is `S`; with a saving above a positive cost it is `S - k < S`. -/
theorem structures_lowers_surplus {S k sv : ℝ} (hk : 0 < k) (hsv : k < sv) :
    structSurplus S k 0 = S ∧ structSurplus S k sv < S := by
  unfold structSurplus
  refine ⟨by simp only [show ¬ k < 0 by linarith, ite_false], ?_⟩
  simp only [hsv, ite_true]; linarith

variable {W : World} {C : Contract W}

/-- **No law that pays beings to restructure economically identical positions is justified (every chooser, given
transfers).** Let `l` treat two economically identical positions differently, so that beings in the group spend the
real cost `k > 0` restructuring, and let the feasible law `l'` tax them by one base and otherwise agree (the group's
total welfare under each is its surplus plus the same remainder; beings outside the group no worse off). If lump-sum
transfers within the group are feasible, `l` is not justified. -/
theorem Justified.no_costly_structuring [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {l l' : C.Law} {S k : ℝ} (hk : 0 < k) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (S - k) = total C G l' s - S) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight hTr (by linarith) hl' hout hacc

end Veil

/-! ## 6. Models: the premises consistent, and needed

Two equally priced states, `q = (1/4, 1/4)`, normal gross return `R = 2`. A stock pays `(4, 0)`; a call at strike 1
pays `(3, 0)`; a put at strike 1 pays `(0, 1)`; a bond pays `(1, 1)`. -/

namespace Models

/-- The state prices of the two-state model: `1/4` each. -/
noncomputable def q : Fin 2 → ℝ := fun _ => 1 / 4

/-- The stock: `4` in state 0, `0` in state 1. -/
noncomputable def stock : Fin 2 → ℝ := ![4, 0]

/-- The call at strike 1: `3` in state 0, `0` in state 1. -/
noncomputable def call : Fin 2 → ℝ := ![3, 0]

/-- The put at strike 1: `0` in state 0, `1` in state 1. -/
noncomputable def put : Fin 2 → ℝ := ![0, 1]

/-- The bond: `1` in each state. -/
noncomputable def bond : Fin 2 → ℝ := ![1, 1]

/-- **NORMAL is consistent.** In the model one unit in each state is worth `1/2 = 1/R` with `R = 2`. -/
theorem q_normal : ∑ s, q s * 2 = 1 := by
  simp [q]; norm_num

/-- **FAIR is consistent, and the prices.** The stock is worth 1, the call `3/4`, the put `1/4`, the bond `1/2`. -/
theorem stock_fair : valueOf q stock = 1 ∧ valueOf q call = 3 / 4 ∧ valueOf q put = 1 / 4 ∧
    valueOf q bond = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [valueOf, q, stock, call, put, bond, Fin.sum_univ_two] <;> norm_num

/-- **Put–call parity in the model.** Stock plus put less call pays the bond in every state. -/
theorem parity (s : Fin 2) : stock s + put s - call s = bond s := by
  fin_cases s <;> norm_num [stock, put, call, bond]

/-- **FAIR is needed for `risk_premium_untaxed`: rents are taxed.** Bought at `1/2` (below its value 1), the stock's
excess tax at `τ = 1/2` is worth `1/4 > 0`. -/
theorem rent_taxed : valueOf q (fun s => (1 / 2 : ℝ) * excess 2 (1 / 2) stock s) = 1 / 4 := by
  rw [excessTax_value q_normal, stock_fair.1]; norm_num

/-- **FULL LOSS OFFSET is needed.** The fairly priced stock (price 1, excess payoff `(2, -2)`) bears an offset tax at
`1/2` worth 0, but a tax at `1/2` on gains only worth `1/4 > 0`: a tax on bearing risk. -/
theorem no_offset_bites :
    valueOf q (fun s => (1 / 2 : ℝ) * excess 2 1 stock s) = 0 ∧
      valueOf q (fun s => (1 / 2 : ℝ) * max (excess 2 1 stock s) 0) = 1 / 4 := by
  constructor
  · rw [excessTax_value q_normal, stock_fair.1]; norm_num
  · simp [valueOf, q, excess, stock, Fin.sum_univ_two]; norm_num

/-- **Classification arbitrage under an income tax.** The synthetic bond (stock plus put less call) costs `1/2`, as the
bond does, and pays the same. Under an income tax (gains taxed with full offset) at `1/2` on stock and bond and `0` on
options, the synthetic bond's tax is worth `1/4` and the bond's `1/8`: economically identical positions, different
taxes. Under the excess base both are worth 0 (`classes_free`). -/
theorem parity_income_arbitrage :
    (1 / 2 : ℝ) * valueOf q stock * (2 - 1) / 2 + 0 * (valueOf q put - valueOf q call) * (2 - 1) / 2 = 1 / 4 ∧
      (1 / 2 : ℝ) * valueOf q bond * (2 - 1) / 2 = 1 / 8 ∧
      valueOf q stock + valueOf q put - valueOf q call = valueOf q bond := by
  obtain ⟨h1, h2, h3, h4⟩ := stock_fair
  rw [h1, h2, h3, h4]; norm_num

end Models

end Lex.TaxFinance
