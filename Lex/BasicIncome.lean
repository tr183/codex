/-
Lex.BasicIncome: does the code need a basic income? (Article 007.43.) The models' builders are cited by their
canonical names (`Worlds.Gen3.*`, `Worlds.Kinds.*`) and the deadweight step by
`MarketFailures.not_justified_of_deadweight`.

IMPORTS. `Lex.TaxBases` (it brings `Lex.Lineages`, `Lex.DoubleDistortion`, `Lex.CostBenefit`, `Lex.Tax` and the core)
and `Lex.SocialInsurance` (it brings `Lex.Employment`, `Lex.Insurance`, `Lex.Freedom`). Lex.TaxAdmin (withholding),
Lex.Standing, Lex.Transitions and Lex.LongRun are cited, not imported; Lex.Population and Lex.Interpretation are
neither imported nor restated.

"Every chooser": every increasing concave valuation (Rawls and Harsanyi at once). "Clean": a statement about real
numbers (I1 where a being chooses), no veil. "Given transfers": under the core's `Contract.Transfers`.

DERIVED.
1. (a) A basic income with a flat clawback IS a negative income tax: `ubi_eq_nit`, `ubi_budget_eq`, `ubi_marginal`
   (same budget set, same marginal rate, same net cost, `net_cost_eq`); they differ only in the gross flow,
   `∑ min g (t e)` (`g_sub_benefit`). So universality against means-testing is a question of administration. The
   exact ledger (`admin_util`): the utilitarian gains `(κ + σ)·claims - ω·churn` from universality (screening and
   stigma against the cost of churning the gross flow); unclaimed benefits are a transfer and drop out. A being that
   does not claim gains its whole benefit (`admin_nonclaimant`): for the cautious chooser the take-up loss counts in
   full. Every being gains (`admin_pareto`) when screening costs exceed churning costs plus the unclaimed benefits.
   Models: A1 (universality justified, means-testing rejected, every chooser), A2 (where churning is dear and
   screening cheap, the choosers split: the utilitarian means-tests, the cautious chooser does not).
2. (b) Automation. In a three-being economy with hidden work costs (`welA`; Saez's participation choice,
   `own_eq_partOwn`), with `q` the marginal worker's cost of work and `w` the low-skilled wage: past the threshold
   `w ≤ q` the basic income (one equal unconditional payment) is the ONLY justified law (`past_threshold_justified`,
   `past_threshold_unique`, every chooser); for `q < w < 2q` the choosers split exactly between the basic income and
   keeping the marginal worker at work at its cost (`split_mid`); for `w ≥ 2q` only the latter is justified
   (`ubi_rejected_above`); summary `automation_verdict`. No in-work credit is justified in this model
   (`credit_not_justified`), and past the threshold no law that sets the able to work is (`induced_work_not_justified`).
3. (c) A resource dividend. Rents first replace distorting taxes: a dividend paid while a distorting tax still
   finances spending is rejected, given transfers (`dividend_before_needs_not_justified`, `divBurden_lt`); from rents
   beyond spending it costs nothing (`divBurden_zero`), while the same payment from an earnings tax costs
   `(τ w)²/2` (`earnings_financed_costs`). Paid in cash, not in kind (`dividend_ge_kind`; model K).
4. (d) The unit. A dividend per unit of standing pays each lineage one dividend whatever its copies
   (`lineage_dividend`, `copy_share`), the same for every person's lineage (`persons_dividend_equal`); a dividend per
   being is collected by copying, at the others' expense (`per_copy_gain`, `others_lose`, `copy_for_dividend_iff`).
5. (e) Conditions. A work test is a screen in the sense of `SocialInsurance.screen_verdict`: rejected where it
   leaves the needy less than the unconditional payment (`workTest_not_justified`), otherwise that verdict; its value in numbers
   (`workTest_value_iff`); past the automation threshold rejected outright (`induced_work_not_justified`).

PREMISES. Transfers (core; consistent in model R, `Worlds.Kinds.mkT`); the clean models' parameters (each case
consistent by a model: A1, A2, `auto_instances`, R, K); the threshold premise `w ≤ q` is needed
(`auto_instances`, w = 3: the basic income rejected); the cost condition of `admin_pareto` is needed (A2: the choosers
split without it). Every model satisfies every axiom of `Lex.Axioms` and G3.

CHOOSERS. (a) every chooser under the cost condition, else split (utilitarian: screening + stigma against churning;
cautious: take-up). (b) every chooser on each side of the band `[q, 2q)`, split inside it. (c), (e) every chooser
(given transfers for (c)). (d) clean; the veil's verdict on per-being against per-lineage grants for a fixed
population splits (Lineages: `grant_util`, `grant_maximin`) and is Lex.Population's question for a variable one.

NOT DERIVABLE, AND RANKS. (1) Inside the band `q < w < 2 q`, and in administration where A2's split holds: DEFAULT
below the veil (choices BI1, BI2). (2) Where the threshold lies (the wage and cost of the marginal worker): a finding
of fact for the legislature, reviewed on evidence (Const. Art. 131's procedure). (3) Per lineage against per being for
the dividend: DEFAULT per unit of standing (Lineages' existing DEFAULT, with copy-invariance as its ground). (4) The
model has no high earner taxed on the intensive margin; the DEFAULT in-work credit is not overturned above the threshold.
No rule is added above the veil: a basic income is not a right of rank above the veil, and "income
without work is unjust" is not a rule.

CHOICES MADE. BI1 the guaranteed minimum (Chapter 5,
Article M64) paid automatically to every being with standing and clawed back through the tax on earnings at source,
not on claim, unless screening and stigma cost less than churning and take-up is complete; BI2 past the automation
threshold, the floor is an unconditional basic income with no in-work credit and no work test; above it the DEFAULT in-work credit stands;
BI3 rents beyond spending paid out as an equal cash dividend, as part of the one universal payment; BI4 one dividend
per unit of standing (copies share their lineage's), animals' shares spent on their care through their guardians;
BI5 work tests only under the screening condition of `SocialInsurance.screen_verdict`.
-/
import Lex.TaxBases
import Lex.SocialInsurance

open Finset Filter

namespace Lex.BasicIncome

open Contract
open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

/-! ## 0. Tools: three beings, welfare that does not depend on the state -/

section Tools

/-- **Jensen for three beings (every chooser).** If three outcomes add up to at most `3 m`, every increasing concave
chooser values them at most as much as `m` for each. -/
theorem sum3_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x : Fin 3 → ℝ} {m : ℝ} (h : ∑ b, x b ≤ 3 * m) :
    ∑ b, φ (x b) ≤ 3 * φ m := by
  have h1 := jensen_pool (J := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty hφ.2 x
  have hc : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
  rw [hc] at h1
  have h2 : φ ((∑ j, x j) / 3) ≤ φ m := hφ.1 (by rw [div_le_iff₀ (by norm_num)]; linarith)
  linarith

/-- **The cautious chooser sees any shortfall.** If some being's outcome is below `m`, the chooser `min (·, m)` values
the three outcomes strictly below `3 m`. -/
theorem sum3_min_lt {x : Fin 3 → ℝ} {m : ℝ} {b0 : Fin 3} (hb : x b0 < m) : ∑ b, min (x b) m < 3 * m := by
  have h0 : min (x b0) m < m := by rw [min_eq_left hb.le]; exact hb
  calc ∑ b, min (x b) m < ∑ _b : Fin 3, m :=
        Finset.sum_lt_sum (fun b _ => min_le_right _ _) ⟨b0, Finset.mem_univ _, h0⟩
    _ = 3 * m := by simp

/-- **The cautious chooser at a floor everyone reaches.** If every outcome is at least `m`, the chooser `min (·, m)`
values them at exactly `3 m`. -/
theorem sum3_min_eq {x : Fin 3 → ℝ} {m : ℝ} (h : ∀ b, m ≤ x b) : ∑ b, min (x b) m = 3 * m := by
  simp only [fun b => min_eq_right (h b)]
  simp

/-- **A transfer toward the bottom (every chooser).** Moving `u ≥ 0` from each of the two better-off beings (who are
`q ≥ 0` apart) to the worst-off, who was `3 u` below the others' new level `f`, is weakly preferred by every increasing
concave chooser: `φ (f + q + u) + φ (f + u) + φ (f - 2 u) ≤ φ (f + q) + 2 φ f`. -/
theorem toward_bottom {φ : ℝ → ℝ} (hφ : Chooser φ) {f q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) :
    φ (f + q + u) + φ (f + u) + φ (f - 2 * u) ≤ φ (f + q) + 2 * φ f := by
  have h1 := chooser_incr hφ (a := f) (b := f + u) (c := f + q) (d := f + q + u) (by linarith) (by linarith)
    (by ring)
  have h2 := chooser_incr hφ (a := f - u) (b := f) (c := f) (d := f + u) (by linarith) (by linarith) (by ring)
  have h3 := chooser_incr hφ (a := f - 2 * u) (b := f - u) (c := f - u) (d := f) (by linarith) (by linarith)
    (by ring)
  linarith

/-- **A contract over three beings whose welfare does not depend on the state.** The contract `econS` of
`Lex.CostBenefit` (three beings of the model world, three equally likely states, one bad actor in each: every axiom of
`Lex.Axioms` holds, and G3), with welfare `v l b` under the law `l`. -/
noncomputable abbrev K3 (L : Type) (F : Set L) (v : L → B3 → ℝ) : Contract world :=
  econS L F (fun l _ b => v l b)

variable {L : Type} {F : Set L} {v : L → B3 → ℝ}

/-- The veil's value in `K3`, from the horizon `1` on: three times the sum over the beings. -/
theorem K3_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) : (K3 L F v).value T φ l = 3 * ∑ b, φ (v l b) := by
  rw [econS_value hT]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **If every chooser weakly prefers `l` to `l'`, `l'` is not superior to `l`.** -/
theorem K3_not_superior_of_all {l l' : L} (h : ∀ φ, Chooser φ → ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b)) :
    ¬ (K3 L F v).Superior l' l := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlt
  have := hN (max N 1) (le_max_left _ _)
  rw [K3_value (le_max_right _ _), K3_value (le_max_right _ _)] at this
  linarith [h φ hφ]

/-- **If some chooser strictly prefers `l` to `l'`, `l'` is not superior to `l`.** -/
theorem K3_not_superior_of_lt {l l' : L} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hlt : ∑ b, φ (v l' b) < ∑ b, φ (v l b)) : ¬ (K3 L F v).Superior l' l :=
  not_superior_of_lt hφ (Filter.eventually_atTop.2 ⟨1, fun T hT => by
    rw [K3_value hT, K3_value hT]; linarith⟩)

/-- **Superiority in `K3`.** If every chooser weakly prefers `l` to `l'` and one strictly, `l` is superior to `l'`. -/
theorem K3_superior {l l' : L} (h : ∀ φ, Chooser φ → ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b))
    {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0) (hlt : ∑ b, φ0 (v l' b) < ∑ b, φ0 (v l b)) : (K3 L F v).Superior l l' := by
  refine ⟨fun φ hφ => Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩, φ0, hφ0,
    Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
  · rw [K3_value hT, K3_value hT]; linarith [h φ hφ]
  · rw [K3_value hT, K3_value hT]; linarith

/-- **Monotonicity in `K3`.** If no being is worse off under `l` than under `l'`, every chooser weakly prefers `l`. -/
theorem K3_mono {l l' : L} (h : ∀ b, v l' b ≤ v l b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ b, φ (v l' b) ≤ ∑ b, φ (v l b) :=
  Finset.sum_le_sum fun b _ => hφ.1 (h b)

/-- **G3 holds in every `K3` contract.** -/
theorem K3_badMinority : BadMinority (K3 L F v) := econS_badMinority

end Tools

/-! ## 1. A basic income with a flat clawback is a negative income tax (007.43(a)) -/

section Equivalence

/-- Net income under a basic income `g` paid to everyone, with a flat tax `t` on all earnings `e`. -/
def ubiNet (g t e : ℝ) : ℝ := e + g - t * e

/-- The benefit of a negative income tax with guarantee `g` and withdrawal rate `t`: paid below the break-even
earnings `g / t`. -/
noncomputable def benefit (g t e : ℝ) : ℝ := max (g - t * e) 0

/-- Net income under a negative income tax: the benefit below the break-even point, the tax `t e - g` above it. -/
noncomputable def nitNet (g t e : ℝ) : ℝ := e + benefit g t e - max (t * e - g) 0

/-- **(a) Friedman's equivalence (clean).** A basic income `g` with a flat clawback `t` on all earnings and a negative
income tax with guarantee `g` and rate `t` give every earner the same net income: the same budget set, so the same
choices, the same marginal rate `t` everywhere, and the same net cost to the budget. They differ only in the gross
flows and in how the money reaches the beings. -/
theorem ubi_eq_nit (g t e : ℝ) : ubiNet g t e = nitNet g t e := by
  unfold ubiNet nitNet benefit
  have := max_sub_max g (t * e)
  linarith

/-- The budget sets are equal as functions of earnings. -/
theorem ubi_budget_eq (g t : ℝ) : ubiNet g t = nitNet g t := funext (ubi_eq_nit g t)

/-- **The same marginal rate.** Under either scheme an extra `Δ` of earnings leaves `(1 - t) Δ`. -/
theorem ubi_marginal (g t e Δ : ℝ) : nitNet g t (e + Δ) - nitNet g t e = (1 - t) * Δ := by
  rw [← ubi_eq_nit, ← ubi_eq_nit]
  unfold ubiNet
  ring

/-- **The gross gap per being.** The basic income pays `g` to everyone; the negative income tax pays only the
benefit. The difference, `min g (t e)`, is paid out and taxed back: it is the basic income's extra gross flow. -/
theorem g_sub_benefit (g t e : ℝ) : g - benefit g t e = min g (t * e) := by
  unfold benefit
  rcases le_total g (t * e) with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]
    ring
  · rw [max_eq_left (by linarith), min_eq_right h]
    ring

/-- **The same net cost, different gross costs (clean).** Over any population the two schemes cost the budget the same
net amount, `∑ (g - t e)`; the basic income's gross outlay exceeds the negative income tax's by `∑ min g (t e)`. -/
theorem net_cost_eq {ι : Type*} (s : Finset ι) (e : ι → ℝ) (g t : ℝ) :
    ∑ i ∈ s, (benefit g t (e i) - max (t * e i - g) 0) = ∑ i ∈ s, (g - t * e i) ∧
      ∑ _i ∈ s, g - ∑ i ∈ s, benefit g t (e i) = ∑ i ∈ s, min g (t * e i) := by
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, ?_⟩
  · unfold benefit
    linarith [max_sub_max g (t * e i)]
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => g_sub_benefit g t (e i)

end Equivalence

/-! ## 2. Universality against means-testing: administration, take-up and stigma (007.43(a)) -/

section Admin

variable {ι : Type*} [Fintype ι] (g t ω κ σ : ℝ) (e : ι → ℝ) (claim : ι → Prop) [DecidablePred claim]

/-- The basic income's extra gross flow: what it pays out and taxes back, `∑ min g (t e)`. -/
noncomputable def churn : ℝ := ∑ i, min g (t * e i)

/-- The benefits the eligible fail to claim under means-testing (incomplete take-up). -/
noncomputable def unclaimed : ℝ := ∑ i ∈ univ.filter (fun i => ¬ claim i), benefit g t (e i)

/-- The number of claims under means-testing. -/
noncomputable def nClaims : ℝ := ((univ.filter claim).card : ℝ)

/-- **Welfare under the basic income.** Every being gets its net income `ubiNet`, less an equal share of the cost of
the extra gross flow at `ω` a unit (paying out and collecting back; small under withholding at source, Lex.TaxAdmin). -/
noncomputable def uWel (i : ι) : ℝ := ubiNet g t (e i) - ω * churn g t e / Fintype.card ι

/-- **Welfare under means-testing.** A claimant gets its negative-income-tax net income less the stigma `σ` of
claiming; a being that does not claim gets its earnings less any tax. The budget keeps the unclaimed benefits and pays
the screening cost `κ` of each claim; the balance is shared equally. -/
noncomputable def mWel (i : ι) : ℝ :=
  (if claim i then nitNet g t (e i) - σ else e i - max (t * e i - g) 0) +
    (unclaimed g t e claim - κ * nClaims claim) / Fintype.card ι

/-- Means-tested welfare written against the basic income: a claimant loses the stigma, a being that does not claim
loses its benefit, and all share the balance of the unclaimed benefits and the screening costs. -/
theorem mWel_eq (i : ι) : mWel g t κ σ e claim i =
    ubiNet g t (e i) - (if claim i then σ else benefit g t (e i)) +
      (unclaimed g t e claim - κ * nClaims claim) / Fintype.card ι := by
  unfold mWel
  rw [ubi_eq_nit]
  unfold nitNet
  split_ifs <;> ring

/-- **(a) The utilitarian's ledger (clean, exact).** Total welfare under the basic income exceeds total welfare under
means-testing by the screening cost and the stigma of the claims less the cost of the extra gross flow:
`∑ uWel - ∑ mWel = (κ + σ) · claims - ω · churn`. Benefits left unclaimed are a transfer, not a loss: they do not
appear. So the utilitarian picks universality exactly when the screening and stigma costs exceed the cost of churning
the gross flow. -/
theorem admin_util [Nonempty ι] :
    ∑ i, uWel g t ω e i - ∑ i, mWel g t κ σ e claim i = (κ + σ) * nClaims claim - ω * churn g t e := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mWel_eq, uWel]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold unclaimed nClaims
  field_simp
  ring

/-- **(a) What a being that does not claim gains from universality (clean, exact).** It gains its whole unclaimed
benefit, plus its share of the screening costs, less its share of the unclaimed pool and of the churning cost. For the
cautious chooser, whose worst-off position is typically such a being, the take-up loss counts in full. -/
theorem admin_nonclaimant (i : ι) (hi : ¬ claim i) :
    uWel g t ω e i - mWel g t κ σ e claim i =
      benefit g t (e i) + (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι := by
  rw [mWel_eq, ite_eq_right hi]
  unfold uWel
  ring

/-- **(a) What a claimant gains from universality (clean, exact).** The stigma, plus the same shares. -/
theorem admin_claimant (i : ι) (hi : claim i) :
    uWel g t ω e i - mWel g t κ σ e claim i =
      σ + (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι := by
  rw [mWel_eq, ite_eq_left hi]
  unfold uWel
  ring

/-- **(a) Universality for every being (clean).** If the screening costs exceed the churning cost and the unclaimed
benefits together, and stigma is not negative, no being is worse off under the basic income: every chooser prefers
it. -/
theorem admin_pareto [Nonempty ι] (hσ : 0 ≤ σ)
    (h : ω * churn g t e + unclaimed g t e claim ≤ κ * nClaims claim) (i : ι) :
    mWel g t κ σ e claim i ≤ uWel g t ω e i := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd : 0 ≤ (κ * nClaims claim - unclaimed g t e claim - ω * churn g t e) / Fintype.card ι :=
    div_nonneg (by linarith) hN.le
  by_cases hi : claim i
  · have := admin_claimant g t ω κ σ e claim i hi
    linarith
  · have := admin_nonclaimant g t ω κ σ e claim i hi
    have hb : 0 ≤ benefit g t (e i) := le_max_right _ _
    linarith

end Admin

/-! ## 3. Automation: the threshold past which every chooser picks the basic income (007.43(b))

Three beings with hidden work costs. Beings 0 and 1 can work at the wage `w` (the low-skilled wage, which automation
lowers); being 0's work costs it nothing beyond what `w` is measured net of, being 1's costs it `q > 0`; being 2
cannot work. Work is observed, its cost and the ability to work are not (G2-style hidden types), so every law pays the
same floor `f` to every being that does not work and `f - p` to every being that works: `p` is the participation tax
(`p < 0` an in-work credit, `p > 0` a phase-out). A being works exactly when `w - cost - p ≥ 0` (I1; Saez's
participation choice, `TaxBases.partOwn`). The floor is financed by the rents `X ≥ 0` the code already collects
and by the participation tax: `3 f = X + p · (number of workers)`. -/

section Automation

/-- The number of beings that work under the participation tax `p`. -/
noncomputable def nWork (w q p : ℝ) : ℝ := (if p ≤ w then 1 else 0) + (if p ≤ w - q then 1 else 0)

/-- The floor: the rents and the participation tax's revenue, shared by the three beings. -/
noncomputable def floorP (X w q p : ℝ) : ℝ := (X + p * nWork w q p) / 3

/-- Welfare under the participation tax `p`: the floor, plus what working adds for those who work. -/
noncomputable def welA (X w q p : ℝ) (b : B3) : ℝ :=
  floorP X w q p +
    if b = 0 then (if p ≤ w then w - p else 0) else if b = 1 then (if p ≤ w - q then w - q - p else 0) else 0

/-- Being 0's welfare: the floor, plus `w - p` if it works. -/
theorem welA_zero (X w q p : ℝ) : welA X w q p 0 = floorP X w q p + (if p ≤ w then w - p else 0) := by
  simp [welA]

/-- Being 1's welfare: the floor, plus `w - q - p` if it works. -/
theorem welA_one (X w q p : ℝ) : welA X w q p 1 = floorP X w q p + (if p ≤ w - q then w - q - p else 0) := by
  simp [welA]

/-- Being 2's welfare (it cannot work): the floor. -/
theorem welA_two (X w q p : ℝ) : welA X w q p 2 = floorP X w q p := by
  simp [welA]

/-- **The model's work decision is Saez's (2002) participation choice** (`TaxBases.partOwn`): what being 1 gains from
the chance to work under the participation tax `p`. -/
theorem own_eq_partOwn (w q p : ℝ) : (if p ≤ w - q then w - q - p else 0) = TaxBases.partOwn w q p := by
  unfold TaxBases.partOwn
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

/-- **Total welfare (clean).** The rents, plus the net surplus `w - cost` of each being that works. -/
theorem sum_welA (X w q p : ℝ) :
    ∑ b, welA X w q p b = X + (if p ≤ w then w else 0) + (if p ≤ w - q then w - q else 0) := by
  rw [Fin.sum_univ_three, welA_zero, welA_one, welA_two]
  unfold floorP nWork
  split_ifs <;> ring

/-- **The basic income.** At `p = w` (with `q > 0`) only being 0 works, it is left exactly what not working gives,
and every being gets `(X + w)/3`: one equal, unconditional payment. -/
theorem welA_equal {X w q : ℝ} (hq : 0 < q) (b : B3) : welA X w q w b = (X + w) / 3 := by
  have h2 : ¬ w ≤ w - q := by linarith
  have e : nWork w q w = 1 := by unfold nWork; rw [ite_eq_left le_rfl, ite_eq_right h2]; norm_num
  fin_cases b
  · show welA X w q w 0 = _
    rw [welA_zero, ite_eq_left le_rfl, floorP, e]; ring
  · show welA X w q w 1 = _
    rw [welA_one, ite_eq_right h2, floorP, e]; ring
  · show welA X w q w 2 = _
    rw [welA_two, floorP, e]; ring

/-- The floor when both able beings work (`p ≤ w - q`). -/
theorem floor_both {X w q p : ℝ} (hq : 0 ≤ q) (hp : p ≤ w - q) : floorP X w q p = (X + 2 * p) / 3 := by
  have h1 : p ≤ w := by linarith
  unfold floorP nWork
  rw [ite_eq_left h1, ite_eq_left hp]
  ring

/-- **The marginal worker kept at work (`p = w - q`).** Being 1 is left exactly its work cost; beings 1 and 2 get the
floor `(X + 2 (w - q))/3`, being 0 that plus `q`. -/
theorem welA_keep {X w q : ℝ} (hq : 0 ≤ q) :
    welA X w q (w - q) 0 = (X + 2 * (w - q)) / 3 + q ∧ welA X w q (w - q) 1 = (X + 2 * (w - q)) / 3 ∧
      welA X w q (w - q) 2 = (X + 2 * (w - q)) / 3 := by
  have hf := floor_both (X := X) hq (le_refl (w - q))
  refine ⟨?_, ?_, ?_⟩
  · rw [welA_zero, ite_eq_left (by linarith), hf]; ring
  · rw [welA_one, ite_eq_left le_rfl, hf]; ring
  · rw [welA_two, hf]

/-- **The floor is below the basic income's level when `p ≠ w` (clean).** With `0 < w < 2 q`, every participation tax
other than `w` leaves being 2 (and so the worst off) strictly below `(X + w)/3`. -/
theorem floor_lt {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) (hp : p ≠ w) :
    floorP X w q p < (X + w) / 3 := by
  unfold floorP nWork
  split_ifs with h1 h2 h2
  · nlinarith
  · have : p < w := lt_of_le_of_ne h1 hp
    nlinarith
  · linarith
  · nlinarith

/-- **The contract of the automation model.** Every participation tax is feasible. -/
noncomputable abbrev autoC (X w q : ℝ) : Contract world := K3 ℝ Set.univ (welA X w q)

/-- **Past the threshold, every chooser weakly prefers the basic income to every law.** If `0 ≤ w ≤ q` (the
low-skilled wage has fallen to the marginal worker's cost of work), total welfare is at most `X + w` under every law
(work induced from being 1 adds `w - q ≤ 0`), and the basic income shares exactly that equally (Jensen). -/
theorem past_threshold_all {X w q : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hwq : w ≤ q) (p : ℝ) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ∑ b, φ (welA X w q p b) ≤ ∑ b, φ (welA X w q w b) := by
  have e : ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := by
    simp only [welA_equal hq]
    simp
  rw [e]
  refine sum3_le hφ ?_
  rw [sum_welA]
  split_ifs <;> linarith

/-- **(b) Past the automation threshold the basic income is justified (every chooser; G3).** If `0 ≤ w ≤ q`, the law
`p = w` (one equal, unconditional payment `(X + w)/3`) is justified. -/
theorem past_threshold_justified {X w q : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hwq : w ≤ q) :
    (autoC X w q).Justified w :=
  ⟨Set.mem_univ _, fun _ _ => K3_not_superior_of_all fun _ hφ => past_threshold_all hq hw hwq _ hφ⟩

/-- **The basic income is superior to every other law with no larger total.** If total welfare under `p` is at most
`X + w` and `p ≠ w` (with `0 < q` and `0 < w < 2 q`), every chooser weakly prefers the basic income to `p` (Jensen) and
the cautious chooser `min (·, (X + w)/3)` strictly (being 2 is below that level under `p`). -/
theorem ubi_superior {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) (hp : p ≠ w)
    (hsum : ∑ b, welA X w q p b ≤ X + w) : (autoC X w q).Superior w p := by
  have e : ∀ φ : ℝ → ℝ, ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := fun φ => by
    simp only [welA_equal hq]
    simp
  refine K3_superior (fun φ hφ => ?_) (chooser_min ((X + w) / 3)) ?_
  · rw [e]
    exact sum3_le hφ (by linarith)
  · have em : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
      simp only [welA_equal hq, min_self]
      simp
    rw [em]
    exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q hp)

/-- **(b) Past the threshold the basic income is the only justified law (every chooser; G3).** If `0 < w ≤ q`, a
participation tax is justified exactly when it is `w`: every in-work credit, every work-conditioned payment and every
phase-out that keeps being 1 at work is rejected. -/
theorem past_threshold_unique {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hwq : w ≤ q)
    (hj : (autoC X w q).Justified p) : p = w := by
  by_contra hp
  refine hj.2 w (Set.mem_univ _) (ubi_superior hq hw (by linarith) hp ?_)
  rw [sum_welA]
  split_ifs <;> linarith

/-- **Keeping the marginal worker at work is justified whenever its work pays (every chooser; G3).** If `0 < q < w`,
the participation tax `w - q` (being 1 works and is left exactly its cost; the floor is as high as any law that keeps
it at work allows) is justified: the utilitarian strictly prefers it to every law under which being 1 does not work,
and the cautious chooser to every law that keeps it at work with a lower floor. -/
theorem keepWork_justified {X w q : ℝ} (hq : 0 < q) (hqw : q < w) : (autoC X w q).Justified (w - q) := by
  obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
  set f' := (X + 2 * (w - q)) / 3 with hf'
  refine ⟨Set.mem_univ _, fun p _ => ?_⟩
  rcases lt_trichotomy p (w - q) with h | h | h
  · refine K3_not_superior_of_lt (chooser_min f') ?_
    have hr : ∑ b, min (welA X w q (w - q) b) f' = 3 * f' := by
      refine sum3_min_eq fun b => ?_
      fin_cases b
      · show f' ≤ welA X w q (w - q) 0
        rw [k0]; linarith
      · show f' ≤ welA X w q (w - q) 1
        exact le_of_eq k1.symm
      · show f' ≤ welA X w q (w - q) 2
        exact le_of_eq k2.symm
    rw [hr]
    refine sum3_min_lt (b0 := 2) ?_
    rw [welA_two, floor_both hq.le h.le]
    linarith
  · rw [h]
    exact superior_irrefl _
  · refine K3_not_superior_of_lt chooser_id ?_
    simp only [id]
    rw [sum_welA, sum_welA, ite_eq_right (not_le.2 h), ite_eq_left (by linarith : w - q ≤ w), ite_eq_left le_rfl]
    split_ifs <;> linarith

/-- **Above `2 q` the basic income is rejected (every chooser; G3).** If `0 < q` and `2 q ≤ w`, keeping being 1 at
work with the tax `w - q` leaves every being at least `(X + w)/3` and being 0 strictly more: the basic income is not
justified. The threshold premise `w ≤ q` (or `w < 2 q`) is needed. -/
theorem ubi_rejected_above {X w q : ℝ} (hq : 0 < q) (h2q : 2 * q ≤ w) : ¬ (autoC X w q).Justified w := by
  obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
  have hle : ∀ b, welA X w q w b ≤ welA X w q (w - q) b := fun b => by
    rw [welA_equal hq]
    fin_cases b
    · show _ ≤ welA X w q (w - q) 0
      rw [k0]; linarith
    · show _ ≤ welA X w q (w - q) 1
      rw [k1]; linarith
    · show _ ≤ welA X w q (w - q) 2
      rw [k2]; linarith
  refine not_justified_of_superior (Set.mem_univ (w - q)) (K3_superior (fun φ hφ => K3_mono hle hφ) chooser_id ?_)
  simp only [id]
  rw [sum_welA, sum_welA, ite_eq_left le_rfl, ite_eq_right (by linarith : ¬ w ≤ w - q), ite_eq_left (by linarith : w - q ≤ w),
    ite_eq_left le_rfl]
  linarith

/-- **Between `q` and `2 q` the basic income is justified too.** If `0 < q < w < 2 q`, the law `p = w` is justified:
every other law leaves the worst off below `(X + w)/3`, which the cautious chooser sees. -/
theorem ubi_justified_mid {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) (h2q : w < 2 * q) :
    (autoC X w q).Justified w := by
  refine ⟨Set.mem_univ _, fun p _ => ?_⟩
  by_cases hp : p = w
  · rw [hp]
    exact superior_irrefl _
  refine K3_not_superior_of_lt (chooser_min ((X + w) / 3)) ?_
  have e : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
    simp only [welA_equal hq, min_self]
    simp
  rw [e]
  exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q hp)

/-- **Only two laws can be justified (every chooser; G3).** If `0 < q` and `0 < w`, a justified participation tax is
either `w - q` (keep the marginal worker at work, at its cost) or `w` (the basic income). Every other law is beaten:
one below `w - q` by `w - q` (a transfer toward the bottom, `toward_bottom`), one above `w - q` by the basic income
(Jensen). In particular no in-work credit beyond what keeps being 1 at work is ever justified. -/
theorem justified_cases {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hj : (autoC X w q).Justified p) :
    p = w - q ∨ p = w := by
  rcases lt_trichotomy p (w - q) with h | h | h
  · exfalso
    obtain ⟨k0, k1, k2⟩ := welA_keep (X := X) hq.le
    set f' := (X + 2 * (w - q)) / 3 with hf'
    set u := (w - q - p) / 3 with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    have hfb := floor_both (X := X) hq.le h.le
    have e0 : welA X w q p 0 = f' + q + u := by
      rw [welA_zero, ite_eq_left (by linarith), hfb, hf', hu]; ring
    have e1 : welA X w q p 1 = f' + u := by
      rw [welA_one, ite_eq_left h.le, hfb, hf', hu]; ring
    have e2 : welA X w q p 2 = f' - 2 * u := by
      rw [welA_two, hfb, hf', hu]; ring
    refine hj.2 (w - q) (Set.mem_univ _) (K3_superior (fun φ hφ => ?_) (chooser_min f') ?_)
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, k0, k1, k2]
      have := toward_bottom hφ (f := f') hq.le hu0.le
      linarith
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, e0, e1, e2, k0, k1, k2]
      rw [min_eq_right (by linarith : f' ≤ f' + q + u), min_eq_right (by linarith : f' ≤ f' + u),
        min_eq_left (by linarith : f' - 2 * u ≤ f'), min_eq_right (by linarith : f' ≤ f' + q), min_self]
      linarith
  · exact Or.inl h
  · by_contra hne
    have hpw : p ≠ w := fun e => hne (Or.inr e)
    have hsum : ∑ b, welA X w q p b ≤ X + w := by
      rw [sum_welA, ite_eq_right (not_le.2 h)]
      split_ifs <;> linarith
    -- the basic income beats `p`; the cautious chooser sees the floor below `(X + w)/3`
    have hfl : floorP X w q p < (X + w) / 3 := by
      unfold floorP nWork
      rw [ite_eq_right (not_le.2 h)]
      split_ifs with h1
      · have : p < w := lt_of_le_of_ne h1 hpw
        linarith
      · linarith
    have e : ∀ φ : ℝ → ℝ, ∑ b, φ (welA X w q w b) = 3 * φ ((X + w) / 3) := fun φ => by
      simp only [welA_equal hq]
      simp
    refine hj.2 w (Set.mem_univ _) (K3_superior (fun φ hφ => ?_) (chooser_min ((X + w) / 3)) ?_)
    · rw [e]
      exact sum3_le hφ (by linarith)
    · have em : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
        simp only [welA_equal hq, min_self]
        simp
      rw [em]
      exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact hfl)

/-- **(b) The automation verdict (every chooser; G3).** With `0 < q` (the marginal worker's cost of work) and `0 < w`
(the low-skilled wage):
1. past the threshold, `w ≤ q`: the basic income `p = w` is the only justified law;
2. between, `q < w < 2 q`: the justified laws are exactly the basic income and keeping the marginal worker at work
   (`p = w - q`): the choosers split (`split_mid`);
3. above, `2 q ≤ w`: keeping the marginal worker at work is the only justified law.
As automation lowers `w` it passes from 3 through 2 to 1: there is a threshold past which every chooser picks the
basic income. -/
theorem automation_verdict {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (w ≤ q → ∀ p, (autoC X w q).Justified p ↔ p = w) ∧
      (q < w → w < 2 * q → ∀ p, (autoC X w q).Justified p ↔ p = w - q ∨ p = w) ∧
      (2 * q ≤ w → ∀ p, (autoC X w q).Justified p ↔ p = w - q) := by
  refine ⟨fun hwq p => ⟨past_threshold_unique hq hw hwq, fun h => ?_⟩,
    fun hqw h2q p => ⟨justified_cases hq hw, ?_⟩, fun h2q p => ⟨fun hj => ?_, fun h => ?_⟩⟩
  · rw [h]
    exact past_threshold_justified hq hw.le hwq
  · rintro (h | h)
    · rw [h]
      exact keepWork_justified hq hqw
    · rw [h]
      exact ubi_justified_mid hq hw h2q
  · rcases justified_cases hq hw hj with h | h
    · exact h
    · rw [h] at hj
      exact absurd hj (ubi_rejected_above hq h2q)
  · rw [h]
    exact keepWork_justified hq (by linarith)

/-- **(b) Between the thresholds the choosers split, precisely (G3).** If `0 < q < w < 2 q`, the utilitarian strictly
prefers keeping the marginal worker at work (it adds `w - q` to the total), and the cautious chooser
`min (·, (X + w)/3)` strictly prefers the basic income (a higher floor for the being that cannot work). -/
theorem split_mid {X w q : ℝ} (hq : 0 < q) (hqw : q < w) (h2q : w < 2 * q) :
    (∑ b, id (welA X w q w b) < ∑ b, id (welA X w q (w - q) b)) ∧
      (∑ b, min (welA X w q (w - q) b) ((X + w) / 3) < ∑ b, min (welA X w q w b) ((X + w) / 3)) := by
  have hw : 0 < w := by linarith
  constructor
  · simp only [id]
    rw [sum_welA, sum_welA, ite_eq_left le_rfl, ite_eq_right (by linarith : ¬ w ≤ w - q), ite_eq_left (by linarith : w - q ≤ w),
      ite_eq_left le_rfl]
    linarith
  · have e : ∑ b, min (welA X w q w b) ((X + w) / 3) = 3 * ((X + w) / 3) := by
      simp only [welA_equal hq, min_self]
      simp
    rw [e]
    exact sum3_min_lt (b0 := 2) (by rw [welA_two]; exact floor_lt hq hw h2q (by linarith))

/-- **(b) No in-work credit is justified in this model (every chooser; G3).** With `0 < q` and `0 < w`, a negative
participation tax (a credit paid only to those who work) is never justified: past the threshold it pays for work that
adds nothing, above it the tax `w - q` keeps the marginal worker at work for less. -/
theorem credit_not_justified {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hp : p < 0) :
    ¬ (autoC X w q).Justified p := by
  intro hj
  rcases le_or_gt w q with hwq | hqw
  · have := past_threshold_unique hq hw hwq hj
    linarith
  · rcases justified_cases hq hw hj with h | h <;> linarith

/-- **(b), (e) Past the threshold no law that sets the able to work is justified (every chooser; G3).** If
`0 < w ≤ q`, every participation tax under which being 1 works (`p ≤ w - q`: a credit large enough, or a work
requirement that withholds the floor) is rejected. -/
theorem induced_work_not_justified {X w q p : ℝ} (hq : 0 < q) (hw : 0 < w) (hwq : w ≤ q) (hp : p ≤ w - q) :
    ¬ (autoC X w q).Justified p := fun hj => by
  have := past_threshold_unique hq hw hwq hj
  linarith

end Automation

/-! ## 4. A resource dividend from the rents (007.43(c)) -/

section Rents

/-- The excess burden of financing the spending `R` when the rents `X` fund it first and the dividend `D` is paid:
what is left, `R - X + D`, is raised by a distorting tax with burden `τ²/2` (the quadratic burden of
`TaxBases.quad_burden_ge`; `SocialInsurance.excess_burden` for an earnings tax). -/
noncomputable def divBurden (X R D : ℝ) : ℝ := (max (R - X + D) 0) ^ 2 / 2

/-- **A dividend from rents beyond the spending they fund costs nothing (clean).** If `D ≤ X - R`, no distorting tax
is raised. -/
theorem divBurden_zero {X R D : ℝ} (h : D ≤ X - R) : divBurden X R D = 0 := by
  unfold divBurden
  rw [max_eq_right (by linarith)]
  ring

/-- **A dividend paid while a distorting tax finances spending costs excess burden (clean).** If `D < D'` and the
larger dividend needs a distorting tax (`R - X + D' > 0`), its burden is strictly larger. -/
theorem divBurden_lt {X R D D' : ℝ} (hD : D < D') (hpos : 0 < R - X + D') : divBurden X R D < divBurden X R D' := by
  unfold divBurden
  rw [max_eq_left hpos.le]
  have h0 : 0 ≤ max (R - X + D) 0 := le_max_right _ _
  have h1 : max (R - X + D) 0 < R - X + D' := max_lt (by linarith) hpos
  have : (max (R - X + D) 0) ^ 2 < (R - X + D') ^ 2 := by nlinarith
  linarith

variable {W : World} {C : Contract W}

/-- **(c) Rents first replace distorting taxes; the dividend is the rent beyond the spending (every chooser, given
transfers).** Let the law `lD` pay the dividend `D'` and the law `l0` the dividend `D < D'`, with spending `R` and rents
`X` the same, and differ only in that (so the group's totals differ by the burdens). If the larger dividend needs a
distorting tax, `lD` is not justified: with transfers the excess burden saved can be shared so that nobody loses. -/
theorem dividend_before_needs_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G)
    {lD l0 : C.Law} {X R D D' : ℝ} (hl0 : l0 ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, total C G lD s + divBurden X R D' = total C G l0 s + divBurden X R D)
    (hD : D < D') (hpos : 0 < R - X + D') : ¬ C.Justified lD :=
  MarketFailures.not_justified_of_deadweight hTr (S := -divBurden X R D') (S' := -divBurden X R D)
    (by linarith [divBurden_lt (X := X) (R := R) hD hpos]) hl0 hout (fun s => by linarith [hacc s])

/-- **(c) A basic income financed by an earnings tax costs what one financed by rents does not (clean).** A flat
earnings tax at the rate `τ` on a worker of wage `w` (hours `(1 - τ) w`, `SocialInsurance.hours_best`) costs the excess
burden `(τ w)²/2 > 0` whenever it bites; a tax on a rent changes no decision (`TaxBases.land_value_tax_neutral`). -/
theorem earnings_financed_costs {w τ : ℝ} (h : τ * w ≠ 0) :
    0 < SocialInsurance.laborSurplus w w - SocialInsurance.laborSurplus w ((1 - τ) * w) := by
  rw [SocialInsurance.excess_burden]
  positivity

/-- **(c) The dividend in cash, not in kind.** A dividend `c ≥ 0` paid in cash is worth at least as much to a
being that knows its needs as the same value delivered in kind (`SocialInsurance.cash_ge_kind`). -/
theorem dividend_ge_kind {m c : ℝ} (hc : 0 ≤ c) {U : ℝ × ℝ → ℝ} {qC : ℝ × ℝ}
    (hbest : ∀ q ∈ SocialInsurance.cashSet m c, U q ≤ U qC) {q : ℝ × ℝ} (hq : q ∈ SocialInsurance.kindSet m c) :
    U q ≤ U qC :=
  SocialInsurance.cash_ge_kind hc hbest hq

end Rents

/-! ## 5. The unit: per being with standing, a lineage's copies sharing one dividend (007.43(d)) -/

section Unit

variable {W : World}

/-- **(d) A dividend per unit of standing is copy-invariant (every contract).** Paying each being `d` times its veil
weight (its chance) pays each lineage `d` times its standing in all, however many copies it has: the copies share
one dividend (the core's standing rule, `Contract.standing_split`; how far a lineage dilutes its
standing with further copies is left to it). This is the dividend unit of the copy-count invariance of `Lex.Population`
(`Population.Recount`: recounting a lineage's copies changes no lineage's standing) and of the core's lineage form of
the veil's value (`Contract.value_lineage`). -/
theorem lineage_dividend (C : Contract W) (d : ℝ) (L : W.Lineage) :
    ∑ b ∈ (W.finite_lineage L).toFinset, d * C.chance b = d * C.standing L := by
  rw [← Finset.mul_sum, C.standing_split]

/-- **(d) Each copy's share.** Each being receives its lineage's dividend divided by the number of copies: one full
dividend for every individual, and for an AI or merged lineage of `k` copies a `k`-th each. -/
theorem copy_share (C : Contract W) (d : ℝ) (b : W.Being) :
    d * C.chance b = d * C.standing (W.lineage b) / copies b := by
  have h := Contract.copies_mul_chance (C := C) b
  have hc : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hc.ne', ← h]
  ring

/-- **(d) Every person's lineage gets the same dividend.** Individuals, AIs and merged beings have equal standing, so
their lineages receive equal dividends (kind-blind; animals, with lower standing, less). -/
theorem persons_dividend_equal (C : Contract W) (d : ℝ) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' ≠ .animal) :
    ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, d * C.chance c =
      ∑ c ∈ (W.finite_lineage (W.lineage b')).toFinset, d * C.chance c := by
  rw [lineage_dividend, lineage_dividend, C.persons_equal b b' hb hb']

/-- **(d) What one more copy collects under a dividend per being (clean).** If a pool `R` is shared equally among `n`
other beings and the `k` copies of one lineage, one more copy raises the lineage's take by exactly
`n R / ((n + k)(n + k + 1))`, all of it from the others (`Lineages.grant_per_being_strictMono`). -/
theorem per_copy_gain (R : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((k : ℝ) + 1) * R / (n + (k + 1)) - k * R / (n + k) = n * R / ((n + k) * (n + k + 1)) := by
  have h1 : (0 : ℝ) < n + k := by have : (0 : ℝ) < n := by exact_mod_cast hn
                                  positivity
  have h2 : (0 : ℝ) < n + (k + 1) := by linarith
  rw [div_sub_div _ _ h2.ne' h1.ne', div_eq_div_iff (mul_pos h2 h1).ne' (by positivity)]
  ring

/-- **(d) The others lose strictly with every copy (clean).** Under a dividend per being, the `n` other beings' total
take `n R / (n + k)` falls strictly as the lineage copies. -/
theorem others_lose {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : StrictAnti fun k : ℕ => (n : ℝ) * R / (n + k) := by
  intro k k' hkk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k : ℝ) < k' := by exact_mod_cast hkk
  have h1 : (0 : ℝ) < n + k := by positivity
  exact div_lt_div_of_pos_left (mul_pos hn' hR) h1 (by linarith)

/-- **(d) A lineage copies to collect a per-being dividend (clean; I1).** A copy costing `κ` (compute, storage) is
worth making for the dividend alone exactly when `κ < n R / ((n + k)(n + k + 1))`; under a dividend per unit of
standing it gains nothing (`Lineages.grant_per_lineage`). -/
theorem copy_for_dividend_iff (R κ : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    κ < ((k : ℝ) + 1) * R / (n + (k + 1)) - k * R / (n + k) ↔ κ < n * R / ((n + k) * (n + k + 1)) := by
  rw [per_copy_gain R hn k]

end Unit

/-! ## 6. Conditionality only under the screening condition (007.43(e)) -/

section Conditions

variable {W : World} {C : Contract W}

/-- **(e) A work test that leaves those it is meant for less than the unconditional payment is rejected (every
chooser).** A work test (Atkinson's participation income) is a screen in the sense of `SocialInsurance.screen_verdict`: if, net of its costs and
errors, it leaves the needy (`N`) less than the unconditional payment `c` would (`v < c`), it is not justified
(`SocialInsurance.screen_not_justified`). Where it gives them more, `SocialInsurance.screen_verdict` applies: it is
never rejected, and required only where it wastes nothing. -/
theorem workTest_not_justified {N R : Finset W.Being} {lU lT : C.Law} {v c : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lT s b = C.welfare lU s b + (v - c))
    (hR : ∀ s, ∀ b ∈ R, b ∉ N → C.welfare lT s b = C.welfare lU s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ R → C.welfare lT s b = C.welfare lU s b)
    (hvc : v < c) (hc : 0 ≤ c) {b₀ : W.Being} (hb₀ : b₀ ∈ N) (s₀ : C.State) (hU : lU ∈ C.feasible) :
    ¬ C.Justified lT :=
  SocialInsurance.screen_not_justified hN hR hout hvc hc hb₀ s₀ hU

/-- **(e) The value of a work test to those who cannot work (clean).** A test that raises the payment to `g'` for those
it passes, wrongly fails a being that cannot work with the chance `ε`, and costs it `κ`, beats the unconditional
payment `g` for that being exactly when `(1 - ε) g' - κ > g`: the screening condition `c < v` in numbers. -/
theorem workTest_value_iff {g g' ε κ : ℝ} : g < (1 - ε) * g' - κ ↔ g + κ < (1 - ε) * g' := by
  constructor <;> intro h <;> linarith

end Conditions

/-! ## 7. Models: every axiom of `Lex.Axioms` holds, and G3

Models A1, A2 and the automation models are `K3` contracts (`Worlds.Gen3.econS`: three beings, three equally
likely states with one bad actor each). Model R is a transfer-closed contract (`Worlds.Kinds.mkT`), so the
transfers premise holds in it. -/

namespace Models

/-- Earnings in models A1 and A2: being 0 earns `4`, beings 1 and 2 nothing. -/
noncomputable def eA : Fin 3 → ℝ := ![4, 0, 0]

/-- Who claims under means-testing in models A1 and A2: being 1 claims, being 2 (eligible) does not. -/
def claimA (i : Fin 3) : Prop := i = 1

/-- Whether a being claims is decidable. -/
instance : DecidablePred claimA := fun i => inferInstanceAs (Decidable (i = 1))

/-- With the guarantee `1` and the rate `1/2`, the basic income's extra gross flow is `1` (being 0's payment, taxed
back). -/
theorem churnA : churn 1 (1 / 2) eA = 1 := by
  norm_num [churn, Fin.sum_univ_three, eA, min_def]

/-- Being 2's benefit `1` goes unclaimed. -/
theorem unclaimedA : unclaimed 1 (1 / 2) eA claimA = 1 := by
  rw [unclaimed, Finset.sum_filter, Fin.sum_univ_three]
  norm_num [claimA, eA, benefit]

/-- One claim. -/
theorem nClaimsA : nClaims claimA = 1 := by
  unfold nClaims
  rw [Finset.card_filter, Fin.sum_univ_three]
  norm_num [claimA]

/-- Model A1's welfare: `true` the basic income, `false` means-testing. -/
noncomputable def vA1 (l : Bool) : B3 → ℝ := if l then ![89 / 30, 29 / 30, 29 / 30] else ![49 / 15, 7 / 6, 4 / 15]

/-- **Model A1's numbers are the clean model's** (guarantee `1`, rate `1/2`, churning cost `ω = 1/10` a unit,
screening cost `κ = 1/5` a claim, stigma `σ = 1/10`). -/
theorem a1_from_clean : (∀ b, uWel 1 (1 / 2) (1 / 10) eA b = vA1 true b) ∧
    ∀ b, mWel 1 (1 / 2) (1 / 5) (1 / 10) eA claimA b = vA1 false b := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · fin_cases b <;> (rw [uWel, churnA]; norm_num [ubiNet, eA, vA1])
  · rw [mWel_eq, unclaimedA, nClaimsA]
    fin_cases b <;> norm_num [ubiNet, benefit, eA, vA1, claimA]

/-- **Model A1: universality for every chooser (G3).** The screening cost and the stigma exceed the churning cost
(`admin_util`: the utilitarian gains `1/5`), and the being that does not claim is the worst off under means-testing:
every chooser weakly prefers the basic income and the utilitarian strictly. The basic income is justified and
means-testing is not. -/
theorem a1_results : (K3 Bool Set.univ vA1).Superior true false ∧ (K3 Bool Set.univ vA1).Justified true ∧
    ¬ (K3 Bool Set.univ vA1).Justified false ∧ BadMinority (K3 Bool Set.univ vA1) := by
  have hsup : (K3 Bool Set.univ vA1).Superior true false := by
    refine K3_superior (fun φ hφ => ?_) chooser_id ?_
    · simp only [vA1, Fin.sum_univ_three]
      simp
      have h1 := spread_le hφ (a := 29 / 30) (b := 29 / 30) (a' := 4 / 15) (b' := 5 / 3) (by norm_num)
        (by norm_num) (by norm_num)
      have h2 := spread_le hφ (a := 5 / 3) (b := 89 / 30) (a' := 7 / 6) (b' := 49 / 15) (by norm_num)
        (by norm_num) (by norm_num)
      linarith
    · simp only [vA1, Fin.sum_univ_three, id]
      norm_num
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h.2 true (Set.mem_univ _) hsup, K3_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

/-- Model A2's welfare: `true` the basic income, `false` means-testing. -/
noncomputable def vA2 (l : Bool) : B3 → ℝ := if l then ![17 / 6, 5 / 6, 5 / 6] else ![33 / 10, 13 / 10, 3 / 10]

/-- **Model A2's numbers are the clean model's** (guarantee `1`, rate `1/2`, churning cost `ω = 1/2` a unit,
screening cost `κ = 1/10` a claim, no stigma). -/
theorem a2_from_clean : (∀ b, uWel 1 (1 / 2) (1 / 2) eA b = vA2 true b) ∧
    ∀ b, mWel 1 (1 / 2) (1 / 10) 0 eA claimA b = vA2 false b := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · fin_cases b <;> (rw [uWel, churnA]; norm_num [ubiNet, eA, vA2])
  · rw [mWel_eq, unclaimedA, nClaimsA]
    fin_cases b <;> norm_num [ubiNet, benefit, eA, vA2, claimA]

/-- **Model A2: the choosers split (G3).** Where churning costs more than screening and stigma (`ω churn = 1/2`
against `(κ + σ) claims = 1/10`), the utilitarian strictly prefers means-testing, while the cautious chooser
`min (·, 5/6)` strictly prefers the basic income (the being that does not claim gets `3/10` under means-testing). Both
are justified. -/
theorem a2_results : (K3 Bool Set.univ vA2).Justified true ∧ (K3 Bool Set.univ vA2).Justified false ∧
    (∑ b, id (vA2 true b) < ∑ b, id (vA2 false b)) ∧
    (∑ b, min (vA2 false b) (5 / 6) < ∑ b, min (vA2 true b) (5 / 6)) ∧ BadMinority (K3 Bool Set.univ vA2) := by
  have hu : ∑ b, id (vA2 true b) < ∑ b, id (vA2 false b) := by
    simp only [vA2, Fin.sum_univ_three, id]
    norm_num
  have hm : ∑ b, min (vA2 false b) (5 / 6) < ∑ b, min (vA2 true b) (5 / 6) := by
    simp only [vA2, Fin.sum_univ_three]
    norm_num [min_def]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hu, hm, K3_badMinority⟩
  · cases l'
    · exact K3_not_superior_of_lt (chooser_min (5 / 6)) hm
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · exact K3_not_superior_of_lt chooser_id hu

/-- **The automation premises are consistent, and the threshold premise is needed (G3).** With rents `X = 1` and
the marginal worker's cost `q = 1`: at the wage `1/2` (past the threshold) only the basic income is justified; at
`3/2` the basic income and keeping the marginal worker at work both are (the choosers split); at `3` only keeping it
at work is (the basic income is rejected: the premise `w ≤ q` is needed). -/
theorem auto_instances :
    (∀ p, (autoC 1 (1 / 2) 1).Justified p ↔ p = 1 / 2) ∧
      (∀ p, (autoC 1 (3 / 2) 1).Justified p ↔ p = 3 / 2 - 1 ∨ p = 3 / 2) ∧
      (∀ p, (autoC 1 3 1).Justified p ↔ p = 3 - 1) ∧ BadMinority (autoC 1 (1 / 2) 1) := by
  refine ⟨(automation_verdict (X := 1) one_pos (by norm_num)).1 (by norm_num),
    (automation_verdict (X := 1) one_pos (by norm_num)).2.1 (by norm_num) (by norm_num),
    (automation_verdict (X := 1) one_pos (by norm_num)).2.2 (by norm_num), K3_badMinority⟩

open Worlds.Kinds (mkT mkT_transfers mkF_badMinority Tr)

/-- Model R's base welfare: rents `1` fund spending `1`; the dividend `1/2` (`true`) needs a distorting tax of `1/2`
whose burden `1/8` falls equally (the dividend itself and the tax are equal shares and cancel); no dividend (`false`)
costs nothing. -/
noncomputable def wR (l : Bool) (_ _ : Fin 3) : ℝ := if l then -(1 / 24) else 0

/-- **Model R**: transfer-closed. -/
noncomputable abbrev cR : Contract Worlds.Kinds.worldK := mkT Bool Set.univ wR

/-- **Model R: a dividend paid before the rents cover spending is rejected, whatever the transfers (every chooser,
given transfers; G3).** The transfers premise holds, and the premises of `dividend_before_needs_not_justified` hold
with rents `X = 1`, spending `R = 1`, the dividends `1/2` and `0`. -/
theorem r_results : Transfers cR Finset.univ ∧ (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cR.Justified (true, τ)) ∧
    BadMinority cR := by
  have : Nonempty cR.State := ⟨(0 : Fin 3)⟩
  have h0 : ((false, (0 : Tr)) : cR.Law) ∈ cR.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, fun τ hτ => ?_, mkF_badMinority⟩
  refine dividend_before_needs_not_justified (X := 1) (R := 1) (D := 0) (D' := 1 / 2) mkT_transfers h0
    (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_) (by norm_num) (by norm_num)
  show ∑ b ∈ Finset.univ, (wR true s b + τ s b) + divBurden 1 1 (1 / 2) =
    ∑ b ∈ Finset.univ, (wR false s b + (0 : Tr) s b) + divBurden 1 1 0
  rw [Finset.sum_add_distrib, hτ s]
  norm_num [wR, divBurden, Fin.sum_univ_three]

/-- Model K's welfare: a rent dividend of `1` a being in cash (`true`), or the same rent spent on a good delivered in
kind (`false`), worth `1` to being 0, which wants it, and `1/2` to beings 1 and 2, which want less of it. -/
noncomputable def vK (l : Bool) : B3 → ℝ := if l then ![1, 1, 1] else ![1, 1 / 2, 1 / 2]

/-- **Model K: the dividend in cash, not in kind (every chooser; G3).** In-kind spending of the rent is not
justified; the cash dividend is. -/
theorem k_results : (K3 Bool Set.univ vK).Justified true ∧ ¬ (K3 Bool Set.univ vK).Justified false ∧
    BadMinority (K3 Bool Set.univ vK) := by
  have hle : ∀ b, vK false b ≤ vK true b := fun b => by fin_cases b <;> norm_num [vK]
  have hsup : (K3 Bool Set.univ vK).Superior true false :=
    K3_superior (fun φ hφ => K3_mono hle hφ) chooser_id (by simp only [vK, Fin.sum_univ_three, id]; norm_num)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h.2 true (Set.mem_univ _) hsup, K3_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

end Models

end Lex.BasicIncome
