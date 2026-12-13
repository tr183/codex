/-
Lex.LongRun: verification against prohibition for a recurring irreversible hazard. Chapter 5 (market failures and dangerous capabilities): Article M34(4) and the Note to Article M31.

**The question.** For armed force and large-scale computation premise A is adopted (in every generation a misuse may
occur with a fresh chance, and its catastrophe is irreversible), and premise F (the future continues). The rule at
bottlenecks is "verification, not prohibition"; `Lex.Bottlenecks` derives it for one generation
(`verification_paretoBetter`, `prohibition_out_of_cascade`). Here, over generations `0, …, T` and in the overtaking
limit of `Lex.Axioms` (`Superior`, `Justified`): verification keeps the capability (a position gets `g = v - c`
before any catastrophe: value kept, cost `c` of verification) but lets a misuse slip in generation `n` with chance
`ε n`, after which every position gets `w = v - H`; prohibition gives every position `z = v - V` (the value `V` lost)
and no catastrophe. `q n` is the chance that a position of generation `n` lives after a catastrophe (premise X′,
`Hazard`); `Q = lim q n` is the chance of ever having one.

**Derived** (every increasing concave chooser, Rawls and Harsanyi at once, unless marked).
(a) Leaks that do not die out (premise R, `Recurs`: `q n → 1`; it holds for a constant leak `ε > 0`, however small,
  and, under independent leaks, exactly when `∑ ε n = ∞`).
  * If a catastrophe is worse than prohibition (`w < z`; in the code's terms `H > V`, with progressive cost) and the future
    continues, prohibition is superior and verification is not justified (`prohibition_superior`,
    `verification_not_justified`, `prohibition_justified`). The condition is exact and does not involve the size of
    the leak: if `H ≤ V`, verification is superior whatever the leaks (`verification_superior_of_le`,
    `verification_superior_iff`).
  * The explicit horizon: with a constant leak `p` (premise A) and generations that do not shrink, every chooser
    weakly prefers prohibition over every horizon of at least `N* = (1 - p)(H - c) / (p (H - V))` generations
    (`prefers_beyond`). For `c = 0`, `p` one per cent and `H = 2V`: 198 generations.
  * At every horizon the comparison is the utilitarian's: every chooser weakly prefers prohibition iff the
    utilitarian does, iff `V · mass ≤ H · exposed` (`prefers_at_iff`, `prefers_at_iff_VH`; Jensen, `sure_of_mean`).
    Prohibition is superior iff that holds over every long enough horizon (`prohibition_superior_iff`, exact).
(b) Leaks that die out (`q n ≤ Q` in every generation).
  * If `(1 - Q) c + Q H < V` (the expected loss of verification, with `Q` the chance that a misuse ever slips
    through, is below the capability's value), the utilitarian strictly prefers verification over every long enough
    horizon and prohibition is not superior (`verification_util_better`, `prohibition_not_superior`). Under any
    dependence `Q ≤ ∑ ε n` (`LeakBound.le_tsum`), so `(1 - E) c + E H < V` with `E = ∑ ε n` suffices
    (`justified_of_summable`).
  * **Utilitarian only.** If `H > V`, verification is never superior, whatever the leaks: the maximin chooser objects
    to any positive chance of a catastrophe worse than prohibition (`verification_not_superior`). With the two laws
    on offer both are justified (`both_justified`): the veil is silent.
  * the cascade decides it: prohibition fails the freedom step's ex ante weighing and is not admitted; the cascade
    admits verification alone (`prohibition_out_of_cascade`, `cascade_eq_other`; model D). The cascade has
    steps 1–5, whose freedom step is the strict weighing (`Contract.WeighedFreedomStrict`, "in doubt, freedom"): at a
    tie, `(1 - Q) c + Q H = V`, prohibition is still not admitted (`prohibition_out_of_cascade_of_le`).
  * Every chooser prefers fewer leaks (`fewer_leaks_superior`): strengthening verification over the generations is
    superior wherever it costs nothing more.
(c) The threshold.
  * In the axioms, for an irreversible hazard with `q n → Q` in a continuing future (`threshold`): if
    `V < (1 - Q) c + Q H`, prohibition is superior; if `(1 - Q) c + Q H < V`, prohibition is not superior and the
    utilitarian prefers verification. With `Q = 1` the first case is exactly `H > V`.
  * Exactly (`recurs_iff`): `Q = 1` iff for every value `V > 0` and every harm `H > V` every chooser comes to prefer
    prohibition. With `Q < 1` some harm worse than the loss of the capability leaves verification justified.
  * At the level of leaks (`IndependentLeaks.recurs_iff`, `leaks_threshold_iff`): under independent leaks below one,
    `Q = 1` iff `∑ ε n = ∞`. Constant leaks, and leaks falling like `1/n`, are not summable (`constant_leaks`,
    `harmonic_leaks`); geometrically falling ones are (`geometric_leaks`). Leaks that fade (`ε n → 0`) need not die
    out.
(d) The rule at bottlenecks, for recurring irreversible hazards with `H > V`: verification is justified only if its
  leaks die out, `∑ ε n < ∞` (`justified_needs_summable`), and only if the chance that a misuse ever slips through
  keeps the expected loss below the value kept (`threshold`; summability alone is not enough, model D′). Where both
  hold, verification is justified and the cascade keeps it, not prohibition (`prohibition_out_of_cascade`).
  Otherwise prohibition is superior.

**Premises** (each a hypothesis or a structure).
* X′ `Hazard` and F `Continues`, imported from `Lex.Catastrophe`; F follows from a human in every generation
  (`Catastrophe.continues_of_humans`). `Irreversible` (`q` never falls; `Catastrophe.Irreversible`), used for the
  threshold.
* R `Recurs` (`q n → 1`), new: the hazard recurs and verification never stops it. Implied by A `Accumulates`
  (`Accumulates.recurs`) and by fresh leaks that are not summable (`FreshLeaks.recurs`).
* The leak premises, new: `FreshLeaks Z ε` (in every generation a fresh slip chance at least `ε k`), `LeakBound Z ε`
  (at most `ε k`, any dependence), `IndependentLeaks Z ε` (exactly `ε k`, independently; it implies both).
* The two laws: `Leaky Z lV g w` (verification) and `Sure C lP z` (prohibition); harm not negative (`w ≤ g`).
* Progressive cost (Article M35) is how `g = v - c`, `w = v - H` are read. With regressive cost (`w = v - c - H`)
  every result holds with `H + c` in place of `H`.

**Consistent and needed** (section 9; every axiom of `Lex.Axioms` holds in each model).
* Model R (`recurring_model`): R, irreversibility, a constant fresh leak (not summable), F and `H > V` hold;
  prohibition is superior and justified, verification is not justified, and the cascade admits prohibition alone.
* Model D (`dying_model`): independent leaks summing to one half, F, `H > V` and `(1 - Q) c + Q H < V` hold; the
  utilitarian prefers verification, neither law is superior, both are justified, and the cascade admits verification
  alone. So (b) is consistent, and R is needed for (a).
* Model D′ (`dying_but_too_harmful`): the same summable leak with `H = 2 > V / Q`: prohibition is superior. The
  condition of (b) is needed; summable leaks alone are not enough.
* Model 1 (`oneGen_model`): R holds but there is one generation: both laws are justified. F is needed.
* `H > V` is needed for (a): `verification_superior_of_le`, a theorem for every hazard.

**Not derivable, for every chooser.** In case (b) with `H > V` the veil does not choose between verification and
prohibition: the utilitarian prefers verification and the maximin chooser prohibition, at every horizon. This is the
middle band of `Lex.Bottlenecks` (c) again, now over generations. **Suggested priority rule:** none new. Below the
veil, the cascade already decides it, for verification, by its freedom step (the ex ante weighing). Reason: it never
overrides the veil (both laws are justified), and it is the rule "verification, not prohibition" exactly where the
expected long-run loss of verification is below the value kept.

**A remark.** `Contract` has finitely many states, so a leak that recurs forever without ever striking cannot be
represented exactly. Premise R and the leak premises speak of the chances `q n`, so the results hold in every model;
the models' recurring leak strikes for certain by generation 1 (as in `Lex.Catastrophe`).

**Imports.** It imports `Lex.Catastrophe` and `Lex.Bottlenecks` instead of restating them:
* from `Lex.Catastrophe`: the generational tools `lv`, `mass`, `exposed`, `safe`, `safe_add_exposed`,
  `mass_nonneg`, `safe_nonneg`, `exposed_nonneg`, `sum_lv`, `safe_bound`, `genW`, `genW_nonneg`, `sum_by_gen`,
  `mass_genW`, `Hazard.stateMass_pos`, and premises X′, A, F and irreversibility (`Hazard`, `Accumulates`,
  `Continues`, `Irreversible`, `continues_of_humans`);
* from `Lex.Bottlenecks`: `value_after` (with `being_value_after`), `value_le_judged`, `prohibition_fails_weighing`,
  `prohibition_fails_weighing_strict`, `not_mem_cascade`, `not_mem_cascade_strict`;
* from the core: `Contract.not_superior_of_lt`, and `Contract.mass`, the states' total weight (the restated
  `stateMass`).
The cascade has steps 1–5: `prohibition_out_of_cascade` asks, as `Bottlenecks.not_mem_cascade` does,
that some law left by step 1 pass the strict freedom step, and `prohibition_out_of_cascade_of_le` is its strict-form
corollary (a tie goes to freedom).
-/
import Lex.Axioms
import Lex.Catastrophe
import Lex.Bottlenecks

open Finset Filter Topology

namespace Lex.LongRun

open Catastrophe (mass exposed safe safe_add_exposed mass_nonneg safe_nonneg exposed_nonneg safe_bound genW
  genW_nonneg sum_by_gen mass_genW Hazard Accumulates Irreversible continues_of_humans)
open Bottlenecks (value_after)
open Contract (not_superior_of_lt Continues)

/-! ## 1. Generations, exposure, and the comparison every chooser follows

The weights of a horizon (`mass`), of its positions living after a catastrophe (`exposed`) and before any
(`safe`), with `safe_add_exposed`, `mass_nonneg`, `safe_nonneg`, `exposed_nonneg` and the lottery value `lv`, are
`Lex.Catastrophe`'s (section 3 there). -/

/-- **A bounded chance gives a bounded exposure.** If every generation that has positions lives after a catastrophe
with chance at most `Q`, at most the share `Q` of every horizon is exposed. -/
theorem exposed_le {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {Q : ℝ} (hq : ∀ n, 0 < c n → q n ≤ Q) (T : ℕ) :
    exposed c q T ≤ Q * mass c T := by
  unfold exposed mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rcases (hc n).eq_or_lt with h | h
  · rw [← h]; simp
  · have := mul_le_mul_of_nonneg_left (hq n h) (hc n)
    linarith

/-- **Every chooser follows the utilitarian toward a sure outcome** (Jensen). If positions of weight `s` get `g` and
positions of weight `e` get `w`, and the sure outcome `z` is at least their mean (`s g + e w ≤ (s + e) z`), every
increasing concave chooser weakly prefers `z` for all of them. -/
theorem sure_of_mean {φ : ℝ → ℝ} (hφ : Chooser φ) {s e g w z : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e)
    (hm : s * g + e * w ≤ (s + e) * z) : s * φ g + e * φ w ≤ (s + e) * φ z := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ z
  have h1 := mul_le_mul_of_nonneg_left (hk g) hs
  have h2 := mul_le_mul_of_nonneg_left (hk w) he
  have h3 := mul_le_mul_of_nonneg_left (show s * g + e * w - (s + e) * z ≤ 0 by linarith) hk0
  nlinarith

/-- **The comparison with a sure outcome is the utilitarian's, exactly.** Every chooser weakly prefers the sure
outcome `z` to the split `g` (weight `s`), `w` (weight `e`) iff the utilitarian does. -/
theorem every_chooser_iff {s e g w z : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) :
    (∀ φ, Chooser φ → s * φ g + e * φ w ≤ (s + e) * φ z) ↔ s * g + e * w ≤ (s + e) * z :=
  ⟨fun h => h id chooser_id, fun hm _ hφ => sure_of_mean hφ hs he hm⟩

/-- **The safe share vanishes when a catastrophe becomes certain.** If no generation's weight is negative, the
weight of the horizon grows without bound, and the chance of living after a catastrophe tends to one, then for every
`δ > 0`, over every long enough horizon the positions living before any catastrophe weigh at most `δ` times the
horizon. -/
theorem safe_small {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hW : Tendsto (mass c) atTop atTop)
    (hq0 : ∀ n, 0 ≤ q n) (hq : Tendsto q atTop (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, safe c q T ≤ δ * mass c T := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hq.eventually_const_lt (show 1 - δ / 2 < 1 by linarith))
  have hterm : ∀ n, c n * (1 - q n) ≤ (if n < n0 then c n else 0) + δ / 2 * c n := by
    intro n
    split_ifs with h
    · nlinarith [hc n, hq0 n, mul_nonneg (hc n) (hq0 n)]
    · have h1 := hn0 n (not_lt.1 h)
      nlinarith [hc n, mul_le_mul_of_nonneg_left (show 1 - q n ≤ δ / 2 by linarith) (hc n)]
  have hsum : ∀ T, safe c q T ≤ mass c n0 + δ / 2 * mass c T := by
    intro T
    have hite : ∑ n ∈ range (T + 1), (if n < n0 then c n else 0) ≤ mass c n0 := by
      rw [← Finset.sum_filter]
      unfold mass
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega) (fun n _ _ => hc n)
    have hsplit : ∑ n ∈ range (T + 1), ((if n < n0 then c n else 0) + δ / 2 * c n) =
        ∑ n ∈ range (T + 1), (if n < n0 then c n else 0) + δ / 2 * mass c T := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass]
    have := Finset.sum_le_sum fun n (_ : n ∈ range (T + 1)) => hterm n
    unfold safe
    linarith
  filter_upwards [hW.eventually_ge_atTop (2 * mass c n0 / δ)] with T hT
  have := (div_le_iff₀ hδ).1 hT
  linarith [hsum T]

/-- **A chance that stays at least `r` exposes at least the share `r` in the long run.** If from some generation on
the chance of living after a catastrophe is at least `r ≥ 0`, and the weight of the horizon grows without bound,
then for every `r' < r`, over every long enough horizon the exposed positions weigh at least `r'` times the horizon. -/
theorem exposed_large {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hW : Tendsto (mass c) atTop atTop)
    (hq0 : ∀ n, 0 ≤ q n) {r r' : ℝ} (hr0 : 0 ≤ r) (hr : ∀ᶠ n in atTop, r ≤ q n) (hr' : r' < r) :
    ∀ᶠ T in atTop, r' * mass c T ≤ exposed c q T := by
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hr
  have hterm : ∀ n, r * c n - (if n < n0 then r * c n else 0) ≤ c n * q n := by
    intro n
    split_ifs with h
    · rw [sub_self]; exact mul_nonneg (hc n) (hq0 n)
    · have := mul_le_mul_of_nonneg_left (hn0 n (not_lt.1 h)) (hc n)
      linarith
  have hsum : ∀ T, r * mass c T - r * mass c n0 ≤ exposed c q T := by
    intro T
    have hite : ∑ n ∈ range (T + 1), (if n < n0 then r * c n else 0) ≤ r * mass c n0 := by
      rw [← Finset.sum_filter, mass, Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega) (fun n _ _ => mul_nonneg hr0 (hc n))
    have hsplit : ∑ n ∈ range (T + 1), (r * c n - (if n < n0 then r * c n else 0)) =
        r * mass c T - ∑ n ∈ range (T + 1), (if n < n0 then r * c n else 0) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mass]
    have := Finset.sum_le_sum fun n (_ : n ∈ range (T + 1)) => hterm n
    unfold exposed
    linarith
  filter_upwards [hW.eventually_ge_atTop (r * mass c n0 / (r - r'))] with T hT
  have := (div_le_iff₀ (by linarith : 0 < r - r')).1 hT
  linarith [hsum T]

/-- **(c) The threshold, in the generational model.** Let the generations' weights be nonnegative with a horizon
weight growing without bound, and the chance `q n` of living after a catastrophe lie in `[0, 1]` and never fall (the
catastrophe is irreversible). Then the chance tends to one **iff** for every harm `H` worse than the loss `V > 0` of
the capability, over every long enough horizon `V · mass ≤ H · exposed` (which is exactly when every chooser prefers
prohibition, `prefers_at_iff_VH`). -/
theorem tendsto_one_iff {c q : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (hW : Tendsto (mass c) atTop atTop)
    (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1) (hmono : Monotone q) :
    Tendsto q atTop (𝓝 1) ↔
      ∀ V H : ℝ, 0 < V → V < H → ∀ᶠ T in atTop, V * mass c T ≤ H * exposed c q T := by
  constructor
  · intro hq V H hV hVH
    have hH : 0 < H := by linarith
    filter_upwards [safe_small hc hW hq0 hq (show 0 < (H - V) / H from div_pos (by linarith) hH)] with T hT
    have hE := safe_add_exposed c q T
    have h1 : H * safe c q T ≤ (H - V) * mass c T := by
      have := mul_le_mul_of_nonneg_left hT hH.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hH.ne'] at this
    nlinarith
  · intro h
    by_contra hq
    have hbound : ∃ Q < 1, ∀ n, q n ≤ Q := by
      by_contra hb
      push Not at hb
      apply hq
      rw [tendsto_order]
      refine ⟨fun a ha => ?_, fun b hb' => Eventually.of_forall fun n => lt_of_le_of_lt (hq1 n) hb'⟩
      obtain ⟨n, hn⟩ := hb a ha
      exact eventually_atTop.2 ⟨n, fun m hm => lt_of_lt_of_le hn (hmono hm)⟩
    obtain ⟨Q, hQ1, hQ⟩ := hbound
    have hQ0 : 0 ≤ Q := (hq0 0).trans (hQ 0)
    have hH : 1 < 2 / (1 + Q) := by rw [lt_div_iff₀ (by linarith)]; linarith
    obtain ⟨T, hT, hM⟩ := ((h 1 (2 / (1 + Q)) one_pos hH).and (hW.eventually_gt_atTop 0)).exists
    have hE := exposed_le hc (fun n _ => hQ n) T
    have h2 : 2 / (1 + Q) * exposed c q T ≤ 2 / (1 + Q) * (Q * mass c T) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h3 : 2 / (1 + Q) * (Q * mass c T) < mass c T := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-! ## 2. Leaks, and the chance of ever having a catastrophe -/

/-- The chance that no misuse has slipped through by generation `n`, when a misuse slips in generation `k` with
chance `ε k`, independently: `∏_{k ≤ n} (1 - ε k)`. -/
def survival (ε : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ range (n + 1), (1 - ε k)

/-- The survival chance is not negative. -/
theorem survival_nonneg {ε : ℕ → ℝ} (hε1 : ∀ k, ε k ≤ 1) (n : ℕ) : 0 ≤ survival ε n :=
  Finset.prod_nonneg fun k _ => by linarith [hε1 k]

/-- The survival chance is at most one. -/
theorem survival_le_one {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k ≤ 1) (n : ℕ) : survival ε n ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ => by linarith [hε1 k]) (fun k _ => by linarith [hε0 k])

/-- The survival chance is at most `exp (-(ε 0 + … + ε n))`, since `1 - x ≤ exp (-x)`. -/
theorem survival_le_exp {ε : ℕ → ℝ} (hε1 : ∀ k, ε k ≤ 1) (n : ℕ) :
    survival ε n ≤ Real.exp (-∑ k ∈ range (n + 1), ε k) := by
  unfold survival
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ => by linarith [hε1 k])
    fun k _ => by linarith [Real.add_one_le_exp (-ε k)]

/-- **Leaks that do not die out make a catastrophe certain.** If the slip chances are not summable
(`∑ ε k = ∞`, as for a constant chance, however small, or one falling like `1/n`), the chance of no catastrophe by
generation `n` tends to zero. -/
theorem survival_tendsto_zero {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) :
    Tendsto (survival ε) atTop (𝓝 0) := by
  have hS : Tendsto (fun n => ∑ k ∈ range (n + 1), ε k) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hε0).1 hns).comp (tendsto_add_atTop_nat 1)
  have hE : Tendsto (fun n => Real.exp (-∑ k ∈ range (n + 1), ε k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hS
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun n => survival_nonneg hε1 n)
    (fun n => survival_le_exp hε1 n)

/-- **Weierstrass's product inequality.** For chances `a k ∈ [0, 1]`, `1 - ∑_{k < m} a k ≤ ∏_{k < m} (1 - a k)`. -/
theorem one_sub_sum_le_prod {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (m : ℕ) :
    1 - ∑ k ∈ range m, a k ≤ ∏ k ∈ range m, (1 - a k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hS0 : 0 ≤ ∑ k ∈ range m, a k := Finset.sum_nonneg fun k _ => h0 k
    nlinarith [h0 m, h1 m, mul_le_mul_of_nonneg_left ih (by linarith [h1 m] : (0 : ℝ) ≤ 1 - a m),
      mul_nonneg (h0 m) hS0]

/-- **The union bound.** The chance that some misuse has slipped through by generation `n` is at most the sum of the
slip chances so far. -/
theorem one_sub_survival_le {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k ≤ 1) (n : ℕ) :
    1 - survival ε n ≤ ∑ k ∈ range (n + 1), ε k := by
  have := one_sub_sum_le_prod hε0 hε1 (n + 1)
  unfold survival
  linarith

/-- Partial sums of nonnegative summable chances are at most their sum. -/
theorem partial_le_tsum {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hs : Summable ε) (n : ℕ) :
    ∑ k ∈ range n, ε k ≤ ∑' k, ε k := by
  have hmono : Monotone (fun n => ∑ k ∈ range n, ε k) :=
    monotone_nat_of_le_succ fun n => by rw [Finset.sum_range_succ]; linarith [hε0 n]
  exact hmono.ge_of_tendsto hs.hasSum.tendsto_sum_nat n

/-- **Leaks that die out leave a catastrophe uncertain.** If the slip chances are summable and each is below one,
the chance of no catastrophe stays above some `δ > 0` in every generation. -/
theorem survival_bounded_below {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k < 1) (hs : Summable ε) :
    ∃ δ > 0, ∀ n, δ ≤ survival ε n := by
  have hlim : Tendsto (fun n => ∑ k ∈ range n, ε k) atTop (𝓝 (∑' k, ε k)) := hs.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (hlim.eventually_const_lt (show ∑' k, ε k - 1 / 2 < ∑' k, ε k by linarith)).exists
  have hP : 0 < ∏ k ∈ range N, (1 - ε k) := Finset.prod_pos fun k _ => by linarith [hε1 k]
  refine ⟨(∏ k ∈ range N, (1 - ε k)) / 2, by positivity, fun n => ?_⟩
  rcases le_or_gt N (n + 1) with hn | hn
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    have htail := one_sub_sum_le_prod (a := fun k => ε (N + k)) (fun k => hε0 _) (fun k => (hε1 _).le) m
    have hsum := partial_le_tsum hε0 hs (N + m)
    rw [Finset.sum_range_add] at hsum
    unfold survival
    rw [hm, Finset.prod_range_add]
    have h2 : (1 : ℝ) / 2 ≤ ∏ k ∈ range m, (1 - ε (N + k)) := by linarith
    nlinarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn.le
    have hle : ∏ k ∈ range N, (1 - ε k) ≤ survival ε n := by
      unfold survival
      rw [hm, Finset.prod_range_add]
      have h0 : 0 ≤ ∏ k ∈ range (n + 1), (1 - ε k) := Finset.prod_nonneg fun k _ => by linarith [hε1 k]
      have h1 : ∏ k ∈ range m, (1 - ε (n + 1 + k)) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => by linarith [hε1 (n + 1 + k)]) (fun k _ => by linarith [hε0 (n + 1 + k)])
      nlinarith
    linarith

/-- **A constant leak never dies out.** A chance `p > 0` of a slip in every generation is not summable. -/
theorem constant_leaks {p : ℝ} (hp : 0 < p) : ¬ Summable (fun _ : ℕ => p) := by
  intro hs
  exact hp.ne' (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

/-- **Leaks that fade like `1/n` do not die out.** A slip chance `e / (n + 1)` with `e > 0` is not summable: verification
whose strength rises so that leaks fall only harmonically still makes a catastrophe certain. -/
theorem harmonic_leaks {e : ℝ} (he : 0 < e) : ¬ Summable (fun n : ℕ => e / ((n : ℝ) + 1)) := by
  intro hs
  have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    refine (hs.mul_left (1 / e)).congr fun n => ?_
    field_simp
  have h2 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine h1.congr fun n => ?_
    push_cast
    ring
  exact Real.not_summable_one_div_natCast h2

/-- **Leaks that fall geometrically die out.** A slip chance `e · r^n` with `0 ≤ r < 1` (verification whose leak rate
falls by the factor `r` in every generation) is summable, with sum `e / (1 - r)`. -/
theorem geometric_leaks {e r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => e * r ^ n) ∧ ∑' n : ℕ, e * r ^ n = e / (1 - r) := by
  refine ⟨(summable_geometric_of_lt_one hr0 hr1).mul_left e, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-! ## 3. The bridge to the contract of `Lex.Axioms`

Imported, not restated: from `Lex.Catastrophe` (section 7 there) the generations' weights
behind the veil (`genW`, `genW_nonneg`, `sum_by_gen`, `mass_genW`), premise X′ (`Hazard`, with
`Hazard.stateMass_pos`), premise F (`Continues`, `continues_of_humans`), premise A (`Accumulates`) and irreversibility
(`Irreversible`); from `Lex.Bottlenecks` (section 4 there) the veil's value of a law with a catastrophe
(`Bottlenecks.value_after`, from `Bottlenecks.being_value_after`); from the core the states' total weight
(`Contract.mass`) and `Contract.not_superior_of_lt`. -/

section Bridge

variable {W : World}

/-- **Premise R (the hazard recurs and is never stopped): the chance of ever having had a catastrophe tends to one.**
Under independent leaks this is exactly `∑ ε n = ∞` (`IndependentLeaks.recurs_iff`); a constant leak `ε > 0` is the
case adopted for force and computation (`FreshLeaks.recurs`, `constant_leaks`). -/
def Recurs {C : Contract W} (Z : Hazard C) : Prop := Tendsto Z.q atTop (𝓝 1)

/-- **Fresh leaks.** In generation `k` a misuse slips past verification with chance at least `ε k`, whatever happened
before, and a catastrophe once caused stays: the chance of no catastrophe by generation `n` is at most
`∏_{k ≤ n} (1 - ε k)`. -/
structure FreshLeaks {C : Contract W} (Z : Hazard C) (ε : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ ε k
  le_one : ∀ k, ε k ≤ 1
  bound : ∀ n, 1 - Z.q n ≤ survival ε n

/-- **A leak bound (any dependence).** In generation `k` a misuse slips past verification with chance at most `ε k`,
so the chance of a catastrophe by generation `n` is at most `ε 0 + … + ε n` (the union bound, which needs no
independence). -/
structure LeakBound {C : Contract W} (Z : Hazard C) (ε : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ ε k
  bound : ∀ n, Z.q n ≤ ∑ k ∈ range (n + 1), ε k

/-- **Independent leaks.** A misuse slips past verification in generation `k` with chance `ε k`, independently of the
other generations, and a catastrophe once caused stays: `q n = 1 - ∏_{k ≤ n} (1 - ε k)`. -/
structure IndependentLeaks {C : Contract W} (Z : Hazard C) (ε : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ ε k
  le_one : ∀ k, ε k ≤ 1
  eq : ∀ n, Z.q n = 1 - survival ε n

/-- **The verification law.** The capability is kept and verified; every position gets `g` before a catastrophe and
`w` after one. (In the code's terms: `g = v - c`, the capability's value kept less the cost `c` of verification, and
`w = v - H`, the harm `H` of the catastrophe, with progressive cost as Article M35.) -/
def Leaky {C : Contract W} (Z : Hazard C) (l : C.Law) (g w : ℝ) : Prop :=
  ∀ s b, C.welfare l s b = if Z.after s b then w else g

/-- **The prohibition law.** The capability is not used; every position gets `z` in every state (in the code's terms
`z = v - V`, the value `V` of the capability lost, and no catastrophe from it). -/
def Sure (C : Contract W) (l : C.Law) (z : ℝ) : Prop := ∀ s b, C.welfare l s b = z

variable {C : Contract W}

namespace Hazard

variable (Z : Hazard C)

/-- The chances are not negative. -/
theorem q_nonneg (n : ℕ) : 0 ≤ Z.q n := (Z.q_mem n).1

/-- The chances are at most one. -/
theorem q_le_one (n : ℕ) : Z.q n ≤ 1 := (Z.q_mem n).2

include Z in
/-- Over every long enough horizon some position is counted. -/
theorem eventually_mass_pos : ∀ᶠ T in atTop, 0 < mass (genW C) T := by
  obtain ⟨s⟩ := Z.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  filter_upwards [eventually_ge_atTop (W.gen b)] with T hT
  rw [mass_genW]
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, W.mem_upto.2 hT⟩

/-- **If a catastrophe is possible, the exposed weight is eventually positive.** -/
theorem eventually_exposed_pos (h : ∃ s b, Z.after s b = true) :
    ∀ᶠ T in atTop, 0 < exposed (genW C) Z.q T := by
  obtain ⟨s, b, hsb⟩ := h
  have hS : 0 < ∑ s ∈ C.states, C.prob s := Z.stateMass_pos
  have hq : 0 < Z.q (W.gen b) := by
    have h1 : C.prob s ≤ ∑ s ∈ C.states.filter (fun s => Z.after s b), C.prob s :=
      Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
        (Finset.mem_filter.2 ⟨C.mem_states s, hsb⟩)
    have hpos : 0 < Z.q (W.gen b) * ∑ s ∈ C.states, C.prob s := by
      rw [← Z.uniform b]; exact (C.prob_pos s).trans_le h1
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_right hn hS.le]
  have hg : 0 < genW C (W.gen b) := lt_of_lt_of_le (C.chance_pos b)
    (Finset.single_le_sum (f := C.chance) (fun b _ => (C.chance_pos b).le)
      (Finset.mem_filter.2 ⟨W.mem_upto.2 le_rfl, rfl⟩))
  filter_upwards [eventually_ge_atTop (W.gen b)] with T hT
  exact lt_of_lt_of_le (mul_pos hg hq) (Finset.single_le_sum (f := fun n => genW C n * Z.q n)
    (fun n _ => mul_nonneg (genW_nonneg C n) (q_nonneg Z n)) (Finset.mem_range.2 (Nat.lt_succ_of_le hT)))

end Hazard

/-- Under premise F the weight of the horizon grows without bound. -/
theorem mass_tendsto (hF : Continues C) : Tendsto (mass (genW C)) atTop atTop := by
  have e : mass (genW C) = fun T => ∑ b ∈ W.upto T, C.chance b := funext (mass_genW C)
  rw [e]; exact hF

/-- **The veil's value of prohibition.** A law giving `z` to every position in every state is worth the states' weight
times the horizon's weight times `φ z`. -/
theorem value_sure (Z : Hazard C) {l : C.Law} {z : ℝ} (h : Sure C l z) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = Contract.mass C * (mass (genW C) T * φ z) := by
  have h' : Leaky Z l z z := fun s b => by rw [h s b, ite_self]
  rw [value_after Z h', ← add_mul, safe_add_exposed]

/-! ## 4. Every chooser at a finite horizon: the comparison is the utilitarian's -/

section Compare

variable (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- The utilitarian weakly prefers prohibition over the horizon `T` iff the safe weight times `g` plus the exposed
weight times `w` is at most the horizon's weight times `z`. -/
theorem util_le_iff (hV : Leaky Z lV g w) (hP : Sure C lP z) (T : ℕ) :
    C.value T id lV ≤ C.value T id lP ↔
      safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w ≤ mass (genW C) T * z := by
  rw [value_after Z hV, value_sure Z hP]
  exact ⟨fun h => le_of_mul_le_mul_left h Z.stateMass_pos,
    fun h => mul_le_mul_of_nonneg_left h Z.stateMass_pos.le⟩

/-- **(a, every chooser, exact at every horizon) Every chooser weakly prefers prohibition over the horizon `T` iff the
utilitarian does:** iff `safe · g + exposed · w ≤ mass · z`. Prohibition is a sure outcome, and every concave chooser
prefers a sure outcome at least the mean (`sure_of_mean`). -/
theorem prefers_at_iff (hV : Leaky Z lV g w) (hP : Sure C lP z) (T : ℕ) :
    (∀ φ, Chooser φ → C.value T φ lV ≤ C.value T φ lP) ↔
      safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w ≤ mass (genW C) T * z := by
  refine ⟨fun h => (util_le_iff Z hV hP T).1 (h id chooser_id), fun hm φ hφ => ?_⟩
  rw [value_after Z hV, value_sure Z hP]
  refine mul_le_mul_of_nonneg_left ?_ Z.stateMass_pos.le
  rw [← safe_add_exposed (genW C) Z.q T] at hm ⊢
  exact sure_of_mean hφ (safe_nonneg (genW_nonneg C) (Hazard.q_le_one Z) T)
    (exposed_nonneg (genW_nonneg C) (Hazard.q_nonneg Z) T) hm

/-- **The same in the code's terms.** With verification giving `u`, or `u - H` after a catastrophe, and prohibition `u - V`,
every chooser weakly prefers prohibition over the horizon `T` iff `V · mass ≤ H · exposed`: iff the expected
catastrophe harm over the horizon is at least the value of the capability lost. -/
theorem prefers_at_iff_VH {u V H : ℝ} (hV : Leaky Z lV u (u - H)) (hP : Sure C lP (u - V)) (T : ℕ) :
    (∀ φ, Chooser φ → C.value T φ lV ≤ C.value T φ lP) ↔
      V * mass (genW C) T ≤ H * exposed (genW C) Z.q T := by
  rw [prefers_at_iff Z hV hP T, ← safe_add_exposed (genW C) Z.q T]
  constructor <;> intro h <;> linarith

/-- **Prohibition is superior when it eventually wins for the utilitarian.** If over every long enough horizon the
utilitarian strictly prefers prohibition (`safe · g + exposed · w < mass · z`), prohibition is superior: every
chooser weakly prefers it (Jensen) and the utilitarian strictly. -/
theorem superior_of_margin (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hm : ∀ᶠ T in atTop, safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w < mass (genW C) T * z) :
    C.Superior lP lV := by
  refine ⟨hm.mono fun T hT φ hφ => (prefers_at_iff Z hV hP T).2 hT.le φ hφ, id, chooser_id,
    hm.mono fun T hT => ?_⟩
  rw [value_after Z hV, value_sure Z hP]
  exact mul_lt_mul_of_pos_left hT Z.stateMass_pos

/-- **The maximin chooser objects to any exposure to a catastrophe worse than prohibition.** If the catastrophe
outcome is below prohibition's (`w < z`) and some position is exposed over the horizon, the chooser `min (·, z)`
strictly prefers prohibition, however small the exposure. -/
theorem min_prefers_sure (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z) {T : ℕ}
    (hT : 0 < exposed (genW C) Z.q T) :
    C.value T (fun x => min x z) lV < C.value T (fun x => min x z) lP := by
  rw [value_after Z hV, value_sure Z hP]
  refine mul_lt_mul_of_pos_left ?_ Z.stateMass_pos
  have hS := safe_nonneg (genW_nonneg C) (Hazard.q_le_one Z) T
  rw [min_self, min_eq_left hwz.le, ← safe_add_exposed (genW C) Z.q T]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_right g z) hS, mul_lt_mul_of_pos_left hwz hT]

/-- **(exact) When prohibition is superior.** If the catastrophe is worse than prohibition (`w < z`) and a
catastrophe is possible, prohibition is superior to verification **iff** over every long enough horizon
`safe · g + exposed · w ≤ mass · z` (the utilitarian weakly prefers prohibition); the strict part is supplied by the
maximin chooser. -/
theorem prohibition_superior_iff (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z)
    (hpos : ∃ s b, Z.after s b = true) :
    C.Superior lP lV ↔
      ∀ᶠ T in atTop, safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w ≤ mass (genW C) T * z := by
  constructor
  · rintro ⟨hp, -⟩
    exact (hp.apply id chooser_id).mono fun T hT => (util_le_iff Z hV hP T).1 hT
  · intro h
    refine ⟨h.mono fun T hT φ hφ => (prefers_at_iff Z hV hP T).2 hT φ hφ, fun x => min x z,
      chooser_min z, ?_⟩
    exact (Hazard.eventually_exposed_pos Z hpos).mono fun T hT => min_prefers_sure Z hV hP hwz hT

/-- **(exact) When verification is justified, with only the two laws on offer.** If the catastrophe is worse than
prohibition and possible, verification is justified **iff** infinitely often the utilitarian strictly prefers it:
`mass · z < safe · g + exposed · w` for arbitrarily long horizons. -/
theorem verification_justified_iff (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z)
    (hpos : ∃ s b, Z.after s b = true) (hPf : lP ∈ C.feasible) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) :
    C.Justified lV ↔
      ∃ᶠ T in atTop, mass (genW C) T * z < safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w := by
  have key : C.Justified lV ↔ ¬ C.Superior lP lV := by
    constructor
    · intro hJ hs; exact hJ.2 lP hPf hs
    · intro hn
      refine ⟨hVf, fun l hl hs => ?_⟩
      rcases only l hl with rfl | rfl
      · exact hn hs
      · exact Contract.superior_irrefl _ hs
  rw [key, prohibition_superior_iff Z hV hP hwz hpos, Filter.not_eventually]
  simp only [not_le]

end Compare

/-! ## 5. (a) Leaks that do not die out: prohibition is superior -/

section Recurring

variable (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- **(a) A recurring irreversible hazard: prohibition is superior (every chooser).** If the chance of ever having had
a catastrophe tends to one (premise R: leaks that never die out, such as a constant leak `ε > 0` however small), the
future continues (F), harm is not negative (`w ≤ g`), and a catastrophe is worse than prohibition (`w < z`, in the code's
terms `H > V`: a generation after the catastrophe is worse off than a generation without the capability), then
prohibition is superior to verification: every chooser weakly, and the utilitarian strictly, prefers it over every
long enough horizon. The condition `w < z` is exact (`verification_superior_of_le`). -/
theorem prohibition_superior (hR : Recurs Z) (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwz : w < z) (hwg : w ≤ g) : C.Superior lP lV := by
  have hW := mass_tendsto hF
  obtain ⟨δ, hδ0, h2⟩ : ∃ δ > 0, δ * (g - w) ≤ (z - w) / 2 :=
    ⟨(z - w) / (2 * (g - w) + 1), div_pos (by linarith) (by linarith),
      by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith⟩
  refine superior_of_margin Z hV hP ?_
  filter_upwards [safe_small (genW_nonneg C) hW (Hazard.q_nonneg Z) hR hδ0, hW.eventually_gt_atTop 0]
    with T hT hM
  have hE : exposed (genW C) Z.q T = mass (genW C) T - safe (genW C) Z.q T := by
    linarith [safe_add_exposed (genW C) Z.q T]
  rw [hE]
  nlinarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.2 hwg), mul_le_mul_of_nonneg_left h2 hM.le,
    mul_pos hM (sub_pos.2 hwz)]

/-- **(a) Verification is then not justified** whenever prohibition is feasible. -/
theorem verification_not_justified (hR : Recurs Z) (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwz : w < z) (hwg : w ≤ g) (hPf : lP ∈ C.feasible) : ¬ C.Justified lV :=
  fun hJ => hJ.2 lP hPf (prohibition_superior Z hR hF hV hP hwz hwg)

/-- **(a) With only the two laws on offer, prohibition is the justified law.** -/
theorem prohibition_justified (hR : Recurs Z) (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwz : w < z) (hwg : w ≤ g) (hPf : lP ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) :
    C.Justified lP := by
  refine ⟨hPf, fun l hl hs => ?_⟩
  rcases only l hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm (prohibition_superior Z hR hF hV hP hwz hwg) hs

/-- **(a) The explicit horizon (every chooser).** With a constant leak `p` (premise A: a fresh chance at least `p` in
every generation) and generations that do not shrink, every chooser weakly prefers prohibition over every horizon of
`T + 1` generations with `(1 - p)(g - w) ≤ p (T + 1)(z - w)`, that is from
`N* = (1 - p)(g - w) / (p (z - w))` generations on; in the code's terms `N* = (1 - p)(H - c) / (p (H - V))`. -/
theorem prefers_beyond {p : ℝ} (hA : Accumulates Z p) (hN : Monotone (genW C)) (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwg : w ≤ g) {T : ℕ} (hT : (1 - p) * (g - w) ≤ p * ((T : ℝ) + 1) * (z - w)) :
    ∀ φ, Chooser φ → C.value T φ lV ≤ C.value T φ lP := by
  rw [prefers_at_iff Z hV hP T]
  have hb := safe_bound (genW_nonneg C) hN hA.p_pos hA.p_le hA.bound T
  have hM := mass_nonneg (genW_nonneg C) T
  have hpT : 0 < p * ((T : ℝ) + 1) := mul_pos hA.p_pos (by positivity)
  have hE : exposed (genW C) Z.q T = mass (genW C) T - safe (genW C) Z.q T := by
    linarith [safe_add_exposed (genW C) Z.q T]
  rw [hE]
  have h1 : p * ((T : ℝ) + 1) * (safe (genW C) Z.q T * (g - w)) ≤
      p * ((T : ℝ) + 1) * (mass (genW C) T * (z - w)) := by
    have e1 := mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hwg)
    have e2 := mul_le_mul_of_nonneg_right hT hM
    nlinarith
  have := le_of_mul_le_mul_left h1 hpT
  nlinarith

/-- Premise A makes the hazard recur (premise R). -/
theorem Accumulates.recurs {p : ℝ} (hA : Accumulates Z p) : Recurs Z := by
  have h0 : 0 ≤ 1 - p := by linarith [hA.p_le]
  have h1 : 1 - p < 1 := by linarith [hA.p_pos]
  have hpow : Tendsto (fun n : ℕ => (1 - p) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_add_atTop_nat 1)
  have hlow : Tendsto (fun n : ℕ => 1 - (1 - p) ^ (n + 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hpow
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => show 1 - (1 - p) ^ (n + 1) ≤ Z.q n by linarith [hA.bound n]) (Hazard.q_le_one Z)

/-- **Fresh leaks that do not die out make the hazard recur.** If in every generation a misuse slips with chance at
least `ε k` and `∑ ε k = ∞`, premise R holds. -/
theorem FreshLeaks.recurs {ε : ℕ → ℝ} (hL : FreshLeaks Z ε) (hns : ¬ Summable ε) : Recurs Z := by
  have hS := survival_tendsto_zero hL.nonneg hL.le_one hns
  have hlow : Tendsto (fun n => 1 - survival ε n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hS
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => show 1 - survival ε n ≤ Z.q n by linarith [hL.bound n]) (Hazard.q_le_one Z)

/-- Independent leaks are fresh leaks. -/
theorem IndependentLeaks.fresh {ε : ℕ → ℝ} (h : IndependentLeaks Z ε) : FreshLeaks Z ε :=
  ⟨h.nonneg, h.le_one, fun n => by rw [h.eq n]; linarith⟩

/-- Independent leaks obey the leak bound (the union bound). -/
theorem IndependentLeaks.leakBound {ε : ℕ → ℝ} (h : IndependentLeaks Z ε) : LeakBound Z ε :=
  ⟨h.nonneg, fun n => by rw [h.eq n]; exact one_sub_survival_le h.nonneg h.le_one n⟩

/-- **(c) Under independent leaks, the hazard recurs iff the leaks are not summable.** With every slip chance below
one, the chance of ever having had a catastrophe tends to one **iff** `∑ ε k = ∞`. -/
theorem IndependentLeaks.recurs_iff {ε : ℕ → ℝ} (h : IndependentLeaks Z ε) (hlt : ∀ k, ε k < 1) :
    Recurs Z ↔ ¬ Summable ε := by
  refine ⟨fun hR hs => ?_, (IndependentLeaks.fresh Z h).recurs Z⟩
  obtain ⟨δ, hδ, hb⟩ := survival_bounded_below h.nonneg hlt hs
  have : (1 : ℝ) ≤ 1 - δ := le_of_tendsto' hR fun n => by rw [h.eq n]; linarith [hb n]
  linarith

/-- Under a leak bound with summable leaks, the chance of ever having a catastrophe is at most `∑ ε k`. -/
theorem LeakBound.le_tsum {ε : ℕ → ℝ} (h : LeakBound Z ε) (hs : Summable ε) (n : ℕ) : Z.q n ≤ ∑' k, ε k :=
  (h.bound n).trans (partial_le_tsum h.nonneg hs (n + 1))

end Recurring

/-! ## 6. (b) Leaks that die out: verification for the utilitarian, the veil silent, the cascade decides -/

section Dying

variable (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- **(b) Verification wins for the utilitarian when the catastrophe's long-run share stays below the value kept.**
If in every generation that has positions the chance of living after a catastrophe is at most `Q`, harm is not
negative, and `Q (g - w) < g - z` (in the code's terms `(1 - Q) c + Q H < V`: the expected loss of verification, with `Q`
the chance that a misuse ever slips through, is below the value of the capability), then over every long enough
horizon the utilitarian strictly prefers verification. **Utilitarian only** (see `verification_not_superior`). -/
theorem verification_util_better' (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) {Q : ℝ}
    (hQ : ∀ n, 0 < genW C n → Z.q n ≤ Q) (hQm : Q * (g - w) < g - z) :
    ∀ᶠ T in atTop, C.value T id lP < C.value T id lV := by
  filter_upwards [Hazard.eventually_mass_pos Z] with T hM
  rw [value_after Z hV, value_sure Z hP]
  refine mul_lt_mul_of_pos_left ?_ Z.stateMass_pos
  have hE := exposed_le (genW_nonneg C) hQ T
  have hS : safe (genW C) Z.q T = mass (genW C) T - exposed (genW C) Z.q T := by
    linarith [safe_add_exposed (genW C) Z.q T]
  show mass (genW C) T * z < safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_right hE (sub_nonneg.2 hwg),
    mul_pos hM (show 0 < g - z - Q * (g - w) by linarith)]

/-- **(b)** `verification_util_better'` with the chance bounded in every generation: if the chance of ever having had
a catastrophe stays at most `Q` (leaks that die out) and `Q (g - w) < g - z`, the utilitarian eventually strictly
prefers verification. -/
theorem verification_util_better (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) {Q : ℝ}
    (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) < g - z) :
    ∀ᶠ T in atTop, C.value T id lP < C.value T id lV :=
  verification_util_better' Z hV hP hwg (fun n _ => hQ n) hQm

/-- **(b, every chooser) Prohibition is then not superior:** the veil does not reject verification. -/
theorem prohibition_not_superior (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) {Q : ℝ}
    (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) < g - z) : ¬ C.Superior lP lV :=
  not_superior_of_lt chooser_id (verification_util_better Z hV hP hwg hQ hQm)

/-- **(b) But verification is not superior either, whatever the leaks, when a catastrophe is worse than
prohibition.** If `w < z` and a catastrophe is possible at all, the maximin chooser `min (·, z)` strictly prefers
prohibition over every long enough horizon. So "verification is superior" holds for the utilitarian only. -/
theorem verification_not_superior (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z)
    (hpos : ∃ s b, Z.after s b = true) : ¬ C.Superior lV lP :=
  not_superior_of_lt (chooser_min z)
    ((Hazard.eventually_exposed_pos Z hpos).mono fun _ hT => min_prefers_sure Z hV hP hwz hT)

/-- **Where a catastrophe is no worse than prohibition, verification is superior, whatever the leaks (every
chooser, Pareto).** If `z ≤ w` (in the code's terms `H ≤ V`), prohibition is below verification's good outcome (`z < g`) and
some position is safe in some state, verification is better for some position and worse for none. So `w < z` in
`prohibition_superior` is exact. -/
theorem verification_superior_of_le (hV : Leaky Z lV g w) (hP : Sure C lP z) (hzw : z ≤ w) (hzg : z < g)
    (hsafe : ∃ s b, Z.after s b = false) : C.Superior lV lP := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · rw [hP s b, hV s b]; split_ifs <;> linarith
  · obtain ⟨s, b, h⟩ := hsafe
    exact ⟨s, b, by rw [hP s b, hV s b, h]; simpa using hzg⟩

/-- **(exact, every chooser) Verification is superior to prohibition iff a catastrophe is no worse than
prohibition.** If prohibition is below verification's good outcome, some position is safe in some state and a
catastrophe is possible: `Superior lV lP ↔ z ≤ w`, whatever the leaks. -/
theorem verification_superior_iff (hV : Leaky Z lV g w) (hP : Sure C lP z) (hzg : z < g)
    (hsafe : ∃ s b, Z.after s b = false) (hpos : ∃ s b, Z.after s b = true) :
    C.Superior lV lP ↔ z ≤ w :=
  ⟨fun h => not_lt.1 fun hwz => verification_not_superior Z hV hP hwz hpos h,
    fun h => verification_superior_of_le Z hV hP h hzg hsafe⟩

/-- **(b) With only the two laws on offer and leaks that die out, the veil justifies both.** Under the hypotheses of
`verification_util_better` and `verification_not_superior`, prohibition and verification are both justified: the
utilitarian blocks prohibition, the maximin chooser blocks verification. -/
theorem both_justified (hV : Leaky Z lV g w) (hP : Sure C lP z) (hPf : lP ∈ C.feasible)
    (hVf : lV ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) (hwg : w ≤ g) (hwz : w < z) {Q : ℝ}
    (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) < g - z) (hpos : ∃ s b, Z.after s b = true) :
    C.Justified lP ∧ C.Justified lV := by
  constructor
  · refine ⟨hPf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact Contract.superior_irrefl _ hs
    · exact verification_not_superior Z hV hP hwz hpos hs
  · refine ⟨hVf, fun l hl hs => ?_⟩
    rcases only l hl with rfl | rfl
    · exact prohibition_not_superior Z hV hP hwg hQ hQm hs
    · exact Contract.superior_irrefl _ hs

/-- **Fewer leaks are better (every chooser).** Two verification regimes with the same outcomes, the second leaking
no more than the first in any generation and less in some generation that has positions: the second is superior.
Strengthening verification over the generations is always worth what it does not cost. -/
theorem fewer_leaks_superior (Z' : Hazard C) {lV' : C.Law} (hV : Leaky Z lV g w) (hV' : Leaky Z' lV' g w)
    (hwg : w < g) (hle : ∀ n, Z'.q n ≤ Z.q n) (hlt : ∃ n, 0 < genW C n ∧ Z'.q n < Z.q n) :
    C.Superior lV' lV := by
  have key : ∀ φ T, C.value T φ lV' - C.value T φ lV =
      Contract.mass C * ((exposed (genW C) Z.q T - exposed (genW C) Z'.q T) * (φ g - φ w)) := by
    intro φ T
    rw [value_after Z' hV', value_after Z hV]
    have e1 : safe (genW C) Z'.q T = mass (genW C) T - exposed (genW C) Z'.q T := by
      linarith [safe_add_exposed (genW C) Z'.q T]
    have e2 : safe (genW C) Z.q T = mass (genW C) T - exposed (genW C) Z.q T := by
      linarith [safe_add_exposed (genW C) Z.q T]
    rw [e1, e2]; ring
  have hEle : ∀ T, exposed (genW C) Z'.q T ≤ exposed (genW C) Z.q T := fun T =>
    Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hle n) (genW_nonneg C n)
  have hs : 0 < Contract.mass C := Z.stateMass_pos
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · have := key φ T
    have h3 : 0 ≤ Contract.mass C * ((exposed (genW C) Z.q T - exposed (genW C) Z'.q T) * (φ g - φ w)) :=
      mul_nonneg hs.le (mul_nonneg (sub_nonneg.2 (hEle T)) (sub_nonneg.2 (hφ.1 hwg.le)))
    linarith
  · obtain ⟨n, hn, hq⟩ := hlt
    filter_upwards [eventually_ge_atTop n] with T hT
    have := key id T
    have hlt' : exposed (genW C) Z'.q T < exposed (genW C) Z.q T :=
      Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (genW_nonneg C k))
        ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hT), mul_lt_mul_of_pos_left hq hn⟩
    have h3 : 0 < Contract.mass C * ((exposed (genW C) Z.q T - exposed (genW C) Z'.q T) * (id g - id w)) :=
      mul_pos hs (mul_pos (sub_pos.2 hlt') (by simp only [id]; linarith))
    linarith

end Dying

/-! ## 7. (c) The threshold: whether the chance of ever having a catastrophe tends to one -/

section Threshold

variable (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- **Prohibition is superior when the long-run exposure exceeds the threshold.** If from some generation on the
chance of living after a catastrophe is at least `r ≥ 0` and `g - z < r (g - w)` (in the code's terms
`V < (1 - r) c + r H`), the future continues and harm is not negative, prohibition is superior (every chooser weakly,
the utilitarian strictly). -/
theorem prohibition_superior_of_ge (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g)
    {r : ℝ} (hr0 : 0 ≤ r) (hrq : ∀ᶠ n in atTop, r ≤ Z.q n) (hr : g - z < r * (g - w)) :
    C.Superior lP lV := by
  have hW := mass_tendsto hF
  have hm0 : 0 < r * (g - w) - (g - z) := by linarith
  obtain ⟨δ, hδ0, h2⟩ : ∃ δ > 0, δ * (g - w) ≤ (r * (g - w) - (g - z)) / 2 :=
    ⟨(r * (g - w) - (g - z)) / (2 * (g - w) + 1), div_pos hm0 (by linarith),
      by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith⟩
  refine superior_of_margin Z hV hP ?_
  filter_upwards [exposed_large (genW_nonneg C) hW (Hazard.q_nonneg Z) hr0 hrq (show r - δ < r by linarith),
    hW.eventually_gt_atTop 0] with T hT hM
  have hS : safe (genW C) Z.q T = mass (genW C) T - exposed (genW C) Z.q T := by
    linarith [safe_add_exposed (genW C) Z.q T]
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.2 hwg), mul_le_mul_of_nonneg_left h2 hM.le,
    mul_pos hM hm0]

/-- **(c) The threshold, in the axioms.** Let the catastrophe be irreversible, the chance of ever having had one tend
to `Q` (the probability of ever having a catastrophe), the future continue and harm be nonnegative.
* If `g - z < Q (g - w)` (in the code's terms `V < (1 - Q) c + Q H`), prohibition is superior: every chooser.
* If `Q (g - w) < g - z`, prohibition is not superior, and the utilitarian strictly prefers verification over every
  long enough horizon.
With `Q = 1` (leaks that do not die out) the first case is exactly `w < z`, a catastrophe worse than prohibition
(`H > V`); with `Q < 1` (leaks that die out) the second case holds for every harm `H < (V - c) / Q + c`. -/
theorem threshold (hI : Irreversible Z) {Q : ℝ} (hlim : Tendsto Z.q atTop (𝓝 Q)) (hF : Continues C)
    (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) :
    (g - z < Q * (g - w) → C.Superior lP lV) ∧
      (Q * (g - w) < g - z → ¬ C.Superior lP lV ∧ ∀ᶠ T in atTop, C.value T id lP < C.value T id lV) := by
  refine ⟨fun hQ => ?_, fun hQ => ?_⟩
  · obtain ⟨d, hd0, hd⟩ : ∃ d > 0, d * (g - w) ≤ (Q * (g - w) - (g - z)) / 2 :=
      ⟨(Q * (g - w) - (g - z)) / (2 * (g - w) + 1), div_pos (by linarith) (by linarith),
        by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith⟩
    have hr' : g - z < (Q - d) * (g - w) := by nlinarith
    refine prohibition_superior_of_ge Z hF hV hP hwg (r := max (Q - d) 0) (le_max_right _ _) ?_ ?_
    · filter_upwards [hlim.eventually_const_lt (show Q - d < Q by linarith)] with n hn
      exact max_le hn.le (Hazard.q_nonneg Z n)
    · calc g - z < (Q - d) * (g - w) := hr'
        _ ≤ max (Q - d) 0 * (g - w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hwg)
  · have hQ' : ∀ n, Z.q n ≤ Q := hI.ge_of_tendsto hlim
    exact ⟨prohibition_not_superior Z hV hP hwg hQ' hQ, verification_util_better Z hV hP hwg hQ' hQ⟩

/-- **(c, exact) The hazard recurs iff every chooser comes to prefer prohibition for every catastrophe worse than
losing the capability.** For an irreversible hazard in a continuing future: the chance of ever having had a
catastrophe tends to one **iff** for every value `V > 0` of the capability and every harm `H > V`, over every long
enough horizon `V · mass ≤ H · exposed`, which is exactly when every chooser weakly prefers prohibition (giving
`u - V`) to verification (giving `u`, or `u - H` after a catastrophe; `prefers_at_iff_VH`). If the chance stays below
one, some harm worse than the loss of the capability still leaves verification preferred by the utilitarian. -/
theorem recurs_iff (hI : Irreversible Z) (hF : Continues C) :
    Recurs Z ↔ ∀ V H : ℝ, 0 < V → V < H →
      ∀ᶠ T in atTop, V * mass (genW C) T ≤ H * exposed (genW C) Z.q T :=
  tendsto_one_iff (genW_nonneg C) (mass_tendsto hF) (Hazard.q_nonneg Z) (Hazard.q_le_one Z) hI

/-- **(c, exact, at the level of leaks)** Under independent leaks with every slip chance below one, an irreversible
hazard in a continuing future: **`∑ ε n = ∞` iff for every value `V > 0` and every harm `H > V`, every chooser comes
to prefer prohibition** (`V · mass ≤ H · exposed` over every long enough horizon). A constant leak `ε > 0` is not
summable (`constant_leaks`), nor is one that fades like `1/n` (`harmonic_leaks`); a geometrically falling one is
(`geometric_leaks`). -/
theorem leaks_threshold_iff {ε : ℕ → ℝ} (h : IndependentLeaks Z ε) (hlt : ∀ k, ε k < 1) (hI : Irreversible Z)
    (hF : Continues C) :
    ¬ Summable ε ↔ ∀ V H : ℝ, 0 < V → V < H →
      ∀ᶠ T in atTop, V * mass (genW C) T ≤ H * exposed (genW C) Z.q T := by
  rw [← IndependentLeaks.recurs_iff Z h hlt, recurs_iff Z hI hF]

end Threshold

/-! ## 8. (d) The rule "verification, not prohibition" for recurring irreversible hazards -/

section Rule

variable (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- **(d) Verification of a recurring irreversible hazard is justified only if its leaks die out.** If in every
generation a misuse slips past verification with a fresh chance at least `ε k`, the future continues, harm is not
negative, a catastrophe is worse than prohibition (`w < z`, `H > V`) and prohibition is feasible, then a justified
verification law has summable leaks: `∑ ε k < ∞`. -/
theorem justified_needs_summable {ε : ℕ → ℝ} (hL : FreshLeaks Z ε) (hF : Continues C) (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwz : w < z) (hwg : w ≤ g) (hPf : lP ∈ C.feasible) (hJ : C.Justified lV) :
    Summable ε := by
  by_contra hns
  exact verification_not_justified Z (FreshLeaks.recurs Z hL hns) hF hV hP hwz hwg hPf hJ

/-- **(d) And it is justified when they die out fast enough.** If in every generation a misuse slips with chance at
most `ε k` (any dependence), `∑ ε k` is finite and `(∑ ε k)(g - w) < g - z` (in the code's terms
`(1 - E) c + E H < V` with `E = ∑ ε k`), and only prohibition and verification are on offer, verification is
justified. -/
theorem justified_of_summable {ε : ℕ → ℝ} (hL : LeakBound Z ε) (hs : Summable ε) (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwg : w ≤ g) (hm : (∑' k, ε k) * (g - w) < g - z) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) : C.Justified lV := by
  refine ⟨hVf, fun l hl hsup => ?_⟩
  rcases only l hl with rfl | rfl
  · exact prohibition_not_superior Z hV hP hwg (LeakBound.le_tsum Z hL hs) hm hsup
  · exact Contract.superior_irrefl _ hsup

/-! The cascade below the veil has steps 1–5 (`Contract.Cascade`), whose freedom step (step 2, after step 1,
protection from suffering) is the strict ex ante weighing, "in doubt, freedom" (`Contract.WeighedFreedomStrict`). The
weighing tools are `Lex.Bottlenecks`': `value_le_judged`, `prohibition_fails_weighing` (the weak weighing fails when
the utilitarian strictly prefers the lift), `prohibition_fails_weighing_strict` (the strict weighing fails as soon as
the utilitarian weakly prefers it), `not_mem_cascade` and `not_mem_cascade_strict`. -/

/-- **(b) The utilitarian weakly prefers verification at every horizon when its expected loss is at most the value
kept.** If the chance of ever having had a catastrophe stays at most `Q`, harm is not negative and
`Q (g - w) ≤ g - z` (in the code's terms `(1 - Q) c + Q H ≤ V`), then over every horizon the utilitarian values verification
at least as highly as prohibition. The weak form of `verification_util_better`, for the cascade's strict freedom step.
**Utilitarian only.** -/
theorem verification_util_le (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g) {Q : ℝ}
    (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) ≤ g - z) (T : ℕ) :
    C.value T id lP ≤ C.value T id lV := by
  rw [value_after Z hV, value_sure Z hP]
  refine mul_le_mul_of_nonneg_left ?_ Z.stateMass_pos.le
  have hE := exposed_le (genW_nonneg C) (fun n _ => hQ n) T
  have hM := mass_nonneg (genW_nonneg C) T
  have hS : safe (genW C) Z.q T = mass (genW C) T - exposed (genW C) Z.q T := by
    linarith [safe_add_exposed (genW C) Z.q T]
  show mass (genW C) T * z ≤ safe (genW C) Z.q T * g + exposed (genW C) Z.q T * w
  rw [hS]
  nlinarith [mul_le_mul_of_nonneg_right hE (sub_nonneg.2 hwg), mul_le_mul_of_nonneg_left hQm hM]

/-- **(d) With leaks that die out, the cascade keeps verification, not prohibition (the long-run form of
`Bottlenecks.prohibition_out_of_cascade`).** If the chance of ever having a catastrophe stays at most `Q` with
`Q (g - w) < g - z`, the prohibition curtails a liberty whose lift is verification, and some law left by step 1 of the
cascade (`Contract.cascadeSuffering`) passes the freedom step (the strict weighing), prohibition is not in the
cascade's admissible set (steps 1–5): the freedom step's ex ante weighing (the utilitarian's) decides what
the veil leaves open (`both_justified`). -/
theorem prohibition_out_of_cascade (I : Institutions C) (t : ℝ) (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwg : w ≤ g) {Q : ℝ} (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) < g - z) {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  Bottlenecks.not_mem_cascade I t
    (Bottlenecks.prohibition_fails_weighing I hfree hlift hVf (verification_util_better Z hV hP hwg hQ hQm)) hpass

/-- **(d, strict form) At a tie the cascade still keeps verification, not prohibition.** As
`prohibition_out_of_cascade`, with the expected loss of verification at most the capability's value,
`Q (g - w) ≤ g - z` (in the code's terms `(1 - Q) c + Q H ≤ V`): the cascade's freedom step is the strict weighing
(`Contract.WeighedFreedomStrict`: a curtailment stands only if the protection of others strictly exceeds the
freedom's value), which the prohibition fails as soon as the utilitarian weakly prefers its lift
(`Bottlenecks.prohibition_fails_weighing_strict`, `Bottlenecks.not_mem_cascade_strict`). -/
theorem prohibition_out_of_cascade_of_le (I : Institutions C) (t : ℝ) (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwg : w ≤ g) {Q : ℝ} (hQ : ∀ n, Z.q n ≤ Q) (hQm : Q * (g - w) ≤ g - z) {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t :=
  Bottlenecks.not_mem_cascade_strict I t (Bottlenecks.prohibition_fails_weighing_strict I hfree hlift hVf
    (Eventually.of_forall (verification_util_le Z hV hP hwg hQ hQm))) hpass

/-- **The cascade admits exactly the one justified law** when only one law is justified and the feasible set is
finite and nonempty. -/
theorem cascade_eq_singleton (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    {l₀ : C.Law} (h : ∀ l, C.Justified l → l = l₀) : Contract.Cascade C I t = {l₀} := by
  obtain ⟨l, hl⟩ := Contract.cascade_nonempty I t hfin hne
  have e := h l (Contract.cascade_justified hl)
  subst e
  ext l'
  constructor
  · intro h'; exact Set.mem_singleton_iff.2 (h l' (Contract.cascade_justified h'))
  · intro h'; rw [Set.mem_singleton_iff.1 h']; exact hl

/-- **With two laws on offer and one struck out, the cascade admits exactly the other.** -/
theorem cascade_eq_other (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) (hout : lP ∉ Contract.Cascade C I t) :
    Contract.Cascade C I t = {lV} := by
  have hsub : ∀ l ∈ Contract.Cascade C I t, l = lV := fun l hl => by
    rcases only l (Contract.cascade_justified hl).1 with rfl | rfl
    · exact absurd hl hout
    · rfl
  obtain ⟨l, hl⟩ := Contract.cascade_nonempty I t hfin hne
  have e := hsub l hl
  subst e
  ext l'
  constructor
  · intro h'; exact Set.mem_singleton_iff.2 (hsub l' h')
  · intro h'; rw [Set.mem_singleton_iff.1 h']; exact hl

end Rule

end Bridge

/-! ## 9. Models: the premises are consistent, and the needed ones are needed

Every axiom of `Lex.Axioms` holds in each model. Two individuals in every generation (`ι = ℕ`, the endless world;
`ι = Unit`, one generation), four states of chance one quarter (the first coordinate says which individual of each
generation is the bad actor, G1–G2), two laws: verification (`true`) and prohibition (`false`), both feasible.
Verification gives `1` before a catastrophe and `w0` after one; prohibition gives `1/4` (the capability is worth
`V = 3/4` a generation). With `w0 = 0` a catastrophe costs `H = 1 > V`. -/

namespace Models

/-- The model worlds (as `Catastrophe.Models.world`): two individuals in each generation `g i` (`i : ι`), all humans
on Earth, all actors, one company. -/
abbrev world (ι : Type) [Inhabited ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite) : World where
  Being := ι × Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := g b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ι × Fin 2
  lineage b := b
  lives _ := rfl
  entity_backed _ := ⟨(default, 0), Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto T := ((hfin T).prod Set.finite_univ).subset fun _ hb => ⟨hb, Set.mem_univ _⟩
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- Welfare in the models: verification (`true`) gives `1`, or `w0` after a catastrophe; prohibition (`false`) gives
a quarter. -/
noncomputable def wel (w0 : ℝ) (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : ℝ :=
  cond l (if aft s n then w0 else 1) (1 / 4)

/-- Welfare is at most one (so suffering, one less welfare, is not negative). -/
theorem wel_le_one {w0 : ℝ} (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) (l : Bool) (s : Fin 2 × Fin 2)
    (n : ℕ) : wel w0 aft l s n ≤ 1 := by
  unfold wel
  cases l
  · norm_num
  · simp only [Bool.cond_true]; split_ifs <;> linarith

/-- The four states' chances add up to one. -/
theorem sum_quarter : ∑ _s : Fin 2 × Fin 2, (1 / 4 : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The model contracts. Every axiom of `Lex.Axioms` holds. The prohibition curtails the liberty to use the
capability (`free l _ _ := l = true`). -/
noncomputable abbrev contract (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (w0 : ℝ) (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    Contract (world ι g hfin) where
  Law := Bool
  feasible := Set.univ
  State := Fin 2 × Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1 / 4
  prob_pos _ := by norm_num
  bad s b := b.2 = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨(default, s.1), rfl⟩
  some_good s := ⟨(default, s.1 + 1), trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
  bad_possible b _ := ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), (by decide : ∀ i : Fin 2, ¬ (i = i + 1)) b.2⟩⟩
  bad_chance_eq b b' _ _ := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases i <;> fin_cases i' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    rw [show ((world ι g hfin).finite_lineage L).toFinset = {L} by ext b; simp]
    simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  welfare l s b := wel w0 aft l s (g b.1)
  suffering l s b := 1 - wel w0 aft l s (g b.1)
  share _ _ _ := 0
  good _ x _ := x + 1
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg l s b := by linarith [wel_le_one hw0 aft l s (g b.1)]
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by ring
  good_mono_share _ _ := fun _ _ h => by simpa using h
  good_mono_env _ _ := fun _ _ _ => le_rfl
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by ring
  regen_mono _ := fun _ _ h => h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := wel w0 aft l s (g b.1)
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte, sum_quarter]
    norm_num
  holds _ _ _ := True
  free l _ _ := l = true
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- The model hazards: a being of generation `n` lives after a catastrophe in the state `s` when `aft s n`, which has
chance `qf n`. Premise X′ holds. -/
noncomputable abbrev hazard (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ)
    (hfin : ∀ T, {i | g i ≤ T}.Finite) (w0 : ℝ) (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool)
    (qf : ℕ → ℝ) (hqf : ∀ n, 0 ≤ qf n ∧ qf n ≤ 1)
    (huni : ∀ n, ∑ _s ∈ Finset.univ.filter (fun s => aft s n), (1 / 4 : ℝ) = qf n) :
    Hazard (contract ι g hfin w0 hw0 aft) where
  after s b := aft s (g b.1)
  q := qf
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aft s (g b.1)), (1 / 4 : ℝ) =
      qf (g b.1) * ∑ _s ∈ Finset.univ, (1 / 4 : ℝ)
    rw [huni, sum_quarter, mul_one]
  q_mem := hqf
  inhabited := ⟨(0, 0)⟩

/-- The model institutions: lifting the prohibition's curtailment gives verification; every being controls itself
(the core's `Control`). -/
noncomputable def inst (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (w0 : ℝ) (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) : Institutions (contract ι g hfin w0 hw0 aft) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  competent _ _ := True
  holder _ := (default, 0)
  holder_actor _ := trivial
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun _ => (default, 0)) h
  owner_member _ := Set.mem_univ _

/-- Only the two laws are on offer. -/
theorem only_two (ι : Type) [Inhabited ι] [DecidableEq ι] (g : ι → ℕ) (hfin : ∀ T, {i | g i ≤ T}.Finite)
    (w0 : ℝ) (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    ∀ l ∈ (contract ι g hfin w0 hw0 aft).feasible, l = false ∨ l = true := fun l _ => by cases l <;> simp

/-- Recurring exposure: a being of generation `n ≥ 1` always lives after a catastrophe (the leak recurs and has
struck by then); one of generation 0 does when `s.2 = 1`. -/
def aftR (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

/-- Exposure under a leak that dies out: a misuse slips only in generation 0 (when `s.2 = 1`), never after. -/
def aftD (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1)

/-- The chance of recurring exposure: one half in generation 0, then one. -/
noncomputable def qR (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

/-- The chances of recurring exposure are chances. -/
theorem qR_mem (n : ℕ) : 0 ≤ qR n ∧ qR n ≤ 1 := by unfold qR; split_ifs <;> norm_num

/-- Recurring exposure has chance `qR`. -/
theorem huniR (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftR s n), (1 / 4 : ℝ) = qR n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_two]
  | succ k => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Exposure under the dying leak has chance one half in every generation. -/
theorem huniD (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftD s n), (1 / 4 : ℝ) = 1 / 2 := by
  rw [Finset.sum_filter]
  norm_num [aftD, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Recurring exposure tends to one. -/
theorem qR_tendsto : Tendsto qR atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => by
    show (1 : ℝ) = qR n
    unfold qR
    split_ifs with h
    · exact absurd h (by omega)
    · rfl⟩)

/-- Recurring exposure does not fall. -/
theorem qR_mono : Monotone qR := by
  intro n m hnm
  unfold qR
  split_ifs with h1 h2 h2
  · exact le_rfl
  · norm_num
  · exfalso; omega
  · exact le_rfl

/-- The endless world: generation `n` for every `n`. -/
theorem finN : ∀ T, {i : ℕ | id i ≤ T}.Finite := fun T => Set.finite_le_nat T

/-- In the endless world there is a human in every generation, so the future continues (premise F). -/
theorem continues_endless (w0 : ℝ) (hw0 : w0 ≤ 1) (aft : Fin 2 × Fin 2 → ℕ → Bool) :
    Continues (contract ℕ id finN w0 hw0 aft) :=
  continues_of_humans _ fun n => ⟨(n, 0), rfl, rfl⟩

/-- The leak of the dying model: a misuse slips in generation 0 with chance one half, never after. -/
noncomputable def εD (k : ℕ) : ℝ := if k = 0 then 1 / 2 else 0

/-- The dying leak sums to one half. -/
theorem εD_hasSum : HasSum εD (1 / 2) := hasSum_ite_eq 0 (1 / 2 : ℝ)

/-- Under the dying leak the chance of no catastrophe is one half in every generation. -/
theorem survival_D (n : ℕ) : survival εD n = 1 / 2 := by
  unfold survival
  rw [Finset.prod_range_succ']
  have h : ∀ k ∈ range n, (1 - εD (k + 1)) = 1 := fun k _ => by simp [εD]
  rw [Finset.prod_congr rfl h, Finset.prod_const_one]
  norm_num [εD]

/-- Model R: the recurring hazard (contract). -/
noncomputable abbrev CR := contract ℕ id finN 0 (by norm_num) aftR
/-- Model R: the recurring hazard (hazard). -/
noncomputable abbrev ZR := hazard ℕ id finN 0 (by norm_num) aftR qR qR_mem huniR
/-- Model R: institutions. -/
noncomputable abbrev IR := inst ℕ id finN 0 (by norm_num) aftR

/-- Model D: the dying leak (contract). -/
noncomputable abbrev CD := contract ℕ id finN 0 (by norm_num) aftD
/-- Model D: the dying leak (hazard). -/
noncomputable abbrev ZD := hazard ℕ id finN 0 (by norm_num) aftD (fun _ => 1 / 2)
  (fun _ => ⟨by norm_num, by norm_num⟩) huniD
/-- Model D: institutions. -/
noncomputable abbrev ID := inst ℕ id finN 0 (by norm_num) aftD

/-- **Consistency of (a), and of the adopted premises for force and computation (model R).** An endless world of
`Lex.Axioms` with a leak that never dies out (a fresh chance at least one half in every generation, so `∑ ε = ∞`):
premises R, irreversibility and F hold, and a catastrophe (`0`) is worse than prohibition (`1/4`). Prohibition is
superior, it is justified and verification is not, and the cascade admits prohibition alone. -/
theorem recurring_model (t : ℝ) :
    Recurs ZR ∧ Irreversible ZR ∧ FreshLeaks ZR (fun _ => 1 / 2) ∧ ¬ Summable (fun _ : ℕ => (1 / 2 : ℝ)) ∧
      Continues CR ∧ CR.Superior false true ∧ CR.Justified false ∧ ¬ CR.Justified true ∧
      Contract.Cascade CR IR t = {false} := by
  have hR : Recurs ZR := qR_tendsto
  have hF : Continues CR := continues_endless 0 (by norm_num) aftR
  have hV : Leaky ZR true 1 0 := fun _ _ => rfl
  have hP : Sure CR false (1 / 4) := fun _ _ => rfl
  have hnJ := verification_not_justified ZR hR hF hV hP (by norm_num) (by norm_num) (Set.mem_univ _)
  refine ⟨hR, qR_mono, ⟨fun _ => by norm_num, fun _ => by norm_num, fun n => ?_⟩, constant_leaks (by norm_num),
    hF, prohibition_superior ZR hR hF hV hP (by norm_num) (by norm_num),
    prohibition_justified ZR hR hF hV hP (by norm_num) (by norm_num) (Set.mem_univ _) (only_two _ _ _ _ _ _),
    hnJ, cascade_eq_singleton IR t Set.finite_univ ⟨false, trivial⟩ fun l hl => ?_⟩
  · show 1 - qR n ≤ survival (fun _ => 1 / 2) n
    unfold survival qR
    rw [Finset.prod_const, Finset.card_range]
    split_ifs with h
    · subst h; norm_num
    · rw [sub_self]; positivity
  · cases l with
    | false => rfl
    | true => exact absurd hl hnJ

/-- **Consistency of (b), and premise R is needed for (a) (model D).** An endless world of `Lex.Axioms` with a leak
that dies out (a misuse slips only in generation 0, with chance one half: independent leaks summing to one half). F
holds and a catastrophe is worse than prohibition, but R fails. The utilitarian strictly prefers verification over
every long enough horizon; neither law is superior; both are justified; and the cascade admits verification alone. -/
theorem dying_model (t : ℝ) :
    ¬ Recurs ZD ∧ IndependentLeaks ZD εD ∧ Summable εD ∧ ∑' k, εD k = 1 / 2 ∧ Continues CD ∧
      (∀ᶠ T in atTop, CD.value T id false < CD.value T id true) ∧
      ¬ CD.Superior false true ∧ ¬ CD.Superior true false ∧ CD.Justified false ∧ CD.Justified true ∧
      Contract.Cascade CD ID t = {true} := by
  have hV : Leaky ZD true 1 0 := fun _ _ => rfl
  have hP : Sure CD false (1 / 4) := fun _ _ => rfl
  have hQ : ∀ n, ZD.q n ≤ 1 / 2 := fun _ => le_rfl
  have hQm : (1 / 2 : ℝ) * (1 - 0) < 1 - 1 / 4 := by norm_num
  have hpos : ∃ s b, ZD.after s b = true := ⟨(0, 1), (0, 0), rfl⟩
  have hboth := both_justified ZD hV hP (Set.mem_univ _) (Set.mem_univ _) (only_two _ _ _ _ _ _)
    (by norm_num) (by norm_num) hQ hQm hpos
  -- Step 1 of the cascade keeps verification: its expected welfare (one half) is above prohibition's (a
  -- quarter), so it protects from suffering ex ante. It curtails nothing, so it passes the strict freedom step.
  have hprot : Contract.ProtectsExAnte CD true := by
    intro s b l' _ _
    refine Or.inr (Or.inl ?_)
    cases l'
    · show ∑ s : Fin 2 × Fin 2, (1 / 4 : ℝ) * wel 0 aftD false s (id b.1) ≤
        ∑ s : Fin 2 × Fin 2, (1 / 4 : ℝ) * wel 0 aftD true s (id b.1)
      norm_num [wel, aftD, Fintype.sum_prod_type, Fin.sum_univ_two]
    · exact le_rfl
  have hout : false ∉ Contract.Cascade CD ID t :=
    prohibition_out_of_cascade ZD ID t hV hP (by norm_num) hQ hQm (b := (0, 0)) (x := ()) (by simp) rfl
      (Set.mem_univ _) ⟨true, Contract.mem_cascadeSuffering hboth.2 (Or.inl hprot), fun _ _ h => absurd rfl h⟩
  refine ⟨fun hR => ?_, ⟨fun k => ?_, fun k => ?_, fun n => ?_⟩, εD_hasSum.summable, εD_hasSum.tsum_eq,
    continues_endless 0 (by norm_num) aftD, verification_util_better ZD hV hP (by norm_num) hQ hQm,
    prohibition_not_superior ZD hV hP (by norm_num) hQ hQm,
    verification_not_superior ZD hV hP (by norm_num) hpos, hboth.1, hboth.2,
    cascade_eq_other ID t Set.finite_univ ⟨false, trivial⟩ (only_two _ _ _ _ _ _) hout⟩
  · have h2 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
    have := tendsto_nhds_unique hR h2
    norm_num at this
  · unfold εD; split_ifs <;> norm_num
  · unfold εD; split_ifs <;> norm_num
  · show (1 / 2 : ℝ) = 1 - survival εD n
    rw [survival_D]; norm_num

/-- Model D′: the same dying leak, but a catastrophe that costs `H = 2` (contract). -/
noncomputable abbrev CD' := contract ℕ id finN (-1) (by norm_num) aftD
/-- Model D′ (hazard). -/
noncomputable abbrev ZD' := hazard ℕ id finN (-1) (by norm_num) aftD (fun _ => 1 / 2)
  (fun _ => ⟨by norm_num, by norm_num⟩) huniD

/-- **Leaks that die out are not enough; the condition of (b) is needed (model D′).** The leak of model D (summable,
chance of ever having a catastrophe one half), but a catastrophe costing `H = 2` against the capability's `V = 3/4`:
`Q H = 1 > V`. Prohibition is superior and verification is not justified. So the condition is
`Q (H - c) < V - c`, not merely `∑ ε < ∞`. -/
theorem dying_but_too_harmful :
    Summable εD ∧ ¬ Recurs ZD' ∧ CD'.Superior false true ∧ ¬ CD'.Justified true := by
  have hV : Leaky ZD' true 1 (-1) := fun _ _ => rfl
  have hP : Sure CD' false (1 / 4) := fun _ _ => rfl
  have hI : Irreversible ZD' := fun _ _ _ => le_rfl
  have hlim : Tendsto ZD'.q atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have hsup := (threshold ZD' hI hlim (continues_endless (-1) (by norm_num) aftD) hV hP (by norm_num)).1
    (by norm_num)
  refine ⟨εD_hasSum.summable, fun hR => ?_, hsup, fun hJ => hJ.2 false (Set.mem_univ _) hsup⟩
  have := tendsto_nhds_unique hR hlim
  norm_num at this

/-- The one-generation world. -/
theorem finU : ∀ T, {i : Unit | (fun _ => 0) i ≤ T}.Finite := fun _ => Set.toFinite _

/-- Model 1: one generation, recurring exposure (contract). -/
noncomputable abbrev C1 := contract Unit (fun _ => 0) finU 0 (by norm_num) aftR
/-- Model 1 (hazard). -/
noncomputable abbrev Z1 := hazard Unit (fun _ => 0) finU 0 (by norm_num) aftR qR qR_mem huniR

/-- **Premise F is needed (model 1).** A world of `Lex.Axioms` with only the present generation: the recurring hazard
of model R (premise R holds) and a catastrophe worse than prohibition, but the future does not continue. The
utilitarian strictly prefers verification and the maximin chooser prohibition: both are justified. -/
theorem oneGen_model : Recurs Z1 ∧ ¬ Continues C1 ∧ C1.Justified true ∧ C1.Justified false := by
  have hV : Leaky Z1 true 1 0 := fun _ _ => rfl
  have hP : Sure C1 false (1 / 4) := fun _ _ => rfl
  have hgen : ∀ n, 0 < genW C1 n → Z1.q n ≤ 1 / 2 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; show qR 0 ≤ 1 / 2; norm_num [qR]
    · exfalso
      have : genW C1 n = 0 := Finset.sum_eq_zero fun b hb =>
        absurd (Finset.mem_filter.1 hb).2 (by show ¬ (0 = n); omega)
      linarith
  have hpos : ∃ s b, Z1.after s b = true := ⟨(0, 1), ((), 0), rfl⟩
  refine ⟨qR_tendsto, fun hC => ?_, ⟨Set.mem_univ _, fun l _ hs => ?_⟩, ⟨Set.mem_univ _, fun l _ hs => ?_⟩⟩
  · obtain ⟨T, hT⟩ := (hC.eventually_ge_atTop 3).exists
    have h1 : ∑ b ∈ (world Unit (fun _ => 0) finU).upto T, C1.chance b =
        (((world Unit (fun _ => 0) finU).upto T).card : ℝ) := by simp
    have h2 : ((world Unit (fun _ => 0) finU).upto T).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
    have h3 : (((world Unit (fun _ => 0) finU).upto T).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  · have hu := verification_util_better' Z1 hV hP (by norm_num) hgen (by norm_num)
    cases l
    · exact not_superior_of_lt chooser_id hu hs
    · exact Contract.superior_irrefl _ hs
  · cases l
    · exact Contract.superior_irrefl _ hs
    · exact verification_not_superior Z1 hV hP (by norm_num) hpos hs

end Models

end Lex.LongRun

/-! ## Moved here: leaks that die out, and open release (from `Lex.AIGovernance`) -/

namespace Lex.LongRun

open Finset Filter Topology
open Catastrophe (Hazard genW genW_nonneg)
open Contract (not_superior_of_lt)
variable {W : World} {C : Contract W}

/-- **Slips bounded below never die out.** A chance of a slip at least `σ > 0` in every generation is not
summable. -/
theorem not_summable_of_ge {ε : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k) : ¬ Summable ε := fun hs =>
  LongRun.constant_leaks hσ (Summable.of_nonneg_of_le (fun _ => hσ.le) h hs)

/-- **Slips bounded below from some generation on never die out either.** -/
theorem not_summable_of_eventually_ge {ε : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ) {n₀ : ℕ} (h : ∀ k, n₀ ≤ k → σ ≤ ε k) :
    ¬ Summable ε := fun hs => by
  obtain ⟨k, hk1, hk2⟩ := ((hs.tendsto_atTop_zero.eventually (gt_mem_nhds hσ)).and
    (eventually_ge_atTop n₀)).exists
  exact absurd (h k hk2) (not_le.2 hk1)

/-- **Premise O (open release).** From generation `n₀` on, after the weights of a capability have been released, every
actor holds the capability and no point of control remains. Some actor is bad in every state (G1), and liability
cannot deter a catastrophic misuse (Article M30), so in every generation from `n₀` on a misuse occurs with a fresh
chance of at least `ρ > 0`, whatever happened before. -/
structure OpenRelease (Z : Hazard C) (ε : ℕ → ℝ) (ρ : ℝ) (n₀ : ℕ) : Prop where
  fresh : FreshLeaks Z ε
  rho_pos : 0 < ρ
  after : ∀ k, n₀ ≤ k → ρ ≤ ε k

/-- **(d) A release makes the hazard recur**: under premise O the chance of ever having had a catastrophe tends to one
(premise R of `Lex.LongRun`). Once released, the weights cannot be recalled, so no later law brings the chance down:
the leak never dies out. -/
theorem OpenRelease.recurs {Z : Hazard C} {ε : ℕ → ℝ} {ρ : ℝ} {n₀ : ℕ} (h : OpenRelease Z ε ρ n₀) : Recurs Z :=
  FreshLeaks.recurs Z h.fresh (not_summable_of_eventually_ge h.rho_pos h.after)

/-- **In the long run every chooser prefers a leak that dies out to one that recurs.** Compare a law `lR` whose hazard
recurs (premise R; welfare `gR` before a catastrophe, `w` after) with a law `lC` whose chance of ever having had a
catastrophe stays at most `Q < 1` (welfare `gC > w` before, the same `w` after). In a continuing future (F), every
chooser weakly prefers `lC` over every long enough horizon, however much more `lR` gives before the catastrophe. -/
theorem dying_prefers_recurring {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q : ℝ} (hR : Recurs Z)
    (hF : Contract.Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w) (hwR : w ≤ gR) (hwC : w < gC)
    (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∀ᶠ T in atTop, C.value T φ lR ≤ C.value T φ lC := by
  have hW := mass_tendsto hF
  have hM : 0 < Contract.mass C := Z.stateMass_pos
  have hsafeC : ∀ T, (1 - Q) * Catastrophe.mass (genW C) T ≤ Catastrophe.safe (genW C) Z'.q T := by
    intro T
    have hE := exposed_le (genW_nonneg C) (fun n _ => hQ n) T
    linarith [Catastrophe.safe_add_exposed (genW C) Z'.q T]
  have key : ∀ T, C.value T φ lC - C.value T φ lR = Contract.mass C *
      (Catastrophe.safe (genW C) Z'.q T * (φ gC - φ w) - Catastrophe.safe (genW C) Z.q T * (φ gR - φ w)) := by
    intro T
    rw [Bottlenecks.value_after Z' hVC, Bottlenecks.value_after Z hVR]
    have h1 := Catastrophe.safe_add_exposed (genW C) Z'.q T
    have h2 := Catastrophe.safe_add_exposed (genW C) Z.q T
    rw [show Catastrophe.exposed (genW C) Z'.q T =
        Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z'.q T by linarith,
      show Catastrophe.exposed (genW C) Z.q T =
        Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z.q T by linarith]
    ring
  rcases (hφ.1 hwC.le).eq_or_lt with heq | hlt
  · have hgR : φ gR = φ w := Catastrophe.flat_of_eq hφ hwC heq hwR
    refine Eventually.of_forall fun T => ?_
    have h := key T
    rw [hgR, ← heq] at h
    simp only [sub_self, mul_zero] at h
    linarith
  · have hA : 0 ≤ φ gR - φ w := sub_nonneg.2 (hφ.1 hwR)
    have hB : 0 < (1 - Q) * (φ gC - φ w) := mul_pos (by linarith) (sub_pos.2 hlt)
    have hδ : 0 < (1 - Q) * (φ gC - φ w) / (φ gR - φ w + 1) := div_pos hB (by linarith)
    filter_upwards [LongRun.safe_small (genW_nonneg C) hW (LongRun.Hazard.q_nonneg Z) hR hδ] with T hT
    have hm0 : 0 ≤ Catastrophe.mass (genW C) T := Catastrophe.mass_nonneg (genW_nonneg C) T
    have h2 : (1 - Q) * (φ gC - φ w) / (φ gR - φ w + 1) * (φ gR - φ w) ≤ (1 - Q) * (φ gC - φ w) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h1 : Catastrophe.safe (genW C) Z.q T * (φ gR - φ w) ≤
        (1 - Q) * (φ gC - φ w) * Catastrophe.mass (genW C) T := by
      calc Catastrophe.safe (genW C) Z.q T * (φ gR - φ w)
          ≤ (1 - Q) * (φ gC - φ w) / (φ gR - φ w + 1) * Catastrophe.mass (genW C) T * (φ gR - φ w) :=
            mul_le_mul_of_nonneg_right hT hA
        _ = ((1 - Q) * (φ gC - φ w) / (φ gR - φ w + 1) * (φ gR - φ w)) * Catastrophe.mass (genW C) T := by
            ring
        _ ≤ (1 - Q) * (φ gC - φ w) * Catastrophe.mass (genW C) T := mul_le_mul_of_nonneg_right h2 hm0
    have h3 : (1 - Q) * (φ gC - φ w) * Catastrophe.mass (genW C) T ≤
        Catastrophe.safe (genW C) Z'.q T * (φ gC - φ w) := by
      have := mul_le_mul_of_nonneg_right (hsafeC T) (sub_nonneg.2 hlt.le)
      linarith
    have h4 : 0 ≤ C.value T φ lC - C.value T φ lR := by
      rw [key T]
      exact mul_nonneg hM.le (by linarith)
    linarith

/-- **`dying_prefers_recurring`, with one horizon for every chooser.** The horizon past which every chooser weakly
prefers controlled access is the same for all choosers: by the chord bound (`Catastrophe.chooser_chord_bound`),
`φ gR - φ w ≤ K (φ gC - φ w)` with `K = max 1 ((gR - w) / (gC - w))` free of the chooser, so the share
`(1 - Q) / K` of safe positions under the release serves every chooser at once. -/
theorem dying_prefers_recurring_uniform {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q : ℝ} (hR : Recurs Z)
    (hF : Contract.Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w) (hwR : w ≤ gR) (hwC : w < gC)
    (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) :
    ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ lR ≤ C.value T φ lC := by
  have hW := mass_tendsto hF
  have hM : 0 < Contract.mass C := Z.stateMass_pos
  have hsafeC : ∀ T, (1 - Q) * Catastrophe.mass (genW C) T ≤ Catastrophe.safe (genW C) Z'.q T := by
    intro T
    have hE := exposed_le (genW_nonneg C) (fun n _ => hQ n) T
    linarith [Catastrophe.safe_add_exposed (genW C) Z'.q T]
  have key : ∀ φ T, C.value T φ lC - C.value T φ lR = Contract.mass C *
      (Catastrophe.safe (genW C) Z'.q T * (φ gC - φ w) - Catastrophe.safe (genW C) Z.q T * (φ gR - φ w)) := by
    intro φ T
    rw [Bottlenecks.value_after Z' hVC, Bottlenecks.value_after Z hVR]
    have h1 := Catastrophe.safe_add_exposed (genW C) Z'.q T
    have h2 := Catastrophe.safe_add_exposed (genW C) Z.q T
    rw [show Catastrophe.exposed (genW C) Z'.q T =
        Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z'.q T by linarith,
      show Catastrophe.exposed (genW C) Z.q T =
        Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z.q T by linarith]
    ring
  set K := max 1 ((gR - w) / (gC - w)) with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hε : 0 < (1 - Q) / K := div_pos (by linarith) hK0
  filter_upwards [LongRun.safe_small (genW_nonneg C) hW (LongRun.Hazard.q_nonneg Z) hR hε] with T hT φ hφ
  have hm0 : 0 ≤ Catastrophe.mass (genW C) T := Catastrophe.mass_nonneg (genW_nonneg C) T
  have hA : 0 ≤ φ gR - φ w := sub_nonneg.2 (hφ.1 hwR)
  have hδ : 0 ≤ φ gC - φ w := sub_nonneg.2 (hφ.1 hwC.le)
  have hc : φ gR - φ w ≤ K * (φ gC - φ w) := Catastrophe.chooser_chord_bound hφ hwC
  have hεm : 0 ≤ (1 - Q) / K * Catastrophe.mass (genW C) T := mul_nonneg hε.le hm0
  have h1 : Catastrophe.safe (genW C) Z.q T * (φ gR - φ w) ≤
      (1 - Q) / K * Catastrophe.mass (genW C) T * (φ gR - φ w) := mul_le_mul_of_nonneg_right hT hA
  have h2 : (1 - Q) / K * Catastrophe.mass (genW C) T * (φ gR - φ w) ≤
      (1 - Q) / K * Catastrophe.mass (genW C) T * (K * (φ gC - φ w)) := mul_le_mul_of_nonneg_left hc hεm
  have e : (1 - Q) / K * Catastrophe.mass (genW C) T * (K * (φ gC - φ w)) =
      (1 - Q) * Catastrophe.mass (genW C) T * (φ gC - φ w) := by
    field_simp
  have h3 : (1 - Q) * Catastrophe.mass (genW C) T * (φ gC - φ w) ≤
      Catastrophe.safe (genW C) Z'.q T * (φ gC - φ w) := mul_le_mul_of_nonneg_right (hsafeC T) hδ
  have h4 : 0 ≤ C.value T φ lC - C.value T φ lR := by
    rw [key φ T]
    exact mul_nonneg hM.le (by linarith)
  linarith

/-- **... and the utilitarian strictly**, over every long enough horizon. -/
theorem dying_util_better {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q : ℝ} (hR : Recurs Z)
    (hF : Contract.Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w) (hwR : w ≤ gR) (hwC : w < gC)
    (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) : ∀ᶠ T in atTop, C.value T id lR < C.value T id lC := by
  have hW := mass_tendsto hF
  have hM : 0 < Contract.mass C := Z.stateMass_pos
  have hA : 0 ≤ gR - w := sub_nonneg.2 hwR
  have hB : 0 < (1 - Q) * (gC - w) := mul_pos (by linarith) (sub_pos.2 hwC)
  have hδ : 0 < (1 - Q) * (gC - w) / (2 * (gR - w + 1)) := div_pos hB (by linarith)
  filter_upwards [LongRun.safe_small (genW_nonneg C) hW (LongRun.Hazard.q_nonneg Z) hR hδ,
    LongRun.Hazard.eventually_mass_pos Z] with T hT hmT
  have hE := exposed_le (genW_nonneg C) (fun n _ => hQ n) T
  have hsC := Catastrophe.safe_add_exposed (genW C) Z'.q T
  have hsR := Catastrophe.safe_add_exposed (genW C) Z.q T
  have h2 : (1 - Q) * (gC - w) / (2 * (gR - w + 1)) * (gR - w) ≤ (1 - Q) * (gC - w) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have h1 : Catastrophe.safe (genW C) Z.q T * (gR - w) ≤ (1 - Q) * (gC - w) / 2 * Catastrophe.mass (genW C) T := by
    calc Catastrophe.safe (genW C) Z.q T * (gR - w)
        ≤ (1 - Q) * (gC - w) / (2 * (gR - w + 1)) * Catastrophe.mass (genW C) T * (gR - w) :=
          mul_le_mul_of_nonneg_right hT hA
      _ = ((1 - Q) * (gC - w) / (2 * (gR - w + 1)) * (gR - w)) * Catastrophe.mass (genW C) T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hmT.le
  have h3 : (1 - Q) * (gC - w) * Catastrophe.mass (genW C) T ≤ Catastrophe.safe (genW C) Z'.q T * (gC - w) := by
    have h5 : (1 - Q) * Catastrophe.mass (genW C) T ≤ Catastrophe.safe (genW C) Z'.q T := by linarith
    have := mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 hwC.le)
    linarith
  rw [Bottlenecks.value_after Z hVR, Bottlenecks.value_after Z' hVC]
  refine mul_lt_mul_of_pos_left ?_ hM
  simp only [id]
  rw [show Catastrophe.exposed (genW C) Z'.q T =
      Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z'.q T by linarith,
    show Catastrophe.exposed (genW C) Z.q T =
      Catastrophe.mass (genW C) T - Catastrophe.safe (genW C) Z.q T by linarith]
  nlinarith [mul_pos hB hmT]


end Lex.LongRun
