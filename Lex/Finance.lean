/-
Lex.Finance: financial stability (laws against market failures).

Premises: the veil (`Contract.Justified`); G (some actors are bad, each with the same chance, and nobody can tell
which ex ante); I (self-interest: I1 best responses, I2 "mostly"); and the code's choice that regulation is limited to
market failures, with the capture test of `Lex.MarketFailures` (a regulation is justified only where the failure costs
more than the expected cost of regulating, the regulator's capture included). That test is cited in words and restated
where it is used. The module imports only `Lex.Axioms`. Every result holds for every chooser (every increasing concave
`φ`: Rawls and Harsanyi at once) unless it says otherwise.

**(a) Bank runs (Diamond and Dybvig 1983).**
* Clean model (section 2): the deposit game with `N` depositors. Waiting is a best response when the other patient
  depositors wait (`wait_best`, `wait_best_strict`). Withdrawing is the strict best response when all the others
  withdraw and the bank cannot pay `c₁` to all but one (`run_best`). Both hold at once in numbers
  (`both_equilibria_example`). Runs exist only because the contract insures: with `c₁ ≤ 1` waiting is strictly
  dominant (`wait_dominant`). Insurance: if the depositors' own utility has `u'(1) > R u'(R)` (relative risk aversion
  above one), some contract `1 < c₁ < latePay < R` raises their utility before they learn their type
  (`insurance_gain`; a worked case, `crra2_example`).
* In the axioms (section 3), under premise LS: when the contract's outcomes lie between autarky's
  (`1 ≤ c₁ ≤ c₂ ≤ R`) with no lower mean, every chooser prefers it (`bank_prefers`, by the two-outcome lemma), the
  utilitarian strictly (`bank_superior`), and autarky is not justified (`autarky_not_justified`). Under the derivative
  condition such a contract exists (`deposits_insure`).
* Both equilibria under I: a self-interested patient depositor runs when all the others run (`selfish_runs`) and waits
  when only the impatient withdraw (`selfish_waits`); the impatient withdraw (`impatient_withdraws`); without
  insurance nobody runs (`selfish_waits_uninsured`). Model DD makes the run consistent with every axiom, I included
  (`dd_run`, `dd_good`, `ddK_equilibria`).

**(b) Deposit insurance, or a lender of last resort.** A credible guarantee makes waiting strictly dominant: under I
every self-interested patient depositor waits in every state, so the good outcome is the only equilibrium
(`selfish_waits_guaranteed`). In it the guarantor pays nothing (`topUp_good`); a run would cost it `N (c₁ - 1)`
(`topUp_run`), but none happens. The veil prefers the guarantee: it is better for some depositor and worse for none
(`RunRisk.paretoBetter`), so it is superior (`RunRisk.superior`) and run-prone deposits are not justified
(`RunRisk.uninsured_not_justified`). This holds bankers' conduct fixed; (c) gives the corrective.

**(c) Moral hazard and capital requirements.**
* Clean model (section 4): with insured deposits `1 - k` and limited liability, the owners' gain from an excess risk
  (`θ Rh < Rs`) is the guarantee's put `(1 - θ)(1 - k)` less the loss of mean (`riskGain_eq`); without the put the
  risk never pays (`riskGain_one`). The deterring requirement is `k* = 1 - (Rs - θ Rh)/(1 - θ)`: the risk pays
  exactly below `k*` (`riskGain_pos_iff`, `riskGain_nonpos_iff`, `riskGain_neg_iff`). Some requirement is needed
  iff the loss of mean is below the chance of failure (`kStar_pos_iff`), and full equity always deters
  (`kStar_lt_one`). Under G a bad banker that gains `μ` from the harm needs `k > k* + μ/(1 - θ)` (`bad_deterred_iff`),
  and no requirement deters a looter, whose `μ` exceeds the loss of mean (`looter_undeterred`). A requirement above
  `k* + μbar/(1 - θ)` leaves only bankers it deters and bankers who would take the risk with no guarantee at all
  (`band_of_capital`).
* In the axioms (section 5), with I1: an insured bank below `k*` takes the risk (`hazard`); above `k*` a good,
  self-interested banker holds the safe asset (`capital_deters`); a looter takes it under every requirement
  (`looter_takes_risk`). Under premises BS and BI the capital requirement is better for some and worse for none than
  the guarantee alone (`capital_paretoBetter`): **without a capital requirement the guarantee is rejected**
  (`guarantee_alone_not_justified`). With the band condition the package (guarantee and requirement) also beats
  uninsured deposits (`package_paretoBetter`), and neither alternative is justified (`package`).
* Supervision (premise SV). Under G a supervisor is captured with positive chance and then catches nothing, so
  supervision always misses somewhere (`Supervision.misses`). The capture test, restated: if the utilitarian prefers
  supervision, its cost is at most the loss it stops times the chance that the supervisor is not captured
  (`Supervision.capture_test`). Supervision that passes the expected-cost test is never rejected
  (`Supervision.not_rejected`). Costly supervision that misses the worst case is not superior either
  (`Supervision.not_superior_of_miss`: a cautious chooser objects). So the veil leaves it open
  (`Supervision.open_choice`), and the capture test decides it. **The veil's package**: guarantee and capital
  requirement (every chooser), plus supervision where the capture test passes.

**(d) Systemic risk and concentration.**
* Clean: contagion along a chain reaches every bank when each failing bank's loss exceeds its creditor's capital
  (`fails_all`); a large-exposure limit contains it (`fails_contained`; `failures_count`: `n + 1` failures against
  `1`). Too big to fail: with systemic harm `H x²`, rescue is the cheaper course exactly above the share `β/H`
  (`rescue_iff`). Under I a self-interested authority then rescues the bank, whatever was announced
  (`rescued_regardless`). So the bank captures the guarantee of all its debt (`tbtf_captures`), and only equity above
  `k*` deters it, where a resolvable bank needs equity and bail-in debt together above `k*`
  (`resolvable_deterred_iff`): that difference is the surcharge. The utilitarian's cap on a share is `capStar`
  (`capStar_best`), and it falls as the harm per unit rises (`capStar_anti`), as in `Lex.Concentration` (a).
* In the axioms, premise SR: when what a cap or surcharge gives up in scale is at most the expected systemic loss,
  every chooser prefers it (`Systemic.prefers`; strictly, `Systemic.superior`). With the cap less concentrated in
  economic power, the big bank's law fails the core's deconcentration test and is not justified
  (`Systemic.too_concentrated`, through `Contract.Justified.not_too_concentrated`).

**(e) Money** (Kydland and Prescott 1977; Barro and Gordon 1983). Under discretion the authority's best inflation is
its bias `b`, whatever is expected (`discretion_best`); the only rational expectation is `b`
(`discretion_equilibrium`); commitment to price stability is better by `b²/2` (`commitment_better`). In the axioms,
under premise MP, a bound, independent authority is better for every position (`Monetary.paretoBetter`) and superior
(`Monetary.superior`). Under I a self-interested authority with discretion inflates (`discretion_inflates`), and an
insulated one follows its mandate (`follows_mandate`, restated from `Lex.Courts`' `merits_of_insulated`). Insulation
does not remove G, hence accountability: a published mandate, review, removal for cause.

**Premises introduced** (structures over a `Contract`). Each holds in a model of section 8 in which every axiom of
`Lex.Axioms` holds:
* LS `LiquidityShocks`, with the vocabulary `Pays`: consistent (`dd_liquidity`, `dd_pays_autarky`,
  `dd_pays_guaranteed`). The depositors' own risk aversion (the gain) is **needed**: with `u = id` every other premise
  holds and autarky is justified against the guaranteed contract (`ddId_autarky_justified`).
* DG `PatientChoice`, `ImpatientChoice`: consistent, in a run state and in a calm state (`dd_run`, `dd_good`).
* DI `GuaranteedChoice` and RR `RunRisk`: consistent (`dd_guaranteedChoice`, `dd_runRisk`, `ddK_results`).
* H `Incentive`, BS `BankSystem`, BI `BankIncentives`: consistent (`bk_incentives`, `bk_system`, `bk_package`). The
  band condition of `package_paretoBetter` is not shown needed by a model: without it a moderately bad banker whom
  the market deters may take the risk under the guarantee, and the package need not beat uninsured deposits state by
  state.
* SV `Supervision`: consistent, with the veil leaving the choice open there (`bk_supervision`,
  `bk_supervision_open`).
* RS `Resolution`, SR `Systemic`, MP `Monetary`: consistent (`sy_resolution`, `sy_systemic`, `sy_big_not_justified`,
  `sy_monetary`, `sy_authority`).

**Tools in the core.** The tools of section 1 (`mass`, `expect_le_of_floor`, `expect_le_of_spread`,
`prefers_of_group`, `superior_of_group`, `not_superior_of_floorOn`, `not_superior_of_util`, `sum_ite_prop`) and
`act_ne_of_lt` are the core's; this module keeps no copies. `Models.mk` stays: its world has three
individuals and one legal entity, any feasible set, welfare given directly and economic power for one being, so it is
not `Lex.Worlds.build` (which is over `humans n`, with no entities, every law feasible, welfare minus a suffering and no
power), though it takes conduct, payoffs and malice the same way.

**Not derivable, and the priority rules suggested.**
1. Supervision that passes the expected-cost test but misses the worst case: choosers disagree and both laws are
   justified (`Supervision.open_choice`, `bk_supervision_open`). Rule: the capture test (`Lex.MarketFailures`) as a
   tie-break below the veil: supervise exactly when its expected cost, capture included, is below the loss it stops.
2. How far the capital requirement goes above the deterring level: the veil rejects every level below `k*` (with G,
   `k* + μbar/(1 - θ)`); above it, with equity socially costless (Modigliani and Miller: the owners' private cost is
   the lost put, a transfer), the levels are alike here. Rule: the least restrictive deterring level (the cascade's
   freedom step, and "regulation limited to market failures").
3. A cap on a systemic bank's share or a surcharge: the veil prefers either to too-big-to-fail when the scale given
   up is at most the expected systemic loss. Rule (below the veil): the surcharge first, since it keeps the scale; the
   cap where a holder's harm is beyond what capital deters (a looter), as `Lex.Concentration` suggests ("strengthen
   checks before lowering a cap").
-/
import Lex.Axioms

open Finset Filter Topology

namespace Lex.Finance

open Contract (superior_irrefl superior_of_paretoBetter not_superior_of_le prefers_of_le mass expect_le_of_floor
  expect_le_of_spread prefers_of_group superior_of_group not_superior_of_floorOn not_superior_of_util sum_ite_prop
  act_ne_of_lt)

/-! ## 1. Tools: how the veil ranks insurance, sure outcomes and floors -/

section Tools

/-! The tools this section had are the core's. The total weight of the states is `Contract.mass`; a sure floor beats a lower mean for every chooser
(`Contract.expect_le_of_floor`); insurance is valued by every chooser (`Contract.expect_le_of_spread`); ranking and
superiority within a group (`Contract.prefers_of_group`, `Contract.superior_of_group`); a floor within a group cannot
be overturned from below (`Contract.not_superior_of_floorOn`); the utilitarian's strict preference blocks superiority
(`Contract.not_superior_of_util`); and the expectation of what turns on a property of the state
(`Contract.sum_ite_prop`). What stays here is below. -/

variable {W : World} {C : Contract W}

/-- The total weight of the states is not negative. -/
theorem mass_nonneg (C : Contract W) : 0 ≤ mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le

/-- With a state, the total weight is positive. -/
theorem mass_pos (s₀ : C.State) : 0 < mass C :=
  lt_of_lt_of_le (C.prob_pos s₀)
    (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le) (C.mem_states s₀))

/-- The utilitarian's expectation is the expected welfare. -/
theorem expect_id (l : C.Law) (b : W.Being) :
    Contract.expect C id l b = ∑ s ∈ C.states, C.prob s * C.welfare l s b := rfl

end Tools

/-! ## 2. (a) Bank runs: the Diamond–Dybvig deposit game (a clean model)

`N` depositors each deposit one unit at date 0. The bank invests it in a technology that returns `R > 1` at date 2,
or `1` if it is liquidated at date 1. A deposit pays `c₁` on demand at date 1; what is left is shared among those who
wait. With `k` early withdrawals: while the bank can pay (`k c₁ ≤ N`), each early withdrawer gets `c₁` and each of the
`N - k` who wait gets `R (N - k c₁)/(N - k)`; when it cannot, it liquidates everything, the early withdrawers share
the `N` units pro rata, and those who wait get nothing. Impatient depositors value only date-1 consumption; patient
ones value the total (they can store). -/

section Runs

/-- What each early withdrawer gets when `k` of the `N` depositors withdraw at date 1. -/
noncomputable def early (N c₁ k : ℝ) : ℝ := if k * c₁ ≤ N then c₁ else N / k

/-- What each depositor who waits gets at date 2 when `k` of the `N` withdraw at date 1. -/
noncomputable def late (N R c₁ k : ℝ) : ℝ := if k * c₁ ≤ N then R * (N - k * c₁) / (N - k) else 0

variable {N R c₁ k n : ℝ}

/-- An early withdrawer never gets more than the promised `c₁`. -/
theorem early_le (hk : 0 < k) : early N c₁ k ≤ c₁ := by
  unfold early
  split_ifs with h
  · exact le_rfl
  · rw [div_le_iff₀ hk]
    linarith [not_le.1 h]

/-- An early withdrawer gets something. -/
theorem early_pos (hN : 0 < N) (hc : 0 < c₁) (hk : 0 < k) : 0 < early N c₁ k := by
  unfold early
  split_ifs
  · exact hc
  · exact div_pos hN hk

/-- **(a) The good equilibrium: waiting is a best response when the other patient depositors wait.** When only the
`n` impatient depositors withdraw and the contract is incentive-compatible (`c₁ ≤ late N R c₁ n`), a patient depositor
who withdrew instead would get at most `c₁`. -/
theorem wait_best (hn : 0 ≤ n) (hIC : c₁ ≤ late N R c₁ n) : early N c₁ (n + 1) ≤ late N R c₁ n :=
  (early_le (by linarith)).trans hIC

/-- The strict form: with `c₁ < late N R c₁ n`, waiting is the strict best response. -/
theorem wait_best_strict (hn : 0 ≤ n) (hIC : c₁ < late N R c₁ n) : early N c₁ (n + 1) < late N R c₁ n :=
  (early_le (by linarith)).trans_lt hIC

/-- **(a) The run: withdrawing is the strict best response when all the others withdraw.** If the bank cannot pay
`c₁` even to all but one depositor (`N < (N - 1) c₁`), a depositor who waits while the other `N - 1` withdraw gets
nothing, and one who withdraws with them gets its pro-rata share `1`. -/
theorem run_best (hN : 1 < N) (hrun : N < (N - 1) * c₁) : late N R c₁ (N - 1) < early N c₁ N := by
  have hc : 0 < c₁ := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : ¬ (N - 1) * c₁ ≤ N := not_le.2 hrun
  have h2 : ¬ N * c₁ ≤ N := by nlinarith
  simp only [late, early, h1, h2, ite_false]
  rw [div_self (by linarith)]
  norm_num

/-- **(a) The run is the price of the insurance.** If the deposit contract offers no liquidity insurance (`c₁ ≤ 1`, no
more than the liquidation value), waiting is strictly better for a patient depositor whatever the others do: there is
no run equilibrium. Runs are possible only because the contract insures (`c₁ > 1`). -/
theorem wait_dominant (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R) (hk : 0 ≤ k) (hkN : k + 1 ≤ N) :
    early N c₁ (k + 1) < late N R c₁ k := by
  have h1 : (k + 1) * c₁ ≤ N := by nlinarith
  have h2 : k * c₁ ≤ N := by nlinarith
  have hNk : 0 < N - k := by linarith
  have h3 : N - k ≤ N - k * c₁ := by nlinarith
  simp only [early, late, h1, h2, ite_true]
  rw [lt_div_iff₀ hNk]
  nlinarith

/-- **(a) Both equilibria, in numbers.** Three depositors, one impatient, `R = 5`, `c₁ = 2`. When the patient
depositors wait they get `5/2`, more than withdrawing would give them (`3/2`); when all withdraw, each gets `1`, and
waiting would give `0`. -/
theorem both_equilibria_example :
    early 3 2 (1 + 1) < late 3 5 2 1 ∧ late 3 5 2 (3 - 1) < early 3 2 3 ∧ late 3 5 2 1 = 5 / 2 := by
  refine ⟨wait_best_strict (by norm_num) ?_, run_best (by norm_num) (by norm_num), ?_⟩ <;> norm_num [late]

/-- **(b) What a guarantee costs.** The guarantor's outlay when `k` depositors withdraw early, if it tops up each early
withdrawer to `c₁` and each depositor who waits to `c₂`. -/
noncomputable def topUp (N R c₁ c₂ k : ℝ) : ℝ := k * (c₁ - early N c₁ k) + (N - k) * (c₂ - late N R c₁ k)

/-- **(b) A guarantee costs nothing in the good equilibrium.** When only the `n` impatient depositors withdraw and the
bank can pay them, it pays everyone in full from its own assets: the top-up to `c₂ = late N R c₁ n` is zero. -/
theorem topUp_good (h : n * c₁ ≤ N) : topUp N R c₁ (late N R c₁ n) n = 0 := by
  simp [topUp, early, h]

/-- **(b) It would cost something in a run**: `N (c₁ - 1) > 0` when all withdraw and `c₁ > 1`. Since under the
guarantee a run is no equilibrium, this is never paid. -/
theorem topUp_run (hN : 0 < N) (hc : 1 < c₁) : topUp N R c₁ c₂ N = N * (c₁ - 1) ∧ 0 < N * (c₁ - 1) := by
  have h : ¬ N * c₁ ≤ N := by nlinarith
  refine ⟨?_, mul_pos hN (by linarith)⟩
  simp only [topUp, early, h, ite_false, sub_self, zero_mul, add_zero]
  rw [div_self hN.ne']

/-! ### Optimal liquidity insurance -/

/-- The good equilibrium's payment to a patient depositor when a fraction `π` is impatient and the bank pays `c₁` at
date 1: what is left of the investment, `1 - π c₁` per depositor, returns `R` and is shared among the `1 - π` who
wait. -/
noncomputable def latePay (R π c₁ : ℝ) : ℝ := R * (1 - π * c₁) / (1 - π)

/-- The depositors' expected utility, before they learn their type, under the deposit contract `c₁`. -/
noncomputable def ddValue (u : ℝ → ℝ) (R π c₁ : ℝ) : ℝ := π * u c₁ + (1 - π) * u (latePay R π c₁)

/-- Autarky is the contract `c₁ = 1`: the impatient get the liquidation value `1`, the patient `R`. -/
theorem latePay_one {R π : ℝ} (hπ : π ≠ 1) : latePay R π 1 = R := by
  have h : (1 : ℝ) - π ≠ 0 := sub_ne_zero.2 (Ne.symm hπ)
  unfold latePay
  rw [mul_one, mul_div_assoc, div_self h, mul_one]

/-- `latePay` is the date-2 payment of the deposit game when a fraction `π` of the `N` depositors withdraws. -/
theorem late_eq_latePay {π : ℝ} (hN : 0 < N) (h : π * N * c₁ ≤ N) :
    late N R c₁ (π * N) = latePay R π c₁ := by
  simp only [late, h, ite_true, latePay]
  rw [show N - π * N * c₁ = N * (1 - π * c₁) by ring, show N - π * N = N * (1 - π) by ring, mul_left_comm,
    mul_div_mul_left _ _ hN.ne']

/-- **(a) Diamond–Dybvig: demand deposits insure against liquidity shocks.** If the depositors' own utility `u` has
`u'(1) > R u'(R)` (relative risk aversion above one between `1` and `R`, Diamond and Dybvig's case; for `u = -1/c` it
reads `1 > 1/R`), some deposit contract `c₁ > 1` with `c₁ < latePay < R` (patient depositors still prefer to wait, and
each type stays between its autarky outcomes) gives every depositor, before it learns its type, more expected utility
than autarky. -/
theorem insurance_gain {u : ℝ → ℝ} {d₁ dR π : ℝ} (hu1 : HasDerivAt u d₁ 1) (huR : HasDerivAt u dR R)
    (hdd : R * dR < d₁) (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 1 < R) :
    ∃ c₁, 1 < c₁ ∧ c₁ < latePay R π c₁ ∧ latePay R π c₁ < R ∧ ddValue u R π 1 < ddValue u R π c₁ := by
  have h1π : 0 < 1 - π := by linarith
  have hc2 : HasDerivAt (latePay R π) (R * -(π * 1) / (1 - π)) 1 :=
    ((((hasDerivAt_id (1 : ℝ)).const_mul π).const_sub 1).const_mul R).div_const (1 - π)
  have huR' : HasDerivAt u dR (latePay R π 1) := by rwa [latePay_one hπ1.ne]
  have hcomp : HasDerivAt (fun c => u (latePay R π c)) (dR * (R * -(π * 1) / (1 - π))) 1 :=
    huR'.comp 1 hc2
  have hf : HasDerivAt (ddValue u R π) (π * d₁ + (1 - π) * (dR * (R * -(π * 1) / (1 - π)))) 1 :=
    (hu1.const_mul π).add (hcomp.const_mul (1 - π))
  have hpos : 0 < π * d₁ + (1 - π) * (dR * (R * -(π * 1) / (1 - π))) := by
    have e : (1 - π) * (dR * (R * -(π * 1) / (1 - π))) = -(π * (R * dR)) := by
      calc (1 - π) * (dR * (R * -(π * 1) / (1 - π))) = -(π * (R * dR)) * ((1 - π) / (1 - π)) := by ring
        _ = -(π * (R * dR)) := by rw [div_self h1π.ne', mul_one]
    rw [e]
    nlinarith [mul_pos hπ0 (sub_pos.2 hdd)]
  have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), ddValue u R π 1 < ddValue u R π c := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
    have ht' : ∀ᶠ c in 𝓝[>] (1 : ℝ), 0 < slope (ddValue u R π) 1 c :=
      ht.filter_mono (nhdsWithin_mono _ fun c hc => (Set.mem_Ioi.1 hc).ne')
    filter_upwards [ht', self_mem_nhdsWithin] with c hc hc1
    rw [slope_def_field] at hc
    have hc1' : 0 < c - 1 := sub_pos.2 hc1
    have := (div_pos_iff_of_pos_right hc1').1 hc
    linarith
  have hd : 0 < 1 - π + R * π := by nlinarith
  have hb : 1 < R / (1 - π + R * π) := by
    rw [lt_div_iff₀ hd]
    nlinarith [mul_pos (sub_pos.2 hR) h1π]
  obtain ⟨c, hc, hcI⟩ := (hev.and (Ioo_mem_nhdsGT hb)).exists
  refine ⟨c, hcI.1, ?_, ?_, hc⟩
  · have h := hcI.2
    rw [lt_div_iff₀ hd] at h
    unfold latePay
    rw [lt_div_iff₀ h1π]
    nlinarith
  · unfold latePay
    rw [div_lt_iff₀ h1π]
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < R) hπ0) (sub_pos.2 hcI.1)]

/-- **(a) A worked case: relative risk aversion 2** (`u = 1 - 1/c`, `R = 4`, `π = 1/2`). The deposit contract
`c₁ = 4/3` pays the patient `8/3`, and the depositors' expected utility rises from `3/8` (autarky) to `7/16`. -/
theorem crra2_example :
    latePay 4 (1 / 2) (4 / 3) = 8 / 3 ∧ ddValue (fun c => 1 - 1 / c) 4 (1 / 2) 1 = 3 / 8 ∧
      ddValue (fun c => 1 - 1 / c) 4 (1 / 2) (4 / 3) = 7 / 16 := by
  refine ⟨by norm_num [latePay], by norm_num [ddValue, latePay], by norm_num [ddValue, latePay]⟩

end Runs

/-! ## 3. (a), (b) In the axioms: the deposit contract behind the veil, both equilibria under I, the guarantee -/

section DepositsVeil

open Classical

variable {W : World} {C : Contract W}

/-- **Premise LS (liquidity shocks; Diamond and Dybvig).** `G` are the depositors, and `imp s b` says that the
depositor `b` is impatient in the state `s`: it must consume at date 1. Behind the veil every depositor is impatient
with the same chance `π` (the veil hides the type, as it hides who is bad). -/
structure LiquidityShocks (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (π : ℝ) :
    Prop where
  chance : ∀ b ∈ G, ∑ s ∈ C.states with imp s b, C.prob s = π * mass C

/-- `l` gives each depositor of `G` the welfare `x` in the states where it is impatient and `y` where it is
patient. -/
def Pays (C : Contract W) (l : C.Law) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (x y : ℝ) : Prop :=
  ∀ s b, b ∈ G → C.welfare l s b = if imp s b then x else y

variable {G : Finset W.Being} {imp : C.State → W.Being → Prop} {π : ℝ}

/-- A depositor's expected welfare under a law that gives `x` to the impatient and `y` to the patient. -/
theorem Pays.mean (hLS : LiquidityShocks C G imp π) {l : C.Law} {x y : ℝ} (h : Pays C l G imp x y)
    {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare l s b = mass C * (π * x + (1 - π) * y) := by
  calc ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (if imp s b then x else y) :=
        Finset.sum_congr rfl fun s _ => by rw [h s b hb]
    _ = mass C * (π * x + (1 - π) * y) := by rw [sum_ite_prop, hLS.chance b hb]; ring

/-- Each depositor, valued by any chooser, under the deposit contract and under autarky. -/
theorem bank_expect_le (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂)) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R ≤ π * u c₁ + (1 - π) * u c₂) {b : W.Being} (hbG : b ∈ G)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : Contract.expect C φ la b ≤ Contract.expect C φ lb b := by
  refine expect_le_of_spread (hu (h1.trans (h12.trans h2))) (fun s => ?_) (fun s => ?_) ?_ hφ
  · rw [ha s b hbG]
    split_ifs <;> simp
  · rw [hb s b hbG]
    split_ifs
    · exact ⟨hu h1, hu (h12.trans h2)⟩
    · exact ⟨hu (h1.trans h12), hu h2⟩
  · rw [Pays.mean hLS ha hbG, Pays.mean hLS hb hbG]
    exact mul_le_mul_of_nonneg_left hgain (mass_nonneg C)

/-- **(a) Demand deposits insure against liquidity shocks, for every chooser.** Under autarky (`la`) an impatient
depositor gets the liquidation value `1`, a patient one the return `R`; under the deposit contract (`lb`, in its good
equilibrium) they get `c₁` and `c₂`, with `1 ≤ c₁ ≤ c₂ ≤ R`. If the depositors' own expected utility is no lower under
the contract (Diamond and Dybvig's condition, `insurance_gain`), every chooser behind the veil weakly prefers the
deposit contract: its outcomes lie between autarky's, with no lower mean (the two-outcome lemma). -/
theorem bank_prefers (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R ≤ π * u c₁ + (1 - π) * u c₂) : C.Prefers lb la :=
  prefers_of_group hout fun _ hφ _ hbG => bank_expect_le hLS ha hb hu h1 h12 h2 hgain hbG hφ

/-- **(a) The deposit contract is superior to autarky** when the depositors' expected utility rises strictly: every
chooser weakly prefers it and the utilitarian strictly. -/
theorem bank_superior (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R < π * u c₁ + (1 - π) * u c₂) (hG : G.Nonempty) (s₀ : C.State) :
    C.Superior lb la := by
  refine superior_of_group hout (fun _ hφ _ hbG => bank_expect_le hLS ha hb hu h1 h12 h2 hgain.le hbG hφ) ?_
  obtain ⟨b, hbG⟩ := hG
  refine ⟨b, hbG, ?_⟩
  rw [expect_id, expect_id, Pays.mean hLS ha hbG, Pays.mean hLS hb hbG]
  exact mul_lt_mul_of_pos_left hgain (mass_pos s₀)

/-- **(a) Autarky is not justified** when a deposit contract that raises the depositors' expected utility is
feasible. -/
theorem autarky_not_justified (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R < π * u c₁ + (1 - π) * u c₂) (hG : G.Nonempty) (s₀ : C.State)
    (hlb : lb ∈ C.feasible) : ¬ C.Justified la :=
  fun h => h.2 lb hlb (bank_superior hLS ha hb hout hu h1 h12 h2 hgain hG s₀)

/-- **(a) Diamond–Dybvig behind the veil.** If the depositors' utility has `u'(1) > R u'(R)`, there is a deposit
contract `c₁` (with `1 < c₁ < latePay < R`) such that every law paying it in its good equilibrium is superior to
autarky: every chooser weakly prefers it, the utilitarian strictly. -/
theorem deposits_insure (hLS : LiquidityShocks C G imp π) (hG : G.Nonempty) (s₀ : C.State) {u : ℝ → ℝ}
    (hu : Monotone u) {d₁ dR R : ℝ} (hd₁ : HasDerivAt u d₁ 1) (hdR : HasDerivAt u dR R) (hdd : R * dR < d₁)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 1 < R) {la : C.Law} (ha : Pays C la G imp (u 1) (u R)) :
    ∃ c₁, 1 < c₁ ∧ c₁ < latePay R π c₁ ∧ latePay R π c₁ < R ∧
      ∀ lb, Pays C lb G imp (u c₁) (u (latePay R π c₁)) →
        (∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) → C.Superior lb la := by
  obtain ⟨c₁, h1, h12, h2, hgain⟩ := insurance_gain hd₁ hdR hdd hπ0 hπ1 hR
  refine ⟨c₁, h1, h12, h2, fun lb hb hout =>
    bank_superior hLS ha hb hout hu h1.le h12.le h2.le ?_ hG s₀⟩
  have e : ddValue u R π 1 = π * u 1 + (1 - π) * u R := by rw [ddValue, latePay_one hπ1.ne]
  rw [← e]
  exact hgain

/-! ### Both equilibria under I

A self-interested actor never takes a course that pays it strictly less than another one open to it (premise I1): the
core's `Contract.act_ne_of_lt`. -/

/-- **Premise DG (a patient depositor's choice).** Under the law `l`, in the state `s`, the patient depositor `b` can
withdraw early (`w`) or wait (`v`), while `k` of the others withdraw (as they do in `s`). Withdrawing pays it, by its
own lights, `u (early N c₁ (k + 1))`; waiting pays `u (late N R c₁ k)`. -/
structure PatientChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (N R c₁ k : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u (early N c₁ (k + 1))
  wait : C.payoffIf l s b v = u (late N R c₁ k)

/-- **Premise DG for an impatient depositor**: date-2 consumption is worth nothing to it. -/
structure ImpatientChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (N c₁ k : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u (early N c₁ (k + 1))
  wait : C.payoffIf l s b v = u 0

variable {l : C.Law} {s : C.State} {b : W.Being} {w v : C.Action} {u : ℝ → ℝ} {N R c₁ c₂ k n : ℝ}

/-- **(a) The run is an equilibrium under I.** When all `N - 1` other depositors withdraw and the bank cannot pay `c₁`
to all but one (`N < (N - 1) c₁`), a self-interested patient depositor does not wait: it runs too. -/
theorem selfish_runs (hb : W.actor b) (hs : C.selfish s b) (hg : PatientChoice C l s b w v u N R c₁ (N - 1))
    (hu : StrictMono u) (hN : 1 < N) (hrun : N < (N - 1) * c₁) : C.act l s b ≠ v :=
  act_ne_of_lt hb hs (a' := w) (by rw [hg.withdraw, hg.wait, sub_add_cancel]; exact hu (run_best hN hrun))

/-- **(a) The good outcome is an equilibrium under I.** When only the `n` impatient depositors withdraw and the
contract pays the patient more for waiting (`c₁ < late N R c₁ n`), a self-interested patient depositor does not
withdraw. -/
theorem selfish_waits (hb : W.actor b) (hs : C.selfish s b) (hg : PatientChoice C l s b w v u N R c₁ n)
    (hu : StrictMono u) (hn : 0 ≤ n) (hIC : c₁ < late N R c₁ n) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu (wait_best_strict hn hIC))

/-- **(a) An impatient depositor withdraws**, in either equilibrium, if it is self-interested. -/
theorem impatient_withdraws (hb : W.actor b) (hs : C.selfish s b) (hg : ImpatientChoice C l s b w v u N c₁ k)
    (hu : StrictMono u) (hN : 0 < N) (hc : 0 < c₁) (hk : 0 ≤ k) : C.act l s b ≠ v :=
  act_ne_of_lt hb hs (a' := w) (by rw [hg.withdraw, hg.wait]; exact hu (early_pos hN hc (by linarith)))

/-- **(a) Without insurance there is no run, under I.** If the contract pays no more than the liquidation value
(`c₁ ≤ 1`), a self-interested patient depositor waits whatever the others do. -/
theorem selfish_waits_uninsured (hb : W.actor b) (hs : C.selfish s b)
    (hg : PatientChoice C l s b w v u N R c₁ k) (hu : StrictMono u) (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R)
    (hk : 0 ≤ k) (hkN : k + 1 ≤ N) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu (wait_dominant hc0 hc1 hR hk hkN))

/-! ### (b) The guarantee -/

/-- **Premise DI (a credible guarantee).** Under the guaranteed law, a patient depositor gets `c₁` if it withdraws
early and `c₂` if it waits, whatever the others do: the guarantor (deposit insurance, or a lender of last resort with
the power to suspend convertibility) makes up any shortfall. -/
structure GuaranteedChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (c₁ c₂ : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u c₁
  wait : C.payoffIf l s b v = u c₂

/-- **(b) A credible guarantee removes the run, under I.** With the guarantee, waiting pays a patient depositor `c₂`
and withdrawing `c₁ < c₂`, whatever the others do: a self-interested patient depositor waits in every state. So the good
outcome is the only equilibrium, and in it the guarantee is never called (`topUp_good`). -/
theorem selfish_waits_guaranteed (hb : W.actor b) (hs : C.selfish s b)
    (hg : GuaranteedChoice C l s b w v u c₁ c₂) (hu : StrictMono u) (h : c₁ < c₂) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu h)

/-- **Premise RR (runs happen without a guarantee).** Without the guarantee (`lu`), in the states `run` the depositors
run and each gets the pro-rata share `1` (`run_best`); in the other states they get the good equilibrium's `c₁` or `c₂`.
With the guarantee (`lg`) they get the good equilibrium in every state, at no cost (`selfish_waits_guaranteed`,
`topUp_good`). Nothing else differs. -/
structure RunRisk (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop)
    (lu lg : C.Law) (u : ℝ → ℝ) (c₁ c₂ : ℝ) : Prop where
  calm : ∀ s b, b ∈ G → ¬ run s → C.welfare lu s b = if imp s b then u c₁ else u c₂
  panic : ∀ s b, b ∈ G → run s → C.welfare lu s b = u 1
  guaranteed : Pays C lg G imp (u c₁) (u c₂)
  outside : ∀ s b, b ∉ G → C.welfare lg s b = C.welfare lu s b

variable {run : C.State → Prop} {lu lg : C.Law}

/-- **(b) The guarantee is better for some depositor and worse for none.** -/
theorem RunRisk.paretoBetter (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u) (h1 : 1 < c₁)
    (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) : C.ParetoBetter lg lu := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.guaranteed s b hb]
      by_cases hr : run s
      · rw [h.panic s b hb hr]
        split_ifs
        · exact hu.monotone h1.le
        · exact hu.monotone (h1.le.trans h12)
      · exact (h.calm s b hb hr).le
    · exact (h.outside s b hb).ge
  · obtain ⟨s, hr⟩ := hrun
    obtain ⟨b, hb⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [h.guaranteed s b hb, h.panic s b hb hr]
    split_ifs
    · exact hu h1
    · exact hu (h1.trans_le h12)

/-- **(b) The veil prefers the guarantee, for every chooser** (strictly for the utilitarian): it removes the run at no
cost in equilibrium. Bankers' conduct is held fixed here; (c) shows what the guarantee does to it, and the corrective. -/
theorem RunRisk.superior (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u) (h1 : 1 < c₁)
    (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) : C.Superior lg lu :=
  superior_of_paretoBetter (h.paretoBetter hu h1 h12 hrun hG)

/-- **(b) Uninsured, run-prone deposits are not justified** when the guarantee is feasible. -/
theorem RunRisk.uninsured_not_justified (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  fun hj => hj.2 lg hlg (h.superior hu h1 h12 hrun hG)

end DepositsVeil

/-! ## 4. (c) Moral hazard and capital requirements (a clean model)

A bank has assets `1`, insured deposits `1 - k` and its owners' stake (equity) `k`. It can hold a safe asset that
returns `Rs` for sure, or take an excess risk: an asset that returns `Rh` with chance `θ` and `0` otherwise, with a
lower mean, `θ Rh < Rs`. The owners have limited liability, and the guarantor pays the depositors when the bank
fails. -/

section Hazard

/-- The owners' payoff from the safe asset: `Rs - (1 - k)`. -/
def ownSafe (Rs k : ℝ) : ℝ := Rs - (1 - k)

/-- The owners' expected payoff from the excess risk under limited liability: `θ (Rh - (1 - k))`. -/
def ownRisky (θ Rh k : ℝ) : ℝ := θ * (Rh - (1 - k))

/-- The guarantee's expected outlay when the bank takes the risk: the value of the put the guarantee gives the owners
(Merton 1977), `(1 - θ)(1 - k)`. -/
def putValue (θ k : ℝ) : ℝ := (1 - θ) * (1 - k)

/-- The owners' gain from taking the excess risk rather than holding the safe asset. -/
def riskGain (θ Rh Rs k : ℝ) : ℝ := ownRisky θ Rh k - ownSafe Rs k

/-- **(c) Where the gain comes from.** The owners' gain from the risk is the guarantee's put, less the excess risk's
loss of mean `Rs - θ Rh`: the risk pays them only because the guarantor bears its downside. -/
theorem riskGain_eq (θ Rh Rs k : ℝ) : riskGain θ Rh Rs k = putValue θ k - (Rs - θ * Rh) := by
  unfold riskGain ownRisky ownSafe putValue
  ring

/-- The owners' payoff from the risk is its mean, less the deposits, plus the put. -/
theorem ownRisky_eq (θ Rh k : ℝ) : ownRisky θ Rh k = θ * Rh - (1 - k) + putValue θ k := by
  unfold ownRisky putValue
  ring

/-- **(c) No put, no hazard.** Without the put (depositors who bear and price the risk, or an all-equity bank,
`k = 1`), the owners bear the whole loss of mean: the excess risk never pays them. -/
theorem riskGain_one (θ Rh Rs : ℝ) : riskGain θ Rh Rs 1 = θ * Rh - Rs := by
  unfold riskGain ownRisky ownSafe
  ring

/-- **(c) The capital requirement that deters**: `k* = 1 - (Rs - θ Rh)/(1 - θ)`. -/
noncomputable def kStar (θ Rh Rs : ℝ) : ℝ := 1 - (Rs - θ * Rh) / (1 - θ)

variable {θ Rh Rs k k' μ : ℝ}

/-- **(c) Insured banks take excess risk below `k*`.** The excess risk pays the owners exactly when their stake is
below `k*`. -/
theorem riskGain_pos_iff (hθ : θ < 1) : 0 < riskGain θ Rh Rs k ↔ k < kStar θ Rh Rs := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGain_eq, putValue, kStar]
  constructor
  · intro h
    have : (Rs - θ * Rh) / (1 - θ) < 1 - k := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  · intro h
    have : (Rs - θ * Rh) / (1 - θ) < 1 - k := by linarith
    rw [div_lt_iff₀ h0] at this
    linarith

/-- **(c) The capital requirement `k ≥ k*` makes the excess risk unprofitable** (weakly). -/
theorem riskGain_nonpos_iff (hθ : θ < 1) : riskGain θ Rh Rs k ≤ 0 ↔ kStar θ Rh Rs ≤ k := by
  rw [← not_lt, riskGain_pos_iff hθ, not_lt]

/-- **(c) Above `k*` the excess risk is strictly unprofitable.** -/
theorem riskGain_neg_iff (hθ : θ < 1) : riskGain θ Rh Rs k < 0 ↔ kStar θ Rh Rs < k := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGain_eq, putValue, kStar]
  constructor
  · intro h
    have : 1 - k < (Rs - θ * Rh) / (1 - θ) := by
      rw [lt_div_iff₀ h0]
      linarith
    linarith
  · intro h
    have : 1 - k < (Rs - θ * Rh) / (1 - θ) := by linarith
    rw [lt_div_iff₀ h0] at this
    linarith

/-- The more capital, the less the risk pays. -/
theorem riskGain_anti (hθ : θ ≤ 1) (hk : k ≤ k') : riskGain θ Rh Rs k' ≤ riskGain θ Rh Rs k := by
  rw [riskGain_eq, riskGain_eq, putValue, putValue]
  nlinarith

/-- Strictly so, when the risk can fail. -/
theorem riskGain_strictAnti (hθ : θ < 1) (hk : k < k') : riskGain θ Rh Rs k' < riskGain θ Rh Rs k := by
  rw [riskGain_eq, riskGain_eq, putValue, putValue]
  nlinarith

/-- **(c) A capital requirement is needed** exactly when the excess risk's loss of mean is below its chance of failure:
`0 < k*` iff `Rs - θ Rh < 1 - θ`. -/
theorem kStar_pos_iff (hθ : θ < 1) : 0 < kStar θ Rh Rs ↔ Rs - θ * Rh < 1 - θ := by
  have h0 : 0 < 1 - θ := by linarith
  rw [kStar, sub_pos, div_lt_one h0]

/-- **(c) Full equity always deters**: `k* < 1` whenever the risk is excess (`θ Rh < Rs`). -/
theorem kStar_lt_one (hθ : θ < 1) (hΔ : θ * Rh < Rs) : kStar θ Rh Rs < 1 := by
  have h0 : 0 < 1 - θ := by linarith
  rw [kStar, sub_lt_self_iff]
  exact div_pos (by linarith) h0

/-- **(c) A bad banker needs more capital (G).** A bad banker that gains `μ` from the excess risk's harm to others is
deterred exactly when its stake exceeds `k* + μ/(1 - θ)`. -/
theorem bad_deterred_iff (hθ : θ < 1) : riskGain θ Rh Rs k + μ < 0 ↔ kStar θ Rh Rs + μ / (1 - θ) < k := by
  have h0 : 0 < 1 - θ := by linarith
  have e : kStar θ Rh Rs + μ / (1 - θ) = 1 + (μ - (Rs - θ * Rh)) / (1 - θ) := by
    rw [kStar]
    ring
  rw [e, riskGain_eq, putValue]
  constructor
  · intro h
    have : (μ - (Rs - θ * Rh)) / (1 - θ) < k - 1 := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  · intro h
    have : (μ - (Rs - θ * Rh)) / (1 - θ) < k - 1 := by linarith
    rw [div_lt_iff₀ h0] at this
    linarith

/-- **(c) No capital requirement deters a looter (G).** A bad banker whose gain from the harm exceeds the excess risk's
loss of mean (`μ > Rs - θ Rh`) gains from the risk at every stake up to full equity: capital alone cannot stop it;
supervision, or a cap on what it controls, must. -/
theorem looter_undeterred (hθ : θ ≤ 1) (hk : k ≤ 1) (hμ : Rs - θ * Rh < μ) : 0 < riskGain θ Rh Rs k + μ := by
  rw [riskGain_eq, putValue]
  nlinarith [mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hk)]

/-- **(c) The capital requirement that deters every banker the market would deter.** If every banker's gain from the
harm is at most `μbar` or exceeds the loss of mean (a looter), a stake above `k* + μbar/(1 - θ)` leaves only two
cases: the banker is deterred under the requirement, or it would take the risk even with no guarantee at all. -/
theorem band_of_capital (hθ : θ < 1) {μbar kK : ℝ} (hkK : kStar θ Rh Rs + μbar / (1 - θ) < kK)
    (hμ : μ ≤ μbar ∨ Rs - θ * Rh < μ) : riskGain θ Rh Rs kK + μ < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ := by
  rcases hμ with h | h
  · left
    have := (bad_deterred_iff hθ).2 hkK
    linarith
  · right
    rw [riskGain_one]
    linarith

end Hazard

/-! ## 5. (c) In the axioms: hazard, the capital requirement, the package, supervision -/

section HazardVeil

open Classical

variable {W : World} {C : Contract W}

/-- **Premise H (the banker's incentive).** Under the law `l`, in the state `s`, the banker can hold the safe asset
(`safe`) or take the excess risk (`risky`). By its own lights, taking the risk gains it the owners' gain at the stake
`k` (`riskGain`), plus `μ`, what it gains from the harm to others when it is bad: nothing when it is good (premise G:
the veil does not count this gain, but it moves the banker). -/
structure Incentive (C : Contract W) (l : C.Law) (s : C.State) (banker : W.Being) (safe risky : C.Action)
    (θ Rh Rs k μ : ℝ) : Prop where
  gain : C.payoffIf l s banker risky - C.payoffIf l s banker safe = riskGain θ Rh Rs k + μ
  malice_nonneg : 0 ≤ μ
  malice_good : ¬ C.bad s banker → μ = 0

variable {l : C.Law} {s : C.State} {banker : W.Being} {safe risky : C.Action} {θ Rh Rs k μ : ℝ}

/-- Under I, a banker takes the risk when it pays. -/
theorem Incentive.takes_risk (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hg : 0 < riskGain θ Rh Rs k + μ) : C.act l s banker ≠ safe :=
  act_ne_of_lt hb hs (a' := risky) (by linarith [h.gain])

/-- Under I, a banker holds the safe asset when the risk does not pay. -/
theorem Incentive.holds_safe (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hg : riskGain θ Rh Rs k + μ < 0) : C.act l s banker ≠ risky :=
  act_ne_of_lt hb hs (a' := safe) (by linarith [h.gain])

/-- A self-interested banker that takes the risk finds that it pays, by its own lights. -/
theorem Incentive.gain_nonneg (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (ha : C.act l s banker = risky) : 0 ≤ riskGain θ Rh Rs k + μ := by
  have := C.self_interest l s banker hb hs safe
  rw [ha] at this
  linarith [h.gain]

/-- **(c) Insured banks take excess risk (limited liability, I).** Under a guarantee with too little capital
(`k < k*`), a self-interested banker, good or bad, takes the excess risk. -/
theorem hazard (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker) (hs : C.selfish s banker)
    (hθ : θ < 1) (hk : k < kStar θ Rh Rs) : C.act l s banker ≠ safe :=
  h.takes_risk hb hs (by linarith [(riskGain_pos_iff hθ).2 hk, h.malice_nonneg])

/-- **(c) A capital requirement above `k*` restores the incentive**: a good, self-interested banker holds the safe
asset. -/
theorem capital_deters (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hgood : ¬ C.bad s banker) (hθ : θ < 1) (hk : kStar θ Rh Rs < k) :
    C.act l s banker ≠ risky :=
  h.holds_safe hb hs (by rw [h.malice_good hgood, add_zero]; exact (riskGain_neg_iff hθ).2 hk)

/-- **(c) A looter takes the risk under every capital requirement (G, I).** -/
theorem looter_takes_risk (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hθ : θ ≤ 1) (hk : k ≤ 1) (hμ : Rs - θ * Rh < μ) : C.act l s banker ≠ safe :=
  h.takes_risk hb hs (looter_undeterred hθ hk hμ)

/-- **Premise BS (the banking system).** The positions in `G` (depositors, owners and taxpayers alike) get their
`base`, a deposit part and, per head, the banking system's return: `Rs` when the banker holds the safe asset and `m`
(the risky asset's mean `θ Rh`, pooled over many banks and spread by the guarantee and taxes) when it takes the excess
risk. Without a guarantee (`lu`) the depositors run in the states `run` and get `1` (`run_best`); with one (`lG`, the
guarantee alone; `lK`, the guarantee with a capital requirement) they get the good equilibrium in every state
(`selfish_waits_guaranteed`). The banker has the two courses; one that does not follow its self-interest acts alike
under the three laws: they differ only in the incentives they give. -/
structure BankSystem (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop)
    (run : C.State → Prop) (banker : W.Being) (safe risky : C.Action) (base : W.Being → ℝ) (u : ℝ → ℝ)
    (c₁ c₂ Rs m : ℝ) (lu lG lK : C.Law) : Prop where
  uninsured : ∀ s b, b ∈ G → C.welfare lu s b =
    base b + (if run s then u 1 else if imp s b then u c₁ else u c₂) + (if C.act lu s banker = risky then m else Rs)
  guaranteed : ∀ s b, b ∈ G → C.welfare lG s b =
    base b + (if imp s b then u c₁ else u c₂) + (if C.act lG s banker = risky then m else Rs)
  capital : ∀ s b, b ∈ G → C.welfare lK s b =
    base b + (if imp s b then u c₁ else u c₂) + (if C.act lK s banker = risky then m else Rs)
  outside_G : ∀ s b, b ∉ G → C.welfare lG s b = C.welfare lu s b
  outside_K : ∀ s b, b ∉ G → C.welfare lK s b = C.welfare lu s b
  two_u : ∀ s, C.act lu s banker = safe ∨ C.act lu s banker = risky
  two_G : ∀ s, C.act lG s banker = safe ∨ C.act lG s banker = risky
  two_K : ∀ s, C.act lK s banker = safe ∨ C.act lK s banker = risky
  alike : ∀ s, ¬ C.selfish s banker →
    C.act lG s banker = C.act lK s banker ∧ C.act lu s banker = C.act lK s banker

/-- **Premise BI (the bankers' incentives under the three laws).** Without the guarantee the owners bear the risk
(no put, as at `k = 1`: `riskGain_one`); under the guarantee alone their stake is `kG`; under the capital requirement
it is `kK`. `μ s` is the banker's gain from the harm in the state `s`. -/
structure BankIncentives (C : Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs kG kK : ℝ)
    (μ : C.State → ℝ) (lu lG lK : C.Law) : Prop where
  uninsured : ∀ s, Incentive C lu s banker safe risky θ Rh Rs 1 (μ s)
  guaranteed : ∀ s, Incentive C lG s banker safe risky θ Rh Rs kG (μ s)
  capital : ∀ s, Incentive C lK s banker safe risky θ Rh Rs kK (μ s)

variable {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop} {base : W.Being → ℝ}
  {u : ℝ → ℝ} {c₁ c₂ m kG kK : ℝ} {μ : C.State → ℝ} {lu lG lK : C.Law}

/-- In every state the banking system returns at least as much under the capital requirement as under the guarantee
alone (I1 for a self-interested banker; premise BS for the rest). -/
theorem ret_capital_ge (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hk : kG < kK) (hm : m ≤ Rs) (s : C.State) :
    (if C.act lG s banker = risky then m else Rs) ≤ (if C.act lK s banker = risky then m else Rs) := by
  by_cases hs : C.selfish s banker
  · by_cases hK : C.act lK s banker = risky
    · have h1 := (hI.capital s).gain_nonneg hb hs hK
      have h2 : 0 < riskGain θ Rh Rs kG + μ s := by
        linarith [riskGain_strictAnti (Rh := Rh) (Rs := Rs) hθ hk]
      have hG' : C.act lG s banker = risky :=
        (hB.two_G s).resolve_left ((hI.guaranteed s).takes_risk hb hs h2)
      simp [hK, hG']
    · rw [ite_eq_right hK]
      split_ifs <;> linarith
  · exact le_of_eq (by rw [(hB.alike s hs).1])

/-- In every state the banking system returns at least as much under the capital requirement as without a guarantee,
when every self-interested banker is either deterred by the requirement or would take the risk even without a
guarantee (`band_of_capital`). -/
theorem ret_capital_ge_uninsured (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ ≤ 1)
    (hkK : kK ≤ 1) (hm : m ≤ Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (s : C.State) :
    (if C.act lu s banker = risky then m else Rs) ≤ (if C.act lK s banker = risky then m else Rs) := by
  by_cases hs : C.selfish s banker
  · rcases hband s hs with h | h
    · rw [ite_eq_right ((hI.capital s).holds_safe hb hs h)]
      split_ifs <;> linarith
    · have hu' : C.act lu s banker = risky :=
        (hB.two_u s).resolve_left ((hI.uninsured s).takes_risk hb hs h)
      have h2 : 0 < riskGain θ Rh Rs kK + μ s := by
        linarith [riskGain_anti (Rh := Rh) (Rs := Rs) hθ hkK]
      have hK' : C.act lK s banker = risky :=
        (hB.two_K s).resolve_left ((hI.capital s).takes_risk hb hs h2)
      simp [hu', hK']
  · exact le_of_eq (by rw [(hB.alike s hs).2])

/-- **(c) The capital requirement beats the guarantee alone: better for some, worse for none.** Under BS and BI, with
the guarantee alone below `k*` and the requirement above it, a self-interested good banker takes the excess risk under
the guarantee alone (`hazard`) and holds the safe asset under the requirement (`capital_deters`); a bad banker the
requirement does not deter would take the risk under the guarantee alone too (its gain is larger there). -/
theorem capital_paretoBetter (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hm : m < Rs)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hG : G.Nonempty) : C.ParetoBetter lK lG := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hB.guaranteed s b hbG, hB.capital s b hbG]
      linarith [ret_capital_ge hB hI hb hθ (hkG.trans hkK) hm.le s]
    · exact le_of_eq ((hB.outside_G s b hbG).trans (hB.outside_K s b hbG).symm)
  · obtain ⟨s, hs, hgd⟩ := hgood
    obtain ⟨b, hbG⟩ := hG
    have hG' : C.act lG s banker = risky :=
      (hB.two_G s).resolve_left (hazard (hI.guaranteed s) hb hs hθ hkG)
    have hK' : C.act lK s banker ≠ risky := capital_deters (hI.capital s) hb hs hgd hθ hkK
    refine ⟨s, b, ?_⟩
    rw [hB.guaranteed s b hbG, hB.capital s b hbG, ite_eq_left hG', ite_eq_right hK']
    linarith

/-- **(c) Without a capital requirement the guarantee is rejected**: when the requirement is feasible, the guarantee
alone is not justified (every chooser weakly prefers the requirement, the utilitarian strictly). -/
theorem guarantee_alone_not_justified
    (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hm : m < Rs)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hG : G.Nonempty) (hlK : lK ∈ C.feasible) :
    ¬ C.Justified lG :=
  fun hj => hj.2 lK hlK (superior_of_paretoBetter
    (capital_paretoBetter hB hI hb hθ hkG hkK hm hgood hG))

/-- **(c) The guarantee with the capital requirement beats uninsured deposits: better for some, worse for none.** The
guarantee ends the runs (b); the requirement keeps the banking system's return at least what it is without a
guarantee, when every self-interested banker is deterred by it or would take the risk anyway (`band_of_capital`). -/
theorem package_paretoBetter (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ ≤ 1)
    (hkK : kK ≤ 1) (hm : m ≤ Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (hu : StrictMono u) (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) :
    C.ParetoBetter lK lu := by
  have hdep : ∀ s b, (if run s then u 1 else if imp s b then u c₁ else u c₂) ≤
      (if imp s b then u c₁ else u c₂) := by
    intro s b
    split_ifs
    · exact hu.monotone h1.le
    · exact hu.monotone (h1.le.trans h12)
    · exact le_rfl
    · exact le_rfl
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hB.uninsured s b hbG, hB.capital s b hbG]
      linarith [hdep s b, ret_capital_ge_uninsured hB hI hb hθ hkK hm hband s]
    · exact le_of_eq (hB.outside_K s b hbG).symm
  · obtain ⟨s, hr⟩ := hrun
    obtain ⟨b, hbG⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [hB.uninsured s b hbG, hB.capital s b hbG, ite_eq_left hr]
    have hlt : u 1 < (if imp s b then u c₁ else u c₂) := by
      split_ifs
      · exact hu h1
      · exact hu (h1.trans_le h12)
    linarith [ret_capital_ge_uninsured hB hI hb hθ hkK hm hband s]

/-- **(c) The veil's package: a guarantee with a capital requirement.** Under BS and BI, with the guarantee alone
below `k*` and a requirement above `k*` that deters every banker the market would deter, neither uninsured deposits nor
the guarantee alone is justified when the package is feasible: every chooser weakly prefers the package to each, and
the utilitarian strictly. -/
theorem package (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hkK1 : kK ≤ 1) (hm : m < Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hu : StrictMono u) (h1 : 1 < c₁) (h12 : c₁ ≤ c₂)
    (hrun : ∃ s, run s) (hG : G.Nonempty) (hlK : lK ∈ C.feasible) :
    C.Superior lK lu ∧ C.Superior lK lG ∧ ¬ C.Justified lu ∧ ¬ C.Justified lG := by
  have h1' := superior_of_paretoBetter
    (package_paretoBetter hB hI hb hθ.le hkK1 hm.le hband hu h1 h12 hrun hG)
  have h2' := superior_of_paretoBetter (capital_paretoBetter hB hI hb hθ hkG hkK hm hgood hG)
  exact ⟨h1', h2', fun hj => hj.2 lK hlK h1', fun hj => hj.2 lK hlK h2'⟩

/-! ### Supervision, and the capture test -/

/-- **Premise SV (supervision).** The law `lS` adds supervision to `lK`. It costs every position in `G` the amount
`κ`, and in the states `caught` it stops a looter's excess risk, saving each position the loss `Δ` (`Rs - m`). A
captured (bad) supervisor catches nothing (G). Nothing else differs. -/
structure Supervision (C : Contract W) (G : Finset W.Being) (lK lS : C.Law) (supervisor : W.Being) (κ Δ : ℝ)
    (caught : C.State → Prop) : Prop where
  supervised : ∀ s b, b ∈ G → C.welfare lS s b = C.welfare lK s b - κ + (if caught s then Δ else 0)
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lK s b
  capture : ∀ s, caught s → ¬ C.bad s supervisor

variable {lS : C.Law} {supervisor : W.Being} {κ Δ : ℝ} {caught : C.State → Prop}

/-- What supervision does to a position's expected welfare: minus its cost, plus the loss it stops. -/
theorem Supervision.expect_eq (h : Supervision C G lK lS supervisor κ Δ caught) {b : W.Being} (hb : b ∈ G) :
    Contract.expect C id lS b =
      Contract.expect C id lK b - κ * mass C + (∑ s ∈ C.states with caught s, C.prob s) * Δ := by
  rw [expect_id, expect_id]
  have e : ∀ s, C.prob s * C.welfare lS s b =
      C.prob s * C.welfare lK s b - κ * C.prob s + C.prob s * (if caught s then Δ else 0) := fun s => by
    rw [h.supervised s b hb]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_prop]
  unfold mass
  ring

/-- **(c) Under G supervision always misses somewhere**: the supervisor, an actor, is bad with positive chance, and a
captured supervisor catches nothing. -/
theorem Supervision.misses (h : Supervision C G lK lS supervisor κ Δ caught) (hsup : W.actor supervisor) :
    ∃ s, ¬ caught s := by
  obtain ⟨⟨s, hs⟩, -⟩ := C.bad_possible supervisor hsup
  exact ⟨s, fun hc => h.capture s hc hs⟩

/-- **(c) The capture test (restated from `Lex.MarketFailures`).** If the utilitarian finds a position no worse off
with supervision, its cost is at most the loss it stops weighted by the chance that the supervisor is not captured:
`κ ≤ Δ (1 - p)` per unit of weight, `p` the supervisor's chance of being bad (G2: the same as every actor's). -/
theorem Supervision.capture_test (h : Supervision C G lK lS supervisor κ Δ caught) {b : W.Being} (hb : b ∈ G)
    (hΔ : 0 ≤ Δ) (hutil : Contract.expect C id lK b ≤ Contract.expect C id lS b) :
    κ * mass C ≤ Δ * (mass C - Contract.pBad C supervisor) := by
  rw [h.expect_eq hb] at hutil
  have hsub : ∑ s ∈ C.states with caught s, C.prob s ≤ ∑ s ∈ C.states with ¬ C.bad s supervisor, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, h.capture s (Finset.mem_filter.1 hs).2⟩)
      (fun s _ _ => (C.prob_pos s).le)
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · supervisor) C.prob
  have hp : ∑ s ∈ C.states with ¬ C.bad s supervisor, C.prob s = mass C - Contract.pBad C supervisor := by
    unfold mass Contract.pBad
    linarith
  rw [hp] at hsub
  nlinarith

/-- **(c) Costly supervision that misses the worst case is not superior**: if it costs something and misses a state
in which some position is worst off without it, the cautious chooser `min (·, t)` objects. -/
theorem Supervision.not_superior_of_miss (h : Supervision C G lK lS supervisor κ Δ caught) (hκ : 0 < κ)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hmiss : ¬ caught s₀)
    (hworst : ∀ s b, b ∈ G → C.welfare lK s₀ b₀ ≤ C.welfare lK s b) : ¬ C.Superior lS lK := by
  refine not_superior_of_floorOn (t := C.welfare lK s₀ b₀) h.outside (fun s b hb => hworst s b hb)
    ⟨s₀, b₀, hb₀, ?_⟩
  rw [h.supervised s₀ b₀ hb₀, ite_eq_right hmiss]
  linarith

/-- **(c) Supervision that passes the expected-cost test cannot be rejected**: when its cost is below the expected
loss it stops (`κ < Δ P(caught)`, per unit of weight), the law without it is not superior. -/
theorem Supervision.not_rejected (h : Supervision C G lK lS supervisor κ Δ caught)
    (hgain : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ) (hG : G.Nonempty) :
    ¬ C.Superior lK lS := by
  have hle : ∀ b, Contract.expect C id lK b ≤ Contract.expect C id lS b := by
    intro b
    by_cases hb : b ∈ G
    · rw [h.expect_eq hb]
      linarith
    · exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hb])
  obtain ⟨b, hb⟩ := hG
  exact not_superior_of_util hle ⟨b, by rw [h.expect_eq hb]; linarith⟩

/-- **(c) The veil leaves supervision open; the capture test decides it.** When supervision passes the expected-cost
test but, being costly, misses the worst case (under G it always misses somewhere: `misses`), neither law is superior
to the other: choosers disagree, and both can be justified. The capture test (`Lex.MarketFailures`, as a tie-break
below the veil) then adopts supervision exactly when its expected cost, capture included, is below the loss it
stops. -/
theorem Supervision.open_choice (h : Supervision C G lK lS supervisor κ Δ caught) (hκ : 0 < κ)
    (hgain : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ) (hG : G.Nonempty)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hmiss : ¬ caught s₀)
    (hworst : ∀ s b, b ∈ G → C.welfare lK s₀ b₀ ≤ C.welfare lK s b) :
    ¬ C.Superior lS lK ∧ ¬ C.Superior lK lS :=
  ⟨h.not_superior_of_miss hκ hb₀ hmiss hworst, h.not_rejected hgain hG⟩

end HazardVeil

/-! ## 6. (d) Systemic risk and concentration -/

section Systemic

/-- **Contagion along a chain of banks.** Bank `0` fails (the shock). Bank `i + 1` holds a claim `x i` on bank `i` and
has capital `K (i + 1)`; when bank `i` fails it pays nothing on the claim, and bank `i + 1` fails if that loss exceeds
its capital. -/
def Fails (K x : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | i + 1 => Fails K x i ∧ K (i + 1) < x i

/-- **(d) A failure spreads when each failing bank's loss exceeds its creditor's capital**: every bank of the chain
fails. -/
theorem fails_all {K x : ℕ → ℝ} (h : ∀ i, K (i + 1) < x i) : ∀ i, Fails K x i
  | 0 => trivial
  | i + 1 => ⟨fails_all h i, h i⟩

/-- **(d) A large-exposure limit contains it**: if the first creditor's exposure is within its capital, only the
failing bank fails. -/
theorem fails_contained {K x : ℕ → ℝ} (h0 : x 0 ≤ K 1) : ∀ i, ¬ Fails K x (i + 1)
  | 0 => fun h => absurd h.2 (not_lt.2 h0)
  | i + 1 => fun h => fails_contained h0 i h.1

open Classical in
/-- **(d) How many fail**: all `n + 1` banks of the chain without the limit, one with it. -/
theorem failures_count {K x : ℕ → ℝ} (n : ℕ) :
    ((∀ i, K (i + 1) < x i) → ((Finset.range (n + 1)).filter (Fails K x)).card = n + 1) ∧
      (x 0 ≤ K 1 → ((Finset.range (n + 1)).filter (Fails K x)).card = 1) := by
  refine ⟨fun h => ?_, fun h0 => ?_⟩
  · rw [Finset.filter_true_of_mem fun i _ => fails_all h i, Finset.card_range]
  · have : (Finset.range (n + 1)).filter (Fails K x) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hi⟩
        rcases i with _ | i
        · rfl
        · exact absurd hi (fails_contained h0 i)
      · rintro rfl
        exact ⟨by omega, trivial⟩
    rw [this, Finset.card_singleton]

/-- **(d) Too big to fail.** When a bank with the share `x > 0` of the system fails, rescuing it costs `β x`; letting
it fail costs the system `H x²` (contagion: its losses reach more creditors and hit each harder). The rescue is the
cheaper course exactly above the share `β / H`. -/
theorem rescue_iff {β H x : ℝ} (hx : 0 < x) (hH : 0 < H) : β * x < H * x ^ 2 ↔ β / H < x := by
  rw [div_lt_iff₀ hH]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- The owners' gain from the excess risk at a bank that can be resolved: only its insured deposits `d` are
guaranteed; its other debt can be bailed in, so its holders price the risk. -/
def riskGainResolvable (θ Rh Rs d : ℝ) : ℝ := (1 - θ) * d - (Rs - θ * Rh)

/-- **(d) A bank too big to fail captures the guarantee.** Its creditors expect the rescue, so all its debt `1 - k` is
in effect guaranteed: its owners' gain from the excess risk is `riskGain` at their stake `k`, at least the gain at a
resolvable bank whose insured deposits are `d ≤ 1 - k`. -/
theorem tbtf_captures {θ Rh Rs d k : ℝ} (hθ : θ ≤ 1) (hd : d ≤ 1 - k) :
    riskGainResolvable θ Rh Rs d ≤ riskGain θ Rh Rs k := by
  rw [riskGain_eq, putValue, riskGainResolvable]
  nlinarith

/-- **(d) The surcharge.** A resolvable bank is deterred exactly when its insured deposits are below `1 - k*` (its
equity and bail-in debt together above `k*`); a bank too big to fail only when its equity alone is above `k*`
(`riskGain_neg_iff`). The surcharge on a systemic bank is the bail-in debt that no longer absorbs its losses. -/
theorem resolvable_deterred_iff {θ Rh Rs d : ℝ} (hθ : θ < 1) :
    riskGainResolvable θ Rh Rs d < 0 ↔ d < 1 - kStar θ Rh Rs := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGainResolvable, kStar, sub_sub_cancel, lt_div_iff₀ h0]
  constructor <;> intro h <;> linarith

/-- **(d) Where the cap on a bank's share lies, for the utilitarian chooser** (the form of `Lex.Concentration`'s
utilitarian cap, restated for this harm). The share `x` of the system brings the scale gain `γ x`, and with the chance
`p` (a bad holder, or a failure) the harm `Δ x + H x²`: the loss on its own share plus the contagion it spreads, which
grows with the square of the share (`failures_count`, `rescue_iff`). -/
noncomputable def capStar (γ p Δ H : ℝ) : ℝ := (γ - p * Δ) / (2 * p * H)

/-- **(d) The expected net value of the share `x` is greatest at `capStar`**, and falls by `p H (x - capStar)²` away
from it: the utilitarian chooser's cap. -/
theorem capStar_best {γ p Δ H : ℝ} (hp : 0 < p) (hH : 0 < H) (x : ℝ) :
    γ * x - p * (Δ * x + H * x ^ 2) = γ * capStar γ p Δ H - p * (Δ * capStar γ p Δ H + H * capStar γ p Δ H ^ 2) -
      p * H * (x - capStar γ p Δ H) ^ 2 := by
  have hp' : p ≠ 0 := hp.ne'
  have hH' : H ≠ 0 := hH.ne'
  unfold capStar
  field_simp
  ring

/-- **(d) The cap is lower where the harm per unit is larger** (as in `Lex.Concentration` (a)). A bank too big to fail
is not deterred by the ordinary capital requirement (`tbtf_captures`), so above the rescue threshold its harm per unit
is larger, and the cap lower. -/
theorem capStar_anti {γ p Δ Δ' H : ℝ} (hp : 0 < p) (hH : 0 < H) (hΔ : Δ ≤ Δ') :
    capStar γ p Δ' H ≤ capStar γ p Δ H := by
  unfold capStar
  have h2 : 0 < 2 * p * H := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  nlinarith

end Systemic

section SystemicVeil

open Classical

variable {W : World} {C : Contract W}

/-- **Premise RS (resolution, ex post).** Under the law `l`, in a state `s` in which a large bank fails, the
authority can rescue it, at the cost `cR` to itself by its own lights, or resolve it, at the cost `cF` (the systemic
harm, for which it is blamed). -/
structure Resolution (C : Contract W) (l : C.Law) (s : C.State) (auth : W.Being) (rescue resolve : C.Action)
    (cR cF : ℝ) : Prop where
  pay_rescue : C.payoffIf l s auth rescue = -cR
  pay_resolve : C.payoffIf l s auth resolve = -cF

/-- **(d) Too big to fail is rescued regardless (I).** When resolving the bank costs more than rescuing it, a
self-interested authority does not resolve it, whatever the law announced in advance: a promise not to rescue such a
bank is not credible, and its creditors know it (`tbtf_captures`). -/
theorem rescued_regardless {l : C.Law} {s : C.State} {auth : W.Being} {rescue resolve : C.Action} {cR cF : ℝ}
    (h : Resolution C l s auth rescue resolve cR cF) (ha : W.actor auth) (hs : C.selfish s auth) (hc : cR < cF) :
    C.act l s auth ≠ resolve :=
  act_ne_of_lt ha hs (a' := rescue) (by rw [h.pay_rescue, h.pay_resolve]; linarith)

/-- **Premise SR (systemic risk).** Under `lB` a bank too big to fail takes the excess risk (`tbtf_captures`,
`hazard`): every position in `G` gets the scale gain `g` and the safe return `Rs`, less the systemic loss `L` in the
states `fail` in which the bank fails. Under `lC` (a cap on its share, or a capital surcharge) every position in `G`
gets at least `t` in every state. Nothing else differs. -/
structure Systemic (C : Contract W) (G : Finset W.Being) (lB lC : C.Law) (fail : C.State → Prop) (g Rs L t : ℝ) :
    Prop where
  big : ∀ s b, b ∈ G → C.welfare lB s b = g + Rs - (if fail s then L else 0)
  capped : ∀ s b, b ∈ G → t ≤ C.welfare lC s b
  outside : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lB s b

variable {G : Finset W.Being} {lB lC : C.Law} {fail : C.State → Prop} {g Rs L t : ℝ}

/-- A position's expected welfare under the too-big-to-fail law. -/
theorem Systemic.mean (h : Systemic C G lB lC fail g Rs L t) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lB s b =
      mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L := by
  have e : ∀ s, C.prob s * C.welfare lB s b = C.prob s * (g + Rs) - C.prob s * (if fail s then L else 0) :=
    fun s => by rw [h.big s b hb]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, sum_ite_prop, ← Finset.sum_mul]
  unfold mass
  ring

/-- A floor of `t` gives an expected welfare of at least `t` per unit of weight. -/
theorem mass_mul_le_of_floor {l : C.Law} {b : W.Being} {t : ℝ} (h : ∀ s, t ≤ C.welfare l s b) :
    mass C * t ≤ ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le

/-- **(d) The cap or the surcharge is preferred behind the veil, for every chooser**, when what it gives up in scale
(`g + Rs - t`) is no more than the expected systemic loss: its sure floor beats the big bank's risky outcome, whose
mean is no higher (Jensen). -/
theorem Systemic.prefers (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L ≤ mass C * t) : C.Prefers lC lB :=
  prefers_of_group h.outside fun _ hφ b hb =>
    expect_le_of_floor (fun s => h.capped s b hb) (by rw [h.mean hb]; exact hmean) hφ

/-- **(d) Superior**, when the expected systemic loss exceeds the scale it gives up: every chooser weakly prefers the
cap or surcharge, the utilitarian strictly. -/
theorem Systemic.superior (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < mass C * t) (hG : G.Nonempty) :
    C.Superior lC lB := by
  refine superior_of_group h.outside (fun _ hφ b hb =>
    expect_le_of_floor (fun s => h.capped s b hb) (by rw [h.mean hb]; exact hmean.le) hφ) ?_
  obtain ⟨b, hb⟩ := hG
  refine ⟨b, hb, ?_⟩
  rw [expect_id, expect_id, h.mean hb]
  exact hmean.trans_le (mass_mul_le_of_floor fun s => h.capped s b hb)

/-- **(d) Too big to fail is too concentrated** (P3's deconcentration; `Lex.Concentration`). When the cap is less
concentrated in economic power and the expected systemic loss exceeds the scale it gives up, the big bank's law fails
the core's test (`Contract.Justified.not_too_concentrated`) and is not justified. -/
theorem Systemic.too_concentrated (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < mass C * t) (hG : G.Nonempty)
    (hpow : C.LessConcentrated .economic lC lB) (hlC : lC ∈ C.feasible) :
    (∃ l' ∈ C.feasible, C.LessConcentrated .economic l' lB ∧ C.Superior l' lB) ∧ ¬ C.Justified lB :=
  ⟨⟨lC, hlC, hpow, h.superior hmean hG⟩, fun hj => hj.not_too_concentrated .economic
    ⟨lC, hlC, hpow, h.superior hmean hG⟩⟩

end SystemicVeil

/-! ## 7. (e) Money: a stable unit of account, and an independent but accountable authority -/

section Money

/-- The monetary authority's loss from inflation `π` when the public expects `πe` (Kydland and Prescott 1977; Barro
and Gordon 1983): the cost of inflation `π²/2`, less what a surprise gains it, `b (π - πe)` (seigniorage, or output
above its natural level). -/
noncomputable def bgLoss (b π πe : ℝ) : ℝ := π ^ 2 / 2 - b * (π - πe)

/-- **(e) Under discretion the authority's best inflation is `b`, whatever the public expects.** -/
theorem discretion_best (b π πe : ℝ) : bgLoss b b πe ≤ bgLoss b π πe := by
  unfold bgLoss
  nlinarith [sq_nonneg (π - b)]

/-- **(e) The inflation bias.** The only inflation the public can rationally expect from an authority with discretion
(one that is its own best response when expected) is `b`. -/
theorem discretion_equilibrium {b π : ℝ} (h : ∀ π', bgLoss b π π ≤ bgLoss b π' π) : π = b := by
  have h1 := h b
  unfold bgLoss at h1
  have h2 : (π - b) ^ 2 ≤ 0 := by nlinarith
  have h3 : (π - b) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

/-- **(e) Commitment beats discretion.** An authority bound to price stability (`π = πe = 0`) does better, by its own
measure, than discretion's equilibrium (`π = πe = b`): the bias costs `b²/2` and buys nothing, since it is
expected. -/
theorem commitment_better {b : ℝ} (hb : b ≠ 0) : bgLoss b 0 0 < bgLoss b b b := by
  unfold bgLoss
  nlinarith [mul_self_pos.2 hb]

end Money

section MoneyVeil

open Classical

variable {W : World} {C : Contract W}

/-- **Premise MP (monetary policy).** Under discretion (`lD`) the public's expectation catches up with the authority's
bias `b`, and every position in `G` bears discretion's loss; under an independent authority bound to price stability
(`lI`) it bears the loss of stable prices, `0`. Nothing else differs. -/
structure Monetary (C : Contract W) (G : Finset W.Being) (lD lI : C.Law) (base : W.Being → ℝ) (b : ℝ) : Prop where
  discretion : ∀ s x, x ∈ G → C.welfare lD s x = base x - bgLoss b b b
  independent : ∀ s x, x ∈ G → C.welfare lI s x = base x - bgLoss b 0 0
  outside : ∀ s x, x ∉ G → C.welfare lI s x = C.welfare lD s x

variable {G : Finset W.Being} {lD lI : C.Law} {base : W.Being → ℝ} {b : ℝ}

/-- **(e) A stable unit of account, under an authority bound to it, is better for every position and worse for
none.** -/
theorem Monetary.paretoBetter (h : Monetary C G lD lI base b) (hb : b ≠ 0) (hG : G.Nonempty) (s₀ : C.State) :
    C.ParetoBetter lI lD := by
  have hlt := commitment_better hb
  refine ⟨fun s x => ?_, ?_⟩
  · by_cases hx : x ∈ G
    · rw [h.discretion s x hx, h.independent s x hx]
      linarith
    · exact (h.outside s x hx).ge
  · obtain ⟨x, hx⟩ := hG
    refine ⟨s₀, x, ?_⟩
    rw [h.discretion s₀ x hx, h.independent s₀ x hx]
    linarith

/-- **(e) The veil prefers the bound authority, for every chooser** (strictly for the utilitarian). -/
theorem Monetary.superior (h : Monetary C G lD lI base b) (hb : b ≠ 0) (hG : G.Nonempty) (s₀ : C.State) :
    C.Superior lI lD :=
  superior_of_paretoBetter (h.paretoBetter hb hG s₀)

/-- **(e) A self-interested authority with discretion inflates (I).** If inflating gains it, by its own lights, what
discretion's loss function says (the surprise's gain at the public's expectation `πe`), it does not keep prices
stable. -/
theorem discretion_inflates {l : C.Law} {s : C.State} {auth : W.Being} {stable inflate : C.Action} {πe : ℝ}
    (hp : C.payoffIf l s auth inflate - C.payoffIf l s auth stable = bgLoss b 0 πe - bgLoss b b πe)
    (hb : b ≠ 0) (ha : W.actor auth) (hs : C.selfish s auth) : C.act l s auth ≠ stable := by
  refine act_ne_of_lt ha hs (a' := inflate) ?_
  have : 0 < bgLoss b 0 πe - bgLoss b b πe := by
    unfold bgLoss
    nlinarith [mul_self_pos.2 hb]
  linarith

/-- **(e) An insulated authority follows its mandate (I; restated from `Lex.Courts`' `merits_of_insulated`).** If
under the law no other course pays the authority as much as its mandate (fixed tenure and pay, no instructions, a
published target), a self-interested authority follows the mandate. Insulation removes the pay channel; it does not
remove G (a bad governor), which is why the independence comes with accountability: a published mandate, review, and
removal for cause. -/
theorem follows_mandate {l : C.Law} {s : C.State} {auth : W.Being} {mandate : C.Action} (ha : W.actor auth)
    (hs : C.selfish s auth) (h : ∀ a, a ≠ mandate → C.payoffIf l s auth a < C.payoffIf l s auth mandate) :
    C.act l s auth = mandate := by
  by_contra hne
  exact act_ne_of_lt ha hs (h _ hne) rfl

end MoneyVeil

/-! ## 8. Models: the premises are consistent with every axiom, and the depositors' risk aversion is needed -/

namespace Models

/-- The three beings of the models: individuals in a body on Earth, of the present generation, all actors. -/
abbrev B := Fin 3

/-- The models' world. -/
abbrev world : World where
  Being := B
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ h => by cases h
  animal_not_party := fun _ h => by cases h
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- Every horizon covers the three beings. -/
theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)

open Classical in
/-- **A contract over the models' world.** Finitely many states `S`, equally likely, with the bad actors `bad` (G1,
G2 as hypotheses); laws `L`, the feasible ones `F`; welfare `w` (bounded); actions `A`, with `act` a best response by
the payoffs `pay` (I1), which at the act are welfare plus malice `mal` (zero for good actors); every actor
self-interested (I2); being `2` holds the share `pw l` of economic power under the law `l`; resources and the
environment are slack. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk (S : Type) [Fintype S] (bad : S → B → Prop) (hsb : ∀ s, ∃ b, bad s b)
    (hsg : ∀ s, ∃ b, ¬ bad s b) (hbp : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (hbe : ∀ b b', ∑ _s ∈ Finset.univ.filter (bad · b), (1 : ℝ) = ∑ _s ∈ Finset.univ.filter (bad · b'), (1 : ℝ))
    (L : Type) (F : Set L) (w : L → S → B → ℝ) (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200)
    (A : Type) (act : L → S → B → A) (pay : L → S → B → A → ℝ) (mal : L → S → B → ℝ)
    (hmal : ∀ l s b, 0 ≤ mal l s b) (hmalg : ∀ l s b, ¬ bad s b → mal l s b = 0)
    (hpay : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) (pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) :
    Contract world where
  Law := L
  feasible := F
  State := S
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad
  bad_actor := fun _ _ _ => trivial
  some_bad := hsb
  some_good := fun s => let ⟨b, hb⟩ := hsg s; ⟨b, trivial, hb⟩
  bad_possible := fun b _ => hbp b
  bad_chance_eq := fun b b' _ _ => hbe b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    have h : (world.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := A
  act := act
  payoffIf := pay
  malice := mal
  malice_nonneg := hmal
  malice_good := hmalg
  payoff_act := hpay
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hbr l s b a
  mostly_selfish := fun b _ => by
    obtain ⟨⟨s, -⟩, -⟩ := hbp b
    have hpos : (0 : ℝ) < ∑ x ∈ (Finset.univ : Finset S), (1 : ℝ) :=
      Finset.sum_pos (fun _ _ => one_pos) ⟨s, Finset.mem_univ _⟩
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power l _ d h := if d = .economic ∧ h = .inl 2 then pw l else 0
  power_nonneg := fun l _ d h => by
    split_ifs
    · exact (hpw l).1
    · exact le_rfl
  power_total := fun l _ d H => by
    by_cases hd : d = .economic
    · subst hd
      simp only [true_and]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact (hpw l).2
      · norm_num
    · simp [hd]
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-! ### Model DD: the deposit game, for (a) and (b) -/

/-- The laws of model DD. -/
inductive DDLaw
  | autarky
  | uninsured
  | guaranteed
  deriving DecidableEq

/-- In the state `s` the depositor `s` is impatient, and it is also the bad actor. -/
def badDD (s b : Fin 3) : Prop := s = b

/-- How many of the others withdraw early, from the depositor `b`'s seat, without a guarantee: in the state `0` all
run; in the others only the impatient depositor withdraws. -/
noncomputable def kOth (s b : Fin 3) : ℝ := if s = 0 then 2 else if s = b then 0 else 1

/-- Consumption under each law (three depositors, `R = 5`, `c₁ = 2`, `late 3 5 2 1 = 5/2`). -/
noncomputable def consDD : DDLaw → Fin 3 → B → ℝ
  | .autarky, s, b => if s = b then 1 else 5
  | .uninsured, s, b => if s = 0 then 1 else if s = b then 2 else 5 / 2
  | .guaranteed, s, b => if s = b then 2 else 5 / 2

/-- What each depositor does (`true`: withdraw early). Without a guarantee all run in the state `0`. -/
def actDD : DDLaw → Fin 3 → B → Bool
  | .autarky, _, _ => true
  | .uninsured, s, b => decide (s = 0 ∨ s = b)
  | .guaranteed, s, b => decide (s = b)

/-- What withdrawing (`true`) or waiting would give the depositor, the others acting as they do. -/
noncomputable def payDD : DDLaw → Fin 3 → B → Bool → ℝ
  | .autarky, s, b, _ => consDD .autarky s b
  | .uninsured, s, b, a =>
      if a then early 3 2 (kOth s b + 1) else if s = b then 0 else late 3 5 2 (kOth s b)
  | .guaranteed, s, b, a => if a then 2 else if s = b then 0 else 5 / 2

/-- At its own act each depositor's payoff is its consumption. -/
theorem payDD_act (l : DDLaw) (s b : Fin 3) : payDD l s b (actDD l s b) = consDD l s b := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [payDD, actDD, consDD, kOth, early, late]

/-- Each depositor's act is a best response (premise I1 holds in model DD). -/
theorem payDD_le (l : DDLaw) (s b : Fin 3) (a : Bool) : payDD l s b a ≤ payDD l s b (actDD l s b) := by
  cases l <;> fin_cases s <;> fin_cases b <;> cases a <;> norm_num [payDD, actDD, consDD, kOth, early, late]

/-- Consumption in model DD lies between `1` and `5`. -/
theorem consDD_bounds (l : DDLaw) (s b : Fin 3) : 1 ≤ consDD l s b ∧ consDD l s b ≤ 5 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [consDD]

/-- **Model DD**: three depositors in the deposit game of section 2 (`N = 3`, `R = 5`, `c₁ = 2`), with the depositors'
utility `u` and the feasible laws `F`. -/
noncomputable abbrev ddC (u : ℝ → ℝ) (hu : Monotone u) (hu1 : -100 ≤ u 1) (hu5 : u 5 ≤ 200) (F : Set DDLaw) :
    Contract world :=
  mk (Fin 3) badDD (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, by unfold badDD; fin_cases s <;> decide⟩)
    (fun b => ⟨⟨b, rfl⟩, ⟨b + 1, by unfold badDD; fin_cases b <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [badDD, Fin.sum_univ_three])
    DDLaw F (fun l s b => u (consDD l s b))
    (fun l s b => ⟨hu1.trans (hu (consDD_bounds l s b).1), (hu (consDD_bounds l s b).2).trans hu5⟩)
    Bool actDD (fun l s b a => u (payDD l s b a)) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun l s b => by rw [payDD_act, add_zero]) (fun l s b a => hu (payDD_le l s b a))
    (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

section DD

variable {u : ℝ → ℝ} {hu : Monotone u} {hu1 : -100 ≤ u 1} {hu5 : u 5 ≤ 200} {F : Set DDLaw}

/-- The three states of model DD weigh `3` in all. -/
theorem dd_mass : mass (ddC u hu hu1 hu5 F) = 3 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) = 3
  norm_num

open Classical in
/-- Premise LS holds in model DD: each depositor is impatient in one state of three. -/
theorem dd_liquidity : LiquidityShocks (ddC u hu hu1 hu5 F) Finset.univ (fun s b => s = b) (1 / 3) := by
  refine ⟨fun b _ => ?_⟩
  rw [dd_mass, Finset.sum_filter]
  fin_cases b <;> simp

open Classical in
/-- Under autarky the impatient depositor gets `u 1`, the patient ones `u 5`. -/
theorem dd_pays_autarky : Pays (ddC u hu hu1 hu5 F) .autarky Finset.univ (fun s b => s = b) (u 1) (u 5) := by
  intro s b _
  fin_cases s <;> fin_cases b <;> simp [consDD]

open Classical in
/-- Under the guarantee the impatient depositor gets `u 2`, the patient ones `u (5/2)`, in every state. -/
theorem dd_pays_guaranteed :
    Pays (ddC u hu hu1 hu5 F) .guaranteed Finset.univ (fun s b => s = b) (u 2) (u (5 / 2)) := by
  intro s b _
  fin_cases s <;> fin_cases b <;> simp [consDD]

open Classical in
/-- Premise RR holds in model DD: without the guarantee the depositors run in the state `0`. -/
theorem dd_runRisk : RunRisk (ddC u hu hu1 hu5 F) Finset.univ (fun s b => s = b) (fun s => s = 0) .uninsured
    .guaranteed u 2 (5 / 2) := by
  refine ⟨fun s b _ hr => ?_, fun s b _ hr => ?_, dd_pays_guaranteed, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  · fin_cases s <;> fin_cases b <;> simp_all [consDD]
  · fin_cases s <;> fin_cases b <;> simp_all [consDD]

/-- **(a) The run is consistent with every axiom, I included.** In model DD without a guarantee, in the state `0`
every depositor withdraws, each by its own best response; a patient depositor faces premise DG with both others
withdrawing, and waiting would give it nothing (so `selfish_runs` applies). -/
theorem dd_run : (∀ b, (ddC u hu hu1 hu5 F).act .uninsured 0 b = true) ∧
    PatientChoice (ddC u hu hu1 hu5 F) .uninsured 0 1 true false u 3 5 2 (3 - 1) := by
  refine ⟨fun b => by fin_cases b <;> rfl, ⟨?_, ?_⟩⟩
  · show u (payDD .uninsured 0 1 true) = u (early 3 2 (3 - 1 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 0 1 false) = u (late 3 5 2 (3 - 1))
    norm_num [payDD, kOth]

/-- **(a) So is the good equilibrium.** In the state `1` without a guarantee only the impatient depositor `1`
withdraws; the patient depositor `0` faces premise DG with one other withdrawing (so `selfish_waits` applies), and the
impatient one faces the impatient form (so `impatient_withdraws` applies). -/
theorem dd_good : (ddC u hu hu1 hu5 F).act .uninsured 1 0 = false ∧ (ddC u hu hu1 hu5 F).act .uninsured 1 1 = true ∧
    PatientChoice (ddC u hu hu1 hu5 F) .uninsured 1 0 true false u 3 5 2 1 ∧
    ImpatientChoice (ddC u hu hu1 hu5 F) .uninsured 1 1 true false u 3 2 0 := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show u (payDD .uninsured 1 0 true) = u (early 3 2 (1 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 0 false) = u (late 3 5 2 1)
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 1 true) = u (early 3 2 (0 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 1 false) = u 0
    norm_num [payDD, kOth]

/-- Premise DI holds in model DD: under the guarantee a patient depositor gets `u 2` for withdrawing and `u (5/2)` for
waiting. -/
theorem dd_guaranteedChoice : GuaranteedChoice (ddC u hu hu1 hu5 F) .guaranteed 1 0 true false u 2 (5 / 2) :=
  ⟨rfl, by show u (payDD .guaranteed 1 0 false) = u (5 / 2); norm_num [payDD]⟩

end DD

/-- A concave, strictly increasing utility with a kink at `2`: slope `1` below it, `1/10` above. -/
noncomputable def uK (c : ℝ) : ℝ := min c ((c + 18) / 10)

/-- The kinked utility is strictly increasing. -/
theorem uK_strictMono : StrictMono uK := fun a b h => by
  unfold uK
  exact lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt (by linarith))

/-- The kinked utility's values at the model's consumption levels. -/
theorem uK_vals : uK 1 = 1 ∧ uK 5 = 23 / 10 ∧ uK 2 = 2 ∧ uK (5 / 2) = 41 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [uK] <;> norm_num [min_def]

/-- Model DD with the kinked utility (`u'(1) = 1 > R u'(R) = 1/2`) and every law feasible. -/
noncomputable abbrev ddK : Contract world :=
  ddC uK uK_strictMono.monotone (by rw [uK_vals.1]; norm_num) (by rw [uK_vals.2.1]; norm_num) Set.univ

/-- **(a), (b) In model DD with risk-averse depositors, the guaranteed deposit contract is justified**, among autarky,
uninsured deposits and the guarantee. Autarky is not, by `autarky_not_justified`, and uninsured deposits are not, by
`RunRisk.uninsured_not_justified`: the premises of both theorems hold here, so neither is vacuous. -/
theorem ddK_results : ddK.Justified .guaranteed ∧ ¬ ddK.Justified .autarky ∧ ¬ ddK.Justified .uninsured := by
  obtain ⟨h1, h5, h2, h52⟩ := uK_vals
  have hgain : (1 / 3 : ℝ) * uK 1 + (1 - 1 / 3) * uK 5 < 1 / 3 * uK 2 + (1 - 1 / 3) * uK (5 / 2) := by
    rw [h1, h5, h2, h52]
    norm_num
  have hsup : ddK.Superior .guaranteed .autarky :=
    bank_superior dd_liquidity dd_pays_autarky dd_pays_guaranteed
      (fun s b hb => absurd (Finset.mem_univ b) hb) uK_strictMono.monotone (by norm_num) (by norm_num)
      (by norm_num) hgain ⟨0, Finset.mem_univ _⟩ (0 : Fin 3)
  have hpb : ddK.ParetoBetter .guaranteed .uninsured :=
    dd_runRisk.paretoBetter uK_strictMono (by norm_num) (by norm_num) ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    autarky_not_justified dd_liquidity dd_pays_autarky dd_pays_guaranteed
      (fun s b hb => absurd (Finset.mem_univ b) hb) uK_strictMono.monotone (by norm_num) (by norm_num)
      (by norm_num) hgain ⟨0, Finset.mem_univ _⟩ (0 : Fin 3) (Set.mem_univ _),
    dd_runRisk.uninsured_not_justified uK_strictMono (by norm_num) (by norm_num) ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩
      (Set.mem_univ _)⟩
  cases l'
  · exact fun h => Contract.not_prefers_of_superior h hsup.1
  · exact not_superior_of_le hpb.1
  · exact superior_irrefl _

/-- **(a) Both equilibria under I, in model DD**: with the kinked utility, `selfish_runs` and `selfish_waits` apply to
the run state and the good state. -/
theorem ddK_equilibria : ddK.act .uninsured 0 1 ≠ false ∧ ddK.act .uninsured 1 0 ≠ true := by
  refine ⟨selfish_runs trivial trivial dd_run.2 uK_strictMono (by norm_num) (by norm_num),
    selfish_waits trivial trivial dd_good.2.2.1 uK_strictMono (by norm_num) ?_⟩
  norm_num [late]

/-- **(a) The depositors' own risk aversion is needed.** With risk-neutral depositors (`u = id`, so that
`u'(1) = 1 < R u'(R) = 5`) every premise of `bank_prefers` but the gain holds in model DD, and autarky is justified
against the guaranteed deposit contract: the utilitarian chooser strictly prefers autarky. -/
theorem ddId_autarky_justified :
    (ddC id monotone_id (by norm_num) (by norm_num) {.autarky, .guaranteed}).Justified .autarky := by
  refine ⟨by simp, fun l' hl' => ?_⟩
  rcases hl' with rfl | hl'
  · exact superior_irrefl _
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩
    · fin_cases b <;> simp [Contract.expect, consDD, Fin.sum_univ_three] <;> norm_num
    · simp [Contract.expect, consDD, Fin.sum_univ_three]
      norm_num

/-! ### Model BK: hazard, the capital requirement and supervision, for (c) -/

/-- The laws of model BK: no guarantee, the guarantee alone, the guarantee with a capital requirement, and the latter
with supervision. -/
inductive BLaw
  | uninsured
  | guarantee
  | capital
  | supervised
  deriving DecidableEq

/-- The bad actors in the six states: each actor alone, then each pair. The banker is being `2`, the supervisor is
being `1`. -/
def badB (s : Fin 6) (b : B) : Prop :=
  (s = 0 ∧ b = 0) ∨ (s = 1 ∧ b = 1) ∨ (s = 2 ∧ b = 2) ∨ (s = 3 ∧ b ≠ 2) ∨ (s = 4 ∧ b ≠ 0) ∨ (s = 5 ∧ b ≠ 1)

/-- The banker is bad, a looter, in the states `2`, `4` and `5`. -/
def looting (s : Fin 6) : Bool := decide (s = 2 ∨ s = 4 ∨ s = 5)

/-- Supervision catches the looter where the supervisor is good: in the states `2` and `5` (in `4` it is captured). -/
def caughtB (s : Fin 6) : Bool := decide (s = 2 ∨ s = 5)

/-- The banker's stake under each law: without a guarantee the owners bear the risk (as at `1`); the guarantee alone
`0`; the requirement `3/4`. -/
noncomputable def kOf : BLaw → ℝ
  | .uninsured => 1
  | .guarantee => 0
  | .capital => 3 / 4
  | .supervised => 3 / 4

/-- The looter's gain from the harm. -/
noncomputable def μB (s : Fin 6) : ℝ := if looting s then 1 else 0

/-- The banker's gain from the excess risk under each law (`θ = 1/2`, `Rh = 3`, `Rs = 7/4`, so `k* = 1/2`). -/
noncomputable def gainB (l : BLaw) (s : Fin 6) : ℝ := riskGain (1 / 2) 3 (7 / 4) (kOf l) + μB s

/-- The banker's act (`true`: the excess risk): the looter's always; a good banker's only under the guarantee
alone. -/
def actB : BLaw → Fin 6 → B → Bool
  | .guarantee, _, _ => true
  | _, s, _ => looting s

/-- Welfare per head: the deposit part (`1` in the run, state `0`, without a guarantee; else `2`) plus the banking
system's return (`7/4` safe, `3/2` with the excess risk); supervision costs `1/16` and stops the loss `1/4` where it
catches the looter. -/
noncomputable def wB : BLaw → Fin 6 → B → ℝ
  | .uninsured, s, _ => (if s = 0 then 1 else 2) + (if looting s then 3 / 2 else 7 / 4)
  | .guarantee, _, _ => 2 + 3 / 2
  | .capital, s, _ => 2 + (if looting s then 3 / 2 else 7 / 4)
  | .supervised, s, _ => 2 + (if looting s then 3 / 2 else 7 / 4) - 1 / 16 + (if caughtB s then 1 / 4 else 0)

/-- The looter's malice. -/
noncomputable def malB (_ : BLaw) (s : Fin 6) (b : B) : ℝ := if b = 2 ∧ looting s = true then 1 else 0

/-- Payoffs: the banker's differ between its two courses by its gain from the risk; the others' are their welfare. -/
noncomputable def payB (l : BLaw) (s : Fin 6) (b : B) (a : Bool) : ℝ :=
  wB l s b + malB l s b + (if b = 2 then (if a then gainB l s else 0) - (if actB l s b then gainB l s else 0) else 0)

/-- At its own act each being's payoff is its welfare plus its malice. -/
theorem payB_act (l : BLaw) (s : Fin 6) (b : B) : payB l s b (actB l s b) = wB l s b + malB l s b := by
  simp [payB]

/-- Each being's act is a best response (premise I1 holds in model BK). -/
theorem payB_le (l : BLaw) (s : Fin 6) (b : B) (a : Bool) : payB l s b a ≤ payB l s b (actB l s b) := by
  unfold payB
  by_cases hb : b = 2
  · subst hb
    cases l <;> fin_cases s <;> cases a <;>
      norm_num [gainB, riskGain, ownRisky, ownSafe, kOf, μB, looting, actB]
  · simp [hb]

/-- Welfare in model BK lies within the bounds of the models' contract. -/
theorem wB_bounds (l : BLaw) (s : Fin 6) (b : B) : -100 ≤ wB l s b ∧ wB l s b ≤ 200 := by
  cases l <;> fin_cases s <;> norm_num [wB, looting, caughtB]

/-- **Model BK**: three beings (a depositor, the supervisor `1`, the banker `2`), six states (each actor bad alone,
then each pair), a run in the state `0`, the feasible laws `F`. -/
noncomputable abbrev bankC (F : Set BLaw) : Contract world :=
  mk (Fin 6) badB
    (fun s => ⟨![0, 1, 2, 0, 1, 0] s, by fin_cases s <;> unfold badB <;> decide⟩)
    (fun s => ⟨![1, 0, 0, 2, 0, 1] s, by fin_cases s <;> unfold badB <;> decide⟩)
    (fun b => ⟨⟨![(0 : Fin 6), 1, 2] b, by fin_cases b <;> unfold badB <;> decide⟩,
      ⟨![(1 : Fin 6), 0, 0] b, by fin_cases b <;> unfold badB <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_six, Fin.sum_univ_six]
      fin_cases b <;> fin_cases b' <;> simp [badB])
    BLaw F wB wB_bounds Bool actB payB malB
    (fun _ _ _ => by unfold malB; split_ifs <;> norm_num)
    (fun _ s b h => by
      unfold malB
      split_ifs with h'
      · exact absurd (by obtain ⟨rfl, h2⟩ := h'; fin_cases s <;> simp_all [badB, looting]) h
      · rfl)
    payB_act payB_le (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

section BK

variable {F : Set BLaw}

/-- The six states of model BK weigh `6` in all. -/
theorem bk_mass : mass (bankC F) = 6 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 6)), (1 : ℝ) = 6
  norm_num

open Classical in
/-- Premise BS holds in model BK (per head, `u = id`, `c₁ = c₂ = 2`, nobody impatient, the run in the state `0`). -/
theorem bk_system : BankSystem (bankC F) Finset.univ (fun _ _ => False) (fun s => s = 0) 2 false true
    (fun _ => 0) id 2 2 (7 / 4) (3 / 2) .uninsured .guarantee .capital := by
  refine ⟨fun s b _ => ?_, fun s b _ => ?_, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb,
    fun s b hb => absurd (Finset.mem_univ b) hb, fun s => Or.symm (Bool.eq_false_or_eq_true _),
    fun s => Or.symm (Bool.eq_false_or_eq_true _), fun s => Or.symm (Bool.eq_false_or_eq_true _),
    fun s h => absurd trivial h⟩ <;>
    fin_cases s <;> simp [wB, actB, looting]

/-- Premise BI holds in model BK: the banker's stake is `1` (no put) without a guarantee, `0` under the guarantee
alone and `3/4` under the requirement; the looter gains `1` from the harm. -/
theorem bk_incentives :
    BankIncentives (bankC F) 2 false true (1 / 2) 3 (7 / 4) 0 (3 / 4) μB .uninsured .guarantee .capital := by
  have hn : ∀ s, 0 ≤ μB s := fun s => by unfold μB; split_ifs <;> norm_num
  have hg : ∀ s, ¬ badB s 2 → μB s = 0 := fun s h => by
    fin_cases s <;> simp_all [μB, badB, looting]
  refine ⟨fun s => ⟨?_, hn s, hg s⟩, fun s => ⟨?_, hn s, hg s⟩, fun s => ⟨?_, hn s, hg s⟩⟩ <;>
    show payB _ s 2 true - payB _ s 2 false = _ <;> simp [payB, gainB, kOf]

open Classical in
/-- Premise SV holds in model BK: supervision costs `1/16`, stops the loss `1/4` in the states `2` and `5`, and the
supervisor (being `1`) is captured in the state `4`. -/
theorem bk_supervision : Supervision (bankC F) Finset.univ .capital .supervised 1 (1 / 16) (1 / 4)
    (fun s => caughtB s = true) :=
  ⟨fun s b _ => by simp [wB], fun s b hb => absurd (Finset.mem_univ b) hb,
    fun s hc => by fin_cases s <;> simp_all [caughtB, badB]⟩

/-- In model BK the deterring capital requirement is `k* = 1/2`. -/
theorem bk_kStar : kStar (1 / 2) 3 (7 / 4) = 1 / 2 := by norm_num [kStar]

/-- The guarantee with the requirement is better for some and worse for none than each of the others. -/
theorem bk_pareto : (bankC F).ParetoBetter .capital .uninsured ∧ (bankC F).ParetoBetter .capital .guarantee := by
  have hband : ∀ s, (bankC F).selfish s 2 →
      riskGain (1 / 2) 3 (7 / 4) (3 / 4) + μB s < 0 ∨ 0 < riskGain (1 / 2) 3 (7 / 4) 1 + μB s := by
    intro s _
    fin_cases s <;> norm_num [riskGain, ownRisky, ownSafe, μB, looting]
  refine ⟨package_paretoBetter bk_system bk_incentives trivial (by norm_num) (by norm_num) (by norm_num) hband
      strictMono_id (by norm_num) le_rfl ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩,
    capital_paretoBetter bk_system bk_incentives trivial (by norm_num) (by rw [bk_kStar]; norm_num)
      (by rw [bk_kStar]; norm_num) (by norm_num) ⟨0, trivial, by show ¬ badB 0 2; unfold badB; decide⟩
      ⟨0, Finset.mem_univ _⟩⟩

/-- **(c) The package in model BK.** Among no guarantee, the guarantee alone and the guarantee with the capital
requirement, the package is justified and the other two are not (by `package`, whose premises hold here, with a
looter in the states `2`, `4`, `5` and a run in the state `0`). -/
theorem bk_package : (bankC {.uninsured, .guarantee, .capital}).Justified .capital ∧
    ¬ (bankC {.uninsured, .guarantee, .capital}).Justified .uninsured ∧
    ¬ (bankC {.uninsured, .guarantee, .capital}).Justified .guarantee := by
  obtain ⟨hu, hg⟩ := bk_pareto (F := {.uninsured, .guarantee, .capital})
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, fun hj => hj.2 .capital (by simp) (superior_of_paretoBetter hu),
    fun hj => hj.2 .capital (by simp) (superior_of_paretoBetter hg)⟩
  rcases hl' with rfl | rfl | hl'
  · exact not_superior_of_le hu.1
  · exact not_superior_of_le hg.1
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact superior_irrefl _

/-- The utilitarian's expectation in model BK: the sum over the six states. -/
theorem bk_expect (l : BLaw) (b : B) : Contract.expect (bankC F) id l b = ∑ s : Fin 6, wB l s b := by
  simp [Contract.expect]

open Classical in
/-- **(c) Supervision is left open by the veil in model BK.** Supervision passes the expected-cost test (it costs
`6/16` in all and saves `8/16`) but misses the looter in the state `4`, where its supervisor is captured, and that is
where positions are worst off: both the requirement with and without supervision are justified (`open_choice`), and
the other two laws are not. -/
theorem bk_supervision_open : (bankC Set.univ).Justified .capital ∧ (bankC Set.univ).Justified .supervised ∧
    ¬ (bankC Set.univ).Justified .uninsured ∧ ¬ (bankC Set.univ).Justified .guarantee := by
  obtain ⟨hu, hg⟩ := bk_pareto (F := Set.univ)
  have hopen := (bk_supervision (F := Set.univ)).open_choice (by norm_num)
    (by rw [bk_mass, Finset.sum_filter, Fin.sum_univ_six]; norm_num [caughtB]) ⟨0, Finset.mem_univ _⟩
    (Finset.mem_univ 0) (s₀ := 4) (by simp [caughtB])
    (fun s b _ => by fin_cases s <;> simp [wB, looting] <;> norm_num)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    fun hj => hj.2 .capital (Set.mem_univ _) (superior_of_paretoBetter hu),
    fun hj => hj.2 .capital (Set.mem_univ _) (superior_of_paretoBetter hg)⟩
  · cases l'
    · exact not_superior_of_le hu.1
    · exact not_superior_of_le hg.1
    · exact superior_irrefl _
    · exact hopen.1
  · cases l'
    · refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩ <;>
        (try fin_cases b) <;> simp only [bk_expect, Fin.sum_univ_six, wB, looting, caughtB] <;> norm_num
    · refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩ <;>
        (try fin_cases b) <;> simp only [bk_expect, Fin.sum_univ_six, wB, looting, caughtB] <;> norm_num
    · exact hopen.2
    · exact superior_irrefl _

end BK

/-! ### Model SY: too big to fail, and money, for (d) and (e) -/

/-- The laws of model SY: a bank too big to fail; a cap on its share; monetary discretion; a bound, independent
monetary authority. -/
inductive SLaw
  | big
  | capped
  | discretion
  | independent
  deriving DecidableEq

/-- Welfare per head. Under `big` the bank too big to fail takes the excess risk and fails in the state `0` (scale
gain `1/2`, safe return `2`, systemic loss `3`); `capped` gives `2`; under `discretion` the inflation bias `b = 1`
costs everyone `bgLoss 1 1 1 = 1/2`; `independent` costs nothing. -/
noncomputable def wS : SLaw → Fin 3 → B → ℝ
  | .big, s, _ => 1 / 2 + 2 - (if s = 0 then 3 else 0)
  | .capped, _, _ => 2
  | .discretion, _, _ => 2 - bgLoss 1 1 1
  | .independent, _, _ => 2 - bgLoss 1 0 0

/-- Acts (`true`): the authority (being `1`) rescues the failing bank; the monetary authority (being `0`) inflates
under discretion and keeps prices stable when bound. -/
def actS : SLaw → Fin 3 → B → Bool
  | .big, _, b => decide (b = 1)
  | .discretion, _, b => decide (b = 0)
  | _, _, _ => false

/-- Payoffs: the authority's under `big` in the state `0`: rescue `-1/2`, resolve `-1`; the monetary authority's:
inflating gains it `1/2` under discretion and costs it `1` when it is bound. The others' are their welfare. -/
noncomputable def payS : SLaw → Fin 3 → B → Bool → ℝ
  | .big, s, b, a => if s = 0 ∧ b = 1 then (if a then -1 / 2 else -1) else wS .big s b
  | .capped, s, b, _ => wS .capped s b
  | .discretion, s, b, a => if b = 0 then wS .discretion s b + (if a then 0 else -1 / 2) else wS .discretion s b
  | .independent, s, b, a => if b = 0 then wS .independent s b + (if a then -1 else 0) else wS .independent s b

/-- At its own act each being's payoff is its welfare. -/
theorem payS_act (l : SLaw) (s b : Fin 3) : payS l s b (actS l s b) = wS l s b + 0 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [payS, actS, wS, bgLoss]

/-- Each being's act is a best response (premise I1 holds in model SY). -/
theorem payS_le (l : SLaw) (s b : Fin 3) (a : Bool) : payS l s b a ≤ payS l s b (actS l s b) := by
  cases l <;> fin_cases s <;> fin_cases b <;> cases a <;> norm_num [payS, actS, wS, bgLoss]

/-- Welfare in model SY lies within the bounds of the models' contract. -/
theorem wS_bounds (l : SLaw) (s b : Fin 3) : -100 ≤ wS l s b ∧ wS l s b ≤ 200 := by
  cases l <;> fin_cases s <;> norm_num [wS, bgLoss]

/-- The economic power of the big bank's holder (being `2`): one half under `big`, a quarter otherwise. -/
noncomputable def pwS : SLaw → ℝ
  | .big => 1 / 2
  | _ => 1 / 4

/-- **Model SY**: three beings, three states (being `s` bad in the state `s`), the feasible laws `F`. -/
noncomputable abbrev sysC (F : Set SLaw) : Contract world :=
  mk (Fin 3) badDD (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, by unfold badDD; fin_cases s <;> decide⟩)
    (fun b => ⟨⟨b, rfl⟩, ⟨b + 1, by unfold badDD; fin_cases b <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [badDD, Fin.sum_univ_three])
    SLaw F wS wS_bounds Bool actS payS (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    payS_act payS_le pwS (fun l => by cases l <;> norm_num [pwS])

section SY

variable {F : Set SLaw}

/-- The three states of model SY weigh `3` in all. -/
theorem sy_mass : mass (sysC F) = 3 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) = 3
  norm_num

open Classical in
/-- Premise SR holds in model SY. -/
theorem sy_systemic : Systemic (sysC F) Finset.univ .big .capped (fun s => s = 0) (1 / 2) 2 3 2 :=
  ⟨fun s b _ => by fin_cases s <;> simp [wS], fun s b _ => le_rfl, fun s b hb => absurd (Finset.mem_univ b) hb⟩

/-- The cap is less concentrated in economic power. -/
theorem sy_lessConcentrated : (sysC F).LessConcentrated .economic .capped .big := by
  refine ⟨fun s h => ?_, ⟨0, .inl 2, ?_⟩⟩
  · dsimp only
    split_ifs <;> norm_num [pwS]
  · dsimp only
    norm_num [pwS]

open Classical in
/-- **(d) In model SY the bank too big to fail is too concentrated and not justified** (by
`Systemic.too_concentrated`, whose premises hold here: scale gain `1/2`, expected systemic loss `1` per head). -/
theorem sy_big_not_justified : ¬ (sysC Set.univ).Justified .big := by
  refine (sy_systemic.too_concentrated ?_ ⟨0, Finset.mem_univ _⟩ sy_lessConcentrated (Set.mem_univ _)).2
  rw [sy_mass, Finset.sum_filter]
  norm_num [Fin.sum_univ_three]

/-- Premise RS holds in model SY: in the state `0` the authority would lose `1/2` by rescuing the failing bank and `1`
by resolving it; so it rescues it (`rescued_regardless`). -/
theorem sy_resolution : Resolution (sysC F) .big 0 1 true false (1 / 2) 1 ∧ (sysC F).act .big 0 1 ≠ false := by
  have h : Resolution (sysC F) .big 0 1 true false (1 / 2) 1 := ⟨by norm_num [payS], by norm_num [payS]⟩
  exact ⟨h, rescued_regardless h trivial trivial (by norm_num)⟩

/-- Premise MP holds in model SY, and the bound authority is superior to discretion (`Monetary.superior`). -/
theorem sy_monetary : Monetary (sysC F) Finset.univ .discretion .independent (fun _ => 2) 1 ∧
    (sysC F).Superior .independent .discretion := by
  have h : Monetary (sysC F) Finset.univ .discretion .independent (fun _ => 2) 1 :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  exact ⟨h, h.superior one_ne_zero ⟨0, Finset.mem_univ _⟩ (0 : Fin 3)⟩

/-- The premises of `discretion_inflates` and `follows_mandate` hold in model SY, for the monetary authority (being
`0`): under discretion it inflates; bound, it keeps prices stable. -/
theorem sy_authority :
    ((sysC F).payoffIf .discretion 1 0 true - (sysC F).payoffIf .discretion 1 0 false = bgLoss 1 0 1 - bgLoss 1 1 1) ∧
      (∀ a, a ≠ false → (sysC F).payoffIf .independent 1 0 a < (sysC F).payoffIf .independent 1 0 false) ∧
      (sysC F).act .discretion 1 0 ≠ false ∧ (sysC F).act .independent 1 0 = false := by
  have h1 : (sysC F).payoffIf .discretion 1 0 true - (sysC F).payoffIf .discretion 1 0 false =
      bgLoss 1 0 1 - bgLoss 1 1 1 := by norm_num [payS, wS, bgLoss]
  have h2 : ∀ a, a ≠ false → (sysC F).payoffIf .independent 1 0 a < (sysC F).payoffIf .independent 1 0 false := by
    intro a ha
    cases a
    · exact absurd rfl ha
    · norm_num [payS, wS, bgLoss]
  exact ⟨h1, h2, discretion_inflates h1 one_ne_zero trivial trivial, follows_mandate trivial trivial h2⟩

end SY

end Models

end Lex.Finance
