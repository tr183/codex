/-
Lex.WitnessesB: models in which every hypothesis of a headline theorem holds (finance, bottlenecks, the long run,
tax, courts and juries, the order of decision, the core's tools).

A theorem whose hypotheses can never hold together says nothing. For each headline of `Lex.Derived` treated here, a
theorem `<headline>_nonvacuous` states that some model (a world, a contract, its laws and the data the headline
names) satisfies every hypothesis of the headline at once. Most models are the ones the modules already built; where
a module had none, the model is built here. Where only a degenerate model is given (one in which the conclusion holds
for a trivial reason), the docstring says so.
-/
import Lex.Joint

namespace Lex.Witnesses

open Finset Filter Topology

/-! ## Finance -/

section Finance

open Finance Finance.Models

/-- The kinked utility of the finance models has slope `1` at `1`. -/
theorem uK_hasDerivAt_one : HasDerivAt uK 1 1 := by
  have h : uK =ᶠ[𝓝 1] id := by
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with c hc
    simp only [uK, id]
    exact min_eq_left (by have : c < 2 := hc; linarith)
  exact (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq h

/-- The kinked utility of the finance models has slope `1/10` at `5`. -/
theorem uK_hasDerivAt_five : HasDerivAt uK (1 / 10) 5 := by
  have h : uK =ᶠ[𝓝 5] fun c => (c + 18) / 10 := by
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 5 by norm_num)] with c hc
    simp only [uK]
    exact min_eq_right (by have : 2 < c := hc; linarith)
  have hd : HasDerivAt (fun c : ℝ => (c + 18) / 10) (1 / 10) 5 := by
    simpa using ((hasDerivAt_id (5 : ℝ)).add_const 18).div_const 10
  exact hd.congr_of_eventuallyEq h

/-- **`fin_deposit_insurance` is not vacuous.** In the finance module's model DD (three depositors, each impatient in
one state of three, `R = 5`) with the kinked utility (`u'(1) = 1 > R u'(R) = 1/2`), every hypothesis holds at
autarky. -/
theorem fin_deposit_insurance_nonvacuous :
    LiquidityShocks ddK univ (fun s b => s = b) (1 / 3) ∧ (univ : Finset B).Nonempty ∧ Monotone uK ∧
      HasDerivAt uK 1 1 ∧ HasDerivAt uK (1 / 10) 5 ∧ (5 : ℝ) * (1 / 10) < 1 ∧ (0 : ℝ) < 1 / 3 ∧
      (1 / 3 : ℝ) < 1 ∧ (1 : ℝ) < 5 ∧ Pays ddK .autarky univ (fun s b => s = b) (uK 1) (uK 5) :=
  ⟨dd_liquidity, univ_nonempty, uK_strictMono.monotone, uK_hasDerivAt_one, uK_hasDerivAt_five, by norm_num,
    by norm_num, by norm_num, by norm_num, dd_pays_autarky⟩

/-- **`fin_no_run` is not vacuous.** In model DD under the guarantee, depositor `0` in state `1` is a self-interested
actor facing premise DI (`u 2` for withdrawing, `u (5/2)` for waiting). -/
theorem fin_no_run_nonvacuous :
    world.actor 0 ∧ ddK.selfish 1 0 ∧ GuaranteedChoice ddK .guaranteed 1 0 true false uK 2 (5 / 2) ∧
      StrictMono uK ∧ (2 : ℝ) < 5 / 2 :=
  ⟨trivial, trivial, dd_guaranteedChoice, uK_strictMono, by norm_num⟩

/-- **`fin_guarantee_alone` is not vacuous.** The finance module's model BK (a depositor, a supervisor, a banker who
loots in three of six states, a run in state `0`) meets every hypothesis. -/
theorem fin_guarantee_alone_nonvacuous :
    BankSystem (bankC Set.univ) univ (fun _ _ => False) (fun s => s = 0) 2 false true (fun _ => 0) id 2 2 (7 / 4)
        (3 / 2) .uninsured .guarantee .capital ∧
      BankIncentives (bankC Set.univ) 2 false true (1 / 2) 3 (7 / 4) 0 (3 / 4) μB .uninsured .guarantee .capital ∧
      world.actor 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < kStar (1 / 2) 3 (7 / 4) ∧ kStar (1 / 2) 3 (7 / 4) < 3 / 4 ∧
      (3 / 2 : ℝ) < 7 / 4 ∧ (∃ s, (bankC Set.univ).selfish s 2 ∧ ¬ (bankC Set.univ).bad s 2) ∧
      (univ : Finset B).Nonempty ∧ BLaw.capital ∈ (bankC Set.univ).feasible :=
  ⟨bk_system, bk_incentives, trivial, by norm_num, by rw [bk_kStar]; norm_num, by rw [bk_kStar]; norm_num,
    by norm_num, ⟨0, trivial, by show ¬ badB 0 2; unfold badB; decide⟩, univ_nonempty, Set.mem_univ _⟩

/-- **`fin_package` is not vacuous.** Model BK meets every hypothesis of the package theorem as well: the capital
requirement `3/4` lies above the deterring `k* = 1/2`, and the looter's gain is out of the band. -/
theorem fin_package_nonvacuous :
    BankSystem (bankC Set.univ) univ (fun _ _ => False) (fun s => s = 0) 2 false true (fun _ => 0) id 2 2 (7 / 4)
        (3 / 2) .uninsured .guarantee .capital ∧
      BankIncentives (bankC Set.univ) 2 false true (1 / 2) 3 (7 / 4) 0 (3 / 4) μB .uninsured .guarantee .capital ∧
      world.actor 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < kStar (1 / 2) 3 (7 / 4) ∧ kStar (1 / 2) 3 (7 / 4) < 3 / 4 ∧
      (3 / 4 : ℝ) ≤ 1 ∧ (3 / 2 : ℝ) < 7 / 4 ∧
      (∀ s, (bankC Set.univ).selfish s 2 →
        riskGain (1 / 2) 3 (7 / 4) (3 / 4) + μB s < 0 ∨ 0 < riskGain (1 / 2) 3 (7 / 4) 1 + μB s) ∧
      (∃ s, (bankC Set.univ).selfish s 2 ∧ ¬ (bankC Set.univ).bad s 2) ∧ StrictMono (id : ℝ → ℝ) ∧
      (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧ (∃ s : Fin 6, s = 0) ∧ (univ : Finset B).Nonempty ∧
      BLaw.capital ∈ (bankC Set.univ).feasible := by
  refine ⟨bk_system, bk_incentives, trivial, by norm_num, by rw [bk_kStar]; norm_num, by rw [bk_kStar]; norm_num,
    by norm_num, by norm_num, fun s _ => ?_, ⟨0, trivial, by show ¬ badB 0 2; unfold badB; decide⟩, strictMono_id,
    by norm_num, le_rfl, ⟨0, rfl⟩, univ_nonempty, Set.mem_univ _⟩
  fin_cases s <;> norm_num [riskGain, ownRisky, ownSafe, μB, looting]

/-- **`fin_money` is not vacuous** (the finance module's `Models.sy_monetary`). In model SY the bound authority and
discretion meet premise MP with the inflation bias `1`. -/
theorem fin_money_nonvacuous :
    Monetary (sysC Set.univ) univ .discretion .independent (fun _ => 2) 1 ∧ (1 : ℝ) ≠ 0 ∧
      (univ : Finset B).Nonempty :=
  ⟨sy_monetary.1, one_ne_zero, univ_nonempty⟩

end Finance

/-! ## Bottlenecks -/

section Bottlenecks

open Bottlenecks Bottlenecks.Models

/-- **`bott_boundary` is not vacuous.** In the bottlenecks module's model A (liability against perfect control, a
misuse striking with chance one half and costing `1`, control costing `1/4`), with the capability's reach below the
boundary (`θ A = 0 < m = 1`), every hypothesis holds. -/
theorem bott_boundary_nonvacuous :
    (EA (1 / 4) (by norm_num)).Gives true 1 (if (1 : ℝ) ≤ 0 * 0 then 1 else 1 - 1) ∧
      (∀ s b, (CA (1 / 4) (by norm_num)).welfare false s b = 1 - 1 / 4) ∧ (0 : ℝ) < 1 / 4 := by
  refine ⟨?_, control_A _ _, by norm_num⟩
  have h : ¬ ((1 : ℝ) ≤ 0 * 0) := by norm_num
  simp only [h, ↓reduceIte]
  exact gives_A _ _

/-- Welfare in the bottleneck model: the bottleneck (`true`) gives `1`, or `0` when a misuse strikes; the dispersed
control (`false`) costs `1/4` more in every state. -/
noncomputable def wBn (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1) else (if s.2 = 1 then -(1 / 4) else 3 / 4)

theorem wBn_le (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wBn l s n ≤ 1 := by
  unfold wBn; split_ifs <;> norm_num

/-- The bottleneck model's contract: one generation, a misuse striking with chance one half. -/
noncomputable abbrev CBn := contract Unit (fun _ => 0) Bottlenecks.Models.finU Bool (1 / 2) half_mem wBn wBn_le

/-- The bottleneck model's exposure. -/
noncomputable abbrev EBn : Concentration.Exposure CBn := expo (fun s => s.2 = 1) (1 / 2) chance_strike

/-- **`bott_bottleneck` is not vacuous.** A model built here: two controls of one dangerous capability with the same
exposure (chance one half, harm `1`); the bottleneck costs nothing, the dispersed control `1/4`. -/
theorem bott_bottleneck_nonvacuous :
    EBn.Gives true (1 - 0) (1 - 0 - 1) ∧ EBn.Gives false (1 - 1 / 4) (1 - 1 / 4 - 1) ∧ (0 : ℝ) ≤ 1 ∧
      (0 : ℝ) ≤ 1 / 4 ∧ EBn.p ≤ EBn.p ∧ ((0 : ℝ) < 1 / 4 ∨ EBn.p < EBn.p ∧ (0 : ℝ) < 1) := by
  refine ⟨gives_of _ (fun s _ hs => ?_) (fun s _ hs => ?_), gives_of _ (fun s _ hs => ?_) (fun s _ hs => ?_),
    by norm_num, by norm_num, le_rfl, Or.inl (by norm_num)⟩
  · have h : s.2 = 1 := hs
    show wBn true s 0 = _
    simp [wBn, h]
  · have h : ¬ s.2 = 1 := hs
    show wBn true s 0 = _
    simp [wBn, h]
  · have h : s.2 = 1 := hs
    show wBn false s 0 = _
    norm_num [wBn, h]
  · have h : ¬ s.2 = 1 := hs
    show wBn false s 0 = _
    norm_num [wBn, h]

/-- **`bott_verifier` is not vacuous** (the bottlenecks module's model P). Liability lets a misuse strike with chance
`π p = 1/2`; a verifier, costing `1/8`, lets it slip with chance `π p² = 1/4` (`π = 1`, `p = 1/2`). -/
theorem bott_verifier_nonvacuous :
    (EL1 true).Gives true 1 (1 - 1) ∧ (EL2 true).Gives false (1 - 1 / 8) (1 - 1) ∧ (EL1 true).p = 1 * (1 / 2) ∧
      (EL2 true).p = 1 * (1 / 2) ^ 2 ∧ (0 : ℝ) ≤ 1 / 8 ∧ (1 / 8 : ℝ) ≤ 1 ∧
      (1 - (EL2 true).p) * (1 / 8) < 1 * (1 / 2 * (1 - 1 / 2)) * 1 := by
  refine ⟨gives_L1 true, gives_of _ (fun s _ hs => ?_) (fun s _ hs => ?_), by show (1 / 2 : ℝ) = _; norm_num,
    by show (1 / 4 : ℝ) = _; norm_num, by norm_num, by norm_num, by show (1 - (1 / 4 : ℝ)) * _ < _; norm_num⟩
  · have h : s.2 = 1 ∧ s.1 = 0 := hs
    show wL true false s 0 = 1 - 1
    simp [wL, h]
  · have h : ¬ (s.2 = 1 ∧ s.1 = 0) := hs
    show wL true false s 0 = 1 - 1 / 8
    simp only [wL, Bool.false_eq_true, ↓reduceIte, ite_eq_right h]

end Bottlenecks

/-! ## The long run -/

section LongRun

open LongRun LongRun.Models

/-- **`longrun_prohibition_superior` is not vacuous** (the long-run module's `Models.recurring_model`): an endless
world with a recurring leak, verification giving `1` or `0` after a catastrophe, prohibition `1/4` for sure. -/
theorem longrun_prohibition_superior_nonvacuous :
    Recurs ZR ∧ CR.Continues ∧ Leaky ZR true 1 0 ∧ Sure CR false (1 / 4) ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 :=
  ⟨(recurring_model 0).1, continues_endless 0 (by norm_num) aftR, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by norm_num⟩

/-- **`longrun_verification_not_justified` is not vacuous** (`Models.recurring_model`). -/
theorem longrun_verification_not_justified_nonvacuous :
    Recurs ZR ∧ CR.Continues ∧ Leaky ZR true 1 0 ∧ Sure CR false (1 / 4) ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 ∧
      false ∈ CR.feasible :=
  ⟨(recurring_model 0).1, continues_endless 0 (by norm_num) aftR, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by norm_num, Set.mem_univ _⟩

/-- **`longrun_recurs_iff` is not vacuous** (`Models.recurring_model`): the recurring hazard is irreversible and the
endless world continues. -/
theorem longrun_recurs_iff_nonvacuous : Catastrophe.Irreversible ZR ∧ CR.Continues :=
  ⟨(recurring_model 0).2.1, continues_endless 0 (by norm_num) aftR⟩

/-- **`longrun_leaks_threshold_iff` is not vacuous** (`Models.dying_model`): independent leaks `εD` below one, an
irreversible hazard (its chance constant), an endless world. -/
theorem longrun_leaks_threshold_iff_nonvacuous :
    IndependentLeaks ZD εD ∧ (∀ k, εD k < 1) ∧ Catastrophe.Irreversible ZD ∧ CD.Continues :=
  ⟨(dying_model 0).2.1, fun k => by unfold εD; split_ifs <;> norm_num, fun _ _ _ => le_rfl,
    continues_endless 0 (by norm_num) aftD⟩

/-- The dying leak bounds the hazard of model D. -/
theorem leakBound_D : LeakBound ZD εD where
  nonneg k := by unfold εD; split_ifs <;> norm_num
  bound n := by
    show (1 / 2 : ℝ) ≤ _
    rw [Finset.sum_range_succ']
    simp [εD]

/-- **`longrun_justified_of_summable` is not vacuous** (model D of the long-run module): the dying leak, summing to
one half, against prohibition at `1/4`. -/
theorem longrun_justified_of_summable_nonvacuous :
    LeakBound ZD εD ∧ Summable εD ∧ Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧
      (∑' k, εD k) * (1 - 0) < 1 - 1 / 4 ∧ true ∈ CD.feasible ∧ (∀ l ∈ CD.feasible, l = false ∨ l = true) :=
  ⟨leakBound_D, εD_hasSum.summable, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by rw [εD_hasSum.tsum_eq]; norm_num, Set.mem_univ _, only_two _ _ _ _ _ _⟩

/-- In model D some law passes the cascade's steps 0 and 1: verification, justified, protecting ex ante and curtailing
nothing (as in `Models.dying_model`). -/
theorem pass_D : ∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l' := by
  have hV : Leaky ZD true 1 0 := fun _ _ => rfl
  have hP : Sure CD false (1 / 4) := fun _ _ => rfl
  have hboth := both_justified ZD hV hP (Set.mem_univ _) (Set.mem_univ _) (only_two _ _ _ _ _ _)
    (by norm_num) (by norm_num) (Q := 1 / 2) (fun _ => le_rfl) (by norm_num) ⟨(0, 1), (0, 0), rfl⟩
  have hprot : Contract.ProtectsExAnte CD true := by
    intro s b l' _ _
    refine Or.inr (Or.inl ?_)
    cases l'
    · show ∑ s : Fin 2 × Fin 2, (1 / 4 : ℝ) * wel 0 aftD false s (id b.1) ≤
        ∑ s : Fin 2 × Fin 2, (1 / 4 : ℝ) * wel 0 aftD true s (id b.1)
      norm_num [wel, aftD, Fintype.sum_prod_type, Fin.sum_univ_two]
    · exact le_rfl
  exact ⟨true, Contract.mem_cascadeSuffering hboth.2 (Or.inl hprot), fun _ _ h => absurd rfl h⟩

/-- **`longrun_prohibition_out_of_cascade` is not vacuous** (`Models.dying_model`): the dying leak (chance at most one
half), verification `1` or `0`, prohibition `1/4`, the prohibition curtailing the liberty that verification frees. -/
theorem longrun_prohibition_out_of_cascade_nonvacuous :
    Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧ (∀ n, ZD.q n ≤ 1 / 2) ∧
      (1 / 2 : ℝ) * (1 - 0) < 1 - 1 / 4 ∧ ¬ CD.free false ((0 : ℕ), (0 : Fin 2)) () ∧
      ID.lift false ((0 : ℕ), (0 : Fin 2)) () = true ∧ true ∈ CD.feasible ∧
      (∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by norm_num, fun _ => le_rfl, by norm_num, by simp, rfl, Set.mem_univ _, pass_D⟩

/-- **`longrun_prohibition_out_of_cascade_of_le` is not vacuous**: model D again (the expected loss `1/2` strictly
below the capability's value `3/4`, so the weak inequality holds too). -/
theorem longrun_prohibition_out_of_cascade_of_le_nonvacuous :
    Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧ (∀ n, ZD.q n ≤ 1 / 2) ∧
      (1 / 2 : ℝ) * (1 - 0) ≤ 1 - 1 / 4 ∧ ¬ CD.free false ((0 : ℕ), (0 : Fin 2)) () ∧
      ID.lift false ((0 : ℕ), (0 : Fin 2)) () = true ∧ true ∈ CD.feasible ∧
      (∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by norm_num, fun _ => le_rfl, by norm_num, by simp, rfl, Set.mem_univ _, pass_D⟩

/-- Model D's exposure in the bottlenecks form: a being is exposed after a catastrophe (chance one half). -/
noncomputable def expoD : Concentration.Exposure CD where
  exposed s b := aftD s (id b.1) = true
  p := 1 / 2
  uniform b := by
    simp only [Finset.sum_filter]
    simp [aftD, Fintype.sum_prod_type]
    norm_num
  inhabited := ⟨(0, 0)⟩

/-- **`bott_prohibition` is not vacuous.** Model D of the long-run module read as a bottleneck: prohibition gives
`1 - 3/4` for sure, verification `1 - 0` or `1 - 1` when exposed (chance one half); the expected loss `1/2` is below
the capability's value `3/4`, and verification passes the cascade's first steps. -/
theorem bott_prohibition_nonvacuous :
    (∀ s b, CD.welfare false s b = 1 - 3 / 4) ∧ expoD.Gives true (1 - 0) (1 - 1) ∧
      ¬ CD.free false ((0 : ℕ), (0 : Fin 2)) () ∧ ID.lift false ((0 : ℕ), (0 : Fin 2)) () = true ∧
      true ∈ CD.feasible ∧ (1 - expoD.p) * 0 + expoD.p * 1 < 3 / 4 ∧
      (∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l') := by
  refine ⟨fun s b => ?_, fun s b => ?_, by simp, rfl, Set.mem_univ _, ?_, pass_D⟩
  rotate_left 2
  · show (1 - (1 / 2 : ℝ)) * 0 + 1 / 2 * 1 < 3 / 4
    norm_num
  · show wel 0 aftD false s (id b.1) = _
    norm_num [wel]
  · simp only [id] at *
    by_cases h : aftD s b.1 = true
    · simp only [show expoD.exposed s b from h, ↓reduceIte]
      show wel 0 aftD true s b.1 = 1 - 1
      simp [wel, h]
    · simp only [show ¬ expoD.exposed s b from h, ↓reduceIte]
      show wel 0 aftD true s b.1 = 1 - 0
      simp [wel, h]

end LongRun

/-! ## Tax -/

section Tax

open Tax

/-- **`tax_highest_type` is not vacuous.** The cost of effort `y²/2` makes `y - y²/2` greatest at `y = 1`, where its
slope is `1`. -/
theorem tax_highest_type_nonvacuous :
    (0 : ℝ) < 1 ∧ (∀ y : ℝ, 0 ≤ y → y - y ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2) ∧ HasDerivAt (fun y : ℝ => y ^ 2 / 2) 1 1 :=
  ⟨one_pos, fun y _ => by nlinarith [sq_nonneg (y - 1)], by simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2⟩

/-- **`tax_consumption` is not vacuous.** A consumer who values the two periods' consumption alike
(`U e1 e2 = e1 + e2`), with no interest and no tax, prefers the bundle `(1, 0)` to every bundle on its budget line. -/
theorem tax_consumption_nonvacuous :
    (0 : ℝ) < 1 + 0 ∧ ∀ e1 e2 : ℝ, e1 + e2 / (1 + 0) = 1 - (1 - 0) * 0 * 0 / (1 + 0) → e1 + e2 ≤ 1 + 0 :=
  ⟨by norm_num, fun e1 e2 h => by simp at h; linarith⟩

/-- **`tax_atkinson_stiglitz` is not vacuous** (the tax module's separable saving model: tastes `y²/2` and `y²/4`,
the utility of later consumption `2b - b²/2`, best at `b = 1` at the price `1`). The empty allocation is admissible
and distorts saving (`b = 0`). -/
theorem tax_atkinson_stiglitz_nonvacuous :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (∀ b, b ≠ 1 → Models.hq b - 1 * b < Models.hq 1 - 1 * 1) ∧
      SAdmissible Models.vLq Models.vHq Models.hq Models.hq 1 1 1 0 ⟨0, 0, 0, 0, 0, 0⟩ ∧
      ((⟨0, 0, 0, 0, 0, 0⟩ : SAlloc).bL ≠ 1 ∨ (⟨0, 0, 0, 0, 0, 0⟩ : SAlloc).bH ≠ 1) := by
  refine ⟨one_pos, one_pos, zero_le_one, Models.hq_unique, ⟨⟨?_, ?_⟩, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    Or.inl (by norm_num)⟩ <;> simp [SUL, SUH, SBudget, Models.hq, Models.vLq, Models.vHq]

/-- **`tax_coordination` is not vacuous** (the tax module's competition model: two jurisdictions, `κ = β = 1`,
`ν = 2`, so the race's rate is `1`; a coordinated rate `2` above it). -/
theorem tax_coordination_nonvacuous : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ tNash (Fin 2) 1 1 2 < 2 :=
  ⟨one_pos, by norm_num, by rw [Models.tNash_model]; norm_num⟩

/-- Welfare in the inheritance model built here: being `0` is the heir, the others givers, of one family whose
responsive bequest is `1`; nothing is accidental. -/
noncomputable def wInh (τ : ℝ) (_ : Fin 2) (b : Fin 3) : ℝ :=
  if decide (b = 0) = true then heirE 0 1 0 (MarketFailures.avg fun _ : Unit => (1 : ℝ)) τ else giverW 1 τ

/-- **`tax_responsive_half` is not vacuous, degenerately.** In the tax module's economy with the rate `1/2` the only
feasible law, every hypothesis holds at the rate `1/2` (justified because it is alone); the conclusion then holds with
equality. -/
theorem tax_responsive_half_nonvacuous :
    (∀ (τ : ℝ) (s : Fin 2), ∀ b ∈ (univ : Finset (Fin 3)),
        (Models.econU ℝ {1 / 2} wInh).welfare τ s b =
          (fun _ => (0 : ℝ)) b + if (decide (b = 0), ()).1 = true then
            heirE 0 ((fun _ : Unit => (1 : ℝ)) ()) 0 (MarketFailures.avg fun _ : Unit => (1 : ℝ)) τ
          else giverW ((fun _ : Unit => (1 : ℝ)) ()) τ) ∧
      (∀ (τ τ' : ℝ) (s : Fin 2), ∀ b ∉ (univ : Finset (Fin 3)),
        (Models.econU ℝ {1 / 2} wInh).welfare τ s b = (Models.econU ℝ {1 / 2} wInh).welfare τ' s b) ∧
      (∀ i : Unit, (0 : ℝ) ≤ (fun _ : Unit => (1 : ℝ)) i) ∧ 0 < MarketFailures.avg (fun _ : Unit => (1 : ℝ)) ∧
      (∃ b ∈ (univ : Finset (Fin 3)), (decide (b = 0), ()).1 = true) ∧
      ((1 / 2 : ℝ) : (Models.econU ℝ {1 / 2} wInh).Law) ∈ (Models.econU ℝ {1 / 2} wInh).feasible ∧
      (1 / 2 : ℝ) ≤ 1 ∧ (Models.econU ℝ {1 / 2} wInh).Justified (1 / 2 : ℝ) := by
  refine ⟨fun τ s b _ => by simp [wInh], fun _ _ _ b hb => absurd (mem_univ b) hb, fun _ => zero_le_one,
    by simp [MarketFailures.avg], ⟨0, mem_univ _, rfl⟩, rfl, by norm_num, rfl, fun l' hl' => ?_⟩
  rw [Set.mem_singleton_iff.1 hl']
  exact Contract.superior_irrefl _

end Tax

/-! ## Courts and G3 -/

section Courts

open ThreeActors.Courts3

/-- **`g3_jury` is not vacuous.** The G3 bench model of `Lex.ThreeActors` (three individuals, each bad with chance
`1/3`) has bad actors a minority, and judge `0` is an actor. -/
theorem g3_jury_nonvacuous : BadMinority (CG (1 / 27) (by norm_num)) ∧ (Worlds.humans 3).actor 0 :=
  ⟨court_badMinority _ _ _ _ _ _ _, trivial⟩

/-- **`g3_panels` is not vacuous** (the G3 bench model; a panel of three, `m = 1`). -/
theorem g3_panels_nonvacuous :
    BadMinority (CG (1 / 27) (by norm_num)) ∧ (Worlds.humans 3).actor 0 ∧ 1 ≤ 1 :=
  ⟨court_badMinority _ _ _ _ _ _ _, trivial, le_rfl⟩

/-- **`g3_bench` is not vacuous** (`Lex.ThreeActors.Courts3.model_bench_G3`): the G3 bench model's ladder, its error
rate the jury at a judge's chance of being good, progressive, with a positive stake and a positive cost per rung. -/
theorem g3_bench_nonvacuous :
    BadMinority (CG (1 / 27) (by norm_num)) ∧ (Worlds.humans 3).actor 0 ∧
      (LG (1 / 27) (by norm_num)).E = (fun m => 1 - Majority.jury (1 - (CG (1 / 27) (by norm_num)).pBad 0 /
        ∑ s ∈ (CG (1 / 27) (by norm_num)).states, (CG (1 / 27) (by norm_num)).prob s) m) ∧
      (LG (1 / 27) (by norm_num)).Progressive ∧ 0 < (LG (1 / 27) (by norm_num)).stake ∧
      0 < (LG (1 / 27) (by norm_num)).perRung := by
  have hp : (LG (1 / 27) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 27) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LG (1 / 27) (by norm_num)).stake = 1 := by simp [Courts.Ladder.stake, LG]
  have hrung : (LG (1 / 27) (by norm_num)).perRung = 1 / 27 := by
    unfold Courts.Ladder.perRung
    rw [show (LG (1 / 27) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 3 × Fin 3, luckG s.2 / 3 * (1 / 27) = 1 / 27
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckG]
    norm_num
  exact ⟨court_badMinority _ _ _ _ _ _ _, trivial, rfl, hp, by rw [hstake]; norm_num, by rw [hrung]; norm_num⟩

end Courts

/-! ## Weighted voting -/

/-- **`const_weighted_impossibility_three` is not vacuous.** Two voters of standing `1` each, each its own lineage,
three alternatives: no lineage carries more than half the standing. -/
theorem const_weighted_impossibility_three_nonvacuous :
    (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ (∀ i : Fin 2, (0 : ℝ) ≤ (fun _ => 1) i) ∧
      WeightedVoting.NoLineageMajority (fun _ : Fin 2 => (1 : ℝ)) (id : Fin 2 → Fin 2) := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩, fun _ => zero_le_one, fun L => ?_⟩
  fin_cases L <;> simp [WeightedVoting.standing, WeightedVoting.total, Finset.filter_eq']

/-! ## Criminal law, contracts, corporations -/

/-- The two-individual model used below for the core's tools: one bad individual per state, two laws; every
individual loses `1` under the law `false`. -/
noncomputable abbrev CDis : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool (fun l _ _ => if l = false then 1 else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)

/-- Disapproval in that model: none (every welfare change is felt). -/
noncomputable def disNone : Disapproval CDis where
  felt := CDis.welfare
  disapproval _ _ _ := 0
  disapproval_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := (add_zero _).symm

/-- **`crim_disapproval` is not vacuous.** In a two-individual model, freeing individual `0`'s conduct (the law
`true`, the lift of `false`) costs the other individual nothing: it gains `1`. -/
theorem crim_disapproval_nonvacuous : disNone.Only false ((fun _ _ _ => true) false (0 : Fin 2) ()) 0 := by
  intro s c hc
  have hc1 : c = 1 := by fin_cases c <;> simp_all
  subst hc1
  show CDis.welfare false s 1 - CDis.welfare true s 1 ≤ 0 - 0
  simp

/-- **`civil_reversible_ok` is not vacuous** (the contracts module's surrender world, `Contracts.Small.sur_premise`):
the compelling law enforces individual `0`'s irreversible surrender of its liberty to leave; exit by damages
surrenders nothing. -/
theorem civil_reversible_ok_nonvacuous :
    Contracts.Surrender (Contracts.Small.surM Set.univ) 1 0 4 3 Contracts.Small.sCost () .compel .exit ∧
      (∀ b w, Contracts.Small.sBy .exit b w → ¬ Contracts.Small.sIrr .exit b w) ∧
      Contracts.Small.sBy .compel 0 () ∧ Contracts.Small.sIrr .compel 0 () :=
  ⟨Contracts.Small.sur_premise _, fun _ _ h => absurd h.1 (by decide), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **`civil_common_control_bad` is not vacuous** (the joint model's institutions with one common controller,
`Joint.V8.instC`): every lineage is a single being, each being is bad exactly when its controller is, and two distinct
beings of different lineages are under common control. -/
theorem civil_common_control_bad_nonvacuous :
    Corporations.LineageControl Joint.V3.contractV ∧
      (∀ s b, Joint.V3.contractV.bad s b ↔ Joint.V3.contractV.bad s (Joint.V8.instC.toControl.owner (.inl b))) ∧
      Joint.V8.instC.toControl.Same (0, false) (3, false) :=
  ⟨⟨fun _ b b' h => by rw [show b = b' from h]⟩, fun s b => (Joint.V8.bad_ownerC s b).symm,
    Joint.V8.sameC_real.1⟩

/-! ## The order of decision -/

/-- **`order_of_decision_rules` is not vacuous** (the core's model `Lex.Model`): two feasible laws. -/
theorem order_of_decision_rules_nonvacuous : Model.contract.feasible.Finite ∧ Model.contract.feasible.Nonempty :=
  ⟨Set.finite_univ, ⟨true, Set.mem_univ _⟩⟩

/-- **`order_rule_dominated` is not vacuous** (`Lex.Model`): with no earlier rule, the rule "the good law" is
dominated as the theorem asks: the one law outside it is Pareto-worse than the good law. -/
theorem order_rule_dominated_nonvacuous :
    ∀ l ∈ Model.contract.ruleBase [], l ∉ ({true} : Set Bool) →
      ∃ l' ∈ Model.contract.ruleBase [], l' ∈ ({true} : Set Bool) ∧ Model.contract.Superior l' l := by
  intro l _ hl
  have : l = false := by cases l <;> simp_all
  subst this
  exact ⟨true, Set.mem_univ _, rfl, Contract.superior_of_paretoBetter Model.true_paretoBetter_false⟩

/-- **`void_whatever_majority` is not vacuous** (the joint model of the core: the good law `true` meets the rule
"the good law" and is Pareto-better than the bad law). -/
theorem void_whatever_majority_nonvacuous :
    true ∈ Joint.contract.feasible ∧ (∀ R ∈ [({true} : Set Bool)], true ∈ R) ∧
      Joint.contract.ParetoBetter true false :=
  ⟨Set.mem_univ _, by simp, Joint.true_paretoBetter_false⟩

/-- **`model_orderL` is not vacuous**: the two predicates "permits torture" and "kills an innocent" may both be false of
the good law. -/
theorem model_orderL_nonvacuous : ¬ (fun _ : Bool => False) true ∧ ¬ (fun _ : Bool => False) true :=
  ⟨id, id⟩

/-! ## The victims' fund, bodies, levels -/

/-- **`fund_levy_eq` is not vacuous** (the joint model's victims' fund, `Joint.V4.fund`): one victim. -/
theorem fund_levy_eq_nonvacuous :
    Joint.V4.fund.victims = {((1 : ℕ), false)} ∧
      ∃ h F x : ℝ, Joint.V4.fund.payout Joint.V3.lStar 0 (1, false) = h - x ∧
        Joint.V4.fund.fromFines Joint.V3.lStar 0 = F - x :=
  ⟨rfl, _, _, 0, (sub_zero _).symm, (sub_zero _).symm⟩

/-- **`fund_split_neutral` is not vacuous, degenerately** (the joint model's victims' fund, the same law on both
sides). -/
theorem fund_split_neutral_nonvacuous :
    (∀ s b, b ≠ ((1 : ℕ), false) → Joint.V4.fund.base Joint.V3.lStar s b = Joint.V4.fund.base Joint.V3.lStar s b) ∧
      (∀ s b, b ≠ ((1 : ℕ), false) →
        Joint.V4.fund.payout Joint.V3.lStar s b = Joint.V4.fund.payout Joint.V3.lStar s b) ∧
      (∀ s b, Joint.V4.fund.levy Joint.V3.lStar s b = Joint.V4.fund.levy Joint.V3.lStar s b) ∧
      (∀ s, Joint.V3.contractV.welfare Joint.V3.lStar s (1, false) =
        Joint.V3.contractV.welfare Joint.V3.lStar s (1, false)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A body of three individuals, any one of whom can act, in a three-individual model. -/
noncomputable def bodies3 :
    Bodies (Worlds.OneBad.mk 3 (by norm_num) Unit (fun _ _ _ => 0) (fun _ _ _ => le_rfl)) where
  members _ := univ
  members_actor _ _ _ := trivial
  quota _ := 1
  quota_pos _ := one_pos
  quota_le _ := by simp

/-- **`bodies_recusal` is not vacuous**: a body of three with quorum one can lose a member. -/
theorem bodies_recusal_nonvacuous : bodies3.quota () ≤ ((bodies3.members ()).erase 0).card := by
  simp [bodies3]

/-- **`smallest_able_level` is not vacuous** (the joint model of the core: two levels, the smaller well-founded, both
capable of the task). -/
theorem smallest_able_level_nonvacuous :
    WellFounded Joint.contract.smaller ∧ ∃ j, Joint.contract.Capable Joint.inst.toLevels.move
      Joint.inst.toLevels.can j () :=
  ⟨(wellFounded_lt : WellFounded (fun j k : Fin 2 => j < k)), ⟨0, Joint.capable_all 0 ()⟩⟩

/-- **`life_event_keeps_standing` is not vacuous, degenerately**: the joint model's individual of generation 0, before
and after an event that leaves it as it is. -/
theorem life_event_keeps_standing_nonvacuous :
    ∃ _ : LifeEvent Joint.contract Joint.contract, Joint.world.kind 0 ≠ .animal :=
  ⟨⟨0, 0, rfl, rfl, rfl⟩, Joint.kindJ_ne_animal 0⟩

/-! ## Insurance and pooling in a two-individual model -/

/-- Welfare loss in the insurance model: under the law `false` each individual loses `2` in the state where it is bad
and nothing otherwise; under the law `true` each loses `1` for sure, its mean. -/
noncomputable abbrev CIns : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool (fun l s b => if l then 1 else if s = b then 2 else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)

theorem cIns_mass : CIns.mass = 2 := by simp [Contract.mass]

/-- **`full_insurance` is not vacuous.** In the insurance model the law `true` gives every individual its mean under
`false` in every state, and individual `0` gains in state `0`. -/
theorem full_insurance_nonvacuous :
    (∀ s b, CIns.welfare true s b = (∑ t ∈ CIns.states, CIns.prob t * CIns.welfare false t b) / CIns.mass) ∧
      CIns.welfare false 0 0 < CIns.welfare true 0 0 := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [cIns_mass]
    fin_cases b <;> simp
  · simp

/-- **`pool_superior` is not vacuous** (the insurance model: pooling gives both individuals `-1` for sure, their mean
under `false`). -/
theorem pool_superior_nonvacuous :
    CIns.Pool univ false true (-1) ∧ (0 : Fin 2) ∈ univ ∧ CIns.welfare false 0 0 < -1 := by
  refine ⟨⟨fun s b _ => by simp, ?_, fun s b hb => absurd (mem_univ b) hb⟩, mem_univ _, by simp⟩
  simp [Fin.sum_univ_two]
  norm_num

/-- **`fair_is_cut` is not vacuous** (the insurance model: insurance at the fair price `-1`). -/
theorem fair_is_cut_nonvacuous : CIns.Fair univ false true (fun _ => -1) := by
  refine ⟨fun s b _ => by simp, fun b _ => ?_, fun s b hb => absurd (mem_univ b) hb⟩
  rw [cIns_mass]
  fin_cases b <;> simp

/-- Welfare loss in the certainty model: under `false` individual `0` loses `2` in state `0` and nothing in state `1`,
individual `1` loses `1`; under `true` individual `0` loses `1` for sure (its mean) and individual `1` nothing. -/
noncomputable abbrev CCert : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool
    (fun l s b => if l then (if b = 0 then 1 else 0) else (if b = 0 then (if s = 0 then 2 else 0) else 1))
    (fun _ _ _ => by split_ifs <;> norm_num)

/-- **`certainty_equivalent` is not vacuous.** In the certainty model the law `true` gives individual `0` its mean
under `false`, and individual `1` gains. -/
theorem certainty_equivalent_nonvacuous :
    (∀ s, CCert.welfare true s 0 = (∑ s' ∈ CCert.states, CCert.prob s' * CCert.welfare false s' 0) / CCert.mass) ∧
      (∀ s b, b ≠ 0 → CCert.welfare false s b ≤ CCert.welfare true s b) ∧
      (∃ s b, b ≠ 0 ∧ CCert.welfare false s b < CCert.welfare true s b) := by
  refine ⟨fun s => ?_, fun s b hb => ?_, ⟨0, 1, by decide, by simp⟩⟩
  · simp [Contract.mass]
  · have : b = 1 := by fin_cases b <;> simp_all
    subst this; simp

/-- **`step5_head_count` is not vacuous.** In the two-individual model above, both of chance `1`, the integer
utilities `1` for the law `true` and `0` for `false` rank the laws as the individuals' expected welfare does. -/
theorem step5_head_count_nonvacuous :
    (0 : ℝ) < 1 ∧ (∀ b ∈ (univ : Finset (Fin 2)), CDis.chance b = 1) ∧
      ∀ (i : (univ : Finset (Fin 2))) (x y : Bool), ((fun (_ : (univ : Finset (Fin 2))) (l : Bool) =>
        if l then (1 : ℤ) else 0) i x < (fun (_ : (univ : Finset (Fin 2))) (l : Bool) => if l then (1 : ℤ) else 0) i y ↔
          CDis.expWelfare x i.1 < CDis.expWelfare y i.1) := by
  refine ⟨one_pos, fun _ _ => rfl, fun i x y => ?_⟩
  obtain ⟨i, -⟩ := i
  fin_cases i <;> cases x <;> cases y <;> simp [Contract.expWelfare]

/-! ## A curtailment the cascade keeps: speech and movement -/

/-- Welfare in the curtailment model: under the law `false` (individual `0`'s one liberty curtailed) both individuals
get `-1`; under the law `true` (the liberty free) individual `0` gets `0` and individual `1` gets `-3`. -/
noncomputable def wCur (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ := if l then (if b = 0 then 0 else -3) else -1

/-- **The curtailment model**: two individuals, one bad per state; under `false` individual `0` is not free. -/
noncomputable abbrev CCur : Contract (Worlds.pers 2 (fun _ => .human) (fun _ => by decide)) :=
  Worlds.mkPersOneBad le_rfl Bool Unit wCur (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)

/-- The curtailment model's institutions: the lift of every curtailment is the law `true`; everyone competent. -/
noncomputable def ICur : Institutions CCur where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True
  holder _ := 0
  holder_actor _ := trivial
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun _ => 0) h
  owner_member _ := Set.mem_univ _

theorem cCur_value (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    CCur.value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (wCur l s b) :=
  Worlds.mkPersOneBad_value le_rfl _ _ _ T φ l

/-- In the curtailment model the curtailment is superior to the liberty, for every chooser: the liberty's gain `1` to
individual `0` is worth less than individual `1`'s loss `2` from the same level. -/
theorem cCur_superior : CCur.Superior false true := by
  refine ⟨fun φ hφ => Eventually.of_forall fun T => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [cCur_value, cCur_value]
    have h1 := Contract.chooser_incr hφ (a := -3) (b := -2) (c := -1) (d := 0) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
    simp [Fin.sum_univ_two, wCur]
    linarith
  · rw [cCur_value, cCur_value]
    simp [Fin.sum_univ_two, wCur]
    norm_num

theorem cCur_justified : CCur.Justified false :=
  ⟨Set.mem_univ _, fun l' _ h => by
    cases l'
    · exact Contract.superior_irrefl _ h
    · exact Contract.superior_asymm cCur_superior h⟩

theorem cCur_only (l : Bool) (h : CCur.Justified l) : l = false := by
  cases l
  · rfl
  · exact absurd cCur_superior (h.2 false (Set.mem_univ _))

/-- In the curtailment model the curtailment protects ex ante: individual `0`'s suffering under it is spared by the
liberty only at a greater expected suffering of individual `1`. -/
theorem cCur_protects : CCur.ProtectsExAnte false := by
  intro s b l' _ hlt
  refine Or.inr (Or.inr ⟨1, ?_⟩)
  cases l' <;> fin_cases b <;> simp_all [Contract.expSuffering, wCur]

/-- In the curtailment model the curtailment passes the strict ex ante weighing: freeing individual `0` (its own loss
from the curtailment not counted against the liberty) costs individual `1` more than it gains `0`. -/
theorem cCur_weighed : CCur.WeighedFreedomStrict ICur.competent ICur.lift false := by
  intro b x hb _
  have hb0 : b = 0 := by
    by_contra h
    exact hb (Or.inr h)
  subst hb0
  refine Eventually.of_forall fun T => ?_
  rw [cCur_value]
  simp [Contract.valueP, Contract.judged, Worlds.upto_pers, Fin.sum_univ_two, wCur, ICur]
  norm_num

/-- In the curtailment model the cascade admits the curtailment alone. -/
theorem cCur_cascade (t : ℝ) : Contract.Cascade CCur ICur t = {false} :=
  LongRun.cascade_eq_singleton ICur t Set.finite_univ ⟨false, Set.mem_univ _⟩ cCur_only

/-- **`const_speech_cascade` is not vacuous.** A model built here (two individuals; a curtailment of individual `0`'s
liberty that costs it `1` and spares individual `1` a loss of `2`): the curtailment passes steps 0 and 1 of the
cascade and is the law the cascade admits, its lift is feasible, and the holder (individual `1`) costs `0` nothing more
than the curtailment (`v = 0`). -/
theorem const_speech_cascade_nonvacuous :
    (∃ l ∈ CCur.cascadeSuffering, CCur.WeighedFreedomStrict ICur.competent ICur.lift l) ∧
      false ∈ Contract.Cascade CCur ICur 0 ∧ ¬ CCur.free false 0 () ∧ ICur.lift false 0 () ∈ CCur.feasible ∧
      Speech.HolderCost CCur false (ICur.lift false 0 ()) 0 1 (fun _ => False) 0 := by
  refine ⟨⟨false, Contract.mem_cascadeSuffering cCur_justified (Or.inl cCur_protects), cCur_weighed⟩,
    by rw [cCur_cascade]; rfl, fun h => by rcases h with h | h <;> simp_all, Set.mem_univ _,
    ⟨trivial, fun s => ?_, fun s _ => ?_, fun s h => h.elim⟩⟩
  · show wCur false s 0 ≤ wCur true s 0
    simp [wCur]
  · show wCur false s 0 + 0 ≤ wCur true s 0
    simp [wCur]

/-- **`intl_movement_cascade` is not vacuous** (the curtailment model above): the cascade admits a curtailment of
individual `0`'s liberty whose lift gives `0` at least as much in every state. -/
theorem intl_movement_cascade_nonvacuous :
    (∃ l' ∈ CCur.cascadeSuffering, CCur.WeighedFreedomStrict ICur.competent ICur.lift l') ∧
      false ∈ Contract.Cascade CCur ICur 0 ∧ ¬ CCur.free false 0 () ∧ ICur.lift false 0 () ∈ CCur.feasible ∧
      (∀ s, CCur.welfare false s 0 ≤ CCur.welfare (ICur.lift false 0 ()) s 0) :=
  ⟨⟨false, Contract.mem_cascadeSuffering cCur_justified (Or.inl cCur_protects), cCur_weighed⟩,
    by rw [cCur_cascade]; rfl, fun h => by rcases h with h | h <;> simp_all, Set.mem_univ _,
    fun s => by show wCur false s 0 ≤ wCur true s 0; simp [wCur]⟩

end Lex.Witnesses
