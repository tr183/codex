import Lex.Joint

namespace Lex.Witnesses

open Finset Filter Topology

section Finance

open Finance Finance.Models

theorem uK_hasDerivAt_one : HasDerivAt uK 1 1 := by
  have h : uK =ᶠ[𝓝 1] id := by
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with c hc
    simp only [uK, id]
    exact min_eq_left (by have : c < 2 := hc; linarith)
  exact (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq h

theorem uK_hasDerivAt_five : HasDerivAt uK (1 / 10) 5 := by
  have h : uK =ᶠ[𝓝 5] fun c => (c + 18) / 10 := by
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 5 by norm_num)] with c hc
    simp only [uK]
    exact min_eq_right (by have : 2 < c := hc; linarith)
  have hd : HasDerivAt (fun c : ℝ => (c + 18) / 10) (1 / 10) 5 := by
    simpa using ((hasDerivAt_id (5 : ℝ)).add_const 18).div_const 10
  exact hd.congr_of_eventuallyEq h

theorem fin_deposit_insurance_nonvacuous :
    LiquidityShocks ddK univ (fun s b => s = b) (1 / 3) ∧ (univ : Finset B).Nonempty ∧ Monotone uK ∧
      HasDerivAt uK 1 1 ∧ HasDerivAt uK (1 / 10) 5 ∧ (5 : ℝ) * (1 / 10) < 1 ∧ (0 : ℝ) < 1 / 3 ∧
      (1 / 3 : ℝ) < 1 ∧ (1 : ℝ) < 5 ∧ Pays ddK .autarky univ (fun s b => s = b) (uK 1) (uK 5) :=
  ⟨dd_liquidity, univ_nonempty, uK_strictMono.monotone, uK_hasDerivAt_one, uK_hasDerivAt_five, by norm_num,
    by norm_num, by norm_num, by norm_num, dd_pays_autarky⟩

theorem fin_no_run_nonvacuous :
    world.actor 0 ∧ ddK.selfish 1 0 ∧ GuaranteedChoice ddK .guaranteed 1 0 true false uK 2 (5 / 2) ∧
      StrictMono uK ∧ (2 : ℝ) < 5 / 2 :=
  ⟨trivial, trivial, dd_guaranteedChoice, uK_strictMono, by norm_num⟩

theorem fin_guarantee_alone_nonvacuous :
    BankSystem (bankC Set.univ) univ (fun _ _ => False) (fun s => s = 0) 2 false true (fun _ => 0) id 2 2 (7 / 4)
        (3 / 2) .uninsured .guarantee .capital ∧
      BankIncentives (bankC Set.univ) 2 false true (1 / 2) 3 (7 / 4) 0 (3 / 4) μB .uninsured .guarantee .capital ∧
      world.actor 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < kStar (1 / 2) 3 (7 / 4) ∧ kStar (1 / 2) 3 (7 / 4) < 3 / 4 ∧
      (3 / 2 : ℝ) < 7 / 4 ∧ (∃ s, (bankC Set.univ).selfish s 2 ∧ ¬ (bankC Set.univ).bad s 2) ∧
      (univ : Finset B).Nonempty ∧ BLaw.capital ∈ (bankC Set.univ).feasible :=
  ⟨bk_system, bk_incentives, trivial, by norm_num, by rw [bk_kStar]; norm_num, by rw [bk_kStar]; norm_num,
    by norm_num, ⟨0, trivial, by show ¬ badB 0 2; unfold badB; decide⟩, univ_nonempty, Set.mem_univ _⟩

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

theorem fin_money_nonvacuous :
    Monetary (sysC Set.univ) univ .discretion .independent (fun _ => 2) 1 ∧ (1 : ℝ) ≠ 0 ∧
      (univ : Finset B).Nonempty :=
  ⟨sy_monetary.1, one_ne_zero, univ_nonempty⟩

end Finance

section Bottlenecks

open Bottlenecks Bottlenecks.Models

theorem bott_boundary_nonvacuous :
    (EA (1 / 4) (by norm_num)).Gives true 1 (if (1 : ℝ) ≤ 0 * 0 then 1 else 1 - 1) ∧
      (∀ s b, (CA (1 / 4) (by norm_num)).welfare false s b = 1 - 1 / 4) ∧ (0 : ℝ) < 1 / 4 := by
  refine ⟨?_, control_A _ _, by norm_num⟩
  have h : ¬ ((1 : ℝ) ≤ 0 * 0) := by norm_num
  simp only [h, ↓reduceIte]
  exact gives_A _ _

noncomputable def wBn (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.2 = 1 then 0 else 1) else (if s.2 = 1 then -(1 / 4) else 3 / 4)

theorem wBn_le (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wBn l s n ≤ 1 := by
  unfold wBn; split_ifs <;> norm_num

noncomputable abbrev CBn := contract Unit (fun _ => 0) Bottlenecks.Models.finU Bool (1 / 2) half_mem wBn wBn_le

noncomputable abbrev EBn : Concentration.Exposure CBn := expo (fun s => s.2 = 1) (1 / 2) chance_strike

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

section LongRun

open LongRun LongRun.Models

theorem longrun_prohibition_superior_nonvacuous :
    Recurs ZR ∧ CR.Continues ∧ Leaky ZR true 1 0 ∧ Sure CR false (1 / 4) ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 :=
  ⟨(recurring_model 0).1, continues_endless 0 (by norm_num) aftR, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by norm_num⟩

theorem longrun_verification_not_justified_nonvacuous :
    Recurs ZR ∧ CR.Continues ∧ Leaky ZR true 1 0 ∧ Sure CR false (1 / 4) ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 ∧
      false ∈ CR.feasible :=
  ⟨(recurring_model 0).1, continues_endless 0 (by norm_num) aftR, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by norm_num, Set.mem_univ _⟩

theorem longrun_recurs_iff_nonvacuous : Catastrophe.Irreversible ZR ∧ CR.Continues :=
  ⟨(recurring_model 0).2.1, continues_endless 0 (by norm_num) aftR⟩

theorem longrun_leaks_threshold_iff_nonvacuous :
    IndependentLeaks ZD εD ∧ (∀ k, εD k < 1) ∧ Catastrophe.Irreversible ZD ∧ CD.Continues :=
  ⟨(dying_model 0).2.1, fun k => by unfold εD; split_ifs <;> norm_num, fun _ _ _ => le_rfl,
    continues_endless 0 (by norm_num) aftD⟩

theorem leakBound_D : LeakBound ZD εD where
  nonneg k := by unfold εD; split_ifs <;> norm_num
  bound n := by
    show (1 / 2 : ℝ) ≤ _
    rw [Finset.sum_range_succ']
    simp [εD]

theorem longrun_justified_of_summable_nonvacuous :
    LeakBound ZD εD ∧ Summable εD ∧ Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧
      (∑' k, εD k) * (1 - 0) < 1 - 1 / 4 ∧ true ∈ CD.feasible ∧ (∀ l ∈ CD.feasible, l = false ∨ l = true) :=
  ⟨leakBound_D, εD_hasSum.summable, fun _ _ => rfl, fun _ _ => rfl, by norm_num,
    by rw [εD_hasSum.tsum_eq]; norm_num, Set.mem_univ _, only_two _ _ _ _ _ _⟩

theorem pass_D : ∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l' := by
  have hV : Leaky ZD true 1 0 := fun _ _ => rfl
  have hP : Sure CD false (1 / 4) := fun _ _ => rfl
  have hboth := both_justified ZD hV hP (Set.mem_univ _) (Set.mem_univ _) (only_two _ _ _ _ _ _)
    (by norm_num) (by norm_num) (Q := 1 / 2) (fun _ => le_rfl) (by norm_num) ⟨(0, 1), (0, 0), rfl⟩
  have hprot : Contract.VeiledProtects CD true := by
    refine Contract.veiledProtects_of_not fun l' _ => ?_
    cases l'
    · exact Contract.not_vSuperior_of_id (fun _ _ => by simp only []; ring)
        (verification_util_better ZD hV hP (by norm_num) (Q := 1 / 2) (fun _ => le_rfl) (by norm_num))
    · exact Contract.vSuperior_irrefl _
  exact ⟨true, Contract.mem_cascadeSuffering hboth.2 (Or.inl hprot), fun _ _ h => absurd (Or.inl rfl) h⟩

theorem longrun_prohibition_out_of_cascade_nonvacuous :
    Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧ (∀ n, ZD.q n ≤ 1 / 2) ∧
      (1 / 2 : ℝ) * (1 - 0) < 1 - 1 / 4 ∧ ¬ CD.free false ((0 : ℕ), (0 : Fin 2)) () ∧
      ID.lift false ((0 : ℕ), (0 : Fin 2)) () = true ∧ true ∈ CD.feasible ∧
      (∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by norm_num, fun _ => le_rfl, by norm_num, by simp, rfl, Set.mem_univ _, pass_D⟩

theorem longrun_prohibition_out_of_cascade_of_le_nonvacuous :
    Leaky ZD true 1 0 ∧ Sure CD false (1 / 4) ∧ (0 : ℝ) ≤ 1 ∧ (∀ n, ZD.q n ≤ 1 / 2) ∧
      (1 / 2 : ℝ) * (1 - 0) ≤ 1 - 1 / 4 ∧ ¬ CD.free false ((0 : ℕ), (0 : Fin 2)) () ∧
      ID.lift false ((0 : ℕ), (0 : Fin 2)) () = true ∧ true ∈ CD.feasible ∧
      (∃ l' ∈ Contract.cascadeSuffering CD, Contract.WeighedFreedomStrict CD ID.competent ID.lift l') :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by norm_num, fun _ => le_rfl, by norm_num, by simp, rfl, Set.mem_univ _, pass_D⟩

noncomputable def expoD : Concentration.Exposure CD where
  exposed s b := aftD s (id b.1) = true
  p := 1 / 2
  uniform b := by
    simp only [Finset.sum_filter]
    simp [aftD, Fintype.sum_prod_type]
    norm_num
  inhabited := ⟨(0, 0)⟩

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

section Tax

open Tax

theorem tax_highest_type_nonvacuous :
    (0 : ℝ) < 1 ∧ (∀ y : ℝ, 0 ≤ y → y - y ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2) ∧ HasDerivAt (fun y : ℝ => y ^ 2 / 2) 1 1 :=
  ⟨one_pos, fun y _ => by nlinarith [sq_nonneg (y - 1)], by simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2⟩

theorem tax_consumption_nonvacuous :
    (0 : ℝ) < 1 + 0 ∧ ∀ e1 e2 : ℝ, e1 + e2 / (1 + 0) = 1 - (1 - 0) * 0 * 0 / (1 + 0) → e1 + e2 ≤ 1 + 0 :=
  ⟨by norm_num, fun e1 e2 h => by simp at h; linarith⟩

theorem tax_atkinson_stiglitz_nonvacuous :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧ (∀ b, b ≠ 1 → Models.hq b - 1 * b < Models.hq 1 - 1 * 1) ∧
      SAdmissible Models.vLq Models.vHq Models.hq Models.hq 1 1 1 0 ⟨0, 0, 0, 0, 0, 0⟩ ∧
      ((⟨0, 0, 0, 0, 0, 0⟩ : SAlloc).bL ≠ 1 ∨ (⟨0, 0, 0, 0, 0, 0⟩ : SAlloc).bH ≠ 1) := by
  refine ⟨one_pos, one_pos, zero_le_one, Models.hq_unique, ⟨⟨?_, ?_⟩, ?_, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    Or.inl (by norm_num)⟩ <;> simp [SUL, SUH, SBudget, Models.hq, Models.vLq, Models.vHq]

theorem tax_coordination_nonvacuous : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ tNash (Fin 2) 1 1 2 < 2 :=
  ⟨one_pos, by norm_num, by rw [Models.tNash_model]; norm_num⟩

noncomputable def wInh (τ : ℝ) (_ : Fin 2) (b : Fin 3) : ℝ :=
  if decide (b = 0) = true then heirE 0 1 0 (MarketFailures.avg fun _ : Unit => (1 : ℝ)) τ else giverW 1 τ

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

section Courts

open ThreeActors.Courts3

theorem g3_jury_nonvacuous : BadMinority (CG (1 / 27) (by norm_num)) ∧ (Worlds.humans 3).actor 0 :=
  ⟨court_badMinority _ _ _ _ _ _ _, trivial⟩

theorem g3_panels_nonvacuous :
    BadMinority (CG (1 / 27) (by norm_num)) ∧ (Worlds.humans 3).actor 0 ∧ 1 ≤ 1 :=
  ⟨court_badMinority _ _ _ _ _ _ _, trivial, le_rfl⟩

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

theorem const_weighted_impossibility_three_nonvacuous :
    (∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ (∀ i : Fin 2, (0 : ℝ) ≤ (fun _ => 1) i) ∧
      WeightedVoting.NoLineageMajority (fun _ : Fin 2 => (1 : ℝ)) (id : Fin 2 → Fin 2) := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩, fun _ => zero_le_one, fun L => ?_⟩
  fin_cases L <;> simp [WeightedVoting.standing, WeightedVoting.total, Finset.filter_eq']

noncomputable abbrev CDis : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool (fun l _ _ => if l = false then 1 else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)

noncomputable def disNone : Disapproval CDis where
  felt := CDis.welfare
  disapproval _ _ _ := 0
  disapproval_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := (add_zero _).symm

theorem crim_disapproval_nonvacuous : disNone.Only false ((fun _ _ _ => true) false (0 : Fin 2) ()) 0 := by
  intro s c hc
  have hc1 : c = 1 := by fin_cases c <;> simp_all
  subst hc1
  show CDis.welfare false s 1 - CDis.welfare true s 1 ≤ 0 - 0
  simp

theorem civil_reversible_ok_nonvacuous :
    Contracts.Surrender (Contracts.Small.surM Set.univ) 1 0 4 3 Contracts.Small.sCost () .compel .exit ∧
      (∀ b w, Contracts.Small.sBy .exit b w → ¬ Contracts.Small.sIrr .exit b w) ∧
      Contracts.Small.sBy .compel 0 () ∧ Contracts.Small.sIrr .compel 0 () :=
  ⟨Contracts.Small.sur_premise _, fun _ _ h => absurd h.1 (by decide), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem civil_common_control_bad_nonvacuous :
    Corporations.LineageControl Joint.V3.contractV ∧
      (∀ s b, Joint.V3.contractV.bad s b ↔ Joint.V3.contractV.bad s (Joint.V8.instC.toControl.owner (.inl b))) ∧
      Joint.V8.instC.toControl.Same (0, false) (3, false) :=
  ⟨⟨fun _ b b' h => by rw [show b = b' from h]⟩, fun s b => (Joint.V8.bad_ownerC s b).symm,
    Joint.V8.sameC_real.1⟩

theorem order_of_decision_rules_nonvacuous : Model.contract.feasible.Finite ∧ Model.contract.feasible.Nonempty :=
  ⟨Set.finite_univ, ⟨true, Set.mem_univ _⟩⟩

theorem order_rule_dominated_nonvacuous :
    ∀ l ∈ Model.contract.ruleBase [], l ∉ ({some true} : Set (Option Bool)) →
      ∃ l' ∈ Model.contract.ruleBase [], l' ∈ ({some true} : Set (Option Bool)) ∧ Model.contract.Superior l' l := by
  intro l _ hl
  rcases l with _ | _ | _
  · exact ⟨some true, Set.mem_univ _, rfl, Contract.superior_of_paretoBetter Model.true_paretoBetter_none⟩
  · exact ⟨some true, Set.mem_univ _, rfl, Contract.superior_of_paretoBetter Model.true_paretoBetter_false⟩
  · exact absurd (Set.mem_singleton _) hl

theorem void_whatever_majority_nonvacuous :
    Joint.gd ∈ Joint.contract.feasible ∧ (∀ R ∈ [({Joint.gd} : Set Joint.LawJ)], Joint.gd ∈ R) ∧
      Joint.contract.ParetoBetter Joint.gd Joint.bd :=
  ⟨Set.mem_univ _, by simp, Joint.true_paretoBetter_false⟩

theorem model_orderL_nonvacuous : ¬ (fun _ : Bool => False) true ∧ ¬ (fun _ : Bool => False) true :=
  ⟨id, id⟩

theorem fund_levy_eq_nonvacuous :
    Joint.V4.fund.victims = {((1 : ℕ), false)} ∧
      ∃ h F x : ℝ, Joint.V4.fund.payout Joint.V3.lStar 0 (1, false) = h - x ∧
        Joint.V4.fund.fromFines Joint.V3.lStar 0 = F - x :=
  ⟨rfl, _, _, 0, (sub_zero _).symm, (sub_zero _).symm⟩

theorem fund_split_neutral_nonvacuous :
    (∀ s b, b ≠ ((1 : ℕ), false) → Joint.V4.fund.base Joint.V3.lStar s b = Joint.V4.fund.base Joint.V3.lStar s b) ∧
      (∀ s b, b ≠ ((1 : ℕ), false) →
        Joint.V4.fund.payout Joint.V3.lStar s b = Joint.V4.fund.payout Joint.V3.lStar s b) ∧
      (∀ s b, Joint.V4.fund.levy Joint.V3.lStar s b = Joint.V4.fund.levy Joint.V3.lStar s b) ∧
      (∀ s, Joint.V3.contractV.welfare Joint.V3.lStar s (1, false) =
        Joint.V3.contractV.welfare Joint.V3.lStar s (1, false)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

noncomputable def bodies3 :
    Bodies (Worlds.OneBad.mk 3 (by norm_num) Unit (fun _ _ _ => 0) (fun _ _ _ => le_rfl)) where
  members _ := univ
  members_actor _ _ _ := trivial
  quota _ := 1
  quota_pos _ := one_pos
  quota_le _ := by simp

theorem bodies_recusal_nonvacuous : bodies3.quota () ≤ ((bodies3.members ()).erase 0).card := by
  simp [bodies3]

theorem smallest_able_level_nonvacuous :
    WellFounded Joint.contract.smaller ∧ ∃ j, Joint.contract.Capable Joint.inst.toLevels.move
      Joint.inst.toLevels.can j () :=
  ⟨(wellFounded_lt : WellFounded (fun j k : Fin 2 => j < k)), ⟨0, Joint.capable_all 0 ()⟩⟩

theorem life_event_keeps_standing_nonvacuous :
    ∃ _ : LifeEvent Joint.contract Joint.contract, Joint.world.kind 0 ≠ .animal :=
  ⟨⟨0, 0, rfl, rfl, fun _ h => h, fun _ h => h, rfl⟩, Joint.kindJ_ne_animal 0⟩

noncomputable abbrev CIns : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool (fun l s b => if l then 1 else if s = b then 2 else 0)
    (fun _ _ _ => by split_ifs <;> norm_num)

theorem cIns_mass : CIns.mass = 2 := by simp [Contract.mass]

theorem full_insurance_nonvacuous :
    (∀ s b, CIns.welfare true s b = (∑ t ∈ CIns.states, CIns.prob t * CIns.welfare false t b) / CIns.mass) ∧
      CIns.welfare false 0 0 < CIns.welfare true 0 0 := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [cIns_mass]
    fin_cases b <;> simp
  · simp

theorem pool_superior_nonvacuous :
    CIns.Pool univ false true (-1) ∧ (0 : Fin 2) ∈ univ ∧ CIns.welfare false 0 0 < -1 := by
  refine ⟨⟨fun s b _ => by simp, ?_, fun s b hb => absurd (mem_univ b) hb⟩, mem_univ _, by simp⟩
  simp [Fin.sum_univ_two]
  norm_num

theorem fair_is_cut_nonvacuous : CIns.Fair univ false true (fun _ => -1) := by
  refine ⟨fun s b _ => by simp, fun b _ => ?_, fun s b hb => absurd (mem_univ b) hb⟩
  rw [cIns_mass]
  fin_cases b <;> simp

noncomputable abbrev CCert : Contract (Worlds.humans 2) :=
  Worlds.OneBad.mk 2 le_rfl Bool
    (fun l s b => if l then (if b = 0 then 1 else 0) else (if b = 0 then (if s = 0 then 2 else 0) else 1))
    (fun _ _ _ => by split_ifs <;> norm_num)

theorem certainty_equivalent_nonvacuous :
    (∀ s, CCert.welfare true s 0 = (∑ s' ∈ CCert.states, CCert.prob s' * CCert.welfare false s' 0) / CCert.mass) ∧
      (∀ s b, b ≠ 0 → CCert.welfare false s b ≤ CCert.welfare true s b) ∧
      (∃ s b, b ≠ 0 ∧ CCert.welfare false s b < CCert.welfare true s b) := by
  refine ⟨fun s => ?_, fun s b hb => ?_, ⟨0, 1, by decide, by simp⟩⟩
  · simp [Contract.mass]
  · have : b = 1 := by fin_cases b <;> simp_all
    subst this; simp

theorem step5_head_count_nonvacuous :
    (0 : ℝ) < 1 ∧ (∀ b ∈ (univ : Finset (Fin 2)), CDis.chance b = 1) ∧
      ∀ (i : (univ : Finset (Fin 2))) (x y : Bool), ((fun (_ : (univ : Finset (Fin 2))) (l : Bool) =>
        if l then (1 : ℤ) else 0) i x < (fun (_ : (univ : Finset (Fin 2))) (l : Bool) => if l then (1 : ℤ) else 0) i y ↔
          CDis.expWelfare x i.1 < CDis.expWelfare y i.1) := by
  refine ⟨one_pos, fun _ _ => rfl, fun i x y => ?_⟩
  obtain ⟨i, -⟩ := i
  fin_cases i <;> cases x <;> cases y <;> simp [Contract.expWelfare]

noncomputable def wCur (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ := if l then (if b = 0 then 0 else -3) else -1

noncomputable abbrev CCur : Contract (Worlds.pers 2 (fun _ => .human) (fun _ => by decide)) :=
  Worlds.mkPersOneBad le_rfl Bool Unit wCur (fun _ _ _ => ()) (fun l b => l = true ∨ b ≠ 0)

noncomputable def ICur : Institutions CCur where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    have hb : b = 0 := by by_contra h; exact hx (Or.inr h)
    subst hb
    exact { frees := Or.inl rfl
            free_else := fun c _ hc => iff_of_true (Or.inl rfl) (Or.inr fun e => hc ⟨e, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => Iff.rfl, checks_eq := fun _ _ => Iff.rfl, needs_eq := fun _ => rfl
            assigned_eq := fun _ => rfl, inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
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

theorem cCur_superior : CCur.Superior false true := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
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

theorem cCur_protects : CCur.ProtectsExAnte false := by
  intro s b l' _ hlt
  refine Or.inr (Or.inr ⟨1, ?_, ?_⟩) <;> cases l' <;> fin_cases b <;> simp_all [Contract.expSuffering, wCur]

theorem cCur_veiled : CCur.VeiledProtects false :=
  Contract.veiledProtects_of_justified_of_neg (fun l s b => by
    cases l <;> fin_cases s <;> fin_cases b <;> simp [CCur, wCur] <;> norm_num) cCur_justified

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

theorem cCur_cascade (t : ℝ) : Contract.Cascade CCur ICur t = {false} :=
  LongRun.cascade_eq_singleton ICur t Set.finite_univ ⟨false, Set.mem_univ _⟩ cCur_only

theorem const_speech_cascade_nonvacuous :
    (∃ l ∈ CCur.cascadeSuffering, CCur.WeighedFreedomStrict ICur.competent ICur.lift l) ∧
      false ∈ Contract.Cascade CCur ICur 0 ∧ ¬ CCur.free false 0 () ∧ ICur.lift false 0 () ∈ CCur.feasible ∧
      Speech.HolderCost CCur false (ICur.lift false 0 ()) 0 1 (fun _ => False) 0 := by
  refine ⟨⟨false, Contract.mem_cascadeSuffering cCur_justified (Or.inl cCur_veiled), cCur_weighed⟩,
    by rw [cCur_cascade]; rfl, fun h => by rcases h with h | h <;> simp_all, Set.mem_univ _,
    ⟨trivial, fun s => ?_, fun s _ => ?_, fun s h => h.elim⟩⟩
  · show wCur false s 0 ≤ wCur true s 0
    simp [wCur]
  · show wCur false s 0 + 0 ≤ wCur true s 0
    simp [wCur]

theorem intl_movement_cascade_nonvacuous :
    (∃ l' ∈ CCur.cascadeSuffering, CCur.WeighedFreedomStrict ICur.competent ICur.lift l') ∧
      false ∈ Contract.Cascade CCur ICur 0 ∧ ¬ CCur.free false 0 () ∧ ICur.lift false 0 () ∈ CCur.feasible ∧
      (∀ s, CCur.welfare false s 0 ≤ CCur.welfare (ICur.lift false 0 ()) s 0) :=
  ⟨⟨false, Contract.mem_cascadeSuffering cCur_justified (Or.inl cCur_veiled), cCur_weighed⟩,
    by rw [cCur_cascade]; rfl, fun h => by rcases h with h | h <;> simp_all, Set.mem_univ _,
    fun s => by show wCur false s 0 ≤ wCur true s 0; simp [wCur]⟩

end Lex.Witnesses
