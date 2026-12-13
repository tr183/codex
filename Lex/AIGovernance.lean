/-
Lex.AIGovernance: frontier AI and other dangerous capabilities. Moved to other modules (deprecated aliases at the
end): `not_summable_of_ge`,
`not_summable_of_eventually_ge`, premise O (`OpenRelease`, `OpenRelease.recurs`), `dying_prefers_recurring` and
`dying_util_better` to Lex.LongRun; `exposure_p_eq` to Lex.Concentration; `lot_two` to the core (`Contract.lot_two`);
premise F is the core's `Contract.Continues`; a generational G3 world is the core's
`Worlds.Gens` (this module's `Models.gworld` stays: its kinds differ). Imports
Lex.LongRun (with Lex.Bottlenecks, Lex.Catastrophe, Lex.Concentration, Lex.Torts), Lex.SpecialPart (with
Lex.Sanctions, Lex.CriminalGeneral, Lex.Lineages, Lex.PersonalRights, Lex.Speech, Lex.Freedom), Lex.CostBenefit
(with Lex.ThreeActors) and Lex.International. Articles 002.33
(part (c)), 005.40 (the regimes and thresholds; the offence is Lex.SpecialPart's), 006.59 (a)–(e), 006.60, 006.61,
008.21, 008.45, 008.57.

"Every chooser" means every increasing concave valuation (Rawls and Harsanyi at once). "Clean" means a statement about
numbers or a game, without the veil. A "reading" is an imported theorem restated with this module's interpretation.

**Derived.**
§1 (006.59(a)) The control point. Among training runs, the best set to control is the runs whose control costs less
  than the expected harm of their product's misuse (`best_optimal`, from `Bottlenecks.best_by_capability`). Under
  premise K (the worth of control rises with compute) it is a compute threshold (`best_upper`, `threshold_exists`,
  `threshold_rule`); K is needed (`threshold_needs_netRises`). The threshold is one of capability: its compute proxy
  falls as algorithms improve (`in_class_iff`, `compute_threshold_anti`), and a fixed compute threshold eventually
  misses dangerous runs (`fixed_threshold_misses`). Training runs are a bottleneck that leaks strictly less than
  control at the users (`bottleneck_leaks_strictly`), so control there is superior (`run_control_superior`; every
  chooser weakly, the utilitarian strictly).
§2 (006.59(b)) Evaluations before deployment are verification whose slip chance per generation is at
  most the sum of the per-run misses and at least one run's (`slip_le_runs`, `runs_slip_ge`). Evaluations whose miss
  chance does not fall make the hazard recur (`fixed_evals_recur`) and, for a hazard of Article M31 with `H > V`, are
  rejected by every chooser (`fixed_evals_rejected`). Evaluations that improve geometrically are justified when the
  stated total `E = N σ₀ / (1 - r)` meets Article M34(4)(b) (`improving_evals_justified`), and the cascade then keeps
  them (`improving_evals_cascade`). For independent slips the stated chance decides exactly (`stated_regime`).
§3 (006.59(c); Article M33) An evaluation by the developer, or by a holder bad together with it, is waste
  (`self_evaluation_waste`, with `exposure_p_eq`); an independent evaluator is superior where it is worth its cost
  (`independent_evaluator_superior`); independence squares the slip (`indep_slip_lt`). Every chooser.
§4 (006.59(d)) Release of weights. Under premise O the hazard recurs (`OpenRelease.recurs`). In a continuing future
  every chooser prefers a leak that dies out to one that recurs (`dying_prefers_recurring`; the utilitarian strictly,
  `dying_util_better`), so controlled access is superior to release (`controlled_access_superior`) and release is not
  justified (`release_not_justified`); not using the capability at all beats release too (`release_vs_prohibition`).
  Below the hazard class release is free (`release_free_ordinary`), and a release is tested against waiting
  (`release_option`, from `Lex.henry_bias`).
§5 (006.60) Information hazards. The exception to Article V12 and Const. Art. 45 holds exactly where liability cannot
  deter and the channel costs no more than the expected harm (`infohazard_boundary`, every chooser); a leaky channel
  beats publication (`channel_superior`, `publication_not_justified`) and, where its worst case is no worse,
  suppression (`channel_beats_suppression`). A court's rule on a class defined in advance beats an office's discretion
  (`class_rule_superior`, `discretion_not_justified`); a restriction the veil keeps protects someone directly
  (`restriction_protects`, Art. 45(3)'s test); it binds every holder alike (`restriction_general`).
§6 (006.61) Worked instances with stated numbers: synthesis screening as a bottleneck (`screening_instance`,
  `leak_mono_evasion`), materials accounting (`accounting_fixed`, `accounting_improving`), challenge inspections
  (`inspections_tighten`).
§7 (008.21) Export controls. Place is no ground (`export_mirror`); binding the polity's own holders too is superior
  where control is worth it (`export_capability_superior`, `export_rule_not_justified`); the export-only rule is never
  the utilitarian's best (`export_rule_util`); where liability deters it is a trade restriction the veil rejects
  (`export_ordinary_rejected`, Article I3).
§8 (008.57) Racing, in a two-level form of Armstrong, Bostrom and Shulman (2016), clean: once anyone races, racing pays
  (`race_dominant`); the only equilibria are all safe or all racing (`eq_extreme`, `race_eq`, `safe_eq_iff`); below
  the concentration premium the race is the only one (`race_unique`), and more competitors make it so
  (`more_teams_race`, `race_with_many`). A treaty that caps and verifies (escape chance `s`, sanction `K`) and shares
  the gains per being (private share `ρ`) deters racing when `s ρ P < (1 - s) K` (`treaty_deters`; with `ρ = 0`, any
  `s < 1`: `treaty_full_sharing`); verification is needed (`treaty_needs_verification`), and sharing or a sanction is
  (`treaty_gain_pos_iff`); enforcement by collective security (`treaty_enforced_iff`). Every chooser prefers the
  treaty to the race when the expected cost of verification is at most the harm it prevents (`share_prize`,
  `treaty_vs_shared`, `treaty_every_chooser`, with `lot_two`); the condition is exactly the utilitarian's
  (`treaty_condition_needed`).
§9 (008.45) An unverified regime (the Biological Weapons Convention's) is rejected: a verified regime whose leaks die
  out, and prohibition, are each superior (`unverified_rejected`, `unverified_not_justified`; every chooser).
§10 (002.33(c), 006.59(e), 008.57(d)) AI rights and the controls are compatible: a control of a dangerous capability
  protects someone, so Lex.Lineages' consent results do not strike it (`control_not_protectsNoOne`); an AI developer
  and a human one are controlled alike (`ai_control_alike`); controlling the capability beats suspending the being
  (`control_beats_suspension`).
§11 (005.40) Evading control: an act-based offence, non-monetary where the harm exceeds any wealth, graded by the
  slip chance created (`evasion_offence`, from Lex.SpecialPart).
§12 Models (every axiom of Lex.Axioms holds; G3; an individual, an AI and a merged being): `race_model`,
  `race_model_game`, `evaluator_model`, `info_model`, `release_model`, `release_cascade`, `netRises_consistent`.

**Premises introduced.** K, `NetRises` (consistent: `netRises_consistent`; needed: `threshold_needs_netRises`).
`BadTogether` (consistent, and the independent alternative strictly better: `evaluator_model`). O, `OpenRelease`, and
U, `Unverified` (the same premise read for a regime that detects nothing) (consistent with G3 and F: `release_model`;
needed: in the same model the leak that dies out, controlled access, is justified). The race game's payoffs and the
treaty's reduced form (`paySafe`, `payFast`, `treatyGain`: clean). Imported, not new: X and X′, F, R and the leak
premises of Lex.LongRun, progressive cost (Article M35), `Speech.InterestedCensor`, `Speech.DirectHarmOnly`.

**Not derivable, for every chooser.** (1) Between controlled access (or verified deployment) whose leaks die out and
prohibition of a capability in the hazard class (`H > V`), the veil is silent (`release_model`: both justified); the
cascade decides for the verified regime (`improving_evals_cascade`, `release_cascade`). (2) The numbers
(the hazard class, `H`, `V`, the slip chances, the treaty's sanction and strength of verification): only their forms
are derived. (3) Which classes of information are hazards: a classification for the court, under the derived test.
(4) The treaty's sharing beyond an equal share per being, and the credibility of enforcement. **Priority rule:** none
new. No rule is added above the veil; where an intuitive absolute (a moratorium on frontier training; absolute freedom
of publication) is not derived, it is not adopted.

**Choices made**: the control point is a capability threshold
with a revised compute proxy; evaluations count as verification only by an evaluator under different control and with
a stated slip chance per generation; release of hazard-class weights is not permitted where controlled access is
feasible; information hazards are restricted by a court on classes defined in advance, never by an office's
discretion; export controls stand only as part of a control binding domestic holders alike; the treaty caps, verifies
and shares per being; unverified regimes are replaced by verified ones; AIs with standing are controlled as any holder,
and suspension is not a means of control. The race and the treaty are modelled in a two-level and a reduced form.

**Conflicts with US, German or French law**: weight release is unrestricted in all three
(beyond the EU AI Act's obligations); the EU AI Act's evaluations are the provider's own (Art. 55); executive
classification of information (US EO 13526; DE VSA, SÜG; FR CP 413-9) against a court on a class; export controls bind
exports only (US EAR; Regulation (EU) 2021/821); the BWC has no verification; no offence of evading verification.
-/
import Lex.LongRun
import Lex.SpecialPart
import Lex.CostBenefit
import Lex.International

open Finset Filter Topology

namespace Lex.AIGovernance

open Concentration (lv exposure_p_eq)
open Catastrophe (Hazard genW genW_nonneg)
open Contract (Continues lot_two)
open LongRun (Recurs FreshLeaks LeakBound IndependentLeaks Leaky Sure survival not_summable_of_ge
  not_summable_of_eventually_ge OpenRelease dying_prefers_recurring dying_prefers_recurring_uniform
  dying_util_better)

/-! ## 1. The training run above a threshold as the bottleneck (006.59(a)) -/

section Threshold

variable {ι : Type*}

/-- **The best control set** among the training runs `U`: the runs whose control costs less than the expected harm
of their product's misuse, `c u < p h u` (`p` the chance, the same for every actor by G2, that the holder is bad). By
`Bottlenecks.best_by_capability` it is at least as good as every other control set. -/
noncomputable def best (U : Finset ι) (c h : ι → ℝ) (p : ℝ) : Finset ι := U.filter fun u => c u < p * h u

/-- **The best control set is optimal** (`Bottlenecks.best_by_capability`, restated for training runs): controlling
exactly the runs whose control costs less than the expected harm it prevents loses no more, in expectation, than
controlling any other set of runs. -/
theorem best_optimal [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) :
    Bottlenecks.ctrlLoss U (best U c h p) c h p ≤ Bottlenecks.ctrlLoss U S c h p :=
  Bottlenecks.best_by_capability U S c h p

/-- **Premise K (the worth of control rises with compute).** For runs ordered by their compute `x`, the expected harm
prevented by controlling a run, less the cost of controlling it, `p h u - c u`, does not fall as compute rises. It
holds when the capability a run produces rises with its compute and control costs the same for every run
(`netRises_of_flat`). -/
def NetRises (x c h : ι → ℝ) (p : ℝ) : Prop := ∀ u v, x u ≤ x v → p * h u - c u ≤ p * h v - c v

/-- **Premise K from capability and flat cost.** If the harm a run's product can do is an increasing function `Hc` of
its compute and control costs the same `κ` for every run, the worth of control rises with compute. -/
theorem netRises_of_flat {x : ι → ℝ} {Hc : ℝ → ℝ} (hH : Monotone Hc) {p : ℝ} (hp : 0 ≤ p) (κ : ℝ) :
    NetRises x (fun _ => κ) (fun u => Hc (x u)) p := fun u v huv => by
  have := mul_le_mul_of_nonneg_left (hH huv) hp
  linarith

/-- **Under premise K the best control set is an upper set in compute**: a run with at least the compute of a run
worth controlling is worth controlling too. -/
theorem best_upper {U : Finset ι} {x c h : ι → ℝ} {p : ℝ} (hK : NetRises x c h p) {u v : ι}
    (hu : u ∈ best U c h p) (hv : v ∈ U) (huv : x u ≤ x v) : v ∈ best U c h p := by
  rw [best, mem_filter] at hu ⊢
  have := hK u v huv
  exact ⟨hv, by linarith [hu.2]⟩

/-- **(a) The best control set is a compute threshold** (under premise K). Some threshold `τ` makes the runs with
compute at least `τ` exactly the runs worth controlling. -/
theorem threshold_exists {U : Finset ι} {x c h : ι → ℝ} {p : ℝ} (hK : NetRises x c h p) :
    ∃ τ : ℝ, best U c h p = U.filter fun u => τ ≤ x u := by
  rcases (best U c h p).eq_empty_or_nonempty with he | hne
  · refine ⟨∑ u ∈ U, |x u| + 1, ?_⟩
    rw [he, eq_comm, Finset.filter_eq_empty_iff]
    intro u hu hle
    have : |x u| ≤ ∑ v ∈ U, |x v| :=
      Finset.single_le_sum (f := fun v => |x v|) (fun v _ => abs_nonneg _) hu
    linarith [le_abs_self (x u)]
  · refine ⟨(best U c h p).inf' hne x, ?_⟩
    ext u
    constructor
    · intro hu
      exact mem_filter.2 ⟨(mem_filter.1 hu).1, inf'_le x hu⟩
    · intro hu
      obtain ⟨hU, hle⟩ := mem_filter.1 hu
      obtain ⟨u₀, hu₀, he⟩ := Finset.exists_mem_eq_inf' hne x
      rw [he] at hle
      exact best_upper hK hu₀ hU hle

/-- **(a) The training-run threshold is the best control rule (every chooser, as `Bottlenecks.best_by_capability`).**
Under premise K some compute threshold `τ` is such that controlling exactly the runs at or above it loses no more, in
expectation, than any other choice of runs to control. -/
theorem threshold_rule [DecidableEq ι] {U : Finset ι} {x c h : ι → ℝ} {p : ℝ} (hK : NetRises x c h p) :
    ∃ τ : ℝ, ∀ S : Finset ι,
      Bottlenecks.ctrlLoss U (U.filter fun u => τ ≤ x u) c h p ≤ Bottlenecks.ctrlLoss U S c h p := by
  obtain ⟨τ, hτ⟩ := threshold_exists (U := U) hK
  exact ⟨τ, fun S => hτ ▸ best_optimal U S c h p⟩

end Threshold

/-- **Premise K is needed.** Two runs: the smaller one (compute 0) produces a capability whose misuse does harm 2, the
larger one (compute 1) a harmless one; control costs `1/2` a run and the chance of a bad holder is `1/2`. Premise K
fails, and every compute threshold loses strictly more than the best control set (control the small run only). -/
theorem threshold_needs_netRises :
    ¬ NetRises (fun u : Fin 2 => if u = 0 then (0 : ℝ) else 1) (fun _ => 1 / 2)
        (fun u => if u = 0 then (2 : ℝ) else 0) (1 / 2) ∧
      ∀ τ : ℝ,
        Bottlenecks.ctrlLoss univ (best univ (fun _ => (1 / 2 : ℝ)) (fun u : Fin 2 => if u = 0 then (2 : ℝ) else 0)
            (1 / 2)) (fun _ => 1 / 2) (fun u => if u = 0 then 2 else 0) (1 / 2) <
          Bottlenecks.ctrlLoss univ (univ.filter fun u : Fin 2 => τ ≤ if u = 0 then (0 : ℝ) else 1) (fun _ => 1 / 2)
            (fun u => if u = 0 then 2 else 0) (1 / 2) := by
  refine ⟨fun h => ?_, fun τ => ?_⟩
  · have := h 0 1 (by norm_num)
    norm_num at this
  · unfold Bottlenecks.ctrlLoss best
    simp only [Fin.sum_univ_two, mem_filter, mem_univ, true_and, Fin.isValue, ↓reduceIte, one_ne_zero]
    by_cases h0 : τ ≤ 0
    · have h1 : τ ≤ 1 := by linarith
      simp only [h0, h1, ↓reduceIte]
      norm_num
    · by_cases h1 : τ ≤ 1 <;> simp only [h0, h1, ↓reduceIte] <;> norm_num

/-- **(a) The threshold is a capability threshold; its compute proxy falls as algorithms improve.** If a run of compute
`x` reaches the capability of effective compute `a x` (`a > 0` the efficiency of the algorithms of its generation)
and the hazard class begins at effective compute `τc`, the run is in the class exactly when `x ≥ τc / a`. -/
theorem in_class_iff {a x τc : ℝ} (ha : 0 < a) : τc ≤ a * x ↔ τc / a ≤ x := by
  rw [div_le_iff₀ ha, mul_comm]

/-- **(a) As efficiency rises the compute threshold falls**: with `a ≤ a'`, the threshold `τc / a'` is at most
`τc / a`. -/
theorem compute_threshold_anti {a a' τc : ℝ} (ha : 0 < a) (haa : a ≤ a') (hτ : 0 ≤ τc) : τc / a' ≤ τc / a :=
  div_le_div_of_nonneg_left hτ ha haa

/-- **(a) A fixed compute threshold eventually misses dangerous runs.** If the efficiency of algorithms grows without
bound over the generations, a run of any fixed positive compute `x`, below a fixed compute threshold `τ₀`, eventually
reaches the hazard class: the threshold must be stated in capability and its compute proxy revised. -/
theorem fixed_threshold_misses {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {x τ₀ τc : ℝ} (hx : 0 < x)
    (hxτ : x < τ₀) : ∀ᶠ n in atTop, x < τ₀ ∧ τc ≤ a n * x :=
  ((Filter.Tendsto.atTop_mul_const hx ha).eventually_ge_atTop τc).mono fun _ h => ⟨hxτ, h⟩

/-- **(a) Training runs are a bottleneck that leaks strictly less.** A control at the `k` training runs above the
threshold (evasion `eB`) against a control at the `n ≥ k` deployments or users (evasion `eU > eB`), with the same
budget `B` and detection technology `d` (increasing, never negative, positive at the runs' effort `B / k`): the runs let
strictly less misuse slip (`Bottlenecks.leak`). -/
theorem bottleneck_leaks_strictly {d : ℝ → ℝ} (hd : Monotone d) {eB eU B k n : ℝ} (he : eB < eU) (heU : eU ≤ 1)
    (hB : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n) (hdk : 0 < d (B / k)) :
    Bottlenecks.leak d eB B k < Bottlenecks.leak d eU B n := by
  have hdiv : B / n ≤ B / k := div_le_div_of_nonneg_left hB hk hkn
  have h1 := hd hdiv
  unfold Bottlenecks.leak
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eU) (sub_nonneg.2 h1), mul_pos (sub_pos.2 he) hdk]

section RunVeil

variable {W : World} {C : Contract W}

/-- **(a) Control at the training runs is superior to control at the users (every chooser).** Both controls cost each
position `c` (the same budget) and let a misuse (attempted with chance `π > 0`, harm `H > 0`) slip with the chances
`Bottlenecks.leak` gives them; the runs leak strictly less (`bottleneck_leaks_strictly`). Every chooser weakly prefers
the control at the runs and the utilitarian strictly (`Bottlenecks.bottleneck_superior`). -/
theorem run_control_superior (EB EU : Concentration.Exposure C) {lB lU : C.Law} {v H c π eB eU B k n : ℝ}
    {d : ℝ → ℝ} (hB : EB.Gives lB (v - c) (v - c - H)) (hU : EU.Gives lU (v - c) (v - c - H))
    (hpB : EB.p = π * Bottlenecks.leak d eB B k) (hpU : EU.p = π * Bottlenecks.leak d eU B n)
    (hd : Monotone d) (hπ : 0 < π) (he : eB < eU) (heU : eU ≤ 1) (hB0 : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n)
    (hdk : 0 < d (B / k)) (hH : 0 < H) : C.Superior lB lU := by
  have hlt : EB.p < EU.p := by
    rw [hpB, hpU]
    exact mul_lt_mul_of_pos_left (bottleneck_leaks_strictly hd he heU hB0 hk hkn hdk) hπ
  exact Bottlenecks.bottleneck_superior EB EU hB hU hH.le le_rfl hlt.le (Or.inr ⟨hlt, hH⟩)

end RunVeil

/-! ## 2. Evaluations before deployment as verification, with a stated slip chance (006.59(b)) -/

/-- **One evaluation per run, many runs: the slip of a generation is at most the sum of the misses** (Bernoulli's
inequality). If each of `N` runs of a generation is evaluated and a dangerous capability is missed with chance `σ`,
independently, a dangerous capability slips through in that generation with chance `1 - (1 - σ)^N ≤ N σ`. -/
theorem slip_le_runs {σ : ℝ} (h1 : σ ≤ 1) (N : ℕ) : 1 - (1 - σ) ^ N ≤ N * σ := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -σ by linarith) N
  have e : (1 : ℝ) + -σ = 1 - σ := by ring
  rw [e] at this
  linarith

/-- **... and at least the miss of one run.** With at least one run in the generation, the slip is at least `σ`. -/
theorem runs_slip_ge {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {N : ℕ} (hN : 1 ≤ N) : σ ≤ 1 - (1 - σ) ^ N := by
  have : (1 - σ) ^ N ≤ (1 - σ) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hN
  linarith [pow_one (1 - σ)]

section Evaluations

variable {W : World} {C : Contract W} (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

/-- **(b) Evaluations whose miss chance does not fall make the hazard recur.** If in every generation a dangerous
capability slips past evaluation with a fresh chance at least `ε k`, and `ε k ≥ σ > 0` (an evaluation regime whose
miss chance per run does not fall, with at least one frontier run per generation: `runs_slip_ge`), the chance of ever
having had a catastrophe tends to one (premise R of `Lex.LongRun`). -/
theorem fixed_evals_recur {ε : ℕ → ℝ} {σ : ℝ} (hL : FreshLeaks Z ε) (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k) : Recurs Z :=
  LongRun.FreshLeaks.recurs Z hL (not_summable_of_ge hσ h)

/-- **(b) Such a regime is rejected for a hazard of Article M31 with `H > V` (every chooser).** Under F, with a
catastrophe worse than losing the capability (`w < z`), prohibition is superior to deployment under evaluations whose
miss chance does not fall, and the latter is not justified (`LongRun.verification_not_justified`). -/
theorem fixed_evals_rejected {ε : ℕ → ℝ} {σ : ℝ} (hL : FreshLeaks Z ε) (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k)
    (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z) (hwg : w ≤ g)
    (hPf : lP ∈ C.feasible) : C.Superior lP lV ∧ ¬ C.Justified lV :=
  ⟨LongRun.prohibition_superior Z (fixed_evals_recur Z hL hσ h) hF hV hP hwz hwg,
    LongRun.verification_not_justified Z (fixed_evals_recur Z hL hσ h) hF hV hP hwz hwg hPf⟩

/-- **(b) Evaluations that improve geometrically are justified when the stated total slip is small enough.** If `N`
runs a generation are evaluated, each missed with chance at most `σ₀ r^k` in generation `k` (`0 ≤ r < 1`), so that a
slip in generation `k` has chance at most `N σ₀ r^k` (the union bound: `slip_le_runs`), and the stated total
`E = N σ₀ / (1 - r)` satisfies `E (g - w) < g - z` (in the article's terms `(1 - E) c + E H < V`), then deployment under the
evaluations is justified where only it and prohibition are on offer (`LongRun.justified_of_summable`). -/
theorem improving_evals_justified {N σ₀ r : ℝ} (hL : LeakBound Z fun k => N * σ₀ * r ^ k) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g)
    (hm : N * σ₀ / (1 - r) * (g - w) < g - z) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) : C.Justified lV := by
  obtain ⟨hs, ht⟩ := LongRun.geometric_leaks (e := N * σ₀) hr0 hr1
  exact LongRun.justified_of_summable Z hL hs hV hP hwg (by rw [ht]; exact hm) hVf only

/-- **(b) ... and the cascade then keeps deployment under evaluations, not prohibition.** With the same stated total
`E = N σ₀ / (1 - r)` and `E (g - w) < g - z`, if prohibition curtails a liberty whose lift is deployment under the
evaluations, prohibition is not in the cascade's admissible set whenever some law left by step 1 passes the freedom
step (`LongRun.prohibition_out_of_cascade`). -/
theorem improving_evals_cascade (I : Institutions C) (t : ℝ) {N σ₀ r : ℝ}
    (hL : LeakBound Z fun k => N * σ₀ * r ^ k) (hr0 : 0 ≤ r) (hr1 : r < 1) (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwg : w ≤ g) (hm : N * σ₀ / (1 - r) * (g - w) < g - z) {b : W.Being} {x : W.Liberty}
    (hfree : ¬ C.free lP b x) (hlift : I.lift lP b x = lV) (hVf : lV ∈ C.feasible)
    (hpass : ∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') :
    lP ∉ Contract.Cascade C I t := by
  obtain ⟨hs, ht⟩ := LongRun.geometric_leaks (e := N * σ₀) hr0 hr1
  refine LongRun.prohibition_out_of_cascade Z I t hV hP hwg (fun n => LongRun.LeakBound.le_tsum Z hL hs n) ?_
    hfree hlift hVf hpass
  rw [ht]; exact hm

/-- **(b) The stated slip chance decides (Article M34(4)–(6)), exactly, for independent slips.** Let a regime
state its slip chance `ε k < 1` per generation, slips being independent across generations. Under F, with a
catastrophe worse than losing the capability (`w < z`, harm not negative) and only deployment under the regime and
prohibition on offer:
1. if the stated chances are not summable, prohibition is superior and the regime is not justified;
2. if they are summable with `(∑ ε) (g - w) < g - z`, the regime is justified.
So the statement of `ε` per generation is what lets the controlling office, and a court, check Article M34(4). -/
theorem stated_regime {ε : ℕ → ℝ} (hI : IndependentLeaks Z ε) (hF : Continues C) (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwz : w < z) (hwg : w ≤ g) (hPf : lP ∈ C.feasible) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) :
    (¬ Summable ε → C.Superior lP lV ∧ ¬ C.Justified lV) ∧
      (Summable ε → (∑' k, ε k) * (g - w) < g - z → C.Justified lV) := by
  refine ⟨fun hns => ?_, fun hs hm => ?_⟩
  · have hR : Recurs Z := LongRun.FreshLeaks.recurs Z (LongRun.IndependentLeaks.fresh Z hI) hns
    exact ⟨LongRun.prohibition_superior Z hR hF hV hP hwz hwg,
      LongRun.verification_not_justified Z hR hF hV hP hwz hwg hPf⟩
  · exact LongRun.justified_of_summable Z (LongRun.IndependentLeaks.leakBound Z hI) hs hV hP hwg hm hVf only

end Evaluations

/-! ## 3. Independent verifiers (006.59(c); Article M33) -/

section Verifiers

variable {W : World} {C : Contract W}

/-- **Premise: the evaluator is bad together with the developer** (common control: the evaluator is the developer, a
copy of its lineage, its subsidiary, or paid on terms the developer sets; `Corporations.LineageControl` gives it for
copies). In every state the evaluator `e` is bad exactly when the developer `d` is. -/
def BadTogether (C : Contract W) (d e : W.Being) : Prop := ∀ s, C.bad s d ↔ C.bad s e

/-- **(c) Self-evaluation is waste (every chooser).** With the developer's own check (`E₁`: a misuse slips when it is
attempted, `att`, and the developer is bad), adding an evaluation by a holder bad together with the developer (`E₂`:
it slips when it is attempted and both are bad) at a cost `c > 0` lets slip exactly what slipped before: the law
without it is superior (`Bottlenecks.same_holder_superior`). -/
theorem self_evaluation_waste (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ} {d e : W.Being}
    {att : C.State → Prop} (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H))
    (hE₁ : ∀ s b, E₁.exposed s b ↔ att s ∧ C.bad s d) (hE₂ : ∀ s b, E₂.exposed s b ↔ att s ∧ C.bad s d ∧ C.bad s e)
    (hT : BadTogether C d e) (hc : 0 < c) (hp1 : E₁.p < 1) : C.Superior l₁ l₂ := by
  have hp : E₂.p = E₁.p := exposure_p_eq E₁ E₂ fun s b => by
    rw [hE₂, hE₁]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hT s).1 h.2⟩⟩
  exact Bottlenecks.same_holder_superior E₁ E₂ h₁ h₂ hp hc hp1

/-- **(c) An independent evaluator is superior where it is worth its cost (every chooser).** With the developer bad
with chance `p` and an independently chosen evaluator, a misuse (attempted with chance `π`) slips with chance `π p²`
instead of `π p`; if `(1 - π p²) c < π p (1 - p) H` the law with the independent evaluator is superior
(`Bottlenecks.verifier_superior`, progressive cost). -/
theorem independent_evaluator_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  Bottlenecks.verifier_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

/-- **(c) Independence squares the slip.** A slip through two independent verifiers, each bad with chance `p`, has
chance `p²`, never more than through one: `p² ≤ p` for `0 ≤ p ≤ 1`, strictly for `0 < p < 1`. -/
theorem indep_slip_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : p ^ 2 < p := by nlinarith

end Verifiers

/-! ## 4. Release of model weights: an irreversible leak under Article M31 (006.59(d)) -/

section Release

variable {W : World} {C : Contract W}

/-- **(d) Controlled access is superior to release (every chooser weakly, the utilitarian strictly).** Let the
release `lR` make the hazard recur (premise O) and controlled access to the weights `lC` (the capability used through
verified access, at a cost, `gC > w`) keep the chance of ever having had a catastrophe at most `Q < 1`. In a
continuing future, controlled access is superior, however much the release gives before the catastrophe. -/
theorem controlled_access_superior {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) : C.Superior lC lR :=
  ⟨dying_prefers_recurring_uniform hO.recurs hF hVR hVC hwR hwC hQ hQ1, id, chooser_id,
    dying_util_better hO.recurs hF hVR hVC hwR hwC hQ hQ1⟩

/-- **(d) Release is then not justified** wherever controlled access is feasible. -/
theorem release_not_justified {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hCf : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  fun hJ => hJ.2 lC hCf (controlled_access_superior hO hF hVR hVC hwR hwC hQ hQ1)

/-- **(d) Against not using the capability at all, release of a capability in the hazard class loses too (every
chooser).** Under premise O and F, if a catastrophe is worse than losing the capability (`w < z`), the law that keeps
the capability unused (`z` for every position) is superior to the release (`LongRun.prohibition_superior`). -/
theorem release_vs_prohibition {Z : Hazard C} {lR lP : C.Law} {gR w z ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hP : Sure C lP z) (hwz : w < z)
    (hwR : w ≤ gR) : C.Superior lP lR :=
  LongRun.prohibition_superior Z hO.recurs hF hVR hP hwz hwR

/-- **(d) Below the hazard class release is free (every chooser).** Where liability deters every misuse of the
released weights (Article M29: an ordinary capability), every position keeps `v` under release, and controlled access
gives no position more and costs some position something: release is superior
(`Bottlenecks.ordinary_liability_superior`). -/
theorem release_free_ordinary {lR lC : C.Law} {v : ℝ} (hR : ∀ s b, C.welfare lR s b = v)
    (hC : ∀ s b, C.welfare lC s b ≤ v) (hc : ∃ s b, C.welfare lC s b < v) : C.Superior lR lC :=
  Bottlenecks.ordinary_liability_superior hR hC hc

/-- **(d) A release is tested against waiting** (`Lex.CostBenefit`'s quasi-option value; every chooser). Releasing
now is irreversible (prospect `D`). Withholding now gives `p₁`, and then either a release later (`d₂`) or, after
learning from evaluations, the better of a later release and keeping the weights closed (`max d₂ (v s)`). Whenever
withholding and releasing later is at least as good as releasing now, keeping the option to decide later is too
(`Lex.henry_bias`): a static test can only err toward the irreversible release. -/
theorem release_option {σ : Type*} {S : Finset σ} {π : σ → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v D : σ → ℝ)
    (h : Contract.lot S π φ D ≤ Contract.lot S π φ fun _ => p₁ + d₂) :
    Contract.lot S π φ D ≤ Contract.lot S π φ fun s => p₁ + max d₂ (v s) :=
  Lex.henry_bias hφ hπ p₁ d₂ v D (Or.inr h)

end Release

/-! ## 5. Information hazards: a court-decided exception to Article V12 and Const. Art. 45 (006.60) -/

section InfoHazards

variable {W : World} {C : Contract W}

/-- **(a) The exception, exactly (every chooser).** Publication (`lPub`, Article V12 and Const. Art. 45 as they stand)
gives every position `v`, or `v - H` when a bad actor's misuse of the information strikes it (chance `p`, premise X);
a bad actor whose gain `m` liability can take away (`m ≤ θ A`) is deterred. Restriction to a controlled channel that
stops every misuse costs `c > 0` (the honest users get the benefit through the channel). Every chooser weakly prefers
the restriction **iff** liability cannot deter (`θ A < m`: Article M30's condition) **and** the channel costs no more
than the expected harm (`c ≤ p H`) (`Bottlenecks.boundary`). Outside this, V12 and Art. 45 stand. -/
theorem infohazard_boundary (E : Concentration.Exposure C) {lPub lCh : C.Law} {v H c θ A m : ℝ}
    (hPub : E.Gives lPub v (if m ≤ θ * A then v else v - H)) (hCh : ∀ s b, C.welfare lCh s b = v - c)
    (hc : 0 < c) : C.Prefers lCh lPub ↔ (θ * A < m ∧ c ≤ E.p * H) :=
  Bottlenecks.boundary E hPub hCh hc

/-- **(a) A leaky channel is superior to publication (every chooser, progressive cost).** Under publication an
undeterred misuse strikes with chance `p`; through a channel that lets a misuse slip with the smaller chance `p'` at a
cost `c` (`0 ≤ c ≤ H`) to the positions it protects, with `(1 - p') c < (p - p') H`, the channel is superior
(`Bottlenecks.leaky_control_superior`). -/
theorem channel_superior (E E' : Concentration.Exposure C) {lPub lCh : C.Law} {v H c : ℝ}
    (hPub : E.Gives lPub v (v - H)) (hCh : E'.Gives lCh (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) : C.Superior lCh lPub :=
  Bottlenecks.leaky_control_superior E E' hPub hCh hc0 hcH hm

/-- **(a) ... so publication is then not justified**, wherever the channel is feasible. -/
theorem publication_not_justified (E E' : Concentration.Exposure C) {lPub lCh : C.Law} {v H c : ℝ}
    (hPub : E.Gives lPub v (v - H)) (hCh : E'.Gives lCh (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) (hf : lCh ∈ C.feasible) : ¬ C.Justified lPub :=
  fun hJ => hJ.2 lCh hf (channel_superior E E' hPub hCh hc0 hcH hm)

/-- **(a) A channel beats suppression where its worst case is no worse (every chooser).** Suppression denies every
honest user the information's value `V` (`v - V`); a channel that lets a misuse slip with chance `p`, harm `H ≤ V`,
cost `c ≤ V`, with expected loss `(1 - p) c + p H < V`, is superior (`Bottlenecks.verification_every_chooser`). Where a
slip is worse than losing the information (`H > V`), the cascade keeps the channel whenever its expected loss is below
`V` (`Bottlenecks.prohibition_out_of_cascade`). -/
theorem channel_beats_suppression (E : Concentration.Exposure C) {lSup lCh : C.Law} {v V H c : ℝ}
    (hSup : ∀ s b, C.welfare lSup s b = v - V) (hCh : E.Gives lCh (v - c) (v - H)) (hHV : H ≤ V) (hcV : c ≤ V)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Superior lCh lSup :=
  Bottlenecks.verification_every_chooser E hSup hCh hHV hcV hu

/-- **(b) A court deciding on a class defined in advance beats an office's discretion (every chooser).** Under `lOff`
an office `k` decides case by case which information to restrict; `lCls` restricts only the class a court defined in
advance. If, whenever the office is bad (G2: with the same chance as any actor), it also restricts information that
hurts it (`Speech.InterestedCensor`: a target `t` strictly worse off), and these extra restrictions protect no one
directly (`Speech.DirectHarmOnly` with no directly harmed being), the court's class rule is superior
(`Speech.censorship_superior`). -/
theorem class_rule_superior {lOff lCls : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C lOff lCls k t)
    (hD : Speech.DirectHarmOnly C lOff lCls t ∅) : C.Superior lCls lOff :=
  Speech.censorship_superior hc hD

/-- **(b) ... and the office's discretion is not justified** wherever the class rule is feasible. -/
theorem discretion_not_justified {lOff lCls : C.Law} {k t : W.Being} (hf : lCls ∈ C.feasible)
    (hc : Speech.InterestedCensor C lOff lCls k t) (hD : Speech.DirectHarmOnly C lOff lCls t ∅) :
    ¬ C.Justified lOff :=
  Speech.not_justified_censorship hf hc hD

/-- **(b) A restriction the veil keeps protects someone directly** (`Speech.speech_boundary`): wherever a justified law
restricts information through an office and the free law is feasible, some being of the class `D` the information
harms directly can expect strictly less under the free law, by some chooser's lights. This is Const. Art. 45(3)'s test,
met by an information hazard because its misuse harms the exposed positions directly. -/
theorem restriction_protects {l l' : C.Law} {k t : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t D) :
    ∃ c ∈ D, c ≠ t ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  Speech.speech_boundary h hf hc hD

/-- **(c) The restriction binds every holder alike (G).** A restriction fixed in advance that reaches every bad holder
in every state reaches every holder (`Bottlenecks.general_of_reaches_bad`), and an exemption (for an office's own
laboratories, say) leaks with the same positive chance whoever is exempt (`Bottlenecks.exemption_leaks`). -/
theorem restriction_general {ctrl : W.Being → Prop} (h : ∀ s b, C.bad s b → ctrl b) {x y : W.Being}
    (hx : W.actor x) (hy : W.actor y) :
    ctrl x ∧ 0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y :=
  ⟨Bottlenecks.general_of_reaches_bad h hx, Bottlenecks.exemption_leaks hx hy⟩

end InfoHazards

/-! ## 6. Biosecurity and nuclear materials: worked instances (006.61)

The numbers are illustrative parameters, not estimates: the legislature and the controlling office set them (Article
M30's range, M34(6)). -/

/-- **Synthesis screening as a bottleneck.** With detection `d (y) = min y 1` (screening effort `y` per point buys
detection up to certainty), a budget of 100, ten synthesis providers through which nearly every order passes
(evasion `1/100`) against a thousand laboratories (evasion `1/2`): the providers let `1/100` of attempted misuse slip,
the laboratories `19/20`. -/
theorem screening_instance :
    Bottlenecks.leak (fun y => min y 1) (1 / 100) 100 10 = 1 / 100 ∧
      Bottlenecks.leak (fun y => min y 1) (1 / 2) 100 1000 = 19 / 20 := by
  constructor <;> norm_num [Bottlenecks.leak]

/-- **A way around the bottleneck erodes it.** The slip at a control point rises with the chance of evading it (for
detection between 0 and 1): benchtop synthesizers that bypass the providers raise `e`, and control must move to the new
bottleneck (the devices) for Article M32(1) to keep holding. -/
theorem leak_mono_evasion {d : ℝ → ℝ} {e e' B m : ℝ} (hd0 : 0 ≤ d (B / m)) (he : e ≤ e') :
    Bottlenecks.leak d e B m ≤ Bottlenecks.leak d e' B m := by
  unfold Bottlenecks.leak
  nlinarith [mul_nonneg (sub_nonneg.2 he) hd0]

/-- **Materials accounting with a fixed detection chance is a regime whose slip does not die out.** A diversion missed
with chance `1/10` in every generation: the slips are not summable (`LongRun.constant_leaks`), so for a catastrophe
worse than the loss of the capability Article M34(4)(a) rejects the regime alone. -/
theorem accounting_fixed : ¬ Summable (fun _ : ℕ => (1 / 10 : ℝ)) :=
  LongRun.constant_leaks (by norm_num)

/-- **Materials accounting that improves.** A miss chance of `1/10` halving every generation sums to `1/5`; with a
catastrophe costing `H = 3`, a capability worth `V = 1` and verification costing `c = 1/10`, the stated total meets
Article M34(4)(b): `(1/5)(H - c) < V - c`. -/
theorem accounting_improving :
    Summable (fun n : ℕ => (1 / 10 : ℝ) * (1 / 2) ^ n) ∧ ∑' n : ℕ, (1 / 10 : ℝ) * (1 / 2) ^ n = 1 / 5 ∧
      (1 / 5 : ℝ) * (3 - 1 / 10) < 1 - 1 / 10 := by
  obtain ⟨hs, ht⟩ := LongRun.geometric_leaks (e := (1 / 10 : ℝ)) (r := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨hs, by rw [ht]; norm_num, by norm_num⟩

/-- **Challenge inspections that tighten.** If a cheating state escapes inspection in generation `n` with chance
`(1 - i₀) rⁿ` (`0 ≤ r < 1`), the slips sum to `(1 - i₀) / (1 - r)`: a regime of this form can meet Article M34(4)(b),
one with a fixed escape chance cannot. -/
theorem inspections_tighten {i₀ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (1 - i₀) * r ^ n) ∧ ∑' n : ℕ, (1 - i₀) * r ^ n = (1 - i₀) / (1 - r) :=
  LongRun.geometric_leaks hr0 hr1

/-! ## 7. Export controls: a bottleneck control only if it binds the polity's own holders alike (008.21) -/

section Export

variable {W : World} {C : Contract W}

open Classical in
/-- **(a) Place is no ground (every chooser; G2).** Let `lx` exempt the home holder `x` and control the foreign holder
`y`, and `ly` the reverse. Whatever their places, every chooser values the two laws alike over every horizon
(`Bottlenecks.kind_rules_alike`, read for place): behind one veil over birthplace (Article I1) an export control that
spares the polity's own holders is worth exactly what its mirror is worth. -/
theorem export_mirror {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lx = C.value T φ ly :=
  Bottlenecks.kind_rules_alike hx hy hlx hly T φ

open Classical in
/-- **(b) Binding the own holders too is superior (every chooser).** Where the control is worth it (`c` times the
states' weight below `x`'s chance of being bad times `H`), the control that binds every holder of the capability, at
home and abroad, is superior to the export control that exempts the home holder `x`
(`Bottlenecks.capability_rule_superior`). -/
theorem export_capability_superior {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H) :
    C.Superior lCap lK :=
  Bottlenecks.capability_rule_superior hx hK hCap hc

open Classical in
/-- **(b) ... so an export control that spares the home holders is not justified** wherever the control of every
holder is feasible and worth it. -/
theorem export_rule_not_justified {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H)
    (hf : lCap ∈ C.feasible) : ¬ C.Justified lK :=
  fun hJ => hJ.2 lCap hf (export_capability_superior hx hK hCap hc)

open Classical in
/-- **(c) For the utilitarian the export control is never better than both binding everyone and binding no one**
(`Bottlenecks.kind_rule_util`, under any correlation between the holders): `2 v(lK) ≤ v(lCap) + v(lNone)` at every
horizon. -/
theorem export_rule_util {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lK lCap lNone : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 ≤ H) (T : ℕ) : 2 * C.value T id lK ≤ C.value T id lCap + C.value T id lNone :=
  Bottlenecks.kind_rule_util hx hy hK hCap hNone hH T

/-- **(d) Where liability deters, an export control protects no one: a trade restriction the veil rejects (every
chooser).** If without the control every position keeps `v` (liability deters misuse abroad as at home) and the
control gives no position more and some less, the control is not justified wherever free trade is feasible
(`Bottlenecks.ordinary_control_rejected`; Article I3). -/
theorem export_ordinary_rejected {lFree lX : C.Law} {v : ℝ} (hFree : ∀ s b, C.welfare lFree s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) (hf : lFree ∈ C.feasible) :
    ¬ C.Justified lX :=
  Bottlenecks.ordinary_control_rejected hFree hX hc hf

end Export

/-! ## 8. Racing (Armstrong, Bostrom and Shulman 2016) and a frontier AI treaty (008.57)

A two-level form of the race: each of `n` teams develops safely or races (cuts safety to be first). A racing team beats
every safe team, ties are broken at random, and the winner takes the prize `P`. A racing winner causes a disaster with
chance `δ`, a loss `L` to each team (`δL` its expected loss); a safe winner causes none. -/

section Race

/-- **The payoff of developing safely** while `k` other teams race, among `n` teams: if some other team races, a racer
wins and the safe team gets nothing but its share of the disaster risk, `-δL`; if none races, it wins with chance
`1/n` and no disaster follows. -/
noncomputable def paySafe (n k : ℕ) (P δL : ℝ) : ℝ := if k = 0 then P / n else -δL

/-- **The payoff of racing** while `k` other teams race: it wins with chance `1/(k+1)`, and the winner, a racer,
causes a disaster with chance `δ`. -/
noncomputable def payFast (k : ℕ) (P δL : ℝ) : ℝ := P / ((k : ℝ) + 1) - δL

/-- **(a) Once anyone races, racing pays (I).** With a positive prize, if at least one other team races, racing is
strictly better for a team than developing safely. -/
theorem race_dominant (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {P δL : ℝ} (hP : 0 < P) : paySafe n k P δL < payFast k P δL := by
  unfold paySafe payFast
  rw [ite_eq_right (by omega)]
  have : 0 < P / ((k : ℝ) + 1) := by positivity
  linarith

/-- **(a) Racing alone pays exactly when the disaster risk is below the prize's concentration premium**: if no other
team races, racing is strictly better iff `δL < P (1 - 1/n)`. -/
theorem race_alone_iff {n : ℕ} {P δL : ℝ} :
    paySafe n 0 P δL < payFast 0 P δL ↔ δL < P * (1 - 1 / n) := by
  unfold paySafe payFast
  rw [ite_eq_left rfl]
  simp only [Nat.cast_zero, zero_add, div_one]
  rw [mul_sub, mul_one, mul_one_div]
  constructor <;> intro h <;> linarith

/-- **A symmetric equilibrium with `m` racing teams** of `n`: no racing team gains by developing safely (the others:
`m - 1` racing), and no safe team gains by racing (the others: `m` racing). -/
def IsEq (n m : ℕ) (P δL : ℝ) : Prop :=
  (1 ≤ m → paySafe n (m - 1) P δL ≤ payFast (m - 1) P δL) ∧ (m < n → payFast m P δL ≤ paySafe n m P δL)

/-- **(a) Everyone racing is always an equilibrium** (two or more teams, a positive prize). -/
theorem race_eq {n : ℕ} (hn : 2 ≤ n) {P δL : ℝ} (hP : 0 < P) : IsEq n n P δL :=
  ⟨fun _ => (race_dominant n (by omega) hP).le, fun h => absurd h (lt_irrefl n)⟩

/-- **(a) The only equilibria are all safe or all racing.** -/
theorem eq_extreme {n m : ℕ} (hm : m ≤ n) {P δL : ℝ} (hP : 0 < P) (h : IsEq n m P δL) : m = 0 ∨ m = n := by
  by_contra hc
  push Not at hc
  have h1 : 1 ≤ m := by omega
  have h2 : m < n := lt_of_le_of_ne hm hc.2
  exact absurd (h.2 h2) (not_le.2 (race_dominant n h1 hP))

/-- **(a) Everyone safe is an equilibrium exactly when the disaster risk is at least the concentration premium**,
`P (1 - 1/n) ≤ δL`. -/
theorem safe_eq_iff {n : ℕ} (hn : 0 < n) {P δL : ℝ} : IsEq n 0 P δL ↔ P * (1 - 1 / n) ≤ δL := by
  constructor
  · rintro ⟨-, h⟩
    exact not_lt.1 fun hlt => absurd (h hn) (not_le.2 (race_alone_iff.2 hlt))
  · intro h
    exact ⟨fun h1 => absurd h1 (by omega),
      fun _ => not_lt.1 fun hlt => absurd (race_alone_iff.1 hlt) (not_lt.2 h)⟩

/-- **(a) The race is the only equilibrium when the disaster risk is below the premium.** With two or more teams, a
positive prize and `δL < P (1 - 1/n)`, every equilibrium has every team racing, and its disaster chance `δ` exceeds the
cooperative outcome's, zero. -/
theorem race_unique {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) {P δL : ℝ} (hP : 0 < P) (hδ : δL < P * (1 - 1 / n))
    (h : IsEq n m P δL) : m = n := by
  rcases eq_extreme hm hP h with rfl | rfl
  · exact absurd ((safe_eq_iff (by omega)).1 h) (not_le.2 hδ)
  · rfl

/-- **(a) More competitors, more racing (Armstrong, Bostrom and Shulman).** If racing alone pays with `n` teams, it pays
with every `n' ≥ n`: the premium `P (1 - 1/n)` rises with the number of teams. -/
theorem more_teams_race {n n' : ℕ} (hn : 0 < n) (hnn : n ≤ n') {P δL : ℝ} (hP : 0 ≤ P)
    (h : δL < P * (1 - 1 / n)) : δL < P * (1 - 1 / n') := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 : ℝ) / n' ≤ 1 / n := one_div_le_one_div_of_le hn0 (by exact_mod_cast hnn)
  nlinarith

/-- **(a) With enough competitors the race is the only equilibrium**: whenever the expected disaster loss is below the
prize, `0 ≤ δL < P`, every number of teams above `P / (P - δL)` makes racing pay even alone. -/
theorem race_with_many {n : ℕ} {P δL : ℝ} (hδ : 0 ≤ δL) (hδP : δL < P) (hn : P / (P - δL) < n) :
    δL < P * (1 - 1 / n) := by
  have hPd : 0 < P - δL := by linarith
  have hn0 : (0 : ℝ) < n := (div_pos (by linarith) hPd).trans hn
  rw [div_lt_iff₀ hPd] at hn
  have h1 : P / n < P - δL := by
    rw [div_lt_iff₀ hn0]
    linarith
  have e : P * (1 - 1 / n) = P - P / n := by ring
  rw [e]
  linarith

/-- **What racing gains a team under a treaty** (reduced form). Under a treaty that caps computation per holder and
verifies training runs, a racing team escapes verification with chance `s` (otherwise it is stopped and sanctioned
`K`); under the sharing of gains per being (Article I1) it keeps only the share `ρ` of what racing would gain it over
developing safely. -/
noncomputable def treatyGain (n k : ℕ) (P δL s ρ K : ℝ) : ℝ :=
  s * ρ * (payFast k P δL - paySafe n k P δL) - (1 - s) * K

/-- What racing would gain a team over developing safely is at most the prize. -/
theorem raceGain_le {n k : ℕ} {P δL : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δL) :
    payFast k P δL - paySafe n k P δL ≤ P := by
  unfold payFast paySafe
  have hk : P / ((k : ℝ) + 1) ≤ P := div_le_self hP (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  split_ifs with h
  · have : 0 ≤ P / (n : ℝ) := div_nonneg hP (Nat.cast_nonneg n)
    linarith
  · linarith

/-- **(b) The treaty deters racing (I).** If the expected private gain from racing undetected is below the expected
sanction, `s ρ P < (1 - s) K`, racing loses a team something whatever the others do: developing safely is every
team's strict best reply, and the only equilibrium is the cooperative one. -/
theorem treaty_deters {n k : ℕ} {P δL s ρ K : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δL) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (h : s * ρ * P < (1 - s) * K) : treatyGain n k P δL s ρ K < 0 := by
  unfold treatyGain
  have := mul_le_mul_of_nonneg_left (raceGain_le (n := n) (k := k) hP hδ) (mul_nonneg hs hρ)
  linarith

/-- **(b) With the gains shared in full per being, any verification and any sanction deter** (`ρ = 0`, `s < 1`,
`K > 0`). -/
theorem treaty_full_sharing {n k : ℕ} {P δL s K : ℝ} (hs : s < 1) (hK : 0 < K) :
    treatyGain n k P δL s 0 K < 0 := by
  unfold treatyGain
  nlinarith [mul_pos (sub_pos.2 hs) hK]

/-- **(b) Verification is needed.** Without it (`s = 1`) and with any private share `ρ > 0`, racing still pays wherever
it paid without the treaty: a cap without verification does not deter. -/
theorem treaty_needs_verification {n k : ℕ} {P δL ρ K : ℝ} (hρ : 0 < ρ)
    (hgain : paySafe n k P δL < payFast k P δL) : 0 < treatyGain n k P δL 1 ρ K := by
  unfold treatyGain
  nlinarith [mul_pos hρ (sub_pos.2 hgain)]

/-- **(b) Sharing, or a sanction, is needed.** Racing gains a team under the treaty exactly when the expected private
gain from racing undetected exceeds the expected sanction: with no sharing (`ρ = 1`) and no sanction (`K = 0`), any
chance of escaping verification (`s > 0`) leaves racing profitable wherever it was. -/
theorem treaty_gain_pos_iff {n k : ℕ} {P δL s ρ K : ℝ} :
    0 < treatyGain n k P δL s ρ K ↔ (1 - s) * K < s * ρ * (payFast k P δL - paySafe n k P δL) := by
  unfold treatyGain
  constructor <;> intro h <;> linarith

/-- **(b) Enforcement by collective security** (`International.deterred_iff_threshold`). A party's defection, gaining
it `g`, is deterred by collective enforcement under the force cap, costing it `k` with chance `π`, exactly when
`π ≥ g / (g + k)`. -/
theorem treaty_enforced_iff {π g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π :=
  International.deterred_iff_threshold hgk

/-- **(a) Sharing the prize per being (every chooser; Article I1).** Teams `j ∈ J` race for a prize `P` that goes to the
winner `win s`, and every team bears the loss `loss s`. Sharing the prize equally, `P / |J|` each, is worth at least as
much to every chooser, summed over the teams (`Contract.share_le`): the winner-take-all race is a spread of the shared
outcome. -/
theorem share_prize {σ ι : Type*} [DecidableEq ι] {S : Finset σ} {π : σ → ℝ} {J : Finset ι}
    (hπ : ∀ s ∈ S, 0 ≤ π s) (hJ : J.Nonempty) {φ : ℝ → ℝ} (hφ : Chooser φ) (win : σ → ι)
    (hwin : ∀ s ∈ S, win s ∈ J) (P : ℝ) (loss : σ → ℝ) :
    ∑ j ∈ J, Contract.lot S π φ (fun s => (if win s = j then P else 0) - loss s) ≤
      J.card * Contract.lot S π φ (fun s => P / J.card - loss s) := by
  refine Contract.share_le hπ hφ fun s hs => le_of_eq ?_
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (hwin s hs), Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **(a) The treaty against the shared race (every chooser, progressive cost).** The shared race gives each position
`b`, or `b - D` on the disaster event `dis`; the treaty, verifying training runs, gives `b - c` (the cost of
verification), or `b - D` on the smaller event `dis'` that a misuse slips through (its victims are not charged the cost
as well: Article M35). If the expected cost borne is at most the expected harm prevented,
`(M - P') c ≤ (P_d - P') D` (`M` the total weight, `P_d` and `P'` the weights of the two events), every chooser weakly
prefers the treaty. -/
theorem treaty_vs_shared {σ : Type*} {S : Finset σ} {π : σ → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ) {b D c : ℝ}
    (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D) (dis dis' : σ → Prop) [DecidablePred dis] [DecidablePred dis']
    (hm : (∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) * c ≤
      (∑ s ∈ S with dis s, π s - ∑ s ∈ S with dis' s, π s) * D)
    (hd' : 0 ≤ ∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) :
    Contract.lot S π φ (fun s => if dis s then b - D else b) ≤
      Contract.lot S π φ (fun s => if dis' s then b - D else b - c) := by
  rw [lot_two, lot_two]
  set M := ∑ s ∈ S, π s
  set Pd := ∑ s ∈ S with dis s, π s
  set Pe := ∑ s ∈ S with dis' s, π s
  have hch := Contract.chord_le hφ.2 (show b - D < b by linarith) (show b - D ≤ b - c by linarith)
    (show b - c ≤ b by linarith)
  have hk : 0 ≤ φ b - φ (b - D) := sub_nonneg.2 (hφ.1 (by linarith))
  have e : (φ b - φ (b - D)) / (b - (b - D)) * (b - c - (b - D)) = (φ b - φ (b - D)) * (D - c) / D := by
    rw [show b - (b - D) = D by ring, show b - c - (b - D) = D - c by ring]
    ring
  rw [e] at hch
  have h1 : (M - Pe) * ((φ b - φ (b - D)) * (D - c) / D) ≤ (M - Pe) * (φ (b - c) - φ (b - D)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd'
  have h3 : M - Pd ≤ (M - Pe) * (D - c) / D := by
    rw [le_div_iff₀ hD]
    nlinarith
  have h2 : (M - Pd) * (φ b - φ (b - D)) ≤ (M - Pe) * ((φ b - φ (b - D)) * (D - c) / D) := by
    calc (M - Pd) * (φ b - φ (b - D)) ≤ (M - Pe) * (D - c) / D * (φ b - φ (b - D)) :=
          mul_le_mul_of_nonneg_right h3 hk
      _ = (M - Pe) * ((φ b - φ (b - D)) * (D - c) / D) := by ring
  nlinarith

/-- **(a) The condition is the utilitarian's, exactly.** If the expected cost exceeds the expected harm prevented,
`(P_d - P') D < (M - P') c`, the utilitarian strictly prefers the shared race to the treaty. -/
theorem treaty_condition_needed {σ : Type*} {S : Finset σ} {π : σ → ℝ} {b D c : ℝ}
    (dis dis' : σ → Prop) [DecidablePred dis] [DecidablePred dis']
    (hm : (∑ s ∈ S with dis s, π s - ∑ s ∈ S with dis' s, π s) * D <
      (∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) * c) :
    Contract.lot S π id (fun s => if dis' s then b - D else b - c) <
      Contract.lot S π id (fun s => if dis s then b - D else b) := by
  rw [lot_two, lot_two]
  simp only [id]
  nlinarith

/-- **(a) The treaty that caps, verifies and shares per being is preferred to the race by every chooser.** Teams
`j ∈ J` (`|J|` beings of equal standing) race for the prize `P`; the race's disaster event is `dis`. The treaty shares
the prize per being and verifies runs, so a disaster follows only on the smaller event `dis'` that a misuse slips
through, at a cost `c` borne by those it protects. If `(M - P') c ≤ (P_d - P') D`, then, summed over the beings, every
chooser values the treaty at least as highly as the race: Jensen for the sharing, the chord for the verification. -/
theorem treaty_every_chooser {σ ι : Type*} [DecidableEq ι] {S : Finset σ} {π : σ → ℝ} {J : Finset ι}
    (hπ : ∀ s ∈ S, 0 ≤ π s) (hJ : J.Nonempty) {φ : ℝ → ℝ} (hφ : Chooser φ) (win : σ → ι)
    (hwin : ∀ s ∈ S, win s ∈ J) {P D c : ℝ} (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D)
    (dis dis' : σ → Prop) [DecidablePred dis] [DecidablePred dis']
    (hm : (∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) * c ≤
      (∑ s ∈ S with dis s, π s - ∑ s ∈ S with dis' s, π s) * D)
    (hd' : 0 ≤ ∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) :
    ∑ j ∈ J, Contract.lot S π φ (fun s => (if win s = j then P else 0) - if dis s then D else 0) ≤
      J.card * Contract.lot S π φ (fun s => if dis' s then P / J.card - D else P / J.card - c) := by
  refine (share_prize hπ hJ hφ win hwin P fun s => if dis s then D else 0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e : Contract.lot S π φ (fun s => P / J.card - if dis s then D else 0) =
      Contract.lot S π φ (fun s => if dis s then P / J.card - D else P / J.card) := by
    unfold Contract.lot
    exact Finset.sum_congr rfl fun s _ => by dsimp only; split_ifs <;> simp
  rw [e]
  exact treaty_vs_shared hφ hD hc0 hcD dis dis' hm hd'

end Race

/-! ## 9. Arms control and verification (008.45): an unverified regime is rejected by Lex.LongRun -/

section ArmsControl

variable {W : World} {C : Contract W}

/-- **Premise U (an unverified regime).** A regime without verification (the Biological Weapons Convention's, say)
leaves a cheating party a fresh chance at least `ρ > 0` of an undetected misuse in every generation from `n₀` on: it is
premise O (`OpenRelease`) for a capability whose regime detects nothing. -/
abbrev Unverified (Z : Hazard C) (ε : ℕ → ℝ) (ρ : ℝ) (n₀ : ℕ) : Prop := OpenRelease Z ε ρ n₀

/-- **(008.45) An unverified regime for a capability of the hazard class is rejected (every chooser).** Under premise U
and F, with a catastrophe worse than losing the capability (`w < z`):
1. a verified regime whose chance of ever having had a catastrophe stays at most `Q < 1` (`gV > w` before it) is
   superior to the unverified one;
2. prohibiting the capability outright is superior to the unverified one too.
So no justified law keeps an unverified regime where either is feasible: a verified regime (or prohibition) is
required for biological capabilities of the hazard class. -/
theorem unverified_rejected {Z Z' : Hazard C} {lU lV lP : C.Law} {gU gV w z Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hU : Unverified Z ε ρ n₀) (hF : Continues C) (hVU : Leaky Z lU gU w) (hVV : Leaky Z' lV gV w)
    (hP : Sure C lP z) (hwU : w ≤ gU) (hwV : w < gV) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hwz : w < z) :
    C.Superior lV lU ∧ C.Superior lP lU :=
  ⟨controlled_access_superior hU hF hVU hVV hwU hwV hQ hQ1, release_vs_prohibition hU hF hVU hP hwz hwU⟩

/-- **(008.45) ... so the unverified regime is not justified** wherever a verified regime or prohibition is feasible. -/
theorem unverified_not_justified {Z Z' : Hazard C} {lU lV lP : C.Law} {gU gV w z Q ρ : ℝ} {ε : ℕ → ℝ}
    {n₀ : ℕ} (hU : Unverified Z ε ρ n₀) (hF : Continues C) (hVU : Leaky Z lU gU w) (hVV : Leaky Z' lV gV w)
    (hP : Sure C lP z) (hwU : w ≤ gU) (hwV : w < gV) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hwz : w < z)
    (hf : lV ∈ C.feasible ∨ lP ∈ C.feasible) : ¬ C.Justified lU := fun hJ => by
  obtain ⟨h1, h2⟩ := unverified_rejected hU hF hVU hVV hP hwU hwV hQ hQ1 hwz
  rcases hf with hf | hf
  · exact hJ.2 lV hf h1
  · exact hJ.2 lP hf h2

end ArmsControl

/-! ## 10. AI rights are compatible with the controls (002.33(c), 006.59(e), 008.57(d)) -/

section Rights

variable {W : World} {C : Contract W}

/-- **(e) A control of a dangerous capability protects someone, so `Lex.Lineages`' consent results do not strike it.**
Let `l` control a capability of the being `b` (an AI with standing training a successor, say) and `l'` lift the
control. If, whenever `b` is bad (G2: with the same chance as any actor), some other being `t` is strictly worse off
under the lift, the curtailment is not one that protects no one (`Lineages.ProtectsNoOne` fails), so
`Lineages.not_weighedStrict`, `not_exAnteStrict` and `not_mem_cascade` (which strike curtailments of copying,
modification, movement or access to computation that protect no one) do not apply to it. -/
theorem control_not_protectsNoOne {compt : C.State → W.Being → Prop} {l l' : C.Law} {b t : W.Being}
    (hb : W.actor b) (htb : t ≠ b) (hharm : ∀ s, C.bad s b → C.welfare l' s t < C.welfare l s t) :
    ¬ Lineages.ProtectsNoOne C compt l l' b := fun h => by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hb
  exact absurd (h.1 s t htb) (not_le.2 (hharm s hs))

open Classical in
/-- **(e) The control binds an AI developer as it binds a human one (every chooser; G2).** A law that exempts the AI
`x` and controls the human `y`, and its mirror, are worth the same to every chooser over every horizon
(`Bottlenecks.kind_rules_alike`); where control is worth it, controlling both is superior to either
(`Bottlenecks.capability_rule_superior`, `export_capability_superior`). The controls attach to the capability, so an
AI's rights and the controls never conflict: the AI is controlled exactly as any holder is. -/
theorem ai_control_alike {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx :=
  ⟨Bottlenecks.kind_rules_not_superior hx hy hlx hly, Bottlenecks.kind_rules_not_superior hy hx hly hlx⟩

/-- **(002.33(a)) Controlling the capability beats suspending the being (every chooser).** If controlling the training
run (`lCt`) protects every other being as well as suspending the AI that runs it (`lS`) does, and leaves the AI no
worse off in any state and better off in some, the control is superior: suspension is not the least restrictive means,
and remains lawful only as a sanction or a measure of guardianship (Const. Art. 14(4)). -/
theorem control_beats_suspension {lS lCt : C.Law} {b : W.Being}
    (hothers : ∀ s c, c ≠ b → C.welfare lS s c ≤ C.welfare lCt s c) (hb : ∀ s, C.welfare lS s b ≤ C.welfare lCt s b)
    (hlt : ∃ s, C.welfare lS s b < C.welfare lCt s b) : C.Superior lCt lS := by
  refine Contract.superior_of_paretoBetter ⟨fun s c => ?_, ?_⟩
  · by_cases hc : c = b
    · subst hc; exact hb s
    · exact hothers s c hc
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, b, hs⟩

end Rights

/-! ## 11. Operating a controlled capability without the control (005.40, with Lex.SpecialPart) -/

/-- **(005.40) The offence of evading control: act-based, non-monetary where the harm exceeds any wealth, graded by the
slip chance created** (`SpecialPart.capability_damages_fail`, `SpecialPart.after_catastrophe`,
`SpecialPart.slip_grading`). A misuser whose gain `m` exceeds what liability can recover, `θ A`, is not deterred by
any damages `D`; after a catastrophe nothing is recovered; and between two evasions raising the chance of a
catastrophic misuse by `s < s'` (harm `H > 0`), a schedule of sanctions `L` keeps marginal deterrence exactly when it
sanctions the larger slip more. -/
theorem evasion_offence {θ A m s s' H : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (hm0 : 0 < m) (hH : 0 < H) (hs : s < s')
    (L : Bool → ℝ) :
    (∀ D, Bottlenecks.recover θ D A < m) ∧ (∀ D A', Bottlenecks.recover 0 D A' < m) ∧
      (Proportionality.MarginalDeterrence (fun big => if big then s' * H else s * H) L ↔ L false < L true) :=
  ⟨fun D => SpecialPart.capability_damages_fail hθ hm D, fun D A' => SpecialPart.after_catastrophe hm0 D A',
    SpecialPart.slip_grading hH hs L⟩

/-! ## 12. Models: every axiom of `Lex.Axioms` holds, bad actors are a minority (G3), and the beings include AIs and
merged beings -/

namespace Models

/-- The kinds of the three persons of each model generation: an individual, an AI and a merged being. -/
abbrev kd3 : Fin 3 → Kind := ![Kind.human, Kind.ai, Kind.merged]

/-- None of them is an animal. -/
theorem kd3_na : ∀ b, kd3 b ≠ .animal := by decide

/-- **Premise K is consistent**: three runs of compute `0, 1, 2`, harm twice the compute, control costing 1. -/
theorem netRises_consistent : NetRises (fun u : Fin 3 => (u : ℝ)) (fun _ => 1) (fun u => 2 * (u : ℝ)) (1 / 2) :=
  netRises_of_flat (Hc := fun y => 2 * y) (fun _ _ h => by linarith) (by norm_num) 1

/-! ### The race and the treaty (008.57), in a world of an individual, an AI and a merged being -/

/-- **The race model's welfare.** States `(j, (win, z))`: person `j` is the bad actor (G3, one in three), `win` the
winning team, a disaster under the race when `z = 0`. Each person is a team. Under the race (`false`, every team
racing, the race game's only equilibrium here: `race_model_game`) the winner gets the prize 3 and every person loses 1
in a disaster. Under the treaty (`true`) the prize is shared, `1` each, verification costs `1/4`, and a disaster
follows only when a misuse slips through (`z = 0` and `win = 0`, one state in six), its victims not charged the cost. -/
noncomputable def wRace (l : Bool) (s : Fin 3 × (Fin 3 × Fin 2)) (i : Fin 3) : ℝ :=
  if l then (if s.2.2 = 0 ∧ s.2.1 = 0 then 1 - 1 else 1 - 1 / 4)
  else (if s.2.1 = i then 3 else 0) - (if s.2.2 = 0 then 1 else 0)

/-- The race model's contract (`Worlds.mk3`: every axiom of `Lex.Axioms` holds). -/
noncomputable abbrev CR :=
  Worlds.mk3 (kd := kd3) (hna := kd3_na) (Fin 3 × Fin 2) Bool Unit wRace (fun _ _ _ => ()) (fun _ _ => True)

/-- **The race model's numbers are the race game's**: three teams, prize 3, disaster chance one half and loss 1, so
`δL = 1/2 < P (1 - 1/3) = 2` and every team racing is the only equilibrium (`race_unique`); with the prize shared in
full and verification catching a racer half the time, the treaty deters racing (`treaty_full_sharing`). -/
theorem race_model_game :
    (∀ m, m ≤ 3 → IsEq 3 m 3 (1 / 2) → m = 3) ∧ ∀ k, treatyGain 3 k 3 (1 / 2) (1 / 2) 0 1 < 0 :=
  ⟨fun _ hm h => race_unique (by norm_num) hm (by norm_num) (by norm_num) h,
    fun _ => treaty_full_sharing (by norm_num) (by norm_num)⟩

/-- Every chooser weakly prefers the treaty in the race model, at every horizon (`treaty_every_chooser`). -/
theorem race_model_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) : CR.value T φ false ≤ CR.value T φ true := by
  rw [Worlds.mk3_value, Worlds.mk3_value]
  have c0 : ∑ _s ∈ (univ : Finset (Fin 3 × (Fin 3 × Fin 2))), (1 : ℝ) = 18 := by
    rw [Finset.sum_const, Finset.card_univ]
    norm_num [Fintype.card_prod]
  have c1 : ∑ s ∈ (univ : Finset (Fin 3 × (Fin 3 × Fin 2))) with s.2.2 = 0, (1 : ℝ) = 9 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun s : Fin 3 × (Fin 3 × Fin 2) => s.2.2 = 0).card = 9 := by decide
    rw [this]
    norm_num
  have c2 : ∑ s ∈ (univ : Finset (Fin 3 × (Fin 3 × Fin 2))) with s.2.2 = 0 ∧ s.2.1 = 0, (1 : ℝ) = 3 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun s : Fin 3 × (Fin 3 × Fin 2) => s.2.2 = 0 ∧ s.2.1 = 0).card = 3 := by decide
    rw [this]
    norm_num
  have key := treaty_every_chooser (S := (univ : Finset (Fin 3 × (Fin 3 × Fin 2)))) (π := fun _ => (1 : ℝ))
    (J := (univ : Finset (Fin 3))) (fun _ _ => zero_le_one) univ_nonempty hφ (fun s => s.2.1)
    (fun _ _ => mem_univ _) (P := 3) (D := 1) (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (fun s => s.2.2 = 0) (fun s => s.2.2 = 0 ∧ s.2.1 = 0) (by simp only [c0, c1, c2]; norm_num)
    (by simp only [c0, c2]; norm_num)
  simp only [Contract.lot, one_mul, Finset.card_univ, Fintype.card_fin] at key
  have e1 : ∑ s : Fin 3 × (Fin 3 × Fin 2), (φ (wRace false s 0) + φ (wRace false s 1) + φ (wRace false s 2)) =
      ∑ j : Fin 3, ∑ s : Fin 3 × (Fin 3 × Fin 2),
        φ ((if s.2.1 = j then 3 else 0) - if s.2.2 = 0 then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Fin.sum_univ_three, wRace]
  have hw : ∀ s i, wRace true s i =
      if s.2.2 = 0 ∧ s.2.1 = 0 then 3 / ((3 : ℕ) : ℝ) - 1 else 3 / ((3 : ℕ) : ℝ) - 1 / 4 := by
    intro s i
    unfold wRace
    norm_num
  have e2 : ∑ s : Fin 3 × (Fin 3 × Fin 2), (φ (wRace true s 0) + φ (wRace true s 1) + φ (wRace true s 2)) =
      ((3 : ℕ) : ℝ) * ∑ s : Fin 3 × (Fin 3 × Fin 2),
        φ (if s.2.2 = 0 ∧ s.2.1 = 0 then 3 / ((3 : ℕ) : ℝ) - 1 else 3 / ((3 : ℕ) : ℝ) - 1 / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hw, hw, hw]
    ring
  rw [e1, e2]
  exact key

/-- **The race model (consistency of section 8, with G3 and AIs).** In a world of an individual, an AI and a merged
being, with bad actors a minority, the treaty that caps, verifies and shares per being is superior to the race (every
chooser weakly, the utilitarian strictly), the treaty is justified, and the race is not. -/
theorem race_model : BadMinority CR ∧ CR.Superior true false ∧ CR.Justified true ∧ ¬ CR.Justified false := by
  have hsup : CR.Superior true false := by
    refine ⟨Eventually.of_forall fun T φ hφ => race_model_prefers hφ T, id, chooser_id,
      Eventually.of_forall fun T => ?_⟩
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [wRace, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num
  exact ⟨Worlds.mk3_badMinority _ _ _, hsup,
    (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun h => h.2 true (Set.mem_univ _) hsup⟩

open Classical in
/-- **Premise BadTogether is consistent, and independence matters** (in the race model's world). A developer is bad
together with itself; and of two different persons, with one bad actor in each state, both are never bad at once,
while either is bad in a third of the states: an independent evaluator lets slip strictly less than the developer's own
check. -/
theorem evaluator_model :
    BadTogether CR 0 0 ∧
      ∑ s ∈ CR.states with CR.bad s 0 ∧ CR.bad s 1, CR.prob s = 0 ∧
        0 < ∑ s ∈ CR.states with CR.bad s 0, CR.prob s := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun s hs => ?_
    exfalso
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hs).2
    have : (0 : Fin 3) = 1 := h0.trans h1.symm
    exact absurd this (by decide)
  · exact Contract.pBad_pos (C := CR) (x := (0 : Fin 3)) trivial

/-! ### An information hazard and its controlled channel (006.60) -/

/-- **The information model's welfare.** States `(j, x)`: person `j` is the bad actor (G3), `x` of four values. Under
publication (`false`) a bad actor's undeterred misuse strikes when `x ≤ 1` (chance one half) and every person loses
everything (`1 - 1`); otherwise every person gets 1. Through the controlled channel (`true`) a misuse slips only when
`x = 0` and `j = 0` (chance one twelfth); the channel costs `1/8` to those it protects. -/
noncomputable def wInfo (l : Bool) (s : Fin 3 × Fin 4) (_ : Fin 3) : ℝ :=
  if l then (if s.2 = 0 ∧ s.1 = 0 then 1 - 1 else 1 - 1 / 8)
  else (if s.2 = 0 ∨ s.2 = 1 then 1 - 1 else 1)

/-- The information model's contract (`Worlds.mk3`). -/
noncomputable abbrev CI :=
  Worlds.mk3 (kd := kd3) (hna := kd3_na) (Fin 4) Bool Unit wInfo (fun _ _ _ => ()) (fun _ _ => True)

/-- **An exposure of the information model** (premise X): an event of the state alone, of chance `pe`, strikes every
person alike. -/
noncomputable def expoI (ev : Fin 3 × Fin 4 → Prop) [DecidablePred ev] (pe : ℝ)
    (hpe : ∑ _s ∈ Finset.univ.filter ev, (1 : ℝ) = pe * 12) : Concentration.Exposure CI where
  exposed s _ := ev s
  p := pe
  uniform _ := by
    have h12 : ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 4)), (1 : ℝ) = 12 := by
      rw [Finset.sum_const, Finset.card_univ]
      norm_num [Fintype.card_prod]
    show _ = pe * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 4)), (1 : ℝ)
    rw [h12]
    convert hpe
  inhabited := ⟨(0, 0)⟩

/-- Publication's exposure has chance one half. -/
theorem info_pub_chance : ∑ _s ∈ Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∨ s.2 = 1), (1 : ℝ) =
    1 / 2 * 12 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∨ s.2 = 1)).card = 6 := by decide
  rw [this]
  norm_num

/-- The channel's exposure has chance one twelfth. -/
theorem info_ch_chance : ∑ _s ∈ Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∧ s.1 = 0), (1 : ℝ) =
    1 / 12 * 12 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∧ s.1 = 0)).card = 1 := by decide
  rw [this]
  norm_num

/-- **The information model (consistency of section 5, with G3 and AIs).** In a world of an individual, an AI and a
merged being, with bad actors a minority, an information hazard whose misuse liability cannot deter: the controlled
channel is superior to publication (`(11/12)(1/8) < (1/2 - 1/12) · 1`), the channel is justified, and publication is
not. -/
theorem info_model : BadMinority CI ∧ CI.Superior true false ∧ CI.Justified true ∧ ¬ CI.Justified false := by
  have hPub : (expoI (fun s => s.2 = 0 ∨ s.2 = 1) (1 / 2) info_pub_chance).Gives false 1 (1 - 1) :=
    Bottlenecks.gives_of _ (fun s b hs => by
        have h : s.2 = 0 ∨ s.2 = 1 := hs
        show wInfo false s b = 1 - 1
        simp [wInfo, h])
      (fun s b hs => by
        have h : ¬ (s.2 = 0 ∨ s.2 = 1) := hs
        show wInfo false s b = 1
        simp only [wInfo, Bool.false_eq_true, ↓reduceIte, ite_eq_right h])
  have hCh : (expoI (fun s => s.2 = 0 ∧ s.1 = 0) (1 / 12) info_ch_chance).Gives true (1 - 1 / 8) (1 - 1) :=
    Bottlenecks.gives_of _ (fun s b hs => by
        have h : s.2 = 0 ∧ s.1 = 0 := hs
        show wInfo true s b = 1 - 1
        simp [wInfo, h])
      (fun s b hs => by
        have h : ¬ (s.2 = 0 ∧ s.1 = 0) := hs
        show wInfo true s b = 1 - 1 / 8
        simp only [wInfo, ↓reduceIte, ite_eq_right h])
  have hsup : CI.Superior true false :=
    channel_superior _ _ hPub hCh (by norm_num) (by norm_num)
      (by show (1 - (1 : ℝ) / 12) * (1 / 8) < (1 / 2 - 1 / 12) * 1; norm_num)
  exact ⟨Worlds.mk3_badMinority _ _ _, hsup,
    (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun h => h.2 true (Set.mem_univ _) hsup⟩

/-! ### Release, an unverified regime, fixed evaluations: the generational model (006.59(b), (d); 008.45) -/

/-- **The generational model world.** In every generation `n` an individual in a body, an AI purely in cyberspace and
a merged being purely in cyberspace, all on Earth, all actors and parties: three actors a generation, so bad actors can
be a minority. -/
abbrev gworld : World where
  Being := ℕ × Fin 3
  Entity := Unit
  kind b := kd3 b.2
  substrate b := if b.2 = 0 then .body else .cyber
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Fin 3
  lineage b := b
  lives b := by
    obtain ⟨n, i⟩ := b
    fin_cases i <;> simp [Kind.Lives, kd3]
  entity_backed _ := ⟨(0, 0), Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := absurd h (kd3_na b.2)
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb => ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- Recurring exposure: a being of generation `n ≥ 1` always lives after a catastrophe (the open leak has struck by
then); one of generation 0 does when `z = 1`. -/
def aftR (s : Fin 3 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

/-- Exposure under controlled access: a misuse slips only in generation 0, in one state of six, never after. -/
def aftD (s : Fin 3 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1 ∧ s.1 = 0)

/-- The recurring chance: one half in generation 0, one after. -/
noncomputable def qR (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

/-- **The generational model's welfare.** Release (`0`) gives 1, or 0 after a catastrophe (`aftR`); controlled access
(`1`) gives `3/4` (verified access costs `1/4`), or 0 after a catastrophe (`aftD`); prohibition (`2`) gives `1/4` (the
capability, worth `3/4`, unused). A catastrophe costs `H = 1 > V = 3/4`. -/
noncomputable def gw (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : ℝ :=
  if l = 0 then (if aftR s n then 0 else 1) else if l = 1 then (if aftD s n then 0 else 3 / 4) else 1 / 4

/-- Welfare is at most one. -/
theorem gw_le (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : gw l s n ≤ 1 := by
  unfold gw; split_ifs <;> norm_num

/-- **The generational model's contract.** States `(j, z)` of chance one sixth: the actors with index `j` are bad (one
in three, G3). Prohibition (`2`) curtails the liberty to use the capability. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev gcon : Contract gworld where
  Law := Fin 3
  feasible := Set.univ
  State := Fin 3 × Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1 / 6
  prob_pos _ := by norm_num
  bad s b := b.2 = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨(0, s.1), rfl⟩
  some_good s := ⟨(0, s.1 + 1), trivial, Worlds.fin3_succ_ne s.1⟩
  bad_possible b _ := ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), fun h => Worlds.fin3_succ_ne b.2 h.symm⟩⟩
  bad_chance_eq b b' _ _ := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases i <;> fin_cases i' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    rw [show (gworld.finite_lineage L).toFinset = {L} by ext b; simp]
    simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ h _ := absurd h (kd3_na b.2)
  welfare l s b := gw l s b.1
  suffering l s b := 1 - gw l s b.1
  share _ _ _ := 0
  good _ x _ := x + 1
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg l s b := by linarith [gw_le l s b.1]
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
  payoffIf l s b _ := gw l s b.1
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : (0 : ℝ) < ∑ _s : Fin 3 × Fin 2, (1 / 6 : ℝ) :=
      Finset.sum_pos (fun _ _ => by norm_num) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free l _ _ := l ≠ 2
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

/-- The six states' chances add up to one. -/
theorem sum_sixth : ∑ _s : Fin 3 × Fin 2, (1 / 6 : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Recurring exposure has the chance `qR n`. -/
theorem huniR (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftR s n), (1 / 6 : ℝ) = qR n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_succ]
  | succ k => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Exposure under controlled access has the chance one sixth in every generation. -/
theorem huniD (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftD s n), (1 / 6 : ℝ) = 1 / 6 := by
  rw [Finset.sum_filter]
  norm_num [aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The release's hazard: premise X′ holds. -/
noncomputable abbrev ZR : Hazard gcon where
  after s b := aftR s b.1
  q := qR
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftR s b.1), (1 / 6 : ℝ) =
      qR b.1 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [huniR, sum_sixth, mul_one]
  q_mem n := by unfold qR; split_ifs <;> norm_num
  inhabited := ⟨(0, 0)⟩

/-- Controlled access's hazard: premise X′ holds. -/
noncomputable abbrev ZD : Hazard gcon where
  after s b := aftD s b.1
  q _ := 1 / 6
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftD s b.1), (1 / 6 : ℝ) =
      1 / 6 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [huniD, sum_sixth, mul_one]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

/-- G3 holds in the generational model: every actor is bad with chance one third. -/
theorem gcon_badMinority : BadMinority gcon := by
  refine ⟨fun b _ => ?_⟩
  unfold Contract.pBad
  obtain ⟨n, i⟩ := b
  rw [Finset.sum_filter]
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ] <;> norm_num

/-- The future continues in the generational model: an individual in every generation (premise F). -/
theorem gcon_continues : Continues gcon :=
  Catastrophe.continues_of_humans gcon fun n => ⟨(n, 0), rfl, rfl⟩

/-- **Premise O is consistent** (with G3 and F): after release a fresh chance one half of a misuse in every
generation. -/
theorem gcon_open : OpenRelease ZR (fun _ => 1 / 2) (1 / 2) 0 :=
  ⟨⟨fun _ => by norm_num, fun _ => by norm_num, fun n => by
    show 1 - qR n ≤ survival (fun _ => 1 / 2) n
    unfold survival qR
    rw [Finset.prod_const, Finset.card_range]
    split_ifs with h
    · subst h; norm_num
    · rw [sub_self]; positivity⟩, by norm_num, fun _ _ => le_rfl⟩

/-- Under release a being gets 1 before a catastrophe and 0 after one. -/
theorem gcon_release : Leaky ZR (0 : Fin 3) 1 0 := fun s b => by
  show gw 0 s b.1 = if aftR s b.1 = true then 0 else 1
  simp [gw]

/-- Under controlled access a being gets `3/4` before a catastrophe and 0 after one. -/
theorem gcon_access : Leaky ZD (1 : Fin 3) (3 / 4) 0 := fun s b => by
  show gw 1 s b.1 = if aftD s b.1 = true then 0 else 3 / 4
  simp [gw]

/-- Under prohibition every being gets `1/4`. -/
theorem gcon_prohibition : Sure gcon (2 : Fin 3) (1 / 4) := fun s b => by
  show gw 2 s b.1 = 1 / 4
  simp [gw]

/-- **The generational model (consistency of sections 2, 4 and 9, with G3, AIs and merged beings).** Release of the
weights (equally: an unverified regime, or deployment under evaluations whose miss chance does not fall) makes the
hazard recur; controlled access and prohibition are each superior to it, and it is not justified. Controlled access
(a leak that dies out, `(1/6)(3/4) < 1/2`) and prohibition are both justified: the veil is silent between them, the
utilitarian prefers controlled access (Article M34(4)(b): the cascade decides for it). -/
theorem release_model :
    BadMinority gcon ∧ Continues gcon ∧ OpenRelease ZR (fun _ => 1 / 2) (1 / 2) 0 ∧ Recurs ZR ∧
      gcon.Superior (1 : Fin 3) 0 ∧ gcon.Superior (2 : Fin 3) 0 ∧ ¬ gcon.Justified (0 : Fin 3) ∧
      gcon.Justified (1 : Fin 3) ∧ gcon.Justified (2 : Fin 3) ∧
      (∀ᶠ T in atTop, gcon.value T id (2 : Fin 3) < gcon.value T id 1) := by
  have hO := gcon_open
  have hF := gcon_continues
  have hQ : ∀ n, ZD.q n ≤ 1 / 6 := fun _ => le_rfl
  have hQm : (1 / 6 : ℝ) * (3 / 4 - 0) < 3 / 4 - 1 / 4 := by norm_num
  have h10 : gcon.Superior (1 : Fin 3) 0 := controlled_access_superior hO hF gcon_release gcon_access
    (by norm_num) (by norm_num) hQ (by norm_num)
  have h20 : gcon.Superior (2 : Fin 3) 0 := release_vs_prohibition hO hF gcon_release gcon_prohibition
    (by norm_num) (by norm_num)
  have h21 : ¬ gcon.Superior (2 : Fin 3) 1 :=
    LongRun.prohibition_not_superior ZD gcon_access gcon_prohibition (by norm_num) hQ hQm
  have h12 : ¬ gcon.Superior (1 : Fin 3) 2 :=
    LongRun.verification_not_superior ZD gcon_access gcon_prohibition (by norm_num) ⟨((0 : Fin 3), (1 : Fin 2)),
      ((0 : ℕ), (0 : Fin 3)), by decide⟩
  refine ⟨gcon_badMinority, hF, hO, hO.recurs, h10, h20, fun h => h.2 1 (Set.mem_univ _) h10,
    ⟨Set.mem_univ _, fun l _ hs => ?_⟩, ⟨Set.mem_univ _, fun l _ hs => ?_⟩,
    LongRun.verification_util_better ZD gcon_access gcon_prohibition (by norm_num) hQ hQm⟩
  · fin_cases l
    · exact Contract.superior_asymm h10 hs
    · exact Contract.superior_irrefl _ hs
    · exact h21 hs
  · fin_cases l
    · exact Contract.superior_asymm h20 hs
    · exact h12 hs
    · exact Contract.superior_irrefl _ hs


/-- The generational model's institutions: lifting prohibition's curtailment gives controlled access; every being
controls itself. -/
noncomputable def gI : Institutions gcon where
  lift _ _ _ := 1
  isLift := ⟨fun _ _ _ => show (1 : Fin 3) ≠ 2 by decide, fun _ _ _ _ _ _ => show (1 : Fin 3) ≠ 2 by decide⟩
  competent _ _ := True
  holder _ := (0, 0)
  holder_actor _ := trivial
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun _ => (0, 0)) h
  owner_member _ := Set.mem_univ _

/-- Controlled access protects from suffering ex ante (step 1 of the cascade): every being can expect at least as much
under it as under release or prohibition. -/
theorem gcon_protects : Contract.ProtectsExAnte gcon (1 : Fin 3) := by
  have key : ∀ (l : Fin 3) (n : ℕ),
      ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * gw l s n ≤ ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * gw 1 s n := by
    intro l n
    fin_cases l
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num [gw, aftR, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]
      · have h1 : 1 ≤ n := hn
        norm_num [gw, aftR, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ, h1]
    · exact le_rfl
    · norm_num [gw, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]
  intro s b l' _ _
  exact Or.inr (Or.inl (key l' b.1))

/-- **The cascade decides the weights question (consistency of Article M34(4)(b) for AI, with G3).** In the
generational model, the veil rejects release and leaves controlled access and prohibition; the cascade's freedom step
(prohibition curtails the use, controlled access is its lift and its expected loss `(1/6)(3/4) < 3/4 - 1/4`) strikes
prohibition: the admissible set is controlled access alone. -/
theorem release_cascade (t : ℝ) : Contract.Cascade gcon gI t = {(1 : Fin 3)} := by
  obtain ⟨-, -, -, -, -, -, hn0, hJ1, -, -⟩ := release_model
  have hpass : ∃ l' ∈ Contract.cascadeSuffering gcon,
      Contract.WeighedFreedomStrict gcon gI.competent gI.lift l' :=
    ⟨1, Contract.mem_cascadeSuffering hJ1 (Or.inl gcon_protects),
      Contract.weighedFreedomStrict_of_free fun _ _ => show (1 : Fin 3) ≠ 2 by decide⟩
  have hout : (2 : Fin 3) ∉ Contract.Cascade gcon gI t :=
    LongRun.prohibition_out_of_cascade ZD gI t gcon_access gcon_prohibition (by norm_num) (fun _ => le_rfl)
      (show (1 / 6 : ℝ) * (3 / 4 - 0) < 3 / 4 - 1 / 4 by norm_num) (b := ((0 : ℕ), (0 : Fin 3))) (x := ())
      (fun h => h rfl) rfl (Set.mem_univ _) hpass
  have hsub : ∀ l ∈ Contract.Cascade gcon gI t, l = 1 := by
    intro l hl
    have hJ := Contract.cascade_justified hl
    fin_cases l
    · exact absurd hJ hn0
    · rfl
    · exact absurd hl hout
  obtain ⟨l₀, hl₀⟩ := Contract.cascade_nonempty gI t Set.finite_univ ⟨0, Set.mem_univ _⟩
  ext l
  exact ⟨fun hl => hsub l hl, fun hl => by rw [Set.mem_singleton_iff.1 hl, ← hsub l₀ hl₀]; exact hl₀⟩
end Models


/-! ## Names moved to other modules (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias not_summable_of_ge := LongRun.not_summable_of_ge
@[deprecated (since := "2026-12-11")] alias not_summable_of_eventually_ge := LongRun.not_summable_of_eventually_ge
@[deprecated (since := "2026-12-11")] alias OpenRelease := LongRun.OpenRelease
@[deprecated (since := "2026-12-11")] alias OpenRelease.recurs := LongRun.OpenRelease.recurs
@[deprecated (since := "2026-12-11")] alias dying_prefers_recurring := LongRun.dying_prefers_recurring
@[deprecated (since := "2026-12-11")] alias dying_util_better := LongRun.dying_util_better
@[deprecated (since := "2026-12-11")] alias exposure_p_eq := Concentration.exposure_p_eq
@[deprecated (since := "2026-12-11")] alias lot_two := Contract.lot_two

end Lex.AIGovernance
