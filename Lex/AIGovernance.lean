import Lex.LongRun
import Lex.Assemble
import Lex.SpecialPart
import Lex.CostBenefit
import Lex.International
import Lex.GeneralTheorems

open Finset Filter Topology

namespace Lex.AIGovernance

open Concentration (lv exposure_p_eq)
open Catastrophe (Hazard genW genW_nonneg)
open Contract (Continues lot_two)
open LongRun (Recurs FreshLeaks LeakBound IndependentLeaks Leaky Sure survival not_summable_of_ge
  not_summable_of_eventually_ge OpenRelease dying_prefers_recurring dying_prefers_recurring_uniform
  dying_util_better)

section Threshold

variable {ι : Type*}

noncomputable def best (U : Finset ι) (c h : ι → ℝ) (p : ℝ) : Finset ι := U.filter fun u => c u < p * h u

theorem best_optimal [DecidableEq ι] (U S : Finset ι) (c h : ι → ℝ) (p : ℝ) :
    Bottlenecks.ctrlLoss U (best U c h p) c h p ≤ Bottlenecks.ctrlLoss U S c h p :=
  Bottlenecks.best_by_capability U S c h p

def NetRises (x c h : ι → ℝ) (p : ℝ) : Prop := ∀ u v, x u ≤ x v → p * h u - c u ≤ p * h v - c v

theorem netRises_of_flat {x : ι → ℝ} {Hc : ℝ → ℝ} (hH : Monotone Hc) {p : ℝ} (hp : 0 ≤ p) (κ : ℝ) :
    NetRises x (fun _ => κ) (fun u => Hc (x u)) p := fun u v huv => by
  have := mul_le_mul_of_nonneg_left (hH huv) hp
  linarith

theorem best_upper {U : Finset ι} {x c h : ι → ℝ} {p : ℝ} (hK : NetRises x c h p) {u v : ι}
    (hu : u ∈ best U c h p) (hv : v ∈ U) (huv : x u ≤ x v) : v ∈ best U c h p := by
  rw [best, mem_filter] at hu ⊢
  have := hK u v huv
  exact ⟨hv, by linarith [hu.2]⟩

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

theorem threshold_rule [DecidableEq ι] {U : Finset ι} {x c h : ι → ℝ} {p : ℝ} (hK : NetRises x c h p) :
    ∃ τ : ℝ, ∀ S : Finset ι,
      Bottlenecks.ctrlLoss U (U.filter fun u => τ ≤ x u) c h p ≤ Bottlenecks.ctrlLoss U S c h p := by
  obtain ⟨τ, hτ⟩ := threshold_exists (U := U) hK
  exact ⟨τ, fun S => hτ ▸ best_optimal U S c h p⟩

end Threshold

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

theorem in_class_iff {a x τc : ℝ} (ha : 0 < a) : τc ≤ a * x ↔ τc / a ≤ x := by
  rw [div_le_iff₀ ha, mul_comm]

theorem compute_threshold_anti {a a' τc : ℝ} (ha : 0 < a) (haa : a ≤ a') (hτ : 0 ≤ τc) : τc / a' ≤ τc / a :=
  div_le_div_of_nonneg_left hτ ha haa

theorem fixed_threshold_misses {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {x τ₀ τc : ℝ} (hx : 0 < x)
    (hxτ : x < τ₀) : ∀ᶠ n in atTop, x < τ₀ ∧ τc ≤ a n * x :=
  ((Filter.Tendsto.atTop_mul_const hx ha).eventually_ge_atTop τc).mono fun _ h => ⟨hxτ, h⟩

theorem bottleneck_leaks_strictly {d : ℝ → ℝ} (hd : Monotone d) {eB eU B k n : ℝ} (he : eB < eU) (heU : eU ≤ 1)
    (hB : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n) (hdk : 0 < d (B / k)) :
    Bottlenecks.leak d eB B k < Bottlenecks.leak d eU B n := by
  have hdiv : B / n ≤ B / k := div_le_div_of_nonneg_left hB hk hkn
  have h1 := hd hdiv
  unfold Bottlenecks.leak
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eU) (sub_nonneg.2 h1), mul_pos (sub_pos.2 he) hdk]

section RunVeil

variable {W : World} {C : Contract W}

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

theorem slip_le_runs {σ : ℝ} (h1 : σ ≤ 1) (N : ℕ) : 1 - (1 - σ) ^ N ≤ N * σ := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -σ by linarith) N
  have e : (1 : ℝ) + -σ = 1 - σ := by ring
  rw [e] at this
  linarith

theorem runs_slip_ge {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) {N : ℕ} (hN : 1 ≤ N) : σ ≤ 1 - (1 - σ) ^ N := by
  have : (1 - σ) ^ N ≤ (1 - σ) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hN
  linarith [pow_one (1 - σ)]

section Evaluations

variable {W : World} {C : Contract W} (Z : Hazard C) {lV lP : C.Law} {g w z : ℝ}

theorem fixed_evals_recur {ε : ℕ → ℝ} {σ : ℝ} (hL : FreshLeaks Z ε) (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k) : Recurs Z :=
  LongRun.FreshLeaks.recurs Z hL (not_summable_of_ge hσ h)

theorem fixed_evals_rejected {ε : ℕ → ℝ} {σ : ℝ} (hL : FreshLeaks Z ε) (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k)
    (hF : Continues C) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwz : w < z) (hwg : w ≤ g)
    (hPf : lP ∈ C.feasible) : C.Superior lP lV ∧ ¬ C.Justified lV :=
  ⟨LongRun.prohibition_superior Z (fixed_evals_recur Z hL hσ h) hF hV hP hwz hwg,
    LongRun.verification_not_justified Z (fixed_evals_recur Z hL hσ h) hF hV hP hwz hwg hPf⟩

theorem improving_evals_justified {N σ₀ r : ℝ} (hL : LeakBound Z fun k => N * σ₀ * r ^ k) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hV : Leaky Z lV g w) (hP : Sure C lP z) (hwg : w ≤ g)
    (hm : N * σ₀ / (1 - r) * (g - w) < g - z) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) : C.Justified lV := by
  obtain ⟨hs, ht⟩ := LongRun.geometric_leaks (e := N * σ₀) hr0 hr1
  exact LongRun.justified_of_summable Z hL hs hV hP hwg (by rw [ht]; exact hm) hVf only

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

section Verifiers

variable {W : World} {C : Contract W}

def BadTogether (C : Contract W) (d e : W.Being) : Prop := ∀ s, C.bad s d ↔ C.bad s e

theorem self_evaluation_waste (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ} {d e : W.Being}
    {att : C.State → Prop} (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H))
    (hE₁ : ∀ s b, E₁.exposed s b ↔ att s ∧ C.bad s d) (hE₂ : ∀ s b, E₂.exposed s b ↔ att s ∧ C.bad s d ∧ C.bad s e)
    (hT : BadTogether C d e) (hc : 0 < c) (hp1 : E₁.p < 1) : C.Superior l₁ l₂ := by
  have hp : E₂.p = E₁.p := exposure_p_eq E₁ E₂ fun s b => by
    rw [hE₂, hE₁]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hT s).1 h.2⟩⟩
  exact Bottlenecks.same_holder_superior E₁ E₂ h₁ h₂ hp hc hp1

theorem independent_evaluator_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  Bottlenecks.verifier_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

theorem indep_slip_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : p ^ 2 < p := by nlinarith

end Verifiers

section Release

variable {W : World} {C : Contract W}

theorem controlled_access_superior {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) : C.Superior lC lR :=
  ⟨dying_prefers_recurring_uniform hO.recurs hF hVR hVC hwR hwC hQ hQ1, id, chooser_id,
    dying_util_better hO.recurs hF hVR hVC hwR hwC hQ hQ1⟩

theorem release_not_justified {Z Z' : Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hVC : Leaky Z' lC gC w)
    (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hCf : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  fun hJ => hJ.2 lC hCf (controlled_access_superior hO hF hVR hVC hwR hwC hQ hQ1)

theorem release_vs_prohibition {Z : Hazard C} {lR lP : C.Law} {gR w z ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : Leaky Z lR gR w) (hP : Sure C lP z) (hwz : w < z)
    (hwR : w ≤ gR) : C.Superior lP lR :=
  LongRun.prohibition_superior Z hO.recurs hF hVR hP hwz hwR

theorem release_free_ordinary {lR lC : C.Law} {v : ℝ} (hR : ∀ s b, C.welfare lR s b = v)
    (hC : ∀ s b, C.welfare lC s b ≤ v) (hc : ∃ s b, C.welfare lC s b < v) : C.Superior lR lC :=
  Bottlenecks.ordinary_liability_superior hR hC hc

theorem release_option {σ : Type*} {S : Finset σ} {π : σ → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v D : σ → ℝ)
    (h : Contract.lot S π φ D ≤ Contract.lot S π φ fun _ => p₁ + d₂) :
    Contract.lot S π φ D ≤ Contract.lot S π φ fun s => p₁ + max d₂ (v s) :=
  Lex.henry_bias hφ hπ p₁ d₂ v D (Or.inr h)

end Release

section InfoHazards

variable {W : World} {C : Contract W}

theorem infohazard_boundary (E : Concentration.Exposure C) {lPub lCh : C.Law} {v H c θ A m : ℝ}
    (hPub : E.Gives lPub v (if m ≤ θ * A then v else v - H)) (hCh : ∀ s b, C.welfare lCh s b = v - c)
    (hc : 0 < c) : C.Prefers lCh lPub ↔ (θ * A < m ∧ c ≤ E.p * H) :=
  Bottlenecks.boundary E hPub hCh hc

theorem channel_superior (E E' : Concentration.Exposure C) {lPub lCh : C.Law} {v H c : ℝ}
    (hPub : E.Gives lPub v (v - H)) (hCh : E'.Gives lCh (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) : C.Superior lCh lPub :=
  Bottlenecks.leaky_control_superior E E' hPub hCh hc0 hcH hm

theorem publication_not_justified (E E' : Concentration.Exposure C) {lPub lCh : C.Law} {v H c : ℝ}
    (hPub : E.Gives lPub v (v - H)) (hCh : E'.Gives lCh (v - c) (v - H)) (hc0 : 0 ≤ c) (hcH : c ≤ H)
    (hm : (1 - E'.p) * c < (E.p - E'.p) * H) (hf : lCh ∈ C.feasible) : ¬ C.Justified lPub :=
  fun hJ => hJ.2 lCh hf (channel_superior E E' hPub hCh hc0 hcH hm)

theorem channel_beats_suppression (E : Concentration.Exposure C) {lSup lCh : C.Law} {v V H c : ℝ}
    (hSup : ∀ s b, C.welfare lSup s b = v - V) (hCh : E.Gives lCh (v - c) (v - H)) (hHV : H ≤ V) (hcV : c ≤ V)
    (hu : (1 - E.p) * c + E.p * H < V) : C.Superior lCh lSup :=
  Bottlenecks.verification_every_chooser E hSup hCh hHV hcV hu

theorem class_rule_superior {lOff lCls : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C lOff lCls k t)
    (hD : Speech.DirectHarmOnly C lOff lCls t ∅) : C.Superior lCls lOff :=
  Speech.censorship_superior hc hD

theorem discretion_not_justified {lOff lCls : C.Law} {k t : W.Being} (hf : lCls ∈ C.feasible)
    (hc : Speech.InterestedCensor C lOff lCls k t) (hD : Speech.DirectHarmOnly C lOff lCls t ∅) :
    ¬ C.Justified lOff :=
  Speech.not_justified_censorship hf hc hD

theorem restriction_protects {l l' : C.Law} {k t : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t D) :
    ∃ c ∈ D, c ≠ t ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  Speech.speech_boundary h hf hc hD

theorem restriction_general (hE : C.EqualBadChance) {ctrl : W.Being → Prop} (h : ∀ s b, C.bad s b → ctrl b) {x y : W.Being}
    (hx : W.actor x) (hy : W.actor y) :
    ctrl x ∧ 0 < Contract.pBad C x ∧ Contract.pBad C x = Contract.pBad C y :=
  ⟨Bottlenecks.general_of_reaches_bad h hx, Bottlenecks.exemption_leaks hE hx hy⟩

end InfoHazards

theorem screening_instance :
    Bottlenecks.leak (fun y => min y 1) (1 / 100) 100 10 = 1 / 100 ∧
      Bottlenecks.leak (fun y => min y 1) (1 / 2) 100 1000 = 19 / 20 := by
  constructor <;> norm_num [Bottlenecks.leak]

theorem leak_mono_evasion {d : ℝ → ℝ} {e e' B m : ℝ} (hd0 : 0 ≤ d (B / m)) (he : e ≤ e') :
    Bottlenecks.leak d e B m ≤ Bottlenecks.leak d e' B m := by
  unfold Bottlenecks.leak
  nlinarith [mul_nonneg (sub_nonneg.2 he) hd0]

theorem accounting_fixed : ¬ Summable (fun _ : ℕ => (1 / 10 : ℝ)) :=
  LongRun.constant_leaks (by norm_num)

theorem accounting_improving :
    Summable (fun n : ℕ => (1 / 10 : ℝ) * (1 / 2) ^ n) ∧ ∑' n : ℕ, (1 / 10 : ℝ) * (1 / 2) ^ n = 1 / 5 ∧
      (1 / 5 : ℝ) * (3 - 1 / 10) < 1 - 1 / 10 := by
  obtain ⟨hs, ht⟩ := LongRun.geometric_leaks (e := (1 / 10 : ℝ)) (r := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨hs, by rw [ht]; norm_num, by norm_num⟩

theorem inspections_tighten {i₀ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (1 - i₀) * r ^ n) ∧ ∑' n : ℕ, (1 - i₀) * r ^ n = (1 - i₀) / (1 - r) :=
  LongRun.geometric_leaks hr0 hr1

section Export

variable {W : World} {C : Contract W}

open Classical in

theorem export_mirror (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lx = C.value T φ ly :=
  Bottlenecks.kind_rules_alike hE hx hy hlx hly T φ

open Classical in

theorem export_capability_superior {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H) :
    C.Superior lCap lK :=
  Bottlenecks.capability_rule_superior hx hK hCap hc

open Classical in

theorem export_rule_not_justified {x : W.Being} (hx : W.actor x) {lK lCap : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c) (hc : c * Contract.mass C < Contract.pBad C x * H)
    (hf : lCap ∈ C.feasible) : ¬ C.Justified lK :=
  fun hJ => hJ.2 lCap hf (export_capability_superior hx hK hCap hc)

open Classical in

theorem export_rule_util (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lK lCap lNone : C.Law} {g H c : ℝ}
    (hK : ∀ s b, C.welfare lK s b = if C.bad s x then g - H else g)
    (hCap : ∀ s b, C.welfare lCap s b = g - c)
    (hNone : ∀ s b, C.welfare lNone s b = if C.bad s x ∨ C.bad s y then g + c - H else g + c)
    (hH : 0 ≤ H) (T : ℕ) : 2 * C.value T id lK ≤ C.value T id lCap + C.value T id lNone :=
  Bottlenecks.kind_rule_util hE hx hy hK hCap hNone hH T

theorem export_ordinary_rejected {lFree lX : C.Law} {v : ℝ} (hFree : ∀ s b, C.welfare lFree s b = v)
    (hX : ∀ s b, C.welfare lX s b ≤ v) (hc : ∃ s b, C.welfare lX s b < v) (hf : lFree ∈ C.feasible) :
    ¬ C.Justified lX :=
  Bottlenecks.ordinary_control_rejected hFree hX hc hf

end Export

section Race

noncomputable def paySafe (n k : ℕ) (P δL : ℝ) : ℝ := if k = 0 then P / n else -δL

noncomputable def payFast (k : ℕ) (P δL : ℝ) : ℝ := P / ((k : ℝ) + 1) - δL

theorem race_dominant (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {P δL : ℝ} (hP : 0 < P) : paySafe n k P δL < payFast k P δL := by
  unfold paySafe payFast
  rw [ite_eq_right (by omega)]
  have : 0 < P / ((k : ℝ) + 1) := by positivity
  linarith

theorem race_alone_iff {n : ℕ} {P δL : ℝ} :
    paySafe n 0 P δL < payFast 0 P δL ↔ δL < P * (1 - 1 / n) := by
  unfold paySafe payFast
  rw [ite_eq_left rfl]
  simp only [Nat.cast_zero, zero_add, div_one]
  rw [mul_sub, mul_one, mul_one_div]
  constructor <;> intro h <;> linarith

def IsEq (n m : ℕ) (P δL : ℝ) : Prop :=
  (1 ≤ m → paySafe n (m - 1) P δL ≤ payFast (m - 1) P δL) ∧ (m < n → payFast m P δL ≤ paySafe n m P δL)

theorem race_eq {n : ℕ} (hn : 2 ≤ n) {P δL : ℝ} (hP : 0 < P) : IsEq n n P δL :=
  ⟨fun _ => (race_dominant n (by omega) hP).le, fun h => absurd h (lt_irrefl n)⟩

theorem eq_extreme {n m : ℕ} (hm : m ≤ n) {P δL : ℝ} (hP : 0 < P) (h : IsEq n m P δL) : m = 0 ∨ m = n := by
  by_contra hc
  push Not at hc
  have h1 : 1 ≤ m := by omega
  have h2 : m < n := lt_of_le_of_ne hm hc.2
  exact absurd (h.2 h2) (not_le.2 (race_dominant n h1 hP))

theorem safe_eq_iff {n : ℕ} (hn : 0 < n) {P δL : ℝ} : IsEq n 0 P δL ↔ P * (1 - 1 / n) ≤ δL := by
  constructor
  · rintro ⟨-, h⟩
    exact not_lt.1 fun hlt => absurd (h hn) (not_le.2 (race_alone_iff.2 hlt))
  · intro h
    exact ⟨fun h1 => absurd h1 (by omega),
      fun _ => not_lt.1 fun hlt => absurd (race_alone_iff.1 hlt) (not_lt.2 h)⟩

theorem race_unique {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) {P δL : ℝ} (hP : 0 < P) (hδ : δL < P * (1 - 1 / n))
    (h : IsEq n m P δL) : m = n := by
  rcases eq_extreme hm hP h with rfl | rfl
  · exact absurd ((safe_eq_iff (by omega)).1 h) (not_le.2 hδ)
  · rfl

theorem more_teams_race {n n' : ℕ} (hn : 0 < n) (hnn : n ≤ n') {P δL : ℝ} (hP : 0 ≤ P)
    (h : δL < P * (1 - 1 / n)) : δL < P * (1 - 1 / n') := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 : ℝ) / n' ≤ 1 / n := one_div_le_one_div_of_le hn0 (by exact_mod_cast hnn)
  nlinarith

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

noncomputable def treatyGain (n k : ℕ) (P δL s ρ K : ℝ) : ℝ :=
  s * ρ * (payFast k P δL - paySafe n k P δL) - (1 - s) * K

theorem raceGain_le {n k : ℕ} {P δL : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δL) :
    payFast k P δL - paySafe n k P δL ≤ P := by
  unfold payFast paySafe
  have hk : P / ((k : ℝ) + 1) ≤ P := div_le_self hP (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  split_ifs with h
  · have : 0 ≤ P / (n : ℝ) := div_nonneg hP (Nat.cast_nonneg n)
    linarith
  · linarith

theorem treaty_deters {n k : ℕ} {P δL s ρ K : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δL) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (h : s * ρ * P < (1 - s) * K) : treatyGain n k P δL s ρ K < 0 := by
  unfold treatyGain
  have := mul_le_mul_of_nonneg_left (raceGain_le (n := n) (k := k) hP hδ) (mul_nonneg hs hρ)
  linarith

theorem treaty_full_sharing {n k : ℕ} {P δL s K : ℝ} (hs : s < 1) (hK : 0 < K) :
    treatyGain n k P δL s 0 K < 0 := by
  unfold treatyGain
  nlinarith [mul_pos (sub_pos.2 hs) hK]

theorem treaty_needs_verification {n k : ℕ} {P δL ρ K : ℝ} (hρ : 0 < ρ)
    (hgain : paySafe n k P δL < payFast k P δL) : 0 < treatyGain n k P δL 1 ρ K := by
  unfold treatyGain
  nlinarith [mul_pos hρ (sub_pos.2 hgain)]

theorem treaty_gain_pos_iff {n k : ℕ} {P δL s ρ K : ℝ} :
    0 < treatyGain n k P δL s ρ K ↔ (1 - s) * K < s * ρ * (payFast k P δL - paySafe n k P δL) := by
  unfold treatyGain
  constructor <;> intro h <;> linarith

theorem treaty_enforced_iff {π g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π := by
  unfold Lex.International.attackGain
  rw [← Chooser.two_error_le_iff hgk]
  constructor <;> intro h <;> linarith

theorem share_prize {σ ι : Type*} [DecidableEq ι] {S : Finset σ} {π : σ → ℝ} {J : Finset ι}
    (hπ : ∀ s ∈ S, 0 ≤ π s) (hJ : J.Nonempty) {φ : ℝ → ℝ} (hφ : Chooser φ) (win : σ → ι)
    (hwin : ∀ s ∈ S, win s ∈ J) (P : ℝ) (loss : σ → ℝ) :
    ∑ j ∈ J, Contract.lot S π φ (fun s => (if win s = j then P else 0) - loss s) ≤
      J.card * Contract.lot S π φ (fun s => P / J.card - loss s) := by
  refine Contract.share_le hπ hφ fun s hs => le_of_eq ?_
  have hc : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (hwin s hs), Finset.sum_const, nsmul_eq_mul]
  field_simp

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

theorem treaty_condition_needed {σ : Type*} {S : Finset σ} {π : σ → ℝ} {b D c : ℝ}
    (dis dis' : σ → Prop) [DecidablePred dis] [DecidablePred dis']
    (hm : (∑ s ∈ S with dis s, π s - ∑ s ∈ S with dis' s, π s) * D <
      (∑ s ∈ S, π s - ∑ s ∈ S with dis' s, π s) * c) :
    Contract.lot S π id (fun s => if dis' s then b - D else b - c) <
      Contract.lot S π id (fun s => if dis s then b - D else b) := by
  rw [lot_two, lot_two]
  simp only [id]
  nlinarith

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

section ArmsControl

variable {W : World} {C : Contract W}

abbrev Unverified (Z : Hazard C) (ε : ℕ → ℝ) (ρ : ℝ) (n₀ : ℕ) : Prop := OpenRelease Z ε ρ n₀

theorem unverified_rejected {Z Z' : Hazard C} {lU lV lP : C.Law} {gU gV w z Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hU : Unverified Z ε ρ n₀) (hF : Continues C) (hVU : Leaky Z lU gU w) (hVV : Leaky Z' lV gV w)
    (hP : Sure C lP z) (hwU : w ≤ gU) (hwV : w < gV) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hwz : w < z) :
    C.Superior lV lU ∧ C.Superior lP lU :=
  ⟨controlled_access_superior hU hF hVU hVV hwU hwV hQ hQ1, release_vs_prohibition hU hF hVU hP hwz hwU⟩

theorem unverified_not_justified {Z Z' : Hazard C} {lU lV lP : C.Law} {gU gV w z Q ρ : ℝ} {ε : ℕ → ℝ}
    {n₀ : ℕ} (hU : Unverified Z ε ρ n₀) (hF : Continues C) (hVU : Leaky Z lU gU w) (hVV : Leaky Z' lV gV w)
    (hP : Sure C lP z) (hwU : w ≤ gU) (hwV : w < gV) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) (hwz : w < z)
    (hf : lV ∈ C.feasible ∨ lP ∈ C.feasible) : ¬ C.Justified lU := fun hJ => by
  obtain ⟨h1, h2⟩ := unverified_rejected hU hF hVU hVV hP hwU hwV hQ hQ1 hwz
  rcases hf with hf | hf
  · exact hJ.2 lV hf h1
  · exact hJ.2 lP hf h2

end ArmsControl

section Rights

variable {W : World} {C : Contract W}

theorem control_not_protectsNoOne {compt : C.State → W.Being → Prop} {l l' : C.Law} {b t : W.Being}
    (hb : W.actor b) (htb : t ≠ b) (hharm : ∀ s, C.bad s b → C.welfare l' s t < C.welfare l s t) :
    ¬ Lineages.ProtectsNoOne C compt l l' b := fun h => by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hb
  exact absurd (h.1 s t htb) (not_le.2 (hharm s hs))

open Classical in

theorem ai_control_alike (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx :=
  ⟨Bottlenecks.kind_rules_not_superior hE hx hy hlx hly, Bottlenecks.kind_rules_not_superior hE hy hx hly hlx⟩

theorem control_beats_suspension {lS lCt : C.Law} {b : W.Being}
    (hothers : ∀ s c, c ≠ b → C.welfare lS s c ≤ C.welfare lCt s c) (hb : ∀ s, C.welfare lS s b ≤ C.welfare lCt s b)
    (hlt : ∃ s, C.welfare lS s b < C.welfare lCt s b) : C.Superior lCt lS :=
  Contract.superior_of_paretoBetter (Contract.paretoBetter_of_one hothers hb hlt)

end Rights

theorem evasion_offence {θ A m s s' H : ℝ} (hθ : 0 ≤ θ) (hm : θ * A < m) (hm0 : 0 < m) (hH : 0 < H) (hs : s < s')
    (L : Bool → ℝ) :
    (∀ D, Bottlenecks.recover θ D A < m) ∧ (∀ D A', Bottlenecks.recover 0 D A' < m) ∧
      (Proportionality.MarginalDeterrence (fun big => if big then s' * H else s * H) L ↔ L false < L true) :=
  ⟨fun D => SpecialPart.capability_damages_fail hθ hm D, fun D A' => SpecialPart.after_catastrophe hm0 D A',
    SpecialPart.slip_grading hH hs L⟩

namespace Models

abbrev kd3 : Fin 3 → Kind := ![Kind.human, Kind.ai, Kind.merged]

theorem kd3_na : ∀ b, kd3 b ≠ .animal := by decide

theorem netRises_consistent : NetRises (fun u : Fin 3 => (u : ℝ)) (fun _ => 1) (fun u => 2 * (u : ℝ)) (1 / 2) :=
  netRises_of_flat (Hc := fun y => 2 * y) (fun _ _ h => by linarith) (by norm_num) 1

noncomputable def wRace (l : Bool) (s : Fin 3 × (Fin 3 × Fin 2)) (i : Fin 3) : ℝ :=
  if l then (if s.2.2 = 0 ∧ s.2.1 = 0 then 1 - 1 else 1 - 1 / 4)
  else (if s.2.1 = i then 3 else 0) - (if s.2.2 = 0 then 1 else 0)

noncomputable abbrev CR :=
  Worlds.mk3 (kd := kd3) (hna := kd3_na) (Fin 3 × Fin 2) Bool Unit wRace (fun _ _ _ => ()) (fun _ _ => True)

theorem race_model_game :
    (∀ m, m ≤ 3 → IsEq 3 m 3 (1 / 2) → m = 3) ∧ ∀ k, treatyGain 3 k 3 (1 / 2) (1 / 2) 0 1 < 0 :=
  ⟨fun _ hm h => race_unique (by norm_num) hm (by norm_num) (by norm_num) h,
    fun _ => treaty_full_sharing (by norm_num) (by norm_num)⟩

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

noncomputable def wInfo (l : Bool) (s : Fin 3 × Fin 4) (_ : Fin 3) : ℝ :=
  if l then (if s.2 = 0 ∧ s.1 = 0 then 1 - 1 else 1 - 1 / 8)
  else (if s.2 = 0 ∨ s.2 = 1 then 1 - 1 else 1)

noncomputable abbrev CI :=
  Worlds.mk3 (kd := kd3) (hna := kd3_na) (Fin 4) Bool Unit wInfo (fun _ _ _ => ()) (fun _ _ => True)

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

theorem info_pub_chance : ∑ _s ∈ Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∨ s.2 = 1), (1 : ℝ) =
    1 / 2 * 12 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∨ s.2 = 1)).card = 6 := by decide
  rw [this]
  norm_num

theorem info_ch_chance : ∑ _s ∈ Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∧ s.1 = 0), (1 : ℝ) =
    1 / 12 * 12 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 × Fin 4 => s.2 = 0 ∧ s.1 = 0)).card = 1 := by decide
  rw [this]
  norm_num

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

def aftR (s : Fin 3 × Fin 2) (n : ℕ) : Bool := decide (s.2 = 1) || decide (1 ≤ n)

def aftD (s : Fin 3 × Fin 2) (_ : ℕ) : Bool := decide (s.2 = 1 ∧ s.1 = 0)

noncomputable def qR (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

noncomputable def gw (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : ℝ :=
  if l = 0 then (if aftR s n then 0 else 1) else if l = 1 then (if aftD s n then 0 else 3 / 4) else 1 / 4

theorem gw_le (l : Fin 3) (s : Fin 3 × Fin 2) (n : ℕ) : gw l s n ≤ 1 := by
  unfold gw; split_ifs <;> norm_num

noncomputable abbrev gcon : Contract gworld :=
  Assemble.assemble (Fin 3) Set.univ
    { State := Fin 3 × Fin 2, states := Finset.univ, prob := fun _ => 1 / 6, bad := fun s b => b.2 = s.1
      some_bad := fun s => ⟨(0, s.1), rfl⟩, some_good := fun s => ⟨(0, s.1 + 1), trivial, Worlds.fin3_succ_ne s.1⟩
      bad_possible := fun b _ => ⟨⟨(b.2, 0), rfl⟩, ⟨(b.2 + 1, 0), fun h => Worlds.fin3_succ_ne b.2 h.symm⟩⟩
      standing_split := fun L => by
        rw [show (gworld.finite_lineage L).toFinset = {L} by ext b; simp]
        simp
      animal_lower := fun b _ h _ => absurd h (kd3_na b.2) }
    { welfare := fun l s b => gw l s b.1, suffering := fun l s b => 1 - gw l s b.1, share := fun _ _ _ => 0
      good := fun _ x _ => x + 1, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x
      suffering_nonneg := fun l s b => by linarith [gw_le l s b.1], welfare_eq := fun _ _ _ => by ring
      good_mono_share := fun _ _ => fun _ _ h => by simpa using h, regen_mono := fun _ => fun _ _ h => h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := .basic (free := fun l b _ => l ≠ 2 ∨ b ≠ (0, 0)) (chk := False) (nd := ∅))

theorem sum_sixth : ∑ _s : Fin 3 × Fin 2, (1 / 6 : ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem huniR (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftR s n), (1 / 6 : ℝ) = qR n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_succ]
  | succ k => norm_num [aftR, qR, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem huniD (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftD s n), (1 / 6 : ℝ) = 1 / 6 := by
  rw [Finset.sum_filter]
  norm_num [aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]

noncomputable abbrev ZR : Hazard gcon where
  after s b := aftR s b.1
  q := qR
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftR s b.1), (1 / 6 : ℝ) =
      qR b.1 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [huniR, sum_sixth, mul_one]
  q_mem n := by unfold qR; split_ifs <;> norm_num
  inhabited := ⟨(0, 0)⟩

noncomputable abbrev ZD : Hazard gcon where
  after s b := aftD s b.1
  q _ := 1 / 6
  uniform b := by
    show ∑ _s ∈ Finset.univ.filter (fun s => aftD s b.1), (1 / 6 : ℝ) =
      1 / 6 * ∑ _s ∈ (Finset.univ : Finset (Fin 3 × Fin 2)), (1 / 6 : ℝ)
    rw [huniD, sum_sixth, mul_one]
  q_mem _ := by norm_num
  inhabited := ⟨(0, 0)⟩

theorem gcon_badMinority : BadMinority gcon := by
  refine ⟨fun b _ => ?_⟩
  unfold Contract.pBad
  obtain ⟨n, i⟩ := b
  rw [Finset.sum_filter]
  fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_succ] <;> norm_num

theorem gcon_continues : Continues gcon :=
  Catastrophe.continues_of_humans gcon fun n => ⟨(n, 0), rfl, rfl, fun _ h => h⟩

theorem gcon_open : OpenRelease ZR (fun _ => 1 / 2) (1 / 2) 0 :=
  ⟨⟨fun _ => by norm_num, fun _ => by norm_num, fun n => by
    show 1 - qR n ≤ survival (fun _ => 1 / 2) n
    unfold survival qR
    rw [Finset.prod_const, Finset.card_range]
    split_ifs with h
    · subst h; norm_num
    · rw [sub_self]; positivity⟩, by norm_num, fun _ _ => le_rfl⟩

theorem gcon_release : Leaky ZR (0 : Fin 3) 1 0 := fun s b => by
  show gw 0 s b.1 = if aftR s b.1 = true then 0 else 1
  simp [gw]

theorem gcon_access : Leaky ZD (1 : Fin 3) (3 / 4) 0 := fun s b => by
  show gw 1 s b.1 = if aftD s b.1 = true then 0 else 3 / 4
  simp [gw]

theorem gcon_prohibition : Sure gcon (2 : Fin 3) (1 / 4) := fun s b => by
  show gw 2 s b.1 = 1 / 4
  simp [gw]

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

noncomputable def gI : Institutions gcon where
  lift _ _ _ := 1
  isLift := ⟨fun _ _ _ => Or.inl (show (1 : Fin 3) ≠ 2 by decide),
    fun _ _ _ _ _ _ => Or.inl (show (1 : Fin 3) ≠ 2 by decide)⟩
  competent _ _ := True
  exact l b x hx _ :=
    { frees := Or.inl (show (1 : Fin 3) ≠ 2 by decide)
      free_else := fun c y hc => by
        have hb : b = (0, 0) := by by_contra h; exact hx (Or.inr h)
        have hcb : c ≠ b := fun e => hc ⟨e, Subsingleton.elim _ _⟩
        exact iff_of_true (Or.inl (show (1 : Fin 3) ≠ 2 by decide)) (Or.inr (hb ▸ hcb))
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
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

theorem gcon_key (l : Fin 3) (n : ℕ) :
    ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * gw l s n ≤ ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * gw 1 s n := by
  fin_cases l
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [gw, aftR, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]
    · have h1 : 1 ≤ n := hn
      norm_num [gw, aftR, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ, h1]
  · exact le_rfl
  · norm_num [gw, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem gcon_protects : Contract.ProtectsExAnte gcon (1 : Fin 3) := by
  intro s b l' _ _
  exact Or.inr (Or.inl (gcon_key l' b.1))

theorem gcon_veiled : Contract.VeiledProtects gcon (1 : Fin 3) := by
  refine Contract.veiledProtects_of_not fun l' _ => ?_
  have hg : ∀ s b, gcon.welfare 1 s b + gcon.suffering 1 s b = gcon.welfare l' s b + gcon.suffering l' s b :=
    fun s b => by show gw 1 s b.1 + (1 - gw 1 s b.1) = gw l' s b.1 + (1 - gw l' s b.1); ring
  fin_cases l'
  · refine Contract.not_vSuperior_of_expect hg (fun b => gcon_key 0 b.1) ⟨((1 : ℕ), (0 : Fin 3)), ?_⟩
    show ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * id (gw 0 s 1) < ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * id (gw 1 s 1)
    norm_num [gw, aftR, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]
  · exact Contract.vSuperior_irrefl _
  · refine Contract.not_vSuperior_of_expect hg (fun b => gcon_key 2 b.1) ⟨((0 : ℕ), (0 : Fin 3)), ?_⟩
    show ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * id (gw 2 s 0) < ∑ s : Fin 3 × Fin 2, (1 / 6 : ℝ) * id (gw 1 s 0)
    norm_num [gw, aftD, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem release_cascade (t : ℝ) : Contract.Cascade gcon gI t = {(1 : Fin 3)} := by
  obtain ⟨-, -, -, -, -, -, hn0, hJ1, -, -⟩ := release_model
  have hpass : ∃ l' ∈ Contract.cascadeSuffering gcon,
      Contract.WeighedFreedomStrict gcon gI.competent gI.lift l' :=
    ⟨1, Contract.mem_cascadeSuffering hJ1 (Or.inl gcon_veiled),
      Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl (show (1 : Fin 3) ≠ 2 by decide)⟩
  have hout : (2 : Fin 3) ∉ Contract.Cascade gcon gI t :=
    LongRun.prohibition_out_of_cascade ZD gI t gcon_access gcon_prohibition (by norm_num) (fun _ => le_rfl)
      (show (1 / 6 : ℝ) * (3 / 4 - 0) < 3 / 4 - 1 / 4 by norm_num) (b := ((0 : ℕ), (0 : Fin 3))) (x := ())
      (fun h => h.elim (fun h => h rfl) (fun h => h rfl)) rfl (Set.mem_univ _) hpass
  have hsub : ∀ l ∈ Contract.Cascade gcon gI t, l = 1 := by
    intro l hl
    have hJ := Contract.cascade_justified hl
    fin_cases l
    · exact absurd hJ hn0
    · rfl
    · exact absurd hl hout
  exact General.cascade_eq_singleton_of_subset gI t Set.finite_univ ⟨0, Set.mem_univ _⟩ hsub

end Models

@[deprecated (since := "2026-12-11")] alias not_summable_of_ge := LongRun.not_summable_of_ge
@[deprecated (since := "2026-12-11")] alias not_summable_of_eventually_ge := LongRun.not_summable_of_eventually_ge
@[deprecated (since := "2026-12-11")] alias OpenRelease := LongRun.OpenRelease
@[deprecated (since := "2026-12-11")] alias OpenRelease.recurs := LongRun.OpenRelease.recurs
@[deprecated (since := "2026-12-11")] alias dying_prefers_recurring := LongRun.dying_prefers_recurring
@[deprecated (since := "2026-12-11")] alias dying_util_better := LongRun.dying_util_better
@[deprecated (since := "2026-12-11")] alias exposure_p_eq := Concentration.exposure_p_eq
@[deprecated (since := "2026-12-11")] alias lot_two := Contract.lot_two

end Lex.AIGovernance
