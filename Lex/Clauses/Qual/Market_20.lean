import Lex.Clauses.Qual.FeaturesMarket
import Lex.AIGovernance
import Lex.LongRun

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M87_2 (a x τc : ℝ) : Prop := τc ≤ a * x

theorem M87_2_iff {a x τc : ℝ} (ha : 0 < a) : M87_2 a x τc ↔ τc / a ≤ x :=
  AIGovernance.in_class_iff ha

def M87_2r (a : ℕ → ℝ) (x τ₀ τc : ℝ) : Prop := ∀ᶠ n in atTop, x < τ₀ ∧ τc ≤ a n * x

theorem M87_2r_iff {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {x τ₀ τc : ℝ} (hx : 0 < x) (hxτ : x < τ₀) :
    M87_2r a x τ₀ τc ↔ True :=
  iff_true_intro (AIGovernance.fixed_threshold_misses ha hx hxτ)

def M87_3 (lB lU : C.Law) : Prop := C.Superior lB lU

theorem M87_3_iff (EB EU : Concentration.Exposure C) {lB lU : C.Law} {v H c π eB eU B k n : ℝ} {d : ℝ → ℝ}
    (hB : EB.Gives lB (v - c) (v - c - H)) (hU : EU.Gives lU (v - c) (v - c - H))
    (hpB : EB.p = π * Bottlenecks.leak d eB B k) (hpU : EU.p = π * Bottlenecks.leak d eU B n) (hd : Monotone d)
    (hπ : 0 < π) (he : eB < eU) (heU : eU ≤ 1) (hB0 : 0 ≤ B) (hk : 0 < k) (hkn : k ≤ n) (hdk : 0 < d (B / k))
    (hH : 0 < H) : M87_3 lB lU ↔ True :=
  iff_true_intro (AIGovernance.run_control_superior EB EU hB hU hpB hpU hd hπ he heU hB0 hk hkn hdk hH)

def M88_1 (l₁ l₂ : C.Law) : Prop := C.Superior l₂ l₁

theorem M88_1_iff (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p) (hp₂ : E₂.p = π * p ^ 2)
    (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) : M88_1 l₁ l₂ ↔ True :=
  iff_true_intro (AIGovernance.independent_evaluator_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw)

def SelfEvalExposure (E₁ E₂ : Concentration.Exposure C) (att : C.State → Prop) (d e : W.Being) : Prop :=
  (∀ s b, E₁.exposed s b ↔ att s ∧ C.bad s d) ∧ (∀ s b, E₂.exposed s b ↔ att s ∧ C.bad s d ∧ C.bad s e)

def M88_1s (l₁ l₂ : C.Law) : Prop := C.Superior l₁ l₂

theorem M88_1s_iff (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ} {d e : W.Being}
    {att : C.State → Prop} (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H))
    (hE : SelfEvalExposure E₁ E₂ att d e) (hT : AIGovernance.BadTogether C d e) (hc : 0 < c) (hp1 : E₁.p < 1) : M88_1s l₁ l₂ ↔ True :=
  iff_true_intro (AIGovernance.self_evaluation_waste E₁ E₂ h₁ h₂ hE.1 hE.2 hT hc hp1)

def M88_3 (lP lV : C.Law) : Prop := C.Superior lP lV ∧ Void lV

theorem M88_3_iff (Z : Catastrophe.Hazard C) {lV lP : C.Law} {g w z : ℝ} {ε : ℕ → ℝ} {σ : ℝ}
    (hL : LongRun.FreshLeaks Z ε) (hσ : 0 < σ) (h : ∀ k, σ ≤ ε k) (hF : Continues C) (hV : LongRun.Leaky Z lV g w)
    (hP : LongRun.Sure C lP z) (hwz : w < z) (hwg : w ≤ g) (hPf : lP ∈ C.feasible) : M88_3 lP lV ↔ True :=
  iff_true_intro (AIGovernance.fixed_evals_rejected Z hL hσ h hF hV hP hwz hwg hPf)

def M88_3m (lV : C.Law) : Prop := C.Justified lV

theorem M88_3m_iff (Z : Catastrophe.Hazard C) {lV lP : C.Law} {g w z : ℝ} {ε : ℕ → ℝ}
    (hL : LongRun.LeakBound Z ε) (hs : Summable ε) (hV : LongRun.Leaky Z lV g w) (hP : LongRun.Sure C lP z)
    (hwg : w ≤ g) (hm : (∑' k, ε k) * (g - w) < g - z) (hVf : lV ∈ C.feasible)
    (only : ∀ l ∈ C.feasible, l = lP ∨ l = lV) : M88_3m lV ↔ True :=
  iff_true_intro (LongRun.justified_of_summable Z hL hs hV hP hwg hm hVf only)

def M91_1 (d : ℝ → ℝ) (e e' B m : ℝ) : Prop := Bottlenecks.leak d e B m ≤ Bottlenecks.leak d e' B m

theorem M91_1_iff {d : ℝ → ℝ} {e e' B m : ℝ} (hd0 : 0 ≤ d (B / m)) (he : e ≤ e') : M91_1 d e e' B m ↔ True :=
  iff_true_intro (AIGovernance.leak_mono_evasion hd0 he)

end Market
end Qual
end Clauses
end Lex
