import Lex.Succession
import Lex.PropertyII
import Lex.RankFree
import Lex.HumanRights
import Lex.Immigration

open Finset Filter

namespace Lex
namespace CivilItems

section Entrench

theorem entrenched_best_iff (f : ℕ → ℝ) :
    (∀ K N, K ≤ N → ∑ t ∈ range K, f t ≤ ∑ t ∈ range N, f t) ↔ ∀ t, 0 ≤ f t := by
  constructor
  · intro h t
    have := h t (t + 1) (Nat.le_succ t)
    rw [Finset.sum_range_succ] at this
    linarith
  · intro h K N hKN
    rw [← Finset.sum_range_add_sum_Ico f hKN]
    have : 0 ≤ ∑ t ∈ Ico K N, f t := Finset.sum_nonneg fun t _ => h t
    linarith

theorem V20_5 {v c : ℕ → ℝ} {T0 : ℕ} :
    ((∀ t, T0 ≤ t → c t ≤ v t) → ∀ N,
        ∑ t ∈ range (min T0 N), (v t - c t) ≤ ∑ t ∈ range N, (v t - c t)) ∧
    ((∀ t, T0 ≤ t → v t ≤ c t) → ∀ {N t1 : ℕ}, T0 ≤ t1 → t1 < N → v t1 < c t1 →
        ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t)) ∧
    ((∀ K N, K ≤ N → ∑ t ∈ range K, (v t - c t) ≤ ∑ t ∈ range N, (v t - c t)) ↔ ∀ t, c t ≤ v t) := by
  refine ⟨fun hk N => Succession.protective_restriction_kept hk N,
    fun hl _ _ h1 h1N hlt => PropertyII.terminate_at_lapse_gt hl h1 h1N hlt, ?_⟩
  rw [entrenched_best_iff (fun t => v t - c t)]
  exact forall_congr' fun t => sub_nonneg

end Entrench

section Refusal

open Classical HybridRisk

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem V120_4 (hcap : ∀ b, cap b) (b₀ : W.Being) {wL wC : C.State → W.Being → ℝ} {m ρ Δ D r : ℝ}
    (hGR_C : ∀ a, ex C wC a = m) (hGR_L : ∀ a, ex C wL a = m + ρ * (Δ - D) + r) :
    (PrefersH C cap wL wC ↔ ρ * D ≤ ρ * Δ + r) ∧ (SuperiorH C cap wC wL ↔ ρ * Δ + r < ρ * D) := by
  refine ⟨RankFree.refusal_alike_iff hcap b₀ hGR_C hGR_L, ?_⟩
  rw [CompelledDonation.alike_superior_iff hcap b₀ hGR_C hGR_L]
  constructor <;> intro h <;> nlinarith

end Refusal

section Transfer

open Contract

theorem transfer_moves_danger {ρ H g : ℝ} (hg : 0 < g) : Immigration.removalValue 0 ρ H g < 0 :=
  Immigration.removal_displaces hg

variable {W : World} {C : Contract W}

theorem transfer_refused_veiled {lT lD : C.Law} (hDom : lD ∈ C.feasible)
    (hDM : ∀ s a, C.suffering lD s a ≤ C.suffering lT s a) {s : C.State} {b : W.Being}
    (hSpare : C.suffering lD s b < C.suffering lT s b) (hnc : ¬ C.consents lT s b) :
    ¬ Contract.VeiledProtects C lT :=
  HumanRights.return_fails_veiled hDom hDM hSpare hnc

theorem transfer_refused_exAnte {lT lD : C.Law} (hDom : lD ∈ C.feasible) {s : C.State} {b : W.Being}
    (hSpare : C.suffering lD s b < C.suffering lT s b) (hnc : ¬ C.consents lT s b)
    (hexp : C.expWelfare lT b < C.expWelfare lD b)
    (hDMe : ∀ a, expSuffering C lD a < expSuffering C lT b) : ¬ ProtectsExAnte C lT :=
  HumanRights.return_fails_step0 hDom hSpare hnc hexp hDMe

end Transfer

end CivilItems
end Lex
