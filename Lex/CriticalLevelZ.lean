import Lex.CoreExtPopulation
import Lex.VeilRanked

open Finset Filter

namespace Lex
namespace CriticalLevelZ

open Classical CoreExtPopulation

variable {W : World} {C : Contract W}

theorem value_sub_create (P : Pop C) {lC lN : C.Law} {j : W.Being} {u : ℝ} (hC : P.ex lC j) (hN : ¬ P.ex lN j)
    (hu : ∀ s, C.welfare lC s j = u) (hrest : ∀ s b, b ≠ j → P.ew lC s b = P.ew lN s b) {T : ℕ}
    (hT : W.gen j ≤ T) (φ : ℝ → ℝ) :
    P.value T φ lC - P.value T φ lN = C.chance j * (∑ s ∈ C.states, C.prob s) * (φ u - φ P.z) := by
  unfold Pop.value
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j (W.mem_upto.2 hT)]
  · have h1 : P.ew lC s j = u := by simp [Pop.ew, hC, hu s]
    have h2 : P.ew lN s j = P.z := by simp [Pop.ew, hN]
    rw [h1, h2]; ring
  · intro b _ hb
    rw [hrest s b hb]; ring

theorem create_iff_level (P : Pop C) {lC lN : C.Law} {j : W.Being} {u : ℝ} (hC : P.ex lC j) (hN : ¬ P.ex lN j)
    (hu : ∀ s, C.welfare lC s j = u) (hrest : ∀ s b, b ≠ j → P.ew lC s b = P.ew lN s b) {T : ℕ}
    (hT : W.gen j ≤ T) (hS : C.states.Nonempty) {φ : ℝ → ℝ} (hφ : StrictMono φ) :
    P.value T φ lN ≤ P.value T φ lC ↔ P.z ≤ u := by
  have e := value_sub_create P hC hN hu hrest hT φ
  have hm : 0 < C.chance j * ∑ s ∈ C.states, C.prob s :=
    mul_pos (C.chance_pos j) (Finset.sum_pos (fun s _ => C.prob_pos s) hS)
  constructor
  · intro h
    by_contra hz
    rw [not_le] at hz
    have : φ u - φ P.z < 0 := sub_neg.2 (hφ hz)
    have : C.chance j * (∑ s ∈ C.states, C.prob s) * (φ u - φ P.z) < 0 := mul_neg_of_pos_of_neg hm this
    linarith
  · intro h
    have : 0 ≤ C.chance j * (∑ s ∈ C.states, C.prob s) * (φ u - φ P.z) :=
      mul_nonneg hm.le (sub_nonneg.2 (hφ.monotone h))
    linarith

def EZ (P : Pop C) (n₀ : ℝ) : Prop := P.z = n₀

theorem no_sadistic_at_neutral {φ : ℝ → ℝ} (hφ : StrictMono φ) {ω : ℝ} (hω : 0 < ω) (n₀ : ℝ) :
    ¬ (∃ e, n₀ < e ∧ ∀ d, ∃ m : ℕ, (m : ℝ) * (ω * (φ e - φ n₀)) < ω * (φ d - φ n₀)) := by
  rintro ⟨e, he, h⟩
  obtain ⟨m, hm⟩ := h n₀
  have : 0 ≤ (m : ℝ) * (ω * (φ e - φ n₀)) :=
    mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hω.le (sub_nonneg.2 (hφ he).le))
  simp at hm
  linarith

theorem repugnant_at_neutral {φ : ℝ → ℝ} (hφ : StrictMono φ) {ω : ℝ} (hω : 0 < ω) (n₀ : ℝ) :
    ∀ e, n₀ < e → ∀ V, ∃ m : ℕ, V < m * (ω * (φ e - φ n₀)) := by
  rcases Population.repugnant_or_sadistic hφ hω n₀ n₀ with h | h
  · exact h
  · exact absurd h (no_sadistic_at_neutral hφ hω n₀)

theorem mandate_at_neutral_iff {a c u n₀ : ℝ} (hc : 0 ≤ c) (hz : n₀ ≤ a - c) :
    (∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ VeilRanked.mandateGap φ a c u n₀) ↔ c ≤ u - n₀ := by
  rw [VeilRanked.mandate_iff hc hz]; constructor <;> intro h <;> linarith

theorem ccprime_at_neutral {a c u n₀ : ℝ} (hc : 0 ≤ c) (hz : n₀ ≤ a - c) (hsur : c ≤ u - n₀) :
    ¬ (u < n₀ + c) ∧ ∀ φ : ℝ → ℝ, Chooser φ → 0 ≤ VeilRanked.mandateGap φ a c u n₀ :=
  ⟨by linarith, (mandate_at_neutral_iff hc hz).2 hsur⟩

theorem ban_iff_dread (q ts g b c ρ δ : ℝ) :
    q * (ts * g - (1 + b) * c) ≤ ρ * (q * ts * g) + δ ↔ q * (ts * g * (1 - ρ) - (1 + b) * c) ≤ δ := by
  constructor <;> intro h <;> nlinarith

theorem ban_without_dread {q ts g b c ρ δ : ℝ} (hq : 0 ≤ q) (hg : 0 ≤ ts * g) (hb : 0 ≤ (1 + b) * c)
    (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) : q * (ts * g - (1 + b) * c) ≤ ρ * (q * ts * g) + δ := by
  rw [ban_iff_dread]
  have : ts * g * (1 - ρ) - (1 + b) * c ≤ 0 := by nlinarith
  nlinarith

theorem dread_needed {q ts g b c ρ δ : ℝ} (hq : 0 < q) (hgap : (1 + b) * c < ts * g * (1 - ρ))
    (hδ : δ < q * (ts * g * (1 - ρ) - (1 + b) * c)) :
    0 < q * (ts * g * (1 - ρ) - (1 + b) * c) ∧ ¬ (q * (ts * g - (1 + b) * c) ≤ ρ * (q * ts * g) + δ) := by
  refine ⟨mul_pos hq (by linarith), fun h => ?_⟩
  rw [ban_iff_dread] at h
  linarith

theorem farm_relief_neutral (u : ℝ) : (0 : ℝ) - u = -u := by ring

theorem farm_ban_needs_negative {u : ℝ} : 0 < (0 : ℝ) - u ↔ u < 0 := by constructor <;> intro h <;> linarith

end CriticalLevelZ
end Lex
