import Lex.ReferencePoint

open Finset

namespace Lex.ReferencePoint

variable {ι : Type*} [Fintype ι]

noncomputable def totalK (φ : ℝ → ℝ) (κ : ι → ℝ) (r a : ι → ℝ) : ℝ := ∑ i, φ (felt (κ i) (r i) (a i))

omit [Fintype ι] in
theorem feltK_nonhuman {human : ι → Prop} {κ : ι → ℝ} (hHUM : ∀ i, ¬ human i → κ i = 1) {i : ι}
    (hi : ¬ human i) (r x : ℝ) : felt (κ i) r x = x := by
  rw [hHUM i hi, felt_one]

theorem totalK_no_human {human : ι → Prop} {κ : ι → ℝ} (hHUM : ∀ i, ¬ human i → κ i = 1)
    (hnone : ∀ i, ¬ human i) (φ : ℝ → ℝ) (r a : ι → ℝ) : totalK φ κ r a = ∑ i, φ (a i) := by
  unfold totalK
  exact Finset.sum_congr rfl fun i _ => by rw [feltK_nonhuman hHUM (hnone i)]

omit [Fintype ι] in

theorem frame_needs_human_loser {κ : ι → ℝ} (φ : ℝ → ℝ) {i : ι} (hi : κ i = 1) (r r' a : ι → ℝ) :
    φ (felt (κ i) (r i) (a i)) = φ (felt (κ i) (r' i) (a i)) := by
  rw [hi, felt_one, felt_one]

theorem pe_typed (φ : ℝ → ℝ) (κ : ι → ℝ) (a : ι → ℝ) : totalK φ κ a a = ∑ i, φ (a i) := by
  simp [totalK, felt_self]

theorem swap_reverses_typed {φ : ℝ → ℝ} (hφ : StrictMono φ) {κ : Fin 2 → ℝ} (h0 : 1 < κ 0) (h1 : 1 < κ 1) :
    totalK φ κ swapA swapB < totalK φ κ swapA swapA ∧ totalK φ κ swapB swapA < totalK φ κ swapB swapB := by
  simp only [totalK, swapA, swapB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [felt_self, felt_self, felt_self, felt_self,
    felt_of_le (by norm_num : (0 : ℝ) ≤ 1), felt_of_ge (by norm_num : (0 : ℝ) ≤ 1),
    felt_of_ge (by norm_num : (0 : ℝ) ≤ 1), felt_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have ha : φ (0 - (κ 1 - 1) * (1 - 0)) < φ 0 := hφ (by linarith)
  have hb : φ (0 - (κ 0 - 1) * (1 - 0)) < φ 0 := hφ (by linarith)
  constructor <;> linarith

theorem swap_tie_of_loser_nonhuman (φ : ℝ → ℝ) {κ : Fin 2 → ℝ} (h1 : κ 1 = 1) :
    totalK φ κ swapA swapB = totalK φ κ swapA swapA := by
  simp only [totalK, swapA, swapB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, felt_one, felt_self, felt_self, felt_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  ring

theorem no_reversal_typed {φ : ℝ → ℝ} (hφ : Monotone φ) {κ : ι → ℝ} {μ H : ℝ} (hκ : ∀ i, 1 ≤ κ i) (hμ : 0 ≤ μ)
    {s a r : ι → ℝ} (hr : ∀ i, min (a i) (s i) ≤ r i) (hr' : ∀ i, r i ≤ max (a i) (s i))
    (hadopt : ∑ i, φ (val (κ i) μ H (s i) (s i)) < ∑ i, φ (val (κ i) μ H (s i) (a i))) :
    ∑ i, φ (val (κ i) μ H (r i) (s i)) < ∑ i, φ (val (κ i) μ H (r i) (a i)) :=
  calc ∑ i, φ (val (κ i) μ H (r i) (s i)) ≤ ∑ i, φ (val (κ i) μ H (s i) (s i)) :=
        Finset.sum_le_sum fun i _ => hφ (revert_le (hκ i) hμ (r i) (s i))
    _ < ∑ i, φ (val (κ i) μ H (s i) (a i)) := hadopt
    _ ≤ ∑ i, φ (val (κ i) μ H (r i) (a i)) :=
        Finset.sum_le_sum fun i _ => hφ (stay_ge (hκ i) hμ (hr i) (hr' i))

theorem adopt_iff_typed (κ : ι → ℝ) (μ H : ℝ) (s a : ι → ℝ) :
    ∑ i, val (κ i) μ H (s i) (s i) < ∑ i, val (κ i) μ H (s i) (a i) ↔
      ∑ i, (κ i - 1) * μ * max 0 (s i - a i) < H * ∑ i, (a i - s i) := by
  have h : ∑ i, val (κ i) μ H (s i) (a i) - ∑ i, val (κ i) μ H (s i) (s i) =
      H * ∑ i, (a i - s i) - ∑ i, (κ i - 1) * μ * max 0 (s i - a i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_self]; unfold val; ring
  constructor <;> intro h' <;> linarith

theorem premium_humans_only {human : ι → Prop} [DecidablePred human] {κ : ι → ℝ}
    (hHUM : ∀ i, ¬ human i → κ i = 1) (μ : ℝ) (s a : ι → ℝ) :
    ∑ i, (κ i - 1) * μ * max 0 (s i - a i) =
      ∑ i ∈ univ.filter human, (κ i - 1) * μ * max 0 (s i - a i) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [hHUM i h]; ring

end Lex.ReferencePoint
