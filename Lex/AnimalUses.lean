import Lex.Basic

namespace Lex
namespace AnimalUses

open Finset

def netRelief (Nh α Na e L : ℝ) : ℝ := α * Na * e - Nh * L

theorem ban_iff (Nh α Na e L : ℝ) : 0 < netRelief Nh α Na e L ↔ Nh * L < α * Na * e := by
  unfold netRelief; constructor <;> intro h <;> linarith

theorem ban_iff_alpha {Nh α Na e L : ℝ} (hpos : 0 < Na * e) :
    0 < netRelief Nh α Na e L ↔ Nh * L / (Na * e) < α := by
  rw [ban_iff, div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

theorem never_banned_of_nonpos_relief {Nh α Na e L : ℝ} (he : e ≤ 0) (hα : 0 ≤ α) (hN : 0 ≤ Na)
    (hL : 0 ≤ Nh * L) : netRelief Nh α Na e L ≤ 0 := by
  unfold netRelief
  have : α * Na * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hN) he
  linarith

section Uses
variable {ι : Type*} (U : Finset ι) (n : ι → ℝ)

def valueOf (B : Finset ι) : ℝ := ∑ i ∈ B, n i

noncomputable def perUse : ℝ := ∑ i ∈ U, max (n i) 0

theorem perUse_ge_total : valueOf n U ≤ perUse U n :=
  Finset.sum_le_sum fun _ _ => le_max_left _ _

theorem perUse_ge_none : 0 ≤ perUse U n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem perUse_ge_any {B : Finset ι} (hB : B ⊆ U) : valueOf n B ≤ perUse U n := by
  unfold valueOf perUse
  calc ∑ i ∈ B, n i ≤ ∑ i ∈ B, max (n i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ U, max (n i) 0 := Finset.sum_le_sum_of_subset_of_nonneg hB fun i _ _ => le_max_right _ _

theorem perUse_gt_total {j : ι} (hj : j ∈ U) (hneg : n j < 0) : valueOf n U < perUse U n :=
  Finset.sum_lt_sum (fun _ _ => le_max_left _ _) ⟨j, hj, lt_of_lt_of_le hneg (le_max_right _ _)⟩

theorem total_not_chosen (h : perUse U n ≤ valueOf n U) : ∀ i ∈ U, 0 ≤ n i := by
  intro i hi
  by_contra hneg
  exact absurd h (not_le.2 (perUse_gt_total U n hi (not_le.1 hneg)))

theorem perUse_eq_total (h : ∀ i ∈ U, 0 ≤ n i) : perUse U n = valueOf n U :=
  Finset.sum_congr rfl fun i hi => max_eq_left (h i hi)

end Uses

def farm_relief (z u : ℝ) : ℝ := z - u

theorem farm_never_banned {Nh α Na L z u : ℝ} (hu : z ≤ u) (hα : 0 ≤ α) (hN : 0 ≤ Na) (hL : 0 ≤ Nh * L) :
    netRelief Nh α Na (farm_relief z u) L ≤ 0 :=
  never_banned_of_nonpos_relief (by unfold farm_relief; linarith) hα hN hL

theorem farm_ban_iff {Nh α Na L z u : ℝ} (hαN : 0 < α * Na) :
    0 < netRelief Nh α Na (farm_relief z u) L ↔ u < z - Nh * L / (α * Na) := by
  rw [ban_iff, farm_relief]
  have key : Nh * L / (α * Na) < z - u ↔ Nh * L < (z - u) * (α * Na) := div_lt_iff₀ hαN
  constructor
  · intro h
    have : Nh * L / (α * Na) < z - u := key.2 (by nlinarith)
    linarith
  · intro h
    have := key.1 (by linarith)
    nlinarith

def cull_relief (d s : ℝ) : ℝ := d - s

theorem cull_never_banned {Nh α Na L d s : ℝ} (hds : d ≤ s) (hα : 0 ≤ α) (hN : 0 ≤ Na) (hL : 0 ≤ Nh * L) :
    netRelief Nh α Na (cull_relief d s) L ≤ 0 :=
  never_banned_of_nonpos_relief (by unfold cull_relief; linarith) hα hN hL

end AnimalUses
end Lex
