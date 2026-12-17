import Lex.TaxGaps2

open Finset

namespace Lex.InheritanceNotPareto

open BequestFinite

noncomputable def kcap : Fin 2 → ℝ := ![1, 11 / 10]

def A0 : Fin 2 → ℝ := fun _ => 0

noncomputable def heir (τ : ℝ) (i : Fin 2) : ℝ := heirS A0 (eqGift kcap 1 τ) 0 τ i

noncomputable def giver (τ : ℝ) (i : Fin 2) : ℝ := giverS A0 kcap (eqGift kcap 1 τ) 1 0 τ i

noncomputable def pos (τ : ℝ) : Fin 4 → ℝ := ![heir τ 0, heir τ 1, giver τ 0, giver τ 1]

theorem kcap_nonneg (j : Fin 2) : 0 ≤ kcap j := by
  fin_cases j <;> norm_num [kcap]

theorem avg_kcap : MarketFailures.avg kcap = 21 / 20 := by
  simp only [MarketFailures.avg, Fin.sum_univ_two, Fintype.card_fin, kcap]
  norm_num

theorem avg_A0 : MarketFailures.avg A0 = 0 := by
  simp [MarketFailures.avg, A0]

theorem heir_eq (τ : ℝ) (i : Fin 2) : heir τ i = heirE (1 / 2) 0 (kcap i) 0 (21 / 20) 1 0 τ := by
  unfold heir
  rw [heirS_eq, avg_kcap, avg_A0, Fintype.card_fin]
  norm_num [A0]

theorem giver_eq (τ : ℝ) (i : Fin 2) : giver τ i = giverE (1 / 2) 0 (kcap i) 0 (21 / 20) 1 0 τ := by
  unfold giver
  rw [giverS_eq _ _ kcap_nonneg, avg_kcap, avg_A0, Fintype.card_fin]
  norm_num [A0]

theorem at_minus_ten :
    heir (-10) 0 = 3 ∧ heir (-10) 1 = 48 / 5 ∧ giver (-10) 0 = -15 ∧ giver (-10) 1 = -51 / 5 := by
  simp only [heir_eq, giver_eq, giverE, heirE, kcap]
  norm_num

theorem at_minus_two :
    heir (-2) 0 = 9 / 5 ∧ heir (-2) 1 = 12 / 5 ∧ giver (-2) 0 = -1 / 5 ∧ giver (-2) 1 = 1 / 5 := by
  simp only [heir_eq, giver_eq, giverE, heirE, kcap]
  norm_num

theorem pos_minus_ten : pos (-10) = ![3, 48 / 5, -15, -51 / 5] := by
  obtain ⟨h0, h1, g0, g1⟩ := at_minus_ten
  simp only [pos, h0, h1, g0, g1]

theorem pos_minus_two : pos (-2) = ![9 / 5, 12 / 5, -1 / 5, 1 / 5] := by
  obtain ⟨h0, h1, g0, g1⟩ := at_minus_two
  simp only [pos, h0, h1, g0, g1]

theorem heirs_lose : heir (-2) 0 < heir (-10) 0 ∧ heir (-2) 1 < heir (-10) 1 := by
  obtain ⟨a0, a1, -, -⟩ := at_minus_ten
  obtain ⟨b0, b1, -, -⟩ := at_minus_two
  rw [a0, a1, b0, b1]
  norm_num

theorem pareto_instance :
    heirE (1 / 2) 0 (kcap 1) 0 (21 / 20) 1 0 (-2) < heirE (1 / 2) 0 (kcap 1) 0 (21 / 20) 1 0 (-10) ∨
      heirE (1 / 2) 0 (kcap 0) 0 (21 / 20) 1 0 (-2) < heirE (1 / 2) 0 (kcap 0) 0 (21 / 20) 1 0 (-10) :=
  TaxGaps2.undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num [kcap])
    (by norm_num [kcap]) (by norm_num [kcap]) (by norm_num) (by norm_num [kcap]) (by norm_num) (by norm_num)

theorem mean_minus_ten : (∑ j, pos (-10) j) / 4 = -63 / 20 := by
  rw [pos_minus_ten, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem above_old_mean (j : Fin 4) : -63 / 20 ≤ pos (-2) j := by
  rw [pos_minus_two]
  fin_cases j <;> norm_num

theorem every_chooser_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ j, φ (pos (-10) j) ≤ ∑ j, φ (pos (-2) j) := by
  have hJ := Contract.jensen_pool (J := (univ : Finset (Fin 4))) univ_nonempty hφ.2 (pos (-10))
  have hc : ((univ : Finset (Fin 4)).card : ℝ) = 4 := by simp
  rw [hc, mean_minus_ten] at hJ
  have hm : ∑ _j : Fin 4, φ (-63 / 20) ≤ ∑ j, φ (pos (-2) j) :=
    sum_le_sum fun j _ => hφ.1 (above_old_mean j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  push_cast at hm
  linarith

theorem utilitarian_strict : ∑ j, id (pos (-10) j) < ∑ j, id (pos (-2) j) := by
  rw [pos_minus_ten, pos_minus_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem veil_not_pareto :
    (∀ φ, Chooser φ → ∑ j, φ (pos (-10) j) ≤ ∑ j, φ (pos (-2) j)) ∧
      (∃ φ, Chooser φ ∧ ∑ j, φ (pos (-10) j) < ∑ j, φ (pos (-2) j)) ∧
      heir (-2) 0 < heir (-10) 0 ∧ heir (-2) 1 < heir (-10) 1 :=
  ⟨fun _ hφ => every_chooser_prefers hφ, ⟨id, chooser_id, utilitarian_strict⟩, heirs_lose⟩

end Lex.InheritanceNotPareto
