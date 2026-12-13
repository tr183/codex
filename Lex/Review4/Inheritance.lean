/-
Lex.Review4.Inheritance: an outside review's finite-family inheritance example, machine-checked (Article X8(2)(d)).

The outside review of 13 December 2026 asked that the equal-standing example behind the lower end of the inheritance
rate be stated on Lex.BequestFinite's own definitions, and that the Pareto comparison (Lex.TaxGaps2) be kept apart
from the comparison by every chooser. Here it is, on `heirS`, `giverS` and `eqGift` themselves (not on a reduced
formula): two families (`Fin 2`), responsive capacities `1` and `11/10` (`kcap`, mean `21/20`), altruism `β = 1`, no
non-responsive estate (`A0`, so the rate `σ` on it plays no part; it is set to `0`), the rebate shared equally between
the two heirs (`θ = 1 − 1/2 = 1/2`), the gifts the equilibrium ones (`eqGift`).

The four positions (each heir, each giver) at the rates `−10` and `−2` (`at_minus_ten`, `at_minus_two`):

| rate | heir 0 | heir 1 | giver 0 | giver 1 |
|---|---|---|---|---|
| `−10` | `3` | `48/5` | `−15` | `−51/5` |
| `−2` | `9/5` | `12/5` | `−1/5` | `1/5` |

These are the reviewer's numbers.

(a) **Both heirs lose** going from `−10` to `−2` (`heirs_lose`). So the move is not a Pareto improvement, and
`TaxGaps2.undominated_low_rates`, whose hypotheses hold here (`pareto_instance`), stays true: no Pareto argument
fixes the lower end.

(b) **Every chooser weakly prefers `−2`** (`every_chooser_prefers`): the mean of the four positions at `−10` is
`−63/20` (`mean_minus_ten`), and every position at `−2` is at least that (`above_old_mean`); so for a nondecreasing
concave `φ`, by Jensen (`Contract.jensen_pool`) and monotonicity, `∑ φ(old) ≤ 4 φ(−63/20) ≤ ∑ φ(new)`. The
utilitarian (`id`) prefers `−2` strictly (`utilitarian_strict`: totals `−63/5` and `21/5`), so `−2` is better than
`−10` behind the veil in the core's sense of superiority, though not in Pareto's (`veil_not_pareto`).

Scope (clean: real numbers, no `Contract`): the four positions are given equal chances; no core contract with a rate
menu, generation constraints and outsiders is built here, and the module claims none.
-/
import Lex.TaxGaps2

open Finset

namespace Lex.Review4.Inheritance

open BequestFinite

/-- The two families' responsive capacities, `1` and `11/10`. -/
noncomputable def kcap : Fin 2 → ℝ := ![1, 11 / 10]

/-- No non-responsive estate. -/
def A0 : Fin 2 → ℝ := fun _ => 0

/-- Heir `i`'s welfare at the rate `τ`: Lex.BequestFinite's `heirS` at the equilibrium gifts, `β = 1`, `σ = 0`. -/
noncomputable def heir (τ : ℝ) (i : Fin 2) : ℝ := heirS A0 (eqGift kcap 1 τ) 0 τ i

/-- Giver `i`'s welfare at the rate `τ`: Lex.BequestFinite's `giverS` at the equilibrium gifts. -/
noncomputable def giver (τ : ℝ) (i : Fin 2) : ℝ := giverS A0 kcap (eqGift kcap 1 τ) 1 0 τ i

/-- The four positions behind the veil: heir 0, heir 1, giver 0, giver 1. -/
noncomputable def pos (τ : ℝ) : Fin 4 → ℝ := ![heir τ 0, heir τ 1, giver τ 0, giver τ 1]

theorem kcap_nonneg (j : Fin 2) : 0 ≤ kcap j := by
  fin_cases j <;> norm_num [kcap]

/-- The mean capacity is `21/20`. -/
theorem avg_kcap : MarketFailures.avg kcap = 21 / 20 := by
  simp only [MarketFailures.avg, Fin.sum_univ_two, Fintype.card_fin, kcap]
  norm_num

theorem avg_A0 : MarketFailures.avg A0 = 0 := by
  simp [MarketFailures.avg, A0]

/-- Each heir's welfare is Lex.BequestFinite's `heirE` with `θ = 1/2` and the mean capacity `21/20`. -/
theorem heir_eq (τ : ℝ) (i : Fin 2) : heir τ i = heirE (1 / 2) 0 (kcap i) 0 (21 / 20) 1 0 τ := by
  unfold heir
  rw [heirS_eq, avg_kcap, avg_A0, Fintype.card_fin]
  norm_num [A0]

/-- Each giver's welfare is Lex.BequestFinite's `giverE` with `θ = 1/2` and the mean capacity `21/20`. -/
theorem giver_eq (τ : ℝ) (i : Fin 2) : giver τ i = giverE (1 / 2) 0 (kcap i) 0 (21 / 20) 1 0 τ := by
  unfold giver
  rw [giverS_eq _ _ kcap_nonneg, avg_kcap, avg_A0, Fintype.card_fin]
  norm_num [A0]

/-- **The four positions at the rate `−10`**: heirs `3` and `48/5`, givers `−15` and `−51/5`. -/
theorem at_minus_ten :
    heir (-10) 0 = 3 ∧ heir (-10) 1 = 48 / 5 ∧ giver (-10) 0 = -15 ∧ giver (-10) 1 = -51 / 5 := by
  simp only [heir_eq, giver_eq, giverE, heirE, kcap]
  norm_num

/-- **The four positions at the rate `−2`**: heirs `9/5` and `12/5`, givers `−1/5` and `1/5`. -/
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

/-- **(a) Both heirs lose going from `−10` to `−2`** (clean): `9/5 < 3` and `12/5 < 48/5`. The move is no Pareto
improvement. -/
theorem heirs_lose : heir (-2) 0 < heir (-10) 0 ∧ heir (-2) 1 < heir (-10) 1 := by
  obtain ⟨a0, a1, -, -⟩ := at_minus_ten
  obtain ⟨b0, b1, -, -⟩ := at_minus_two
  rw [a0, a1, b0, b1]
  norm_num

/-- The example satisfies the hypotheses of `TaxGaps2.undominated_low_rates` (heir 1 above the mean capacity, heir 0
below it, the rate `−10` at or below heir 0's peak), which therefore applies to it: one of the two heirs loses. -/
theorem pareto_instance :
    heirE (1 / 2) 0 (kcap 1) 0 (21 / 20) 1 0 (-2) < heirE (1 / 2) 0 (kcap 1) 0 (21 / 20) 1 0 (-10) ∨
      heirE (1 / 2) 0 (kcap 0) 0 (21 / 20) 1 0 (-2) < heirE (1 / 2) 0 (kcap 0) 0 (21 / 20) 1 0 (-10) :=
  TaxGaps2.undominated_low_rates (by norm_num) (by norm_num) (by norm_num) (by norm_num [kcap])
    (by norm_num [kcap]) (by norm_num [kcap]) (by norm_num) (by norm_num [kcap]) (by norm_num) (by norm_num)

/-- The mean of the four positions at `−10` is `−63/20`. -/
theorem mean_minus_ten : (∑ j, pos (-10) j) / 4 = -63 / 20 := by
  rw [pos_minus_ten, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Every position at `−2` is at least the mean `−63/20` of the positions at `−10`. -/
theorem above_old_mean (j : Fin 4) : -63 / 20 ≤ pos (-2) j := by
  rw [pos_minus_two]
  fin_cases j <;> norm_num

/-- **(b) Every chooser weakly prefers `−2` to `−10`** (clean, equal chances): for every nondecreasing concave `φ`,
`∑ φ(positions at −10) ≤ ∑ φ(positions at −2)`. Jensen gives the left side at most `4 φ(−63/20)`, and monotonicity
gives each term on the right at least `φ(−63/20)`. -/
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

/-- **The utilitarian prefers `−2` strictly**: the totals are `−63/5` at `−10` and `21/5` at `−2`. -/
theorem utilitarian_strict : ∑ j, id (pos (-10) j) < ∑ j, id (pos (-2) j) := by
  rw [pos_minus_ten, pos_minus_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- **Superior behind the veil, not a Pareto improvement**: every chooser weakly prefers `−2`, the utilitarian
strictly, and yet both heirs are worse off at `−2`. The Pareto statement of Lex.TaxGaps2 and the comparison by every
chooser answer different questions. -/
theorem veil_not_pareto :
    (∀ φ, Chooser φ → ∑ j, φ (pos (-10) j) ≤ ∑ j, φ (pos (-2) j)) ∧
      (∃ φ, Chooser φ ∧ ∑ j, φ (pos (-10) j) < ∑ j, φ (pos (-2) j)) ∧
      heir (-2) 0 < heir (-10) 0 ∧ heir (-2) 1 < heir (-10) 1 :=
  ⟨fun _ hφ => every_chooser_prefers hφ, ⟨id, chooser_id, utilitarian_strict⟩, heirs_lose⟩

end Lex.Review4.Inheritance
