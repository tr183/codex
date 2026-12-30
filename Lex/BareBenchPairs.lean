import Lex.BareCaseMore

namespace Lex.BareBenchPairs

open Finset Classical

section Count

variable {Ω ι : Type*} [Fintype ι] {S : Finset Ω} {μ : Ω → ℝ} {err : Ω → ι → Prop} {k : ℕ} {c : ℝ}

omit [Fintype ι] in

theorem pairs_ge {A : Finset ι} (h : k + 1 ≤ A.card) : (k + 1) * k ≤ A.offDiag.card := by
  rw [Finset.offDiag_card]
  have : (k + 1) * k + A.card ≤ A.card * A.card := by nlinarith
  omega

theorem bench_errs_le (hμ : ∀ ω ∈ S, 0 ≤ μ ω) (hn : Fintype.card ι = 2 * k + 1) (hk : 1 ≤ k)
    (h : ∀ i j, i ≠ j → ∑ ω ∈ S with err ω i ∧ err ω j, μ ω ≤ c) :
    (k + 1) * ∑ ω ∈ S with k + 1 ≤ (univ.filter (err ω)).card, μ ω ≤ 2 * (2 * k + 1) * c := by
  have h1 : ((k + 1) * k : ℝ) * ∑ ω ∈ S with k + 1 ≤ (univ.filter (err ω)).card, μ ω ≤
      ∑ ω ∈ S, μ ω * ((univ.filter (err ω)).offDiag.card : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun ω hω => ?_
    split_ifs with hm
    · have : (((k + 1) * k : ℕ) : ℝ) ≤ ((univ.filter (err ω)).offDiag.card : ℝ) := by exact_mod_cast pairs_ge hm
      push_cast at this
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left this (hμ ω hω)
    · exact mul_nonneg (hμ ω hω) (Nat.cast_nonneg _)
  have h2 : ∀ ω, ((univ.filter (err ω)).offDiag.card : ℝ) = ∑ p ∈ (univ : Finset ι).offDiag, if err ω p.1 ∧ err ω p.2 then (1 : ℝ) else 0 := fun ω => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h3 : ∑ ω ∈ S, μ ω * ((univ.filter (err ω)).offDiag.card : ℝ) =
      ∑ p ∈ (univ : Finset ι).offDiag, ∑ ω ∈ S with err ω p.1 ∧ err ω p.2, μ ω := by
    simp only [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  have h4 : ∑ p ∈ (univ : Finset ι).offDiag, ∑ ω ∈ S with err ω p.1 ∧ err ω p.2, μ ω ≤ ((2 * k + 1) * (2 * k) : ℝ) * c := by
    refine (Finset.sum_le_card_nsmul _ _ c fun p hp => h p.1 p.2 (Finset.mem_offDiag.1 hp).2.2).trans (le_of_eq ?_)
    rw [Finset.offDiag_card, Finset.card_univ, hn, nsmul_eq_mul]
    congr 1
    have : (2 * k + 1) * (2 * k + 1) - (2 * k + 1) = (2 * k + 1) * (2 * k) := by
      rw [show (2 * k + 1) * (2 * k + 1) = (2 * k + 1) * (2 * k) + (2 * k + 1) by ring, Nat.add_sub_cancel]
    rw [this]; push_cast; ring
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h5 := (h1.trans h3.le).trans h4
  have h6 : (k : ℝ) * ((k + 1) * ∑ ω ∈ S with k + 1 ≤ (univ.filter (err ω)).card, μ ω) ≤ k * (2 * (2 * k + 1) * c) := by nlinarith
  exact le_of_mul_le_mul_left h6 hk0

end Count

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

theorem bench_helps {F : C.State → Prop} {err : C.State → ι → Prop} {k : ℕ} (hn : Fintype.card ι = 2 * k + 1) (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ i j, i ≠ j → Checks.mass C (fun s => err s i ∧ err s j) ≤ c) (hc : 2 * (2 * k + 1) * c < (k + 1) * Checks.mass C F) :
    0 < Checks.mass C (fun s => F s ∧ ¬ k + 1 ≤ (univ.filter (err s)).card) - Checks.mass C (fun s => ¬ F s ∧ k + 1 ≤ (univ.filter (err s)).card) := by
  rw [BareCaseMore.review_helps_iff F fun s => k + 1 ≤ (univ.filter (err s)).card]
  have h1 : (k + 1) * Checks.mass C (fun s => k + 1 ≤ (univ.filter (err s)).card) ≤ 2 * (2 * k + 1) * c := by
    have h2 := bench_errs_le (S := C.states) (μ := C.prob) (err := err) (c := c) (fun s _ => (C.prob_pos s).le) hn hk fun i j hij => by
      have := h i j hij
      unfold Checks.mass at this
      convert this
    unfold Checks.mass
    convert h2
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  exact lt_of_mul_lt_mul_left (h1.trans_lt hc) hk0.le

theorem quarter_enough {k : ℕ} {c e : ℝ} (hc0 : 0 ≤ c) (h : 4 * c < e) : 2 * (2 * k + 1) * c < (k + 1) * e := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem numbers : (2 * ∑ ω ∈ (univ : Finset (Fin 4)) with 2 ≤ (univ.filter fun i : Fin 3 =>
      (ω = 0 ∧ i ≠ 2) ∨ (ω = 1 ∧ i ≠ 1) ∨ (ω = 2 ∧ i ≠ 0) ∨ (ω = 3 ∧ i = 0)).card, (![2, 2, 2, 94] : Fin 4 → ℝ) ω = 2 * (2 * 1 + 1) * 2) ∧
    2 * (2 * 1 + 1) * 2 < 2 * (10 : ℝ) := by
  constructor
  · have : (univ : Finset (Fin 4)).filter (fun ω => 2 ≤ (univ.filter fun i : Fin 3 =>
      (ω = 0 ∧ i ≠ 2) ∨ (ω = 1 ∧ i ≠ 1) ∨ (ω = 2 ∧ i ≠ 0) ∨ (ω = 3 ∧ i = 0)).card) = {0, 1, 2} := by
      ext ω; fin_cases ω <;> simp <;> decide
    rw [this]
    norm_num [Matrix.cons_val]
  · norm_num

end Lex.BareBenchPairs

#print axioms Lex.BareBenchPairs.bench_errs_le
#print axioms Lex.BareBenchPairs.bench_helps
#print axioms Lex.BareBenchPairs.quarter_enough
#print axioms Lex.BareBenchPairs.numbers
