import Lex.ArchitectureAxioms

open Finset

namespace Lex.OrderWeights

open Lex.ArchitectureAxioms

variable {n : ℕ} {α : Type*}

def score (pr : α → Finset (Fin n)) (w : Fin n → ℝ) (a : α) : ℝ := ∑ i ∈ pr a, w i

def topW (pr : α → Finset (Fin n)) (w : Fin n → ℝ) (S : Set α) : Set α :=
  {a | a ∈ S ∧ ∀ b ∈ S, score pr w b ≤ score pr w a}

def wOf (A : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ A then (n : ℝ) + 1 else 1

theorem wOf_pos (A : Finset (Fin n)) (i : Fin n) : 0 < wOf A i := by
  unfold wOf; split_ifs <;> positivity

theorem sum_wOf (A B : Finset (Fin n)) :
    ∑ i ∈ B, wOf A i = ((n : ℝ) + 1) * (B.filter (· ∈ A)).card + (B.filter (· ∉ A)).card := by
  unfold wOf
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem score_lt_of_not_subset {A B : Finset (Fin n)} (h : ¬ A ⊆ B) :
    ∑ i ∈ B, wOf A i < ∑ i ∈ A, wOf A i := by
  rw [sum_wOf, sum_wOf]
  have hAA : A.filter (· ∈ A) = A := Finset.filter_true_of_mem fun _ h => h
  have hA0 : A.filter (· ∉ A) = ∅ := Finset.filter_false_of_mem fun _ h h' => h' h
  rw [hAA, hA0, Finset.card_empty, Nat.cast_zero, add_zero]
  obtain ⟨j, hjA, hjB⟩ := Finset.not_subset.1 h
  have hsub : B.filter (· ∈ A) ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun he => ?_⟩
    have : j ∈ B.filter (· ∈ A) := by rw [he]; exact hjA
    exact hjB (Finset.mem_filter.1 this).1
  have hk : (B.filter (· ∈ A)).card + 1 ≤ A.card := Finset.card_lt_card hsub
  have hm : (B.filter (· ∉ A)).card ≤ n := by
    simpa using Finset.card_le_univ (B.filter (· ∉ A))
  have hk' : ((B.filter (· ∈ A)).card : ℝ) + 1 ≤ A.card := by exact_mod_cast hk
  have hm' : ((B.filter (· ∉ A)).card : ℝ) ≤ n := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem undominated_eq_iUnion_weights (pr : α → Finset (Fin n)) (S : Set α) :
    undominated pr S = ⋃ (w : Fin n → ℝ) (_ : ∀ i, 0 < w i), topW pr w S := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · intro ha
    refine ⟨wOf (pr a), wOf_pos _, ha.1, fun b hb => ?_⟩
    unfold score
    by_cases hsub : pr a ⊆ pr b
    · have heq : pr a = pr b := by
        by_contra hne
        exact ha.2 b hb (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      rw [heq]
    · exact (score_lt_of_not_subset hsub).le
  · rintro ⟨w, hw, haS, hmax⟩
    refine ⟨haS, fun b hb hss => ?_⟩
    have hdiff : (pr b \ pr a).Nonempty := Finset.sdiff_nonempty.2 fun h => hss.2 h
    have hpos : 0 < ∑ i ∈ pr b \ pr a, w i := Finset.sum_pos (fun i _ => hw i) hdiff
    have hsplit := Finset.sum_sdiff (f := w) hss.1
    have := hmax b hb
    unfold score at this
    linarith

theorem excluded_iff_every_weighting (pr : α → Finset (Fin n)) (S : Set α) (a : α) :
    a ∉ undominated pr S ↔ ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → a ∉ topW pr w S := by
  rw [undominated_eq_iUnion_weights]
  simp only [Set.mem_iUnion, not_exists]

def prof : Fin 4 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {3}
  | 2 => {0, 1}
  | 3 => {1, 3}

theorem conflict_both_excluded :
    (¬ prof 0 ⊆ prof 1 ∧ ¬ prof 1 ⊆ prof 0) ∧
    (0 : Fin 4) ∉ undominated prof Set.univ ∧ (1 : Fin 4) ∉ undominated prof Set.univ ∧
    (2 : Fin 4) ∈ undominated prof Set.univ ∧ (3 : Fin 4) ∈ undominated prof Set.univ := by
  refine ⟨by decide, fun h => h.2 2 trivial (by decide), fun h => h.2 3 trivial (by decide),
    ⟨trivial, fun b _ => ?_⟩, ⟨trivial, fun b _ => ?_⟩⟩ <;>
  fin_cases b <;> decide

end Lex.OrderWeights
