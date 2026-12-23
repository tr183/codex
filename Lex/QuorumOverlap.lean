import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

namespace Lex.QuorumOverlap

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {N Q f : ℕ}

def Safe (α : Type*) [Fintype α] [DecidableEq α] (Q f : ℕ) : Prop :=
  ∀ B A A' : Finset α, B.card = f → A.card = Q → A'.card = Q → ∃ x ∈ A ∩ A', x ∉ B

def Live (α : Type*) [Fintype α] [DecidableEq α] (Q f : ℕ) : Prop :=
  ∀ B : Finset α, B.card = f → ∃ A : Finset α, A.card = Q ∧ Disjoint A B

theorem safe_iff (hN : Fintype.card α = N) (hf : f ≤ N) (hQ : Q ≤ N) : Safe α Q f ↔ N + f < 2 * Q := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := Q) (by rw [card_univ, hN]; exact hQ)

    have hAc : Aᶜ.card = N - Q := by rw [card_compl, hN, hA]
    obtain ⟨A', hA'⟩ : ∃ A' : Finset α, A'.card = Q ∧ (A ∩ A').card ≤ f := by
      rcases le_total Q (N - Q) with hle | hle
      · obtain ⟨A', h1, h2⟩ := exists_subset_card_eq (hAc ▸ hle : Q ≤ Aᶜ.card)
        refine ⟨A', h2, ?_⟩
        have : A ∩ A' = ∅ := disjoint_iff_inter_eq_empty.1
          (disjoint_left.2 fun x hx hx' => (mem_compl.1 (h1 hx')) hx)
        rw [this]; simp
      · obtain ⟨D, h1, h2⟩ := exists_subset_card_eq (s := A) (n := Q - (N - Q)) (by omega)
        have hd : Disjoint Aᶜ D := disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (h1 hx')
        refine ⟨Aᶜ ∪ D, by rw [card_union_of_disjoint hd, hAc, h2]; omega, ?_⟩
        have : A ∩ (Aᶜ ∪ D) = D := by
          ext x; simp only [mem_inter, mem_union, mem_compl]
          exact ⟨fun h => h.2.resolve_left fun h' => h' h.1, fun h => ⟨h1 h, Or.inr h⟩⟩
        rw [this, h2]; omega
    obtain ⟨B, h1, h2⟩ := exists_superset_card_eq (s := A ∩ A') (n := f) hA'.2 (by rw [hN]; exact hf)
    obtain ⟨x, hx, hx'⟩ := h B A A' h2 hA hA'.1
    exact hx' (h1 hx)
  · intro h B A A' hB hA hA'
    by_contra hc
    push Not at hc
    have h1 : (A ∩ A').card ≤ f := hB ▸ card_le_card fun x hx => hc x hx
    have h2 := card_union_add_card_inter A A'
    have h3 : (A ∪ A').card ≤ N := hN ▸ card_le_univ _
    omega

theorem live_iff (hN : Fintype.card α = N) (hf : f ≤ N) : Live α Q f ↔ Q ≤ N - f := by
  constructor
  · intro h
    obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := f) (by rw [card_univ, hN]; exact hf)
    obtain ⟨A, hA, hd⟩ := h B hB
    have := card_union_of_disjoint hd
    have h3 : (A ∪ B).card ≤ N := hN ▸ card_le_univ _
    omega
  · intro h B hB
    obtain ⟨A, h1, h2⟩ := exists_subset_card_eq (s := Bᶜ) (n := Q) (by rw [card_compl, hN, hB]; exact h)
    exact ⟨A, h2, disjoint_left.2 fun x hx => mem_compl.1 (h1 hx)⟩

theorem tolerates_iff (hN : Fintype.card α = N) (hf : f ≤ N) (hQ : Q ≤ N) :
    (Safe α Q f ∧ Live α Q f) ↔ N + f < 2 * Q ∧ Q ≤ N - f := by rw [safe_iff hN hf hQ, live_iff hN hf]

theorem exists_iff (hN : Fintype.card α = N) (hf : f ≤ N) :
    (∃ Q ≤ N, Safe α Q f ∧ Live α Q f) ↔ 3 * f + 1 ≤ N := by
  constructor
  · rintro ⟨Q, hQ, h⟩; have := (tolerates_iff hN hf hQ).1 h; omega
  · exact fun h => ⟨N - f, by omega, (tolerates_iff hN hf (by omega)).2 (by omega)⟩

theorem largest (hN : Fintype.card α = N) (h3 : 3 * f + 1 ≤ N) :
    (Safe α (N - f) f ∧ Live α (N - f) f) ∧ ∀ Q ≤ N, Safe α Q f ∧ Live α Q f → Q ≤ N - f :=
  ⟨(tolerates_iff hN (by omega) (by omega)).2 (by omega), fun _ hQ h => ((tolerates_iff hN (by omega) hQ).1 h).2⟩

theorem only_iff (hN : Fintype.card α = N) (h3 : 3 * f + 1 ≤ N) :
    (∀ Q ≤ N, Safe α Q f ∧ Live α Q f → Q = N - f) ↔ N = 3 * f + 1 ∨ N = 3 * f + 2 := by
  constructor
  · intro h
    by_contra hc
    have := h (N - f - 1) (by omega) ((tolerates_iff hN (by omega) (by omega)).2 (by omega))
    omega
  · intro h Q hQ h'
    have := (tolerates_iff hN (by omega) hQ).1 h'
    omega

theorem six_one : (Safe (Fin 6) 4 1 ∧ Live (Fin 6) 4 1) ∧ (Safe (Fin 6) 5 1 ∧ Live (Fin 6) 5 1) ∧
    ¬ (Safe (Fin 6) 3 1 ∧ Live (Fin 6) 3 1) ∧ ¬ (Safe (Fin 6) 6 1 ∧ Live (Fin 6) 6 1) := by
  have h := fun Q (hQ : Q ≤ 6) => tolerates_iff (α := Fin 6) (N := 6) (Q := Q) (f := 1) (by simp) (by norm_num) hQ
  rw [h 4 (by norm_num), h 5 (by norm_num), h 3 (by norm_num), h 6 (by norm_num)]
  omega

end Lex.QuorumOverlap
