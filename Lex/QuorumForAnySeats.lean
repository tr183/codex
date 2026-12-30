import Lex.QuorumOperators

namespace Lex.QuorumForAnySeats

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {N Q f : ℕ}

theorem overlap {A B : Finset V} (hA : Q ≤ #A) (hB : Q ≤ #B) : 2 * Q ≤ #(A ∩ B) + Fintype.card V := by
  have h := card_union_add_card_inter A B
  have h1 := card_le_univ (A ∪ B)
  omega

theorem one_use_iff (hf : f ≤ Fintype.card V) (hQ : Q ≤ Fintype.card V) :
    (∀ bad A B : Finset V, #bad = f → Q ≤ #A → Q ≤ #B → ∃ i ∈ A ∩ B, i ∉ bad) ↔ Fintype.card V + f < 2 * Q := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨bad, -, hb⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := f) (by rwa [card_univ])
    rcases le_total Q f with h1 | h1
    · obtain ⟨i, hi, hn⟩ := h bad bad bad hb (hb ▸ h1) (hb ▸ h1)
      exact hn (mem_inter.1 hi).1
    · have hr : #(univ \ bad) = Fintype.card V - f := by rw [card_univ_sdiff, hb]
      obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (s := univ \ bad) (n := Q - f) (by omega)
      have hd : Disjoint bad P := disjoint_left.2 fun i hi hp => (mem_sdiff.1 (hP hp)).2 hi
      have hd' : Disjoint bad ((univ \ bad) \ P) := disjoint_left.2 fun i hi hp => (mem_sdiff.1 (mem_sdiff.1 hp).1).2 hi
      obtain ⟨i, hi, hn⟩ := h bad (bad ∪ P) (bad ∪ ((univ \ bad) \ P)) hb (by rw [card_union_of_disjoint hd]; omega) (by rw [card_union_of_disjoint hd', card_sdiff_of_subset hP]; omega)
      obtain ⟨h2, h3⟩ := mem_inter.1 hi
      rcases mem_union.1 h2 with h2 | h2
      · exact hn h2
      · rcases mem_union.1 h3 with h3 | h3
        · exact hn h3
        · exact (mem_sdiff.1 h3).2 h2
  · intro h bad A B hb hA hB
    have := overlap hA hB
    exact exists_mem_notMem_of_card_lt_card (by omega)

theorem honest_fill_iff (hf : f ≤ Fintype.card V) : (∀ bad : Finset V, #bad = f → ∃ A : Finset V, Q ≤ #A ∧ Disjoint A bad) ↔ Q ≤ Fintype.card V - f := by
  constructor
  · intro h
    obtain ⟨bad, -, hb⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := f) (by rwa [card_univ])
    obtain ⟨A, hA, hd⟩ := h bad hb
    have h1 := card_union_of_disjoint hd
    have h2 := card_le_univ (A ∪ bad)
    omega
  · intro h bad hb
    exact ⟨univ \ bad, by rw [card_univ_sdiff, hb]; exact h, sdiff_disjoint⟩

theorem some_quorum_iff (hf : f ≤ N) : (∃ Q, N + f < 2 * Q ∧ Q ≤ N - f) ↔ 3 * f + 1 ≤ N :=
  ⟨fun ⟨Q, h1, h2⟩ => by omega, fun h => ⟨N - f, by omega, le_rfl⟩⟩

theorem safe_quorum (h : 3 * f + 1 ≤ Fintype.card V) :
    (∀ bad A B : Finset V, #bad = f → Fintype.card V - f ≤ #A → Fintype.card V - f ≤ #B → ∃ i ∈ A ∩ B, i ∉ bad) ∧
      ∀ bad : Finset V, #bad = f → ∃ A : Finset V, Fintype.card V - f ≤ #A ∧ Disjoint A bad :=
  ⟨(one_use_iff (by omega) (Nat.sub_le _ _)).2 (by omega), (honest_fill_iff (by omega)).2 le_rfl⟩

def tooMany (N f : ℕ) (p : ℝ) : ℝ := ∑ k ∈ Icc (f + 1) N, (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)

theorem tooMany_three (p : ℝ) : tooMany 3 1 p = QuorumOperators.capture p := QuorumOperators.capture_three p

theorem quorum_superior {W : World} {C : Contract W} (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c p p' : ℝ} (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp : E₁.p = p) (hp' : E₂.p = p') (hc : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - p') * c < (p - p') * H) : C.Superior l₂ l₁ :=
  Bottlenecks.leaky_control_superior E₁ E₂ h₁ h₂ hc hcH (by rw [hp, hp']; exact hw)

example : ¬ (∀ bad A B : Finset (Fin 3), #bad = 1 → 2 ≤ #A → 2 ≤ #B → ∃ i ∈ A ∩ B, i ∉ bad) ∧ (∀ bad A B : Finset (Fin 4), #bad = 1 → 3 ≤ #A → 3 ≤ #B → ∃ i ∈ A ∩ B, i ∉ bad) ∧ ∀ bad : Finset (Fin 4), #bad = 1 → ∃ A : Finset (Fin 4), 3 ≤ #A ∧ Disjoint A bad := by
  refine ⟨?_, (safe_quorum (V := Fin 4) (f := 1) (by simp)).1, (safe_quorum (V := Fin 4) (f := 1) (by simp)).2⟩
  rw [one_use_iff (by simp) (by simp)]; simp

example : tooMany 7 2 (1 / 10) < 1 / 37 := by
  norm_num [tooMany, sum_Icc_succ_top, Nat.choose]

end Lex.QuorumForAnySeats
