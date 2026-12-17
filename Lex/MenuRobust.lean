import Mathlib

namespace Lex
namespace MenuRobust

variable {α : Type*}

def Unbeaten (R : α → α → Prop) (M : Set α) : Set α := {x | x ∈ M ∧ ∀ y ∈ M, ¬ R y x}

theorem robust_iff {R : α → α → Prop} (hirr : ∀ x, ¬ R x x) (B U : Set α) (hBU : B ⊆ U) (Q : α → Prop) :
    (∀ M : Set α, B ⊆ M → M ⊆ U → ∀ x ∈ Unbeaten R M, Q x) ↔ ∀ x ∈ U, ¬ Q x → ∃ b ∈ B, R b x := by
  constructor
  · intro h x hx hQ
    by_contra hno
    simp only [not_exists, not_and] at hno
    refine hQ (h (insert x B) (Set.subset_insert x B) (Set.insert_subset hx hBU) x ⟨Set.mem_insert x B, ?_⟩)
    intro y hy hyx
    rcases hy with rfl | hy
    · exact hirr y hyx
    · exact hno y hy hyx
  · intro h M hBM hMU x ⟨hxM, hun⟩
    by_contra hQ
    obtain ⟨b, hb, hbx⟩ := h x (hMU hxM) hQ
    exact hun b (hBM hb) hbx

theorem ends_not_enough :
    let R : Fin 4 → Fin 4 → Prop := fun y x => (y = 2 ∧ x = 1) ∨ (y = 3 ∧ x = 2)
    let Q : Fin 4 → Prop := fun x => x ≠ 2
    (∀ x ∈ Unbeaten R {0, 1}, Q x) ∧ (∀ x ∈ Unbeaten R {0, 1, 2, 3}, Q x) ∧
      ¬ (∀ x ∈ Unbeaten R {0, 1, 2}, Q x) := by
  intro R Q
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, -⟩ rfl
    simp at hx
  · rintro x ⟨-, hun⟩ rfl
    exact hun 3 (by simp) (Or.inr ⟨rfl, rfl⟩)
  · intro h
    refine h 2 ⟨by simp, ?_⟩ rfl
    intro y hy hR
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hR with ⟨-, h1⟩ | ⟨rfl, -⟩
    · exact absurd h1 (by decide)
    · rcases hy with h | h | h <;> exact absurd h (by decide)

end MenuRobust
end Lex
