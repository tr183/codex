import Lex.VertexSearch
import Lex.Guarantees

noncomputable section

open Classical

set_option linter.unusedSectionVars false

namespace Lex

namespace VertexSearchOrder

open VertexSearch Guarantees MinCascade

variable {α : Type*}

theorem success_of_witness (Q : Fin 3 → α → Prop) (P : α → Prop) {S : Set α} {w : α} (hw : w ∈ S)
    (hall : ∀ l ∈ S, prof Q l ⊆ prof Q w) (hPw : P w) : ∀ a ∈ undom (tests Q P) S, P a := by
  refine (coverage Q P S).2 fun B hB => ?_
  obtain ⟨l, hl, hlB⟩ := hB.1
  have hwB : prof Q w = B := hB.2 w hw (hlB ▸ hall l hl)
  exact ⟨w, ⟨hw, hwB⟩, hPw⟩

theorem permitted_of_no_extension (Q : Fin 3 → α → Prop) (P : α → Prop) {S : Set α} {a : α} (ha : a ∈ S)
    (h : ∀ b ∈ S, prof Q a ⊆ prof Q b → (P a → P b) → prof Q a = prof Q b ∧ (P b → P a)) :
    a ∈ undom (tests Q P) S := by
  refine ⟨ha, fun b hb hd => ?_⟩
  rw [dom_iff] at hd
  obtain ⟨hs, hp, hx⟩ := hd
  obtain ⟨heq, hback⟩ := h b hb hs hp
  rcases hx with hne | ⟨hPb, hPa⟩
  · exact hne heq
  · exact hPa (hback hPb)

theorem failure_of_permitted (Q : Fin 3 → α → Prop) (P : α → Prop) {S : Set α} {a : α} (ha : a ∈ S)
    (hPa : ¬ P a)
    (h : ∀ b ∈ S, prof Q a ⊆ prof Q b → (P a → P b) → prof Q a = prof Q b ∧ (P b → P a)) :
    ¬ ∀ x ∈ undom (tests Q P) S, P x :=
  fun hall => hPa (hall a (permitted_of_no_extension Q P ha h))

variable {ι M ρ : Type*} [Fintype ι] [Fintype M] [Fintype ρ] {N : M → Type*} [∀ m, Fintype (N m)]

theorem coverage_mixtures (D : Data ι M ρ N) {κ : Type*} (blk : κ → Finset M) (Q : Fin 3 → (ι → ℝ) → Prop)
    (P : (ι → ℝ) → Prop) :
    (∀ a ∈ undom (tests Q P) {p | p ∈ Simplex ι ∧ D.CommonJ blk p}, P a) ↔
      ∀ B, MaxComb Q {p | p ∈ Simplex ι ∧ D.CommonJ blk p} B →
        ∃ l ∈ group Q {p | p ∈ Simplex ι ∧ D.CommonJ blk p} B, P l :=
  coverage Q P _

end VertexSearchOrder

end Lex
