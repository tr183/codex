import Lex.Identify

open Set

namespace Lex
namespace ClaimReadings

open Identify

section Restrict

variable {Ω F V α β : Type*} {Ωk Ω' : Set Ω} {obs : F → Ω → V}

theorem settles_restrict {ans : Ω → α} {T : Set F} (h : Ωk ⊆ Ω') (hs : Settles Ω' obs ans T) :
    Settles Ωk obs ans T :=
  fun ω₁ h₁ ω₂ h₂ hag => hs ω₁ (h h₁) ω₂ (h h₂) hag

theorem implements_restrict {A : Ω → Set β} {T : Set F} (h : Ωk ⊆ Ω') (hi : Implements Ω' obs A T) :
    Implements Ωk obs A T := by
  obtain ⟨g, hg, hr⟩ := hi
  exact ⟨g, fun ω hω => hg ω (h hω), fun ω₁ h₁ ω₂ h₂ hag => hr ω₁ (h h₁) ω₂ (h h₂) hag⟩

theorem cost_le_of_restrict {ans : Ω → α} (c : F → ℕ) (h : Ωk ⊆ Ω') {T : Finset F}
    (hs : Settles Ω' obs ans (T : Set F)) :
    ∃ T' : Finset F, Settles Ωk obs ans (T' : Set F) ∧ ∑ f ∈ T', c f ≤ ∑ f ∈ T, c f :=
  ⟨T, settles_restrict h hs, le_rfl⟩

theorem all_restrict {P : Ω → Prop} (h : Ωk ⊆ Ω') (hP : ∀ ω ∈ Ω', P ω) : ∀ ω ∈ Ωk, P ω :=
  fun ω hω => hP ω (h hω)

end Restrict

namespace XorTwo

def obs : Fin 2 → Fin 4 → ℕ := ![![0, 0, 1, 1], ![0, 1, 0, 1]]

def ans : Fin 4 → Bool := ![false, true, true, false]

def cost : Fin 2 → ℕ := ![1, 1]

def real : Set (Fin 4) := {0, 3}

theorem product_cost_two : ∀ T : Finset (Fin 2), ∑ f ∈ T, cost f < 2 →
    ¬ Settles (univ : Set (Fin 4)) obs ans (T : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies, Finset.mem_coe]; decide

theorem product_both_settle : Settles (univ : Set (Fin 4)) obs ans (univ : Set (Fin 2)) := by
  unfold Settles; simp only [mem_univ, true_implies]; decide

theorem realizable_settled : Settles real obs ans (∅ : Set (Fin 2)) := by
  intro ω₁ h₁ ω₂ h₂ _
  simp only [real, mem_insert_iff, mem_singleton_iff] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl

theorem identified_only_on_real :
    Identified real (fun ω => ({ans ω} : Set Bool)) ∧
      ¬ Identified (univ : Set (Fin 4)) (fun ω => ({ans ω} : Set Bool)) := by
  refine ⟨?_, ?_⟩
  · intro ω₁ h₁ ω₂ h₂
    simp only [real, mem_insert_iff, mem_singleton_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rfl
  · intro h
    have := h 0 (mem_univ _) 1 (mem_univ _)
    simp [ans] at this

end XorTwo

section Only

variable {L : Type*}

theorem onlyIf_iff_no_violator (P : Set L) (X G : L → Prop) :
    (∀ l ∈ P, X l → G l) ↔ ¬ ∃ l ∈ P, X l ∧ ¬ G l := by
  constructor
  · rintro h ⟨l, hl, hx, hg⟩; exact hg (h l hl hx)
  · intro h l hl hx
    by_contra hg; exact h ⟨l, hl, hx, hg⟩

def PermittedBoth (P : Set L) (X : L → Prop) : Prop := (∃ l ∈ P, X l) ∧ ∃ l ∈ P, ¬ X l

theorem permittedBoth_iff (P : Set L) (X : L → Prop) :
    PermittedBoth P X ↔ (∃ l ∈ P, X l) ∧ ¬ ∀ l ∈ P, X l := by
  unfold PermittedBoth
  constructor
  · rintro ⟨h1, l, hl, hx⟩; exact ⟨h1, fun h => hx (h l hl)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    exact h2 fun l hl => Classical.byContradiction fun hx => h ⟨l, hl, hx⟩

end Only

namespace OnlyTwo

def X : Bool → Prop := fun _ => True

def G : Bool → Prop := fun b => b = true

theorem witness_not_restriction :
    (∃ l ∈ (univ : Set Bool), X l ∧ G l) ∧ ¬ ∀ l ∈ (univ : Set Bool), X l → G l := by
  refine ⟨⟨true, mem_univ _, trivial, rfl⟩, fun h => ?_⟩
  have := h false (mem_univ _) trivial
  simp [G] at this

theorem restriction_without_witness :
    (∀ l ∈ (univ : Set Bool), (fun _ => False) l → G l) ∧
      ¬ ∃ l ∈ (univ : Set Bool), (fun _ => False) l ∧ G l := by
  refine ⟨fun _ _ h => h.elim, ?_⟩
  rintro ⟨_, _, h, _⟩; exact h

end OnlyTwo

namespace Triangle

def pairs : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}

def DisjointPairs (M : Finset (Finset (Fin 3))) : Prop := ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → Disjoint p p'

instance (M : Finset (Finset (Fin 3))) : Decidable (DisjointPairs M) := by
  unfold DisjointPairs; infer_instance

theorem pair_survives_loss : ∀ o : Fin 3, ∃ p ∈ pairs, o ∉ p := by decide

theorem matching_le_one : ∀ M ∈ pairs.powerset, DisjointPairs M → M.card ≤ 1 := by decide +kernel

theorem bound_fails : (∀ o : Fin 3, ∃ p ∈ pairs, o ∉ p) ∧
    ¬ ∃ M ∈ pairs.powerset, DisjointPairs M ∧ 0 + 1 + 1 ≤ M.card := by
  refine ⟨pair_survives_loss, ?_⟩
  rintro ⟨M, hM, hD, hc⟩
  have := matching_le_one M hM hD
  omega

end Triangle

theorem exists_unbeaten {α : Type*} [Finite α] (better : α → α → Prop) [IsTrans α better] [Std.Irrefl better]
    (S : Set α) (hS : S.Nonempty) : ∃ a ∈ S, ∀ x ∈ S, ¬ better x a :=
  (Finite.wellFounded_of_trans_of_irrefl better).has_min S hS

theorem no_unbeaten_descent : ¬ ∃ a : ℕ, ∀ x : ℕ, ¬ a < x :=
  fun ⟨a, h⟩ => h (a + 1) (Nat.lt_succ_self a)

end ClaimReadings
end Lex
