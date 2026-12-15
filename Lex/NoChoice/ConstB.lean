import Mathlib

namespace NoChoiceConstB

variable {Θ : Type*}

def HoldsAcross (A : Set Θ) (P : Θ → Prop) : Prop := ∀ θ ∈ A, P θ

def Open (A : Set Θ) (P : Θ → Prop) : Prop := ¬ HoldsAcross A P ∧ ¬ HoldsAcross A (fun θ => ¬ P θ)

theorem across_iff (A : Set Θ) (P : Θ → Prop) : HoldsAcross A P ↔ ∀ θ ∈ A, P θ := Iff.rfl

theorem fail_defeats {A : Set Θ} {P : Θ → Prop} {θ : Θ} (hθ : θ ∈ A) (hfail : ¬ P θ) : ¬ HoldsAcross A P :=
  fun h => hfail (h θ hθ)

theorem hold_not_establish {A : Set Θ} {P : Θ → Prop} {θ θ' : Θ} (_hθ : θ ∈ A) (hP : P θ) (hθ' : θ' ∈ A)
    (hfail : ¬ P θ') : P θ ∧ ¬ HoldsAcross A P :=
  ⟨hP, fail_defeats hθ' hfail⟩

theorem hold_not_establish_general :
    ¬ ∀ (A : Set Bool) (P : Bool → Prop) (θ : Bool), θ ∈ A → P θ → HoldsAcross A P := by
  intro h
  have := h Set.univ (fun b => b = true) true (Set.mem_univ _) rfl false (Set.mem_univ _)
  exact Bool.false_ne_true this

theorem open_iff (A : Set Θ) (P : Θ → Prop) :
    Open A P ↔ (∃ θ ∈ A, P θ) ∧ ∃ θ ∈ A, ¬ P θ := by
  unfold Open HoldsAcross
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    obtain ⟨θ, hθ, hn⟩ := h1
    obtain ⟨θ', hθ', hp⟩ := h2
    exact ⟨⟨θ', hθ', hp⟩, ⟨θ, hθ, hn⟩⟩
  · rintro ⟨⟨θ, hθ, hp⟩, ⟨θ', hθ', hn⟩⟩
    exact ⟨fun h => hn (h θ' hθ'), fun h => h θ hθ hp⟩

theorem not_open_of_across {A : Set Θ} {P : Θ → Prop} (h : HoldsAcross A P) : ¬ Open A P :=
  fun ho => ho.1 h

theorem settled_of_single (θ₀ : Θ) (P : Θ → Prop) : ¬ Open {θ₀} P := by
  rw [open_iff]
  rintro ⟨⟨θ, hθ, hp⟩, ⟨θ', hθ', hn⟩⟩
  rw [Set.mem_singleton_iff] at hθ hθ'
  subst hθ; subst hθ'
  exact hn hp

theorem open_two_models {A : Set Θ} {P : Θ → Prop} (h : Open A P) :
    ∃ θ ∈ A, ∃ θ' ∈ A, P θ ∧ ¬ P θ' ∧ θ ≠ θ' := by
  obtain ⟨⟨θ, hθ, hp⟩, ⟨θ', hθ', hn⟩⟩ := (open_iff A P).1 h
  exact ⟨θ, hθ, θ', hθ', hp, hn, fun e => hn (e ▸ hp)⟩

end NoChoiceConstB
