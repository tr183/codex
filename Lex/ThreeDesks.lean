import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Lex.ThreeDesks

section Six

variable {on off x y z y' : ℕ}

def OneFalse (h₁ h₂ h₃ : Prop) : Prop := (h₁ ∧ h₂) ∨ (h₁ ∧ h₃) ∨ (h₂ ∧ h₃)

theorem agree {h₁ h₂ h₃ : Prop} (one : OneFalse h₁ h₂ h₃) (r₁ : h₁ → x = on) (r₂ : h₂ → y = off) (r₃ : h₃ → z = on + off) (sum : x + y = z) :
    x = on ∧ y = off := by
  rcases one with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨r₁ a, r₂ b⟩
  · have := r₁ a; have := r₃ b; omega
  · have := r₂ a; have := r₃ b; omega

theorem one_more {h₁ h₂ h₃ : Prop} (one : OneFalse h₁ h₂ h₃) (r₁ : h₁ → x = on ∧ y' = off) (r₂ : h₂ → y = off) (r₃ : h₃ → z = on + off) (sum : x + y ≠ z) :
    (y' = y → h₂) ∧ (y' ≠ y → h₃) := by
  rcases one with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => b, fun h => absurd ((r₁ a).2.trans (r₂ b).symm) h⟩
  · refine ⟨fun h => absurd ?_ sum, fun _ => b⟩
    have := r₁ a; have := r₃ b; omega
  · exact ⟨fun _ => a, fun _ => b⟩

theorem majority {h₁ h₂ h₃ : Prop} {s a₁ a₂ a₃ : Bool} (one : OneFalse h₁ h₂ h₃) (r₁ : h₁ → a₁ = s) (r₂ : h₂ → a₂ = s) (r₃ : h₃ → a₃ = s) :
    (a₁ && a₂ || a₁ && a₃ || a₂ && a₃) = s := by
  rcases one with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [r₁ a, r₂ b]; cases s <;> cases a₃ <;> rfl
  · rw [r₁ a, r₃ b]; cases s <;> cases a₂ <;> rfl
  · rw [r₂ a, r₃ b]; cases s <;> cases a₁ <;> rfl

structure Desk where
  on : ℕ
  off : ℕ
  sum : ℕ
  named : Bool

def settle (d₁ d₂ d₃ : Desk) : ℕ × ℕ × Bool :=
  if d₁.on + d₂.off = d₃.sum then (d₁.on, d₂.off, d₁.named && d₂.named || d₁.named && d₃.named || d₂.named && d₃.named)
  else if d₁.off = d₂.off then (d₂.on, d₂.off, d₂.named)
  else (d₃.on, d₃.sum - d₃.on, d₃.named)

theorem six {d₁ d₂ d₃ : Desk} {s : Bool} (one : OneFalse (d₁ = ⟨on, off, on + off, s⟩) (d₂ = ⟨on, off, on + off, s⟩) (d₃ = ⟨on, off, on + off, s⟩)) :
    settle d₁ d₂ d₃ = (on, off, s) := by
  have on_of : ∀ {d : Desk}, d = ⟨on, off, on + off, s⟩ → d.on = on := fun h => by rw [h]
  have off_of : ∀ {d : Desk}, d = ⟨on, off, on + off, s⟩ → d.off = off := fun h => by rw [h]
  have sum_of : ∀ {d : Desk}, d = ⟨on, off, on + off, s⟩ → d.sum = on + off := fun h => by rw [h]
  have named_of : ∀ {d : Desk}, d = ⟨on, off, on + off, s⟩ → d.named = s := fun h => by rw [h]
  unfold settle
  split_ifs with h1 h2
  · obtain ⟨e1, e2⟩ := agree one on_of off_of sum_of h1
    rw [e1, e2, majority one named_of named_of named_of]
  · have h := (one_more one (fun h => ⟨on_of h, off_of h⟩) off_of sum_of h1).1 h2
    rw [on_of h, off_of h, named_of h]
  · have h := (one_more one (fun h => ⟨on_of h, off_of h⟩) off_of sum_of h1).2 h2
    rw [on_of h, sum_of h, named_of h, Nat.add_sub_cancel_left]

end Six

section Fixed

variable {Ω O : Type*} {A : Fin 3 → Type*}

theorem fixed_iff (q : ∀ i, Ω → A i) (f : Ω → O) :
    (∀ ω ω' (a : ∀ i, A i), (∃ j, ∀ i, i ≠ j → a i = q i ω) → (∃ j, ∀ i, i ≠ j → a i = q i ω') → f ω = f ω') ↔ ∀ i ω ω', q i ω = q i ω' → f ω = f ω' := by
  constructor
  · intro h i ω ω' e
    refine h ω ω' (fun k => if k = i + 1 then q k ω else q k ω') ⟨i + 2, fun k hk => ?_⟩ ⟨i + 1, fun k hk => ?_⟩
    · by_cases h1 : k = i + 1
      · exact ite_eq_left h1
      · have : k = i := by omega
        subst this
        rw [ite_eq_right h1, e]
    · exact ite_eq_right hk
  · rintro h ω ω' a ⟨j, hj⟩ ⟨j', hj'⟩
    obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 3, k ≠ j ∧ k ≠ j' := (by decide : ∀ j j' : Fin 3, ∃ k : Fin 3, k ≠ j ∧ k ≠ j') j j'
    exact h k ω ω' ((hj k hk).symm.trans (hj' k hk'))

def asked (l T : Finset (Fin 3)) : ℕ × ℕ × Bool := ((T ∩ l).card, (T \ l).card, decide (0 ∈ T))

theorem two_are_not_enough : ∀ l : Finset (Fin 3), (l = {0, 1} ∨ l = {2}) → ∀ S S' : Finset (Fin 3), ∃ T T' : Finset (Fin 3),
    (T ∩ S).card = (T' ∩ S).card ∧ (T ∩ S').card = (T' ∩ S').card ∧ asked l T ≠ asked l T' := by
  rintro l (rfl | rfl) <;> decide

theorem three_are_enough (l T T' : Finset (Fin 3)) (h1 : (T ∩ l).card = (T' ∩ l).card) (h2 : (T \ l).card = (T' \ l).card)
    (h3 : decide (0 ∈ T) = decide (0 ∈ T')) : asked l T = asked l T' := by simp only [asked, h1, h2, h3]

end Fixed

end Lex.ThreeDesks
