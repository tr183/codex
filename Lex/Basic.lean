import Mathlib

namespace Lex

inductive Kind

  | human

  | ai

  | merged

  | animal
  deriving DecidableEq, Repr

inductive Substrate

  | body

  | robot

  | cyber
  deriving DecidableEq, Repr

inductive Place
  | earth
  | colony (n : ℕ)
  deriving DecidableEq, Repr

inductive Domain
  | economic
  | political
  | computational
  | information
  | force
  deriving DecidableEq, Repr

def Kind.Lives : Kind → Substrate → Prop
  | .human, _ => True
  | .animal, s => s = .body
  | .ai, s => s = .cyber ∨ s = .robot
  | .merged, _ => True

def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min (c : ℝ) : Chooser fun x => min x c :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

end Lex
