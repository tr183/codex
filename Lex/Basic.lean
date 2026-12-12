/-
Lex: the sorts of the axiom system.
The starting point: the code deals with individuals, legal entities, AIs, beings that merged an individual and an AI,
and animals, such as dolphins, that also deserve rights. AIs and merged individuals may live purely in cyberspace; AIs
can take physical form as robots. There is one planet, Earth, for now, and later perhaps colonies on other celestial
bodies.
-/
import Mathlib

namespace Lex

/-- The kinds of beings that hold a position behind the veil. Legal entities are not among them (see
`World.Entity`). -/
inductive Kind
  /-- An individual. -/
  | human
  /-- An artificial intelligence. -/
  | ai
  /-- A being that merged an individual and an AI. -/
  | merged
  /-- An animal that deserves rights, such as a dolphin. -/
  | animal
  deriving DecidableEq, Repr

/-- What a being lives in. -/
inductive Substrate
  /-- A biological body. -/
  | body
  /-- A robot: a physical form for an AI. -/
  | robot
  /-- Purely in cyberspace, on hardware at some place. -/
  | cyber
  deriving DecidableEq, Repr

/-- Where a being's body or hardware is: Earth for now, later perhaps colonies on other celestial bodies. -/
inductive Place
  | earth
  | colony (n : ℕ)
  deriving DecidableEq, Repr

/-- The domains of power, each with its own measure of concentration (one measure per
domain). `force` (armed and police force) is added to the four other domains. -/
inductive Domain
  | economic
  | political
  | computational
  | information
  | force
  deriving DecidableEq, Repr

/-- The substrates each kind can live in. Individuals and animals live in a body. AIs live purely in cyberspace or
as robots. Merged beings live in a body or purely in cyberspace; whether they can take a robot's form is left open,
and they are allowed it here, so that the laws derived must cover that case too. -/
def Kind.Lives : Kind → Substrate → Prop
  | .human, s => s = .body
  | .animal, s => s = .body
  | .ai, s => s = .cyber ∨ s = .robot
  | .merged, _ => True

/-- A chooser behind the veil: more welfare is better (`Monotone`) and the chooser is not risk-loving
(`ConcaveOn`). Utilitarian choosers (`id`) are among them, and maximin choosers in the limit. -/
def Chooser (φ : ℝ → ℝ) : Prop := Monotone φ ∧ ConcaveOn ℝ Set.univ φ

theorem chooser_id : Chooser id := ⟨monotone_id, concaveOn_id convex_univ⟩

theorem chooser_min (c : ℝ) : Chooser fun x => min x c :=
  ⟨fun _ _ h => min_le_min_right c h, (concaveOn_id convex_univ).inf (concaveOn_const c convex_univ)⟩

end Lex
