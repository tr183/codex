import Mathlib

namespace Lex.ReassignUpdate

variable {Rest Task Level : Type*} [DecidableEq Task]

abbrev Law (Rest Task Level : Type*) := Rest × (Task → Level)

def move (l : Law Rest Task Level) (t : Task) (j : Level) : Law Rest Task Level :=
  (l.1, Function.update l.2 t j)

theorem assigned (l : Law Rest Task Level) (t : Task) (j : Level) : (move l t j).2 t = j := by
  simp [move]

theorem self (l : Law Rest Task Level) (t : Task) : move l t (l.2 t) = l := by
  simp [move]

theorem twice (l : Law Rest Task Level) (t : Task) (j k : Level) : move (move l t j) t k = move l t k := by
  simp [move]

theorem welfare_self {S B : Type*} (w : Law Rest Task Level → S → B → ℝ) (l : Law Rest Task Level) (t : Task)
    (s : S) (b : B) : w (move l t (l.2 t)) s b = w l s b := by rw [self]

theorem welfare_twice {S B : Type*} (w : Law Rest Task Level → S → B → ℝ) (l : Law Rest Task Level) (t : Task)
    (j k : Level) (s : S) (b : B) : w (move (move l t j) t k) s b = w (move l t k) s b := by rw [twice]

end Lex.ReassignUpdate
