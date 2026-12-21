import Mathlib

namespace Lex.LiftNotUnique

inductive L3 | curb | liftA | liftB deriving DecidableEq

def free3 : L3 → Prop
  | .curb => False
  | _ => True

def w3 : L3 → ℝ
  | .curb => 2
  | .liftA => 3
  | .liftB => 1

def IsLift3 (lift : L3 → L3) : Prop := ∀ l, free3 (lift l)

def Stands (lift : L3 → L3) : Prop := ¬ (w3 L3.curb < w3 (lift L3.curb))

theorem two_lifts_differ :
    IsLift3 (fun _ => L3.liftA) ∧ IsLift3 (fun _ => L3.liftB) ∧
      ¬ Stands (fun _ => L3.liftA) ∧ Stands (fun _ => L3.liftB) := by
  refine ⟨fun _ => trivial, fun _ => trivial, ?_, ?_⟩ <;> simp [Stands, w3] <;> norm_num

end Lex.LiftNotUnique
