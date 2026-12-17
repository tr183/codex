import Lex.ThresholdPolicies

namespace Lex.ThresholdOD

open Lex Contract MinCascade ThresholdPolicies

theorem undom_singleton {α : Type*} (Ps : List (α → Prop)) (a : α) : undom Ps {a} = {a} := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, fun b hb => ?_⟩
    rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hb]
    rintro ⟨-, P, -, hP, hnP⟩
    exact hnP hP

theorem justified_set : {l | CM.Justified l} = {TM.law {1}} := by
  ext l
  exact justified_iff l

theorem od_eq (A : (CM.State → world.Being → ℝ) → CM.State → world.Being → ℝ) (compt : CM.State → world.Being → Prop)
    (lift : CM.Law → world.Being → world.Liberty → CM.Law) (t : ℝ) :
    CM.OrderOfDecision A {l | CM.Justified l} compt lift t = {TM.law {1}} := by
  rw [justified_set]
  exact undom_singleton _ _

end Lex.ThresholdOD
