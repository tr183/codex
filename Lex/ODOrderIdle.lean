import Lex.Axioms
import Lex.MinCascade

namespace Lex.ODOrderIdle

open Lex

variable {α : Type*}

theorem undom_perm {Ps Qs : List (α → Prop)} (h : Ps.Perm Qs) (S : Set α) :
    MinCascade.undom Ps S = MinCascade.undom Qs S :=
  MinCascade.undom_congr (fun _ => h.mem_iff) S

variable {W : World} (C : Contract W)

theorem orderOfDecision_freedom_first (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    MinCascade.undom [Contract.WeighedFreedomStrict C compt lift, Contract.SufferingTest C A S,
        Contract.RightsTest C, Contract.Floor C t] S
      = C.OrderOfDecision A S compt lift t := by
  unfold Contract.OrderOfDecision Contract.odTests
  exact undom_perm (List.Perm.swap _ _ _) S

theorem orderOfDecision_any_listing (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (Qs : List (C.Law → Prop)) (h : (C.odTests A S compt lift t).Perm Qs) :
    MinCascade.undom Qs S = C.OrderOfDecision A S compt lift t := by
  unfold Contract.OrderOfDecision
  exact (undom_perm h S).symm

end Lex.ODOrderIdle
