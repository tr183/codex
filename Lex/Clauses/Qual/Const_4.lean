import Lex.Clauses.Qual.FeaturesConst
import Lex.RankedRules
import Lex.Freedom

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A13

variable {W : World}

def C13_1 (C : Contract W) : Prop :=
  ∀ (lC lL : C.Law) (b : W.Being), RankedRules.SelfKnowledge C lC lL b → RankedRules.Verdict C lL lC

theorem C13_1_iff (C : Contract W) : C13_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ M => M.lift_verdict⟩

def C13_3 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop :=
  ∀ l b x, C.Justified l → (∀ s, ¬ compt s b) → lift l b x ∈ C.feasible →
    ¬ Contract.SuperiorP C (Contract.judged C compt l (lift l b x) b) (C.welfare l)

theorem C13_3_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : C13_3 C compt lift ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hj hb hf => Freedom.guardianship (compt := compt) (lift := lift) hj hb hf⟩

def C13_4_soft (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ l, (∀ b x, C.free l b x) → Contract.ExAnteFreedomStrict C compt lift l ∧ Contract.ExAnteFreedom C compt lift l ∧ C.MaxFreedom l

theorem C13_4_soft_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : C13_4_soft C compt lift ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => Freedom.freedom_of_free h⟩

def C13_4 (g k : ℝ) : Prop := k < g

theorem C13_4_iff (g k h : ℝ) : C13_4 g k ↔ (Freedom.Small.softM g k h).Superior .soft .ban :=
  Freedom.Small.soft_superior_ban_iff.symm

def C13_5 (C : Contract W) : Prop :=
  ∀ (lE lN : C.Law) (b cp : W.Being), RankedRules.Exit C lE lN b cp → RankedRules.Verdict C lN lE

theorem C13_5_iff (C : Contract W) : C13_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ M => M.lift_verdict⟩

def C13_6 : Prop :=
  Freedom.Small.manipM.Justified .restrict ∧ ¬ Freedom.Small.manipM.Justified .allow ∧
    ¬ Freedom.Small.manipM.Justified .bar ∧
    Contract.ExAnteFreedom Freedom.Small.manipM Freedom.Small.capAll Freedom.Small.manipLift .restrict ∧
    Freedom.Small.manipM.MaxFreedom .restrict ∧
    ¬ Contract.ExAnteFreedom Freedom.Small.manipM Freedom.Small.capAll Freedom.Small.manipLift .bar

theorem C13_6_iff : C13_6 ↔ True := ⟨fun _ => trivial, fun _ => Freedom.Small.manipulation⟩

def C13_7 (g k : ℝ) : Prop := g ≤ k

theorem C13_7_iff (g k h : ℝ) : C13_7 g k ↔ ¬ (Freedom.Small.softM g k h).Superior .soft .ban := by
  rw [Freedom.Small.soft_superior_ban_iff, C13_7, not_lt]

end A13

end Const
end Qual
end Clauses
end Lex
