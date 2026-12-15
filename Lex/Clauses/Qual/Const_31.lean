import Lex.Clauses.Qual.Const_30
import Lex.KillingRegime

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A64

variable {W : World}

def C64_1c : Prop :=
  ∀ M : KillingRegime.KR, 0 < M.d → ¬ (Suffering.contract M.spec).Superior true false

theorem C64_1c_iff : C64_1c ↔ True :=
  ⟨fun _ => trivial, fun _ M hd => KillingRegime.KR.regime_not_superior M hd⟩

def C64_2 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level) (E : Finset W.Being),
    C.feasible.Finite → C.feasible.Nonempty →
    (Contract.OrderL C I t rules).Nonempty ∧ (Contract.DecisionL C I t rules task j E).Nonempty

theorem C64_2_iff (C : Contract W) : C64_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ I t rules task j E hfin hne =>
    ⟨Contract.orderL_nonempty I t rules hfin hne, Contract.decisionL_nonempty I t rules task j E hfin hne⟩⟩

def C64_4c (C : Contract W) : Prop :=
  ∀ l l' : C.Law, FeaturesConst3.RecordDuty C l l' → C.Superior l' l

theorem C64_4c_iff (C : Contract W) : C64_4c C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ h => h.superior⟩

def C64_4d (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (R : Set C.Law),
    (∀ l ∈ Contract.ruleBase C rules, l ∉ R → ∃ l' ∈ Contract.ruleBase C rules, l' ∈ R ∧ C.Superior l' l) →
    Contract.OrderL C I t (rules ++ [R]) = Contract.OrderL C I t rules

theorem C64_4d_iff (C : Contract W) : C64_4d C ↔ True :=
  ⟨fun _ => trivial, fun _ I t rules R hdom => Contract.orderL_append_of_dominated I t rules R hdom⟩

def C64_5 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law)
    (l : C.Law), l ∈ Contract.OrderR C I t bySurrender irreversible R →
    (Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty → l ∈ R

theorem C64_5_iff (C : Contract W) : C64_5 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ h hR => Contract.orderR_no_derogation h hR⟩

def C64_6 (C : Contract W) : Prop :=
  ∀ lX lD lB : C.Law, lB ∈ C.feasible → C.Superior lB lD → (∀ s b, C.welfare lX s b ≤ C.welfare lD s b) →
    ¬ C.Justified lX

theorem C64_6_iff (C : Contract W) : C64_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hB hsup hle => Contract.through_another_le hB hsup hle⟩

end A64

end Const
end Qual
end Clauses
end Lex
