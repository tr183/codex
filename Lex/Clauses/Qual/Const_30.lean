import Lex.Clauses.Qual.FeaturesConst3
import Lex.WithinRules
import Lex.Treaties
import Lex.International

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A61

variable {W : World}

def C61_3a (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (l l' : C.Law), l' ∈ C.feasible →
    (∀ R ∈ rules, l' ∈ R) → C.ParetoBetter l' l → l ∉ Contract.OrderL C I t rules

theorem C61_3a_iff (C : Contract W) : C61_3a C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hl' hR hpb => Contract.not_mem_orderL_of_better hl' hR hpb⟩

def C61_3 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (l : C.Law), l ∈ Contract.OrderL C I t rules →
    (∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) → C.JustifiedWithin {l | ∀ R ∈ rules, l ∈ R} l

theorem C61_3_iff (C : Contract W) : C61_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hall => Contract.orderL_justifiedWithin h hall⟩

def C61_3c (C : Contract W) (S : Set C.Law) (l : C.Law) : Prop := C.JustifiedWithin S l

theorem C61_3c_iff (C : Contract W) (S : Set C.Law) (l : C.Law) :
    C61_3c C S l ↔ (WithinRules.restrict C S).Justified l :=
  WithinRules.justified_restrict_iff.symm

def C61_3d (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) (l : C.Law),
    l ∈ Contract.OrderL C I t (Contract.TRulesV5 C I.toLiberties bySurrender irreversible permits kills) →
    (∃ l' ∈ C.feasible, l' ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible) →
    C.ExAnteFreedom I.competent I.lift l

theorem C61_3d_iff (C : Contract W) : C61_3d C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ h hP => WithinRules.orderL_tRules_exAnteFreedom h hP⟩

end A61

section A62

variable {W : World}

def C62_1 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (t : C.Task) (j : C.Level) (b : W.Being), C.Subsidiary l → b ∈ C.affected t → b ∉ C.scope j →
    C.assigned l t ≠ j

theorem C62_1_iff (C : Contract W) : C62_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ hP4 hb hj => Treaties.treaty_ranks_above hP4 hb hj⟩

def C62_1_later (C : Contract W) : Prop :=
  ∀ (V : Levels C) (l : C.Law) (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j →
    ¬ C.Subsidiary (V.move l t j)

theorem C62_1_later_iff (C : Contract W) : C62_1_later C ↔ True :=
  ⟨fun _ => trivial, fun _ V l _ _ _ hb hj => Treaties.override_not_subsidiary V l hb hj⟩

def C62_2 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (t : C.Task) (j : C.Level), C.Subsidiary l → C.able j t → ¬ C.smaller j (C.assigned l t)

theorem C62_2_iff (C : Contract W) : C62_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hP4 hj => International.not_above_able hP4 hj⟩

def C62_3 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (l : C.Law), l ∈ C.Cascade I t → C.Justified l

theorem C62_3_iff (C : Contract W) : C62_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h => Contract.cascade_justified h⟩

end A62

end Const
end Qual
end Clauses
end Lex
