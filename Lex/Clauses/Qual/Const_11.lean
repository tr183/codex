import Lex.Suffering
import Lex.Recount
import Lex.Defences
import Lex.PersonalRights

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A21

variable {W : World}

def C21_2 (C : Contract W) : Prop := Suffering.Triage C → ∀ l : C.Law, C.Justified l → C.ProtectsExAnte l

theorem C21_2_iff (C : Contract W) : C21_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ hp _ h => Suffering.protectsExAnte_of_triage h hp⟩

def C21_3 : Prop :=
  ∀ {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (R : Population.Recount C₁ C₂) (_ : R.Uniform)
    (l : C₁.Law), Contract.VeiledProtects C₂ (R.law l) ↔ Contract.VeiledProtects C₁ l

theorem C21_3_iff : C21_3 ↔ True :=
  ⟨fun _ => trivial, fun _ => by intro _ _ _ _ _ U l; exact Population.Recount.veiledProtects_iff U l⟩

def C21_4 (C : Contract W) : Prop := ∀ (I : Institutions C) (t : ℝ) (l : C.Law), l ∈ Contract.Cascade C I t → C.Justified l

theorem C21_4_iff (C : Contract W) : C21_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h => Contract.cascade_justified h⟩

def C21_5_consent (C : Contract W) : Prop :=
  ∀ l : C.Law, (∀ l' ∈ C.feasible, Contract.ConsentExcused C l l') → Contract.VeiledProtects C l

theorem C21_5_consent_iff (C : Contract W) : C21_5_consent C ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => Contract.veiledProtects_of_consent h⟩

end A21

section A23

variable {W : World}

def C23_1 (C : Contract W) : Prop :=
  ∀ (lP lB : C.Law) (k t : W.Being), Contract.HarmInBadHands C lP lB k t → lB ∈ C.feasible → ¬ C.Justified lP

theorem C23_1_iff (C : Contract W) : C23_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hB => PersonalRights.killing_rejected h hB⟩

def C23_1_defence (C : Contract W) : Prop :=
  ∀ (lN lD : C.Law) (att vic : C.State → W.Being), Contract.PairShift C lN lD att vic → C.Superior lD lN

theorem C23_1_defence_iff (C : Contract W) : C23_1_defence C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h => Defences.defence_superior h⟩

def C23_1_necessity (C : Contract W) : Prop :=
  ∀ (lP lN : C.Law) (saved : C.State → W.Being), Defences.LesserEvil C lP lN saved → lN ∈ C.feasible →
    C.Superior lN lP ∧ ¬ C.Justified lP

theorem C23_1_necessity_iff (C : Contract W) : C23_1_necessity C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ h hN => ⟨h.superior, h.prohibition_not_justified hN⟩⟩

def C23_2 (C : Contract W) : Prop :=
  ∀ (lP lB : C.Law) (k b : W.Being) (dmg : C.State → Prop), PersonalRights.RunsOn C lP lB k b dmg →
    lB ∈ C.feasible → Contract.HarmInBadHands C lP lB k b ∧ ¬ C.Justified lP

theorem C23_2_iff (C : Contract W) : C23_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ h hB => ⟨h.harmInBadHands, PersonalRights.substrate_damage_rejected h hB⟩⟩

end A23

end Const
end Qual
end Clauses
end Lex
