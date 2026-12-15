import Lex.SettledFamilies

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace FeaturesConst3

variable {W : World}

def RecordDuty (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ R : Courts.Reform C l l', R.Progressive ∧ ∃ δ : W.Being → ℝ,
    (∀ b ∈ R.parties, Courts.mass C R.wrong' b = Courts.mass C R.wrong b - δ b) ∧
    (∀ b ∈ R.parties, 0 ≤ δ b) ∧ R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * δ b

theorem RecordDuty.superior {C : Contract W} {l l' : C.Law} (h : RecordDuty C l l') : C.Superior l' l := by
  obtain ⟨R, hp, δ, h1, h2, h3⟩ := h
  exact SettledFamilies.record_duty_superior R hp δ h1 h2 h3

theorem RecordDuty.not_justified {C : Contract W} {l l' : C.Law} (h : RecordDuty C l l') (hl' : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior

end FeaturesConst3

end Qual
end Clauses
end Lex
