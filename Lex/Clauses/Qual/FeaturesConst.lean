import Lex.Axioms

namespace Lex
namespace Clauses
namespace Qual

variable {W : World}

structure ImpossibleDemand (C : Contract W) (lD lN : C.Law) where
  sanction : C.State → W.Being → ℝ
  enforce : C.State → W.Being → ℝ
  sanction_nonneg : ∀ s b, 0 ≤ sanction s b
  enforce_nonneg : ∀ s b, 0 ≤ enforce s b
  welfare_eq : ∀ s b, C.welfare lD s b = C.welfare lN s b - sanction s b - enforce s b
  costly : ∃ s b, 0 < sanction s b + enforce s b

namespace ImpossibleDemand

variable {C : Contract W} {lD lN : C.Law}

def On (X : ImpossibleDemand C lD lN) (A : Set W.Being) : Prop :=
  ∀ s b, b ∉ A → X.sanction s b = 0 ∧ X.enforce s b = 0

theorem paretoBetter (X : ImpossibleDemand C lD lN) : C.ParetoBetter lN lD := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [X.welfare_eq]; linarith [X.sanction_nonneg s b, X.enforce_nonneg s b]
  · obtain ⟨s, b, h⟩ := X.costly
    exact ⟨s, b, by rw [X.welfare_eq]; linarith⟩

theorem superior (X : ImpossibleDemand C lD lN) : C.Superior lN lD :=
  Contract.superior_of_paretoBetter X.paretoBetter

theorem not_justified (X : ImpossibleDemand C lD lN) (hN : lN ∈ C.feasible) : ¬ C.Justified lD :=
  fun h => h.2 lN hN X.superior

end ImpossibleDemand

end Qual
end Clauses
end Lex
