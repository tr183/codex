import Lex.Axioms

namespace Lex
namespace ConstLevy

variable {W : World}

structure FineToCharge (C : Contract W) where
  isFine : C.Law → Prop
  charge : C.Law → C.Law
  stigma : C.Law → C.State → W.Being → ℝ
  stigma_nonneg : ∀ l s b, 0 ≤ stigma l s b
  welfare_charge : ∀ l, isFine l → ∀ s b, C.welfare (charge l) s b = C.welfare l s b + stigma l s b
  closed : ∀ l ∈ C.feasible, isFine l → charge l ∈ C.feasible

namespace FineToCharge

variable {C : Contract W} (F : FineToCharge C)

theorem levy_of_trigger {l : C.Law} (hf : F.isFine l) (hpos : ∃ s b, 0 < F.stigma l s b) :
    C.ParetoBetter (F.charge l) l := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [F.welfare_charge l hf]; linarith [F.stigma_nonneg l s b]
  · obtain ⟨s, b, h⟩ := hpos
    exact ⟨s, b, by rw [F.welfare_charge l hf]; linarith⟩

theorem fine_not_justified {l : C.Law} (hl : l ∈ C.feasible) (hf : F.isFine l) (hpos : ∃ s b, 0 < F.stigma l s b) :
    ¬ C.Justified l :=
  Contract.not_justified_of_superior (F.closed l hl hf) (Contract.superior_of_paretoBetter (F.levy_of_trigger hf hpos))

theorem no_levy_region_empty {l : C.Law} (hl : l ∈ C.feasible) (hf : F.isFine l) :
    ∃ l' ∈ C.feasible, ∀ s b, C.welfare l s b ≤ C.welfare l' s b :=
  ⟨F.charge l, F.closed l hl hf, fun s b => by rw [F.welfare_charge l hf]; linarith [F.stigma_nonneg l s b]⟩

theorem label_only {l : C.Law} (hf : F.isFine l) (h0 : ∀ s b, F.stigma l s b = 0) :
    (∀ s b, C.welfare (F.charge l) s b = C.welfare l s b) ∧ ¬ C.Superior (F.charge l) l ∧
      ¬ C.Superior l (F.charge l) := by
  have he : ∀ s b, C.welfare (F.charge l) s b = C.welfare l s b := fun s b => by
    rw [F.welfare_charge l hf, h0, add_zero]
  exact ⟨he, Contract.not_superior_of_le fun s b => (he s b).le,
    Contract.not_superior_of_le fun s b => (he s b).ge⟩

end FineToCharge

end ConstLevy
end Lex
