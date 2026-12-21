import Lex.OrdinalSuffering

namespace Lex.OrdinalSuffering

open Finset Contract MinCascade

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

theorem suff_pass_excused (hx : PrefersP C (C.welfare a) (C.welfare b)) : SufferingTest C id {a, b} a := by
  intro l' hl' _
  rcases hl' with rfl | hl'
  · exact Filter.Eventually.of_forall fun _ _ _ => le_refl _
  · rw [Set.mem_singleton_iff.1 hl']
    exact hx

theorem plain_indifferent (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hab : PrefersP C (C.welfare a) (C.welfare b)) (hba : PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt lift t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt lift t = {a}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass_excused hab
  have sb : SufferingTest C id {a, b} b := by rw [Set.pair_comm]; exact suff_pass_excused hba
  have fa := PairModels.freedom_free compt lift hfa
  have fb := PairModels.freedom_free compt lift hfb
  refine ⟨fun hfl => PairModels.od_tie fun P hP => ?_, fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_,
    Floor C t, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1

end Lex.OrdinalSuffering
