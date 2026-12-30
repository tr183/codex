import Lex.OrdinalSuffering
import Lex.ParameterBounds

namespace Lex.BothFree

open Contract OrdinalSuffering

variable {W : World} {C : Contract W} {a b : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}

theorem sup_alone (fa : FreedomTest C compt a) (fb : FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b) (hS : SuperiorP C (negS C a) (negS C b))
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧ (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have sa : SufferingTest C id {a, b} a := suff_pass_pref hS.1
  have sb : ¬ SufferingTest C id {a, b} b := suff_fail_sup hS hx
  refine ⟨fun hfl => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩,
    fun h1 h2 => PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl)) ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) sa sb h1 h2⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd hPb sb
  · exact iff_of_true fa fb |>.2 hPb
  · exact hR.2 hPb
  · exact hfl.elim id fun h => absurd hPb h

theorem floor_alone (fa : FreedomTest C compt a) (fb : FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b) (hab : ¬ SuperiorP C (negS C a) (negS C b))
    (hba : ¬ SuperiorP C (negS C b) (negS C a)) :
    (Floor C t a → ¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) ∧ ((Floor C t a ↔ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  obtain ⟨sa, sb⟩ := suff_both_of_neither hab hba
  refine ⟨fun h1 h2 => PairModels.od_left ⟨fun P hP hPb => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h1, h2⟩, fun hfl => PairModels.od_tie fun P hP => ?_⟩
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sa
    · exact fa
    · exact hR.2 hPb
    · exact h1
  · rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact iff_of_true sa sb
    · exact iff_of_true fa fb
    · exact hR
    · exact hfl

theorem aggregate_iff {x g s : ℝ} (hg : 0 ≤ g) (h0 : 0 ≤ s) (h1 : s < 1) :
    (∀ εN εR : ℝ, 0 ≤ εN → 0 ≤ εR → s * εR + (1 - s) * εN ≤ g → 1 + εN < (x - 1) * (1 + εR)) ↔ 2 + g / (1 - s) < x := by
  have hs : 0 < 1 - s := by linarith
  have hn : 0 ≤ g / (1 - s) := div_nonneg hg hs.le
  constructor
  · intro H
    have := H (g / (1 - s)) 0 hn le_rfl (by rw [mul_zero, zero_add, mul_div_cancel₀ _ hs.ne'])
    linarith
  · intro hx εN εR hN hR hag
    have : εN ≤ g / (1 - s) := by rw [le_div_iff₀ hs]; nlinarith [mul_nonneg h0 hR]
    nlinarith

example : (2 : ℝ) + 0.78 / (1 - 0.35) = 3.2 ∧ (2 : ℝ) + 0.78 = 2.78 := by norm_num

end Lex.BothFree
