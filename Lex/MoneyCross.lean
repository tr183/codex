import Lex.TaxMoneyPairs

namespace Lex.MoneyCross

open Contract MinCascade

variable {W : World} {C : Contract W}
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {a b : C.Law}

theorem money_cross (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hxb : ¬ PrefersP C (C.welfare b) (C.welfare a))
    {ma mb : ℝ} (hfa' : ∀ t, Floor C t a ↔ t ≤ ma) (hfb' : ∀ t, Floor C t b ↔ t ≤ mb) :
    (SuperiorP C (negS C a) (negS C b) → mb ≤ ma →
        OrderOfDecision C id {a, b} compt lift ma = {a}) ∧
    (SuperiorP C (negS C a) (negS C b) → ma < mb →
        OrderOfDecision C id {a, b} compt lift mb = {a, b}) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) → mb < ma →
        OrderOfDecision C id {a, b} compt lift ma = {a}) ∧
    (¬ SuperiorP C (negS C a) (negS C b) → ¬ SuperiorP C (negS C b) (negS C a) → ma = mb →
        OrderOfDecision C id {a, b} compt lift ma = {a, b}) := by
  refine ⟨fun hS hle => ?_, fun hS hlt => ?_, fun h1 h2 hlt => ?_, fun h1 h2 heq => ?_⟩
  · exact (OrdinalSuffering.plain_sup (compt := compt) (lift := lift) (t := ma) hfa hR hS hxb).1
      (Or.inl ((hfa' ma).2 le_rfl))
  · exact (OrdinalSuffering.plain_sup (compt := compt) (lift := lift) (t := mb) hfa hR hS hxb).2
      ((hfb' mb).2 le_rfl) (fun h => absurd ((hfa' mb).1 h) (not_le.2 hlt))
  · exact (OrdinalSuffering.plain_neither (compt := compt) (lift := lift) (t := ma) hfa hfb hR h1 h2).2
      ((hfa' ma).2 le_rfl) (fun h => absurd ((hfb' ma).1 h) (not_le.2 hlt))
  · exact (OrdinalSuffering.plain_neither (compt := compt) (lift := lift) (t := ma) hfa hfb hR h1 h2).1
      (iff_of_true ((hfa' ma).2 le_rfl) ((hfb' ma).2 heq.le))

end Lex.MoneyCross
