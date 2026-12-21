import Lex.IntlDecisionOrder

namespace Lex.IntlDecisionOrder

open Contract MinCascade

variable {W : World} {C : Contract W} {lA lN : C.Law} {a v : W.Being} {s₀ s₁ : C.State} {D H : ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}

theorem vpost_tie_od_omit (P : Step1VeiledVerdicts.VPost C lA lN a v s₀ s₁ D H) (hDH : D = H) (hp : C.prob s₀ = C.prob s₁)
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free lN p x) (hl : lift lN p x = lA) (hfA : lA ∈ C.feasible)
    (hfa : ∀ x y, C.free lA x y) (hR : RightsTest C lN ↔ RightsTest C lA)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id lN ≤ C.value T id lA) :
    ((Floor C t lA ∨ ¬ Floor C t lN) → OrderOfDecision C id {lN, lA} compt lift t = {lA}) ∧
      (Floor C t lN → ¬ Floor C t lA → OrderOfDecision C id {lN, lA} compt lift t = {lN, lA}) :=
  OrdinalSuffering.curb_neither_free hx hl hfA hfa hR (IntlDecisionOrder.vpost_tie_neither P hDH hp).2
    (IntlDecisionOrder.vpost_tie_neither P hDH hp).1 hu

end Lex.IntlDecisionOrder
