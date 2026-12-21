import Lex.CoreAPG

namespace Lex.Contract

variable {W : World} {C : Contract W}

theorem superiorAPG_congr_right {cap : W.Being → Prop} {l₀ l l' : C.Law}
    (h : C.apgProfile cap (C.welfare l) = C.apgProfile cap (C.welfare l')) :
    C.SuperiorAPG cap l₀ l ↔ C.SuperiorAPG cap l₀ l' := by
  have hv : ∀ T φ, C.valueAPG cap T φ l = C.valueAPG cap T φ l' := fun T φ => by
    unfold valueAPG; rw [h]
  simp only [SuperiorAPG, PrefersAPG, hv]

theorem justifiedAPG_iff_of_apgProfile_eq {cap : W.Being → Prop} {l l' : C.Law}
    (hf : l ∈ C.feasible ↔ l' ∈ C.feasible)
    (h : C.apgProfile cap (C.welfare l) = C.apgProfile cap (C.welfare l')) :
    C.JustifiedAPG cap l ↔ C.JustifiedAPG cap l' := by
  unfold JustifiedAPG
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨hf.1 hl, fun l₀ h₀ hs => hn l₀ h₀ ((superiorAPG_congr_right h).2 hs)⟩
  · rintro ⟨hl, hn⟩
    exact ⟨hf.2 hl, fun l₀ h₀ hs => hn l₀ h₀ ((superiorAPG_congr_right h).1 hs)⟩

end Lex.Contract
