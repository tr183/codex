import Lex.IntlDecisionOrder
import Lex.CoreOD

namespace Lex.IntlDecisionOrder

open Contract MinCascade Checks.TwoOffices

variable {H c : ℝ}

theorem cm_separating {hH : 0 ≤ H} {hc : 0 ≤ c} {r : Bool} : (cm H c hH hc r).Separating := by
  intro s s' h
  have h0 := Contract.bad_iff_of_conduct h 0
  have h1 := Contract.bad_iff_of_conduct h 1
  change badT s 0 ↔ badT s' 0 at h0
  change badT s 1 ↔ badT s' 1 at h1
  rcases s with ⟨_ | _, _ | _⟩ <;> rcases s' with ⟨_ | _, _ | _⟩ <;> simp [badT] at h0 h1 ⊢

theorem regressive_od_APG (hH : 0 ≤ H) (hc : 0 ≤ c) (cap : world.Being → Prop)
    {compt : (cm H c hH hc true).State → world.Being → Prop}
    {lift : (cm H c hH hc true).Law → world.Being → world.Liberty → (cm H c hH hc true).Law} (hc0 : 0 < c) :
    OrderOfDecision (cm H c hH hc true) ((cm H c hH hc true).apgProfile cap)
      {(false, false), (true, true)} compt lift (1 - H) = {(false, false)} := by
  have hA : (cm H c hH hc true).apgProfile cap = id :=
    funext (CoreOD.apgProfile_of_sep cm_separating cap)
  rw [hA]
  exact regressive_od hH hc hc0

theorem regressive_both_justifiedAPG {hH : 0 ≤ H} {hc : 0 ≤ c} (cap : world.Being → Prop) (h : 4 * c < H)
    (hc0 : 0 < c) :
    (cm H c hH hc true).JustifiedAPG cap (true, true) ∧ (cm H c hH hc true).JustifiedAPG cap (false, false) :=
  ⟨(Contract.justifiedAPG_iff_of_sep cm_separating cap).2 (regressive_both_justified (hH := hH) (hc := hc) h hc0).1,
    (Contract.justifiedAPG_iff_of_sep cm_separating cap).2 (regressive_both_justified (hH := hH) (hc := hc) h hc0).2⟩

end Lex.IntlDecisionOrder
