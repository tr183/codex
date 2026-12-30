import Lex.BareStepOne
import Lex.PairModels
import Lex.SmallTable

namespace Lex.BareNeedsMet

open Finset Contract BareStepOne

variable {W : World} {C : Contract W} {a b : C.Law}

theorem alike_of_needs_met {g d : C.Law → C.State → W.Being → ℝ} {f : C.State → W.Being → ℝ → ℝ} {need : C.State → W.Being → ℝ}
    (ha : ∀ s x, C.suffering a s x = d a s x + f s x (g a s x)) (hb : ∀ s x, C.suffering b s x = d b s x + f s x (g b s x))
    (h0 : ∀ s x w, need s x ≤ w → f s x w = 0) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, (need s x ≤ g a s x ∧ need s x ≤ g b s x) ∨ g a s x = g b s x) : Alike C a b := fun s x => by
  rw [ha, hb, hd]
  rcases hg s x with ⟨h1, h2⟩ | h
  · rw [h0 s x _ h1, h0 s x _ h2]
  · rw [h]

theorem kept_of_needs_met {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {t : ℝ} {g d : C.Law → C.State → W.Being → ℝ}
    {f : C.State → W.Being → ℝ → ℝ} {need : C.State → W.Being → ℝ}
    (ha : ∀ s x, C.suffering a s x = d a s x + f s x (g a s x)) (hb : ∀ s x, C.suffering b s x = d b s x + f s x (g b s x))
    (h0 : ∀ s x w, need s x ≤ w → f s x w = 0) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, (need s x ≤ g a s x ∧ need s x ≤ g b s x) ∨ g a s x = g b s x)
    (hfa : ∀ x y, C.free a x y) (hfb : ∀ x y, C.free b x y) (hR : AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b) :
    ((Floor C t a ↔ Floor C t b) → OrderOfDecision C A {a, b} compt t = {a, b}) ∧
      (Floor C t a → ¬ Floor C t b → OrderOfDecision C A {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C A {a, b} compt t = {b}) :=
  plain_alike (alike_of_needs_met ha hb h0 hd hg) hfa hfb hR

theorem of_deprivation {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ} (h : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s x, d a s x = d b s x)
    (hg : ∀ s x, (θ ≤ g a s x ∧ θ ≤ g b s x) ∨ g a s x = g b s x) : Alike C a b :=
  alike_of_needs_met (f := fun _ _ => σ) (need := fun _ _ => θ) (h.split a) (h.split b) (fun _ _ w => h.zero w) hd hg

section Numbers

open SmallTable

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 30 else 12) else if b = 1 then (if l then 15 else 40) else if b = 2 then (if s = 0 then -3 else 7) else if b = 3 then -2 else 6

noncomputable def goods (l : Bool) (b : Fin 5) : ℝ := if b = 0 then (if l then 30 else 12) else if b = 1 then (if l then 15 else 40) else if b = 3 then 1 else 7

noncomputable def other (s : Fin 3) (b : Fin 5) : ℝ := if b = 2 ∧ s = 0 then 3 else 0

noncomputable def needs (b : Fin 5) : ℝ := if b = 0 then 10 else if b = 1 then 14 else 3

example : Alike (mk tab) true false := by
  refine alike_of_needs_met (C := mk tab) (g := fun l _ b => goods l b) (d := fun _ s b => other s b)
    (f := fun _ b w => max (needs b - w) 0) (need := fun _ b => needs b) (fun s x => ?_) (fun s x => ?_) (fun _ _ w h => max_eq_right (by linarith)) (fun _ _ => rfl) fun s x => ?_
  · show max (-(tab true s x)) 0 = other s x + max (needs x - goods true x) 0
    unfold tab goods needs other; fin_cases x <;> fin_cases s <;> norm_num
  · show max (-(tab false s x)) 0 = other s x + max (needs x - goods false x) 0
    unfold tab goods needs other; fin_cases x <;> fin_cases s <;> norm_num
  · unfold goods needs; fin_cases x <;> norm_num

end Numbers

end Lex.BareNeedsMet

#print axioms Lex.BareNeedsMet.alike_of_needs_met
#print axioms Lex.BareNeedsMet.kept_of_needs_met
#print axioms Lex.BareNeedsMet.of_deprivation
