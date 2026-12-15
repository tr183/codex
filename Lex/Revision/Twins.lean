import Lex.Admission
import Lex.AdmittedPriors
import Lex.CoreAPG

open Filter

namespace Lex.Revision.Twins

open Lex

section Abstract

variable {Θ : Type*}

theorem admission_beats_twin_left {A : Set Θ} {a a' b : Θ → (ℝ → ℝ) → ℝ} (h : ∀ θ φ, a θ φ = a' θ φ) :
    Admission.Beats A a b ↔ Admission.Beats A a' b := by
  have e : a = a' := funext fun θ => funext fun φ => h θ φ
  rw [e]

theorem admission_beats_twin_right {A : Set Θ} {a b b' : Θ → (ℝ → ℝ) → ℝ} (h : ∀ θ φ, b θ φ = b' θ φ) :
    Admission.Beats A a b ↔ Admission.Beats A a b' := by
  have e : b = b' := funext fun θ => funext fun φ => h θ φ
  rw [e]

end Abstract

variable {W : World} (C : Contract W)

section Across

variable {Θ : Type*}

theorem valueP_twin {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (p : C.State → ℝ) (T : ℕ)
    (φ : ℝ → ℝ) : AdmittedPriors.valueP C p T φ l = AdmittedPriors.valueP C p T φ l' := by
  unfold AdmittedPriors.valueP
  simp only [h]

theorem beats_twin_left {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (A : Finset Θ)
    (p : Θ → C.State → ℝ) (k : C.Law) : AdmittedPriors.Beats C A p l k ↔ AdmittedPriors.Beats C A p l' k := by
  unfold AdmittedPriors.Beats
  simp only [valueP_twin C h]

theorem beats_twin_right {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (A : Finset Θ)
    (p : Θ → C.State → ℝ) (k : C.Law) : AdmittedPriors.Beats C A p k l ↔ AdmittedPriors.Beats C A p k l' := by
  unfold AdmittedPriors.Beats
  simp only [valueP_twin C h]

theorem rejected_twin {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (A : Finset Θ)
    (p : Θ → C.State → ℝ) :
    (∃ k ∈ C.feasible, AdmittedPriors.Beats C A p k l) ↔ ∃ k ∈ C.feasible, AdmittedPriors.Beats C A p k l' := by
  simp only [beats_twin_right C h]

theorem justifiedAcross_twin {l l' : C.Law} (hl : l ∈ C.feasible ↔ l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (A : Finset Θ) (p : Θ → C.State → ℝ) :
    AdmittedPriors.JustifiedAcross C A p l ↔ AdmittedPriors.JustifiedAcross C A p l' := by
  unfold AdmittedPriors.JustifiedAcross
  rw [hl]
  simp only [beats_twin_right C h]

end Across

theorem valueAPG_twin {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (cap : W.Being → Prop)
    (T : ℕ) (φ : ℝ → ℝ) : C.valueAPG cap T φ l = C.valueAPG cap T φ l' := by
  have e : C.welfare l = C.welfare l' := funext fun s => funext fun b => h s b
  unfold Contract.valueAPG
  rw [e]

theorem superiorAPG_twin_left {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b)
    (cap : W.Being → Prop) (k : C.Law) : C.SuperiorAPG cap l k ↔ C.SuperiorAPG cap l' k := by
  unfold Contract.SuperiorAPG Contract.PrefersAPG
  simp only [valueAPG_twin C h]

theorem superiorAPG_twin_right {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b)
    (cap : W.Being → Prop) (k : C.Law) : C.SuperiorAPG cap k l ↔ C.SuperiorAPG cap k l' := by
  unfold Contract.SuperiorAPG Contract.PrefersAPG
  simp only [valueAPG_twin C h]

theorem justifiedAPG_twin {l l' : C.Law} (hl : l ∈ C.feasible ↔ l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (cap : W.Being → Prop) :
    C.JustifiedAPG cap l ↔ C.JustifiedAPG cap l' := by
  unfold Contract.JustifiedAPG
  rw [hl]
  simp only [superiorAPG_twin_right C h]

end Lex.Revision.Twins
