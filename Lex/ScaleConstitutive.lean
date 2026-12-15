import Lex.ScaleRanges
import Lex.ScaleKinds

open Finset

namespace Lex
namespace ScaleConstitutive

open ScaleRanges

variable {ι κ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq β]

omit [DecidableEq ι] in

theorem accepts_self (who : ι → β) (u : ι → ℝ) : Accepts who u u := fun _ _ _ _ _ => Iff.rfl

theorem acceptance_only_iff (who : ι → β) (u : ι → ℝ) (w : κ → ℝ) (x y : κ → ι)
    (hsame : ∀ k, who (x k) = who (y k)) :
    (∀ U, Accepts who u U → AllPrefer w U x y) ↔
      ScaleKinds.PerBeing Finset.univ w (fun k => who (x k)) (fun k => u (x k)) (fun k => u (y k)) := by
  constructor
  · intro h
    refine (ScaleKinds.cnc_iff _ _ _ _ _).1 fun a γ ha φ hφ => ?_
    have hU := accepts_cnc who (accepts_self who u) a γ ha
    have := h _ hU φ hφ
    unfold ScaleRanges.val at this
    have e : ∀ k, a (who (y k)) * u (y k) + γ (who (y k)) = a (who (x k)) * u (y k) + γ (who (x k)) := fun k => by
      rw [hsame k]
    simpa only [e] using this
  · intro h U hU φ hφ
    obtain ⟨a, c, ha, hv⟩ := acceptance_cnc who (accepts_self who u) hU
    have := (ScaleKinds.cnc_iff _ _ _ _ _).2 h a c ha φ hφ
    unfold ScaleRanges.val
    have e : ∀ i, U i = a (who i) * u i + c (who i) := hv
    simp only [e]
    have e2 : ∀ k, a (who (y k)) * u (y k) + c (who (y k)) = a (who (x k)) * u (y k) + c (who (x k)) := fun k => by
      rw [hsame k]
    simpa only [e2] using this

theorem acceptance_no_tradeoff (who : ι → β) (u : ι → ℝ) (w : κ → ℝ) (x y : κ → ι)
    (hsame : ∀ k, who (x k) = who (y k)) {a b : β}
    (ha : ∑ k ∈ ScaleKinds.fib Finset.univ (fun k => who (x k)) a, w k * u (x k) <
      ∑ k ∈ ScaleKinds.fib Finset.univ (fun k => who (x k)) a, w k * u (y k))
    (hb : ∑ k ∈ ScaleKinds.fib Finset.univ (fun k => who (x k)) b, w k * u (y k) <
      ∑ k ∈ ScaleKinds.fib Finset.univ (fun k => who (x k)) b, w k * u (x k)) :
    ¬ (∀ U, Accepts who u U → AllPrefer w U x y) ∧ ¬ (∀ U, Accepts who u U → AllPrefer w U y x) := by
  obtain ⟨h1, h2⟩ := ScaleKinds.no_verdict_on_tradeoff_abs Finset.univ w (fun k => who (x k))
    (fun k => u (x k)) (fun k => u (y k)) ha hb
  refine ⟨fun h => h1 ((acceptance_only_iff who u w x y hsame).1 h), fun h => h2 ?_⟩
  have hsame' : ∀ k, who (y k) = who (x k) := fun k => (hsame k).symm
  have := (acceptance_only_iff who u w y x hsame').1 h
  intro c φ hφ
  have hc := this c φ hφ
  have ef : ScaleKinds.fib Finset.univ (fun k => who (y k)) c = ScaleKinds.fib Finset.univ (fun k => who (x k)) c := by
    unfold ScaleKinds.fib; simp only [hsame']
  rw [ef] at hc
  exact hc

end ScaleConstitutive
end Lex
