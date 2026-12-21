import Lex.UniformHorizon
import Lex.StopLoss

open Finset Filter

namespace Lex.UHFiniteLevels

variable {W : World} {C : Contract W}

def FiniteLevels (C : Contract W) (l l' : C.Law) (P : Finset ℝ) : Prop :=
  ∀ s b, C.welfare l s b ∈ P ∧ C.welfare l' s b ∈ P

theorem value_repr {P : Finset ℝ} {l : C.Law} (hP : ∀ s b, C.welfare l s b ∈ P) {φ : ℝ → ℝ} {c : ℝ}
    {a : ℝ → ℝ} (hrep : ∀ x ∈ P, φ x = c + ∑ t ∈ P, a t * min x t) (T : ℕ) :
    C.value T φ l =
      c * C.value T (fun _ => 1) l + ∑ t ∈ P, a t * C.value T (fun x => min x t) l := by
  have hpt : ∀ s b, C.prob s * C.chance b * φ (C.welfare l s b) =
      c * (C.prob s * C.chance b * 1) +
        ∑ t ∈ P, a t * (C.prob s * C.chance b * min (C.welfare l s b) t) := by
    intro s b
    rw [hrep _ (hP s b), mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun t _ => by ring
  unfold Contract.value
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => hpt s b]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem value_one (T : ℕ) (l l' : C.Law) : C.value T (fun _ => 1) l = C.value T (fun _ => 1) l' := by
  simp only [Contract.value]

theorem prefers_iff_old_of_finiteLevels {l l' : C.Law} {P : Finset ℝ} (h : FiniteLevels C l l' P) :
    C.Prefers l l' ↔ UniformHorizon.OldPrefers C l l' := by
  refine ⟨UniformHorizon.prefers_old, fun ho => ?_⟩
  have hall : ∀ᶠ T in atTop, ∀ t ∈ P,
      C.value T (fun x => min x t) l' ≤ C.value T (fun x => min x t) l :=
    (Filter.eventually_all_finset P).2 fun t _ => ho _ (chooser_min t)
  refine hall.mono fun T hT φ hφ => ?_
  obtain ⟨c, a, ha, hrep, -⟩ := StopLoss.chooser_repr φ hφ P
  rw [value_repr (fun s b => (h s b).2) hrep, value_repr (fun s b => (h s b).1) hrep, value_one T l' l]
  exact add_le_add le_rfl (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hT t ht) (ha t ht))

theorem superior_iff_old_of_finiteLevels {l l' : C.Law} {P : Finset ℝ} (h : FiniteLevels C l l' P) :
    C.Superior l l' ↔ UniformHorizon.OldSuperior C l l' := by
  unfold Contract.Superior UniformHorizon.OldSuperior
  rw [prefers_iff_old_of_finiteLevels h]

end Lex.UHFiniteLevels
