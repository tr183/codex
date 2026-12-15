import Lex.BoundedTransfersModel
import Lex.BoundedRedistributable

open Finset

namespace Lex.BoundedRedistributableModel

open Lex.BoundedTransfersModel

theorem boundedRedistributable (l : LawB) : Contract.BoundedRedistributable contractB G0 l :=
  boundedTransfers_G0.boundedRedistributable (Set.mem_univ _)

theorem not_redistributable (l : LawB) : ¬ Contract.Redistributable contractB G0 l := by
  classical
  intro hR
  let t : Fin 3 → ℝ := fun s => 5 - contractB.welfare l s (0, false)
  let τ : Fin 3 → ℕ × Bool → ℝ := fun s b =>
    (if b = (0, false) then t s else 0) - (if b = (0, true) then t s else 0)
  have hsum : ∀ s, ∑ b ∈ G0, τ s b = 0 := fun s => by
    rw [G0, Finset.sum_pair (by simp)]
    simp [τ]
  obtain ⟨l'', -, hw⟩ := hR τ hsum
  have e := hw 0 (0, false)
  have hin : ((0 : ℕ), false) ∈ G0 := by simp [G0]
  rw [ite_eq_left hin] at e
  have hτ : τ 0 (0, false) = t 0 := by simp [τ]
  rw [hτ] at e
  have hle := welfare_le l'' 0 (0, false)
  simp only [t] at e
  linarith

theorem lean_not_justified_br (y : Fin 3 → Set.Icc (-1 : ℝ) 1) : ¬ contractB.Justified (lean y) := by
  have ht : ∀ (l : LawB) s, Contract.total contractB G0 l s = contractB.welfare l s (0, false) +
      contractB.welfare l s (0, true) := fun l s => by
    unfold Contract.total; rw [G0, Finset.sum_pair (by simp)]
  unfold lean
  refine (boundedRedistributable lAmple).not_justified_of_redistribution
    (fun s b hb => by rw [welfare_out _ s hb, welfare_out _ s hb]) (fun s => ?_) ⟨0, ?_⟩
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith

end Lex.BoundedRedistributableModel

open Lex.BoundedTransfersModel Lex.BoundedRedistributableModel in

theorem Lex.premisesV3_boundedRedistributable_consistent :
    ∃ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (l : C.Law) (G : Finset W.Being),
      C.Justified l ∧ Lex.Derived.PremisesV3 C I l ∧ (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      2 ≤ G.card ∧ (∀ l' ∈ C.feasible, Lex.Contract.BoundedRedistributable C G l' ∧
        ¬ Lex.Contract.Redistributable C G l') ∧
      (∃ l' ∈ C.feasible, ¬ C.Justified l') :=
  ⟨_, contractB, instB, lAmple, G0, justified_ample, premisesV3, ⟨(0, true), (0, false), rfl, rfl⟩,
    by decide, fun l' _ => ⟨boundedRedistributable l', not_redistributable l'⟩,
    ⟨lean y0, Set.mem_univ _, lean_not_justified_br y0⟩⟩
