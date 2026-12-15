import Lex.Characterization
import Lex.CascadeOrder

open Lex.Characterization

namespace Lex.CharacterizationCore

open Contract StepOrder CascadeOrder

variable {W : World} {C : Contract W}

def tf (C : Contract W) (I : Institutions C) (t : ℝ) : Fin 5 → C.Law → Prop :=
  ![VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, CheckedC C I.holder I.toControl,
    fun l => EqualRightsAmong C (Alike C l) l, Floor C t]

theorem tests_eq_ofFn (I : Institutions C) (t : ℝ) : tests C I t = List.ofFn (tf C I t) := by
  simp [tests, tf, List.ofFn_succ]

theorem run_eq_runG (S : Set C.Law) (Ps : List (C.Law → Prop)) : CascadeOrder.run C S Ps = runG S Ps := by
  induction Ps generalizing S with
  | nil => rfl
  | cons P Ps ih => exact ih _

theorem stepFloor_eq_top (I : Institutions C) (t : ℝ) (S : Set C.Law) :
    stepFloor C I t S = top (prof (tf C I t)) (lexP (pIdx 5)) S := by
  rw [stepFloor_eq_run, run_eq_runG, tests_eq_ofFn, run_ofFn]

noncomputable def orderOfDecision (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) : Set C.Law :=
  six C V (stepFloor C I t S)

theorem orderOfDecision_eq (I : Institutions C) (t : ℝ) (V : Finset W.Being) :
    orderOfDecision I t V = orderRule (prof (tf C I t)) (pIdx 5) (six C V) := by
  funext S
  unfold orderOfDecision orderRule
  rw [stepFloor_eq_top]

theorem orderOfDecision_characterized (I : Institutions C) (t : ℝ) (V : Finset W.Being) (F : Set C.Law → Set C.Law) :
    (∃ R, Axioms (prof (tf C I t)) (pIdx 5) (six C V) F R) ↔ F = orderOfDecision I t V := by
  rw [orderOfDecision_eq]
  exact characterization _ (pIdx_injective 5) _ F

theorem decisionL_eq (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) :
    DecisionL C I t (TRules C permits) task j E = orderOfDecision I t (electorate C task j E) (J C) := by
  rw [decisionL_tRules]
  rfl

theorem orderOfDecision_testPareto (I : Institutions C) (t : ℝ) (V : Finset W.Being) :
    TestPareto (prof (tf C I t)) (orderOfDecision I t V) := by
  rw [orderOfDecision_eq]
  exact orderRule_testPareto _ fun X => (tail_six V X).1

def σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1

theorem swapped_placements :
    (pIdx 5 ∘ σ.symm) 0 < (pIdx 5 ∘ σ.symm) 1 ∧
      ∀ i j : Fin 5, i < j → (i, j) ≠ (0, 1) → (pIdx 5 ∘ σ.symm) j < (pIdx 5 ∘ σ.symm) i := by
  unfold σ
  decide

theorem swapped_rule_eq (I : Institutions C) (t : ℝ) (V : Finset W.Being) (S : Set C.Law) :
    orderRule (prof (tf C I t)) (pIdx 5 ∘ σ.symm) (six C V) S =
      six C V (CascadeOrder.run C S [WeighedFreedomStrict C I.competent I.lift, VeiledProtects C,
        CheckedC C I.holder I.toControl, fun l => EqualRightsAmong C (Alike C l) l, Floor C t]) := by
  unfold orderRule
  congr 1
  have e : top (prof (tf C I t)) (lexP (pIdx 5 ∘ σ.symm)) S = top (prof (tf C I t ∘ σ)) (lexP (pIdx 5)) S := by
    ext a
    simp only [top, Set.mem_setOf_eq]
    exact and_congr Iff.rfl (forall₂_congr fun b _ => (lexP_prof_perm _ σ _ a b).symm)
  rw [e, ← run_ofFn, run_eq_runG]
  congr 1

theorem six_singleton (V : Finset W.Being) (x : C.Law) : six C V {x} = {x} := by
  have h := tail_six (C := C) V {x}
  apply Set.Subset.antisymm h.1
  obtain ⟨y, hy⟩ := h.2 (Set.singleton_nonempty x)
  have := h.1 hy
  rw [Set.mem_singleton_iff] at this
  subst this
  exact Set.singleton_subset_iff.2 hy

theorem suffering_before_freedom_chosen (t : ℝ) (V : Finset (Suffering.world W4.spec.kind).Being) :
    Axioms (prof (tf W4.soc W4.inst t)) (pIdx 5 ∘ σ.symm) (six W4.soc V)
        (orderRule (prof (tf W4.soc W4.inst t)) (pIdx 5 ∘ σ.symm) (six W4.soc V)) (lexP (pIdx 5 ∘ σ.symm)) ∧
      orderRule (prof (tf W4.soc W4.inst t)) (pIdx 5 ∘ σ.symm) (six W4.soc V) (J W4.soc) = {false} ∧
      orderOfDecision W4.inst t V (J W4.soc) = {true} := by
  refine ⟨orderRule_axioms _ ((pIdx_injective 5).comp (Equiv.injective _)) _, ?_, ?_⟩
  · rw [swapped_rule_eq]
    show six W4.soc V (CascadeOrder.run W4.soc (filterOr W4.soc (filterOr W4.soc (J W4.soc)
      (WeighedFreedomStrict W4.soc W4.inst.competent W4.inst.lift)) (VeiledProtects W4.soc)) _) = _
    rw [W4.freedom_first, run_eq_runG, runG_singleton, six_singleton]
  · unfold orderOfDecision
    have : stepFloor W4.soc W4.inst t (J W4.soc) = {true} := W4.cascade_suffering_first t
    rw [this, six_singleton]

theorem majority_before_floor_overrides (I : Institutions C) (t : ℝ) (V : Finset W.Being) {a b : C.Law}
    (hagree : ∀ P ∈ [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, CheckedC C I.holder I.toControl,
      fun l => EqualRightsAmong C (Alike C l) l], (P a ↔ P b))
    (hba : 0 < margin C V b a) (hab : ¬ 0 < margin C V a b) (hbb : ¬ 0 < margin C V b b) :
    runG (six C V (runG ({a, b} : Set C.Law) [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift,
      CheckedC C I.holder I.toControl, fun l => EqualRightsAmong C (Alike C l) l])) [Floor C t] = {b} :=
  count_before_overrides (beats := fun x y => 0 < margin C V x y) _ _ hagree hba hab hbb

end Lex.CharacterizationCore
