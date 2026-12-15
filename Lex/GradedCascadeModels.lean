import Lex.GradedCascade
import Lex.ChoiceConsistencyModels

open Filter

namespace Lex.GradedCascade.Models

open Contract Suffering Lex.ChoiceConsistency Lex.ChoiceConsistency.Models Lex.GradedCascade

section Small

variable {B : Type} [Fintype B] {n : ℕ} {g s : Fin n → B → ℝ} {hg : ∀ l x, 0 ≤ g l x} {hs : ∀ l x, 0 ≤ s l x}
  {cap : ℝ} {hcap : ∀ l, ∑ x, g l x ≤ cap}

theorem wfs_all (M : Set (Fin n)) (l : Fin n) :
    WFSOn (contract (mkSpec n g s hg hs cap hcap)) M (instS _).competent (instS _).lift l :=
  fun _ _ hx _ => absurd trivial hx

theorem checked_none (M : Set (Fin n)) (l : Fin n) :
    ¬ CheckedCOn (contract (mkSpec n g s hg hs cap hcap)) M (instS _).holder (instS _).toControl l := by
  intro hc
  obtain ⟨o', ho, -⟩ := hc.1 ()
  exact ho (Control.same_refl _ _)

theorem er_all (l : Fin n) :
    EqualRightsAmong (contract (mkSpec n g s hg hs cap hcap)) (Alike (contract (mkSpec n g s hg hs cap hcap)) l) l :=
  fun _ _ _ _ _ _ => Iff.rfl

theorem floor_all {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (l : Fin n) :
    Floor (contract (mkSpec n g s hg hs cap hcap)) t l := by
  intro st b
  cases b with
  | inl _ => simpa using ht0
  | inr x => simpa [mkSpec] using ht l x

theorem gc_mk {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    gcOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t voters M =
      gradedOn [veilGrade (contract (mkSpec n g s hg hs cap hcap)),
        ind (VPOn (contract (mkSpec n g s hg hs cap hcap)) Set.univ),
        ind (Unbeaten (contract (mkSpec n g s hg hs cap hcap)) voters
          (s1On (contract (mkSpec n g s hg hs cap hcap)) Set.univ))] M := by
  unfold gcOn grades
  rw [cascadeOn_mk ht ht0]
  simp only [gradedOn, argmaxOn_ind_all (wfs_all _), argmaxOn_ind_none (checked_none _), argmaxOn_ind_all er_all,
    argmaxOn_ind_all (floor_all ht ht0)]

theorem gc11_mk [Nonempty B] {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    gc11On (contract (mkSpec n g s hg hs cap hcap)) (instS _) t (minW g s) voters M =
      gradedOn [veilGrade (contract (mkSpec n g s hg hs cap hcap)),
        ind (VPOn (contract (mkSpec n g s hg hs cap hcap)) (JustOn (contract (mkSpec n g s hg hs cap hcap)) Set.univ)),
        ind (· ∈ fixedOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t (minW g s) voters Set.univ)] M := by
  have hm : ∀ l, min (minW g s l) t = t := fun l =>
    min_eq_right (le_min ht0 (Finset.le_inf' _ _ fun x _ => ht l x))
  unfold gc11On grades11
  simp only [List.cons_append, List.nil_append, gradedOn, argmaxOn_ind_all (wfs_all _),
    argmaxOn_ind_none (checked_none _), argmaxOn_ind_all er_all,
    argmaxOn_of_const (c := fun l => min (minW g s l) t) (fun x y => by simp only [hm, le_refl])]
  rfl

theorem veilGrade_unique {a0 b0 : Fin n}
    (hsup : ∀ a b, (contract (mkSpec n g s hg hs cap hcap)).Superior a b ↔ (a = a0 ∧ b = b0)) (l : Fin n) :
    veilGrade (contract (mkSpec n g s hg hs cap hcap)) l = if l = b0 then -1 else 0 := by
  unfold veilGrade dominators
  by_cases hl : l = b0
  · have e : {l' | l' ∈ (contract (mkSpec n g s hg hs cap hcap)).feasible ∧
        (contract (mkSpec n g s hg hs cap hcap)).Superior l' l} = {a0} := by
      ext l'
      simp only [Set.mem_setOf_eq, hsup, Set.mem_singleton_iff, hl, and_true]
      exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
    rw [e, Set.ncard_singleton, if_pos hl]
    norm_num
  · have e : {l' | l' ∈ (contract (mkSpec n g s hg hs cap hcap)).feasible ∧
        (contract (mkSpec n g s hg hs cap hcap)).Superior l' l} = ∅ := by
      ext l'
      simp only [Set.mem_setOf_eq, hsup, hl, and_false, Set.mem_empty_iff_false]
    rw [e, Set.ncard_empty, if_neg hl]
    norm_num

theorem veilGrade_none (hsup : ∀ a b, ¬ (contract (mkSpec n g s hg hs cap hcap)).Superior a b) (l : Fin n) :
    veilGrade (contract (mkSpec n g s hg hs cap hcap)) l = 0 := by
  unfold veilGrade dominators
  have e : {l' | l' ∈ (contract (mkSpec n g s hg hs cap hcap)).feasible ∧
      (contract (mkSpec n g s hg hs cap hcap)).Superior l' l} = ∅ := by
    ext l'
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ => hsup l' l
  rw [e, Set.ncard_empty]
  norm_num

end Small

theorem ind_of {α : Type*} {P : α → Prop} {x : α} (h : P x) : ind P x = 1 := by simp [ind, h]
theorem ind_of_not {α : Type*} {P : α → Prop} {x : α} (h : ¬ P x) : ind P x = 0 := by simp [ind, h]

theorem ind_eq {α : Type*} {P Q : α → Prop} [DecidablePred Q] (h : ∀ x, P x ↔ Q x) (x : α) :
    ind P x = if Q x then 1 else 0 := by
  by_cases hq : Q x
  · rw [if_pos hq, ind_of ((h x).2 hq)]
  · rw [if_neg hq, ind_of_not fun hp => hq ((h x).1 hp)]

namespace M1

open Lex.ChoiceConsistency.Models.M1

theorem gcS (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) Set.univ),
      ind (Unbeaten (contract S) voters (s1On (contract S) Set.univ))] M :=
  gc_mk ht (by norm_num) M

theorem gc11S (M : Set (Fin 3)) : gc11On (contract S) (instS S) (-10) (minW g s) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) (JustOn (contract S) Set.univ)),
      ind (· ∈ fixedOn (contract S) (instS S) (-10) (minW g s) voters Set.univ)] M :=
  gc11_mk ht (by norm_num) M

theorem J_univ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 2} := by
  ext l; fin_cases l <;> simp [JustOn, Lex.ChoiceConsistency.maxOn, sup_iff]

theorem v0 (l : Fin 3) : veilGrade (contract S) l = if l = 1 then -1 else 0 := veilGrade_unique sup_iff l

theorem vp (M : Set (Fin 3)) (l : Fin 3) : VPOn (contract S) M l :=
  vpOn_of fun _ _ => not_vsup_of fun x => by rw [hs0, hs0]

theorem unb (l : Fin 3) : Unbeaten (contract S) voters (s1On (contract S) Set.univ) l ↔ l ≠ 1 := by
  rw [s1On_S, J_univ]
  fin_cases l <;> simp [Unbeaten, margin_pos]

theorem fixed_univ :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0, 2} := by
  rw [fixed_S, s1In_S, J_univ]
  have hm : Lex.ChoiceConsistency.maxOn (Lex.ChoiceConsistency.Beats (contract S) voters) ({0, 2} : Set (Fin 3)) = {0, 2} := by
    ext l; fin_cases l <;> simp [Lex.ChoiceConsistency.maxOn, Lex.ChoiceConsistency.Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact Set.insert_nonempty _ _), hm]

noncomputable def rk (l : Fin 3) : ℝ := if l = 1 then 0 else 1

theorem gc_rank (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M = argmaxOn rk M := by
  rw [gcS]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, ind_of (vp _ _), ind_eq unb, rk]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc11_rank (M : Set (Fin 3)) :
    gc11On (contract S) (instS S) (-10) (minW g s) voters M = argmaxOn rk M := by
  rw [gc11S, fixed_univ]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, ind_of (vp _ _), rk]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc_xy : gcOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_univ : gcOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0, 2} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_xy : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_univ : gc11On (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0, 2} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem frontier (Ch : Set (Fin 3) → Set (Fin 3)) (hsub : ∀ M, Ch M ⊆ M)
    (hne : ∀ M : Set (Fin 3), M.Finite → M.Nonempty → (Ch M).Nonempty) (hR : Respects (contract S).Superior Ch)
    (hS : SymmetricOn (contract S).Superior Ch) : ¬ SenBeta Ch :=
  not_beta_of_symmetric (x := 0) (y := 1) (z := 2) hsub hne hR hS sup21 (by decide) (by simp [sup_iff])
    (by simp [sup_iff]) (by decide) (by simp [sup_iff]) (by simp [sup_iff])

theorem gc_not_symmetric : ¬ SymmetricOn (contract S).Superior (gcOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h 0 1 (by decide) (by simp [sup_iff]) (by simp [sup_iff])
  rw [gc_xy] at this
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := this ▸ (by simp)
  simp at h1

end M1

namespace CE1

open Lex.ChoiceConsistency.Models.CE1

theorem gcS (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) Set.univ),
      ind (Unbeaten (contract S) voters (s1On (contract S) Set.univ))] M :=
  gc_mk ht (by norm_num) M

theorem gc11S (M : Set (Fin 3)) : gc11On (contract S) (instS S) (-10) (minW g s) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) (JustOn (contract S) Set.univ)),
      ind (· ∈ fixedOn (contract S) (instS S) (-10) (minW g s) voters Set.univ)] M :=
  gc11_mk ht (by norm_num) M

theorem v0 (l : Fin 3) : veilGrade (contract S) l = if l = 2 then -1 else 0 := veilGrade_unique sup_iff l

theorem nvsup_d (l' : Fin 3) : ¬ VSuperior (contract S) l' (2 : Fin 3) :=
  not_vsup_of (by intro x; fin_cases l' <;> fin_cases x <;> norm_num [s])

theorem vp (l : Fin 3) : VPOn (contract S) Set.univ l ↔ l = 2 := by
  fin_cases l
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (Set.mem_univ _) vsup10 0 (by norm_num [s])
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (Set.mem_univ _) vsup21 1 (by norm_num [s])
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' _ => nvsup_d l'

theorem vp11 (l : Fin 3) : VPOn (contract S) (JustOn (contract S) Set.univ) l ↔ l ≠ 0 := by
  rw [J_univ]
  fin_cases l
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (by simp) vsup10 0 (by norm_num [s])
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' hl' => by
      rcases hl' with rfl | rfl
      · exact nvsup01
      · exact vSuperior_irrefl _
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' _ => nvsup_d l'

theorem unb (l : Fin 3) : Unbeaten (contract S) voters (s1On (contract S) Set.univ) l ↔ l = 0 := by
  rw [s1_univ]
  fin_cases l <;> simp [Unbeaten, margin_pos]

noncomputable def rk (l : Fin 3) : ℝ := if l = 0 then 2 else if l = 1 then 1 else 0

noncomputable def rk11 (l : Fin 3) : ℝ := if l = 1 then 2 else if l = 0 then 1 else 0

theorem gc_rank (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M = argmaxOn rk M := by
  rw [gcS]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk, ind_eq unb, ind_eq vp]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc11_rank (M : Set (Fin 3)) :
    gc11On (contract S) (instS S) (-10) (minW g s) voters M = argmaxOn rk11 M := by
  rw [gc11S, fixed_univ]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk11, ind_eq vp11]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc_ab : gcOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_univ : gcOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_ab : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {1} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_univ : gc11On (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {1} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]

end CE1

namespace CE2

open Lex.ChoiceConsistency.Models.CE2

theorem gcS (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) Set.univ),
      ind (Unbeaten (contract S) voters (s1On (contract S) Set.univ))] M :=
  gc_mk ht (by norm_num) M

theorem gc11S (M : Set (Fin 3)) : gc11On (contract S) (instS S) (-10) (minW g s) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) (JustOn (contract S) Set.univ)),
      ind (· ∈ fixedOn (contract S) (instS S) (-10) (minW g s) voters Set.univ)] M :=
  gc11_mk ht (by norm_num) M

theorem v0 (l : Fin 3) : veilGrade (contract S) l = if l = 2 then -1 else 0 := veilGrade_unique sup_iff l

theorem J_univ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, Lex.ChoiceConsistency.maxOn, sup_iff]

theorem vsup21 : VSuperior (contract S) (2 : Fin 3) (1 : Fin 3) :=
  vsup_of (by intro x; fin_cases x <;> norm_num [s]) 0 (by norm_num [s])

theorem nvsup_2 (l' : Fin 3) : ¬ VSuperior (contract S) l' (2 : Fin 3) :=
  not_vsup_of (by intro x; fin_cases l' <;> fin_cases x <;> norm_num [s])

theorem margin_nonpos (a b : Fin 3) : ¬ 0 < margin (contract S) voters a b := by
  fin_cases a <;> fin_cases b <;> rw [margin_S] <;> simp only [Fin.sum_univ_two] <;> norm_num [g, s]

theorem vp (l : Fin 3) : VPOn (contract S) Set.univ l ↔ l = 2 := by
  fin_cases l
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (Set.mem_univ _) vsup20 0 (by norm_num [s])
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (Set.mem_univ _) vsup01 0 (by norm_num [s])
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' _ => nvsup_2 l'

theorem vp11 (l : Fin 3) : VPOn (contract S) (JustOn (contract S) Set.univ) l ↔ l ≠ 1 := by
  rw [J_univ]
  fin_cases l
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' hl' => by
      rcases hl' with rfl | rfl
      · exact vSuperior_irrefl _
      · exact nvsup10
  · refine iff_of_false ?_ (by decide)
    exact not_vpOn (by simp) vsup01 0 (by norm_num [s])
  · refine iff_of_true ?_ (by decide)
    exact vpOn_of fun l' _ => nvsup_2 l'

theorem unb (l : Fin 3) : Unbeaten (contract S) voters (s1On (contract S) Set.univ) l :=
  fun l' _ => margin_nonpos l' l

theorem s1In_univ : s1In (contract S) (Set.univ : Set (Fin 3)) = {0} := by
  unfold s1In; rw [J_univ, step1_01]

theorem fixed_univ :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [fixed_S, s1In_univ]; exact step6Smith_single _ _

noncomputable def rk (l : Fin 3) : ℝ := if l = 2 then 0 else 1

noncomputable def rk11 (l : Fin 3) : ℝ := if l = 0 then 2 else if l = 1 then 1 else 0

theorem gc_rank (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M = argmaxOn rk M := by
  rw [gcS]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk, ind_of (unb _), ind_eq vp]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc11_rank (M : Set (Fin 3)) :
    gc11On (contract S) (instS S) (-10) (minW g s) voters M = argmaxOn rk11 M := by
  rw [gc11S, fixed_univ]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk11, ind_eq vp11]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc_01 : gcOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0, 1} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_12 : gcOn (contract S) (instS S) (-10) voters ({1, 2} : Set (Fin 3)) = {1} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_20 : gcOn (contract S) (instS S) (-10) voters ({2, 0} : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_univ : gcOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0, 1} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_01 : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_12 : gc11On (contract S) (instS S) (-10) (minW g s) voters ({1, 2} : Set (Fin 3)) = {1} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_20 : gc11On (contract S) (instS S) (-10) (minW g s) voters ({2, 0} : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_univ : gc11On (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]

end CE2

namespace CE3

open Lex.ChoiceConsistency.Models.CE3

theorem gcS (M : Set (Fin 4)) : gcOn (contract S) (instS S) (-10) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) Set.univ),
      ind (Unbeaten (contract S) voters (s1On (contract S) Set.univ))] M :=
  gc_mk ht (by norm_num) M

theorem gc11S (M : Set (Fin 4)) : gc11On (contract S) (instS S) (-10) (minW g s) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) (JustOn (contract S) Set.univ)),
      ind (· ∈ fixedOn (contract S) (instS S) (-10) (minW g s) voters Set.univ)] M :=
  gc11_mk ht (by norm_num) M

theorem v0 (l : Fin 4) : veilGrade (contract S) l = 0 := veilGrade_none no_sup l

theorem vp (M : Set (Fin 4)) (l : Fin 4) : VPOn (contract S) M l :=
  vpOn_of fun _ _ => not_vsup_of fun x => by rw [hs0, hs0]

theorem not_unb (l : Fin 4) : ¬ Unbeaten (contract S) voters (s1On (contract S) Set.univ) l := by
  rw [s1On_S, J_eq]
  intro hu
  fin_cases l
  · exact hu 1 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 2 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))

noncomputable def rk (_ : Fin 4) : ℝ := 0

noncomputable def rk11 (l : Fin 4) : ℝ := if l = 3 then 0 else 1

theorem gc_rank (M : Set (Fin 4)) : gcOn (contract S) (instS S) (-10) voters M = argmaxOn rk M := by
  rw [gcS]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp [lexGe, v0, rk, ind_of (vp _ _), ind_of_not (not_unb _)]

theorem gc11_rank (M : Set (Fin 4)) :
    gc11On (contract S) (instS S) (-10) (minW g s) voters M = argmaxOn rk11 M := by
  rw [gc11S, fixed_univ]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk11, ind_of (vp _ _)]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc_univ : gcOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 4)) = Set.univ := by
  rw [gc_rank]; ext l; simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_AD : gcOn (contract S) (instS S) (-10) voters ({0, 3} : Set (Fin 4)) = {0, 3} := by
  rw [gc_rank]; ext l; simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_AB : gcOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 4)) = {0, 1} := by
  rw [gc_rank]; ext l; simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_univ :
    gc11On (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 4)) = {0, 1, 2} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_AD : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 3} : Set (Fin 4)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_AB : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 4)) = {0, 1} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk11, Fin.forall_fin_succ, Fin.exists_fin_succ]

end CE3

namespace X3

open Lex.ChoiceConsistency.Models.X3

theorem gcS (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) Set.univ),
      ind (Unbeaten (contract S) voters (s1On (contract S) Set.univ))] M :=
  gc_mk ht (by norm_num) M

theorem gc11S (M : Set (Fin 3)) : gc11On (contract S) (instS S) (-10) (minW g s) voters M =
    gradedOn [veilGrade (contract S), ind (VPOn (contract S) (JustOn (contract S) Set.univ)),
      ind (· ∈ fixedOn (contract S) (instS S) (-10) (minW g s) voters Set.univ)] M :=
  gc11_mk ht (by norm_num) M

theorem v0 (l : Fin 3) : veilGrade (contract S) l = if l = 1 then -1 else 0 := veilGrade_unique sup_iff l

theorem vp (M : Set (Fin 3)) (l : Fin 3) : VPOn (contract S) M l :=
  vpOn_of fun _ _ => not_vsup_of fun x => by rw [hs0, hs0]

theorem unb (l : Fin 3) : Unbeaten (contract S) voters (s1On (contract S) Set.univ) l ↔ l ≠ 2 := by
  rw [s1On_S, J_univ]
  fin_cases l <;> simp [Unbeaten, margin_pos]

noncomputable def rk (l : Fin 3) : ℝ := if l = 0 then 2 else if l = 2 then 1 else 0

theorem gc_rank (M : Set (Fin 3)) : gcOn (contract S) (instS S) (-10) voters M = argmaxOn rk M := by
  rw [gcS]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk, ind_of (vp _ _), ind_eq unb]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc11_rank (M : Set (Fin 3)) :
    gc11On (contract S) (instS S) (-10) (minW g s) voters M = argmaxOn rk M := by
  rw [gc11S, fixed_univ]
  refine gradedOn_eq_argmaxOn (fun x y => ?_) M
  simp only [lexGe, v0, rk, ind_of (vp _ _)]
  fin_cases x <;> fin_cases y <;> simp [ind] <;> norm_num

theorem gc_univ : gcOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc_xw : gcOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_univ : gc11On (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]
theorem gc11_xw : gc11On (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [gc11_rank]; ext l; fin_cases l <;> simp [argmaxOn, rk, Fin.forall_fin_succ, Fin.exists_fin_succ]

end X3

end Lex.GradedCascade.Models
