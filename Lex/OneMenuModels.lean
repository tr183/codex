import Lex.OneMenu
import Lex.ChoiceConsistencyModels

namespace Lex.OneMenu.Models

open Lex.ChoiceConsistency Lex.ChoiceConsistency.Models Contract Suffering

namespace X3

open Lex.ChoiceConsistency.Models.X3

local notation "F" => fixedOn (contract S) (instS S) (-10) (minW g s) voters

theorem F_ne : ∀ M : Set (Fin 3), M.Finite → M.Nonempty → (F M).Nonempty :=
  fun _ hM hne => fixedOn_nonempty _ _ _ _ hM hne

theorem F_wz : F ({1, 2} : Set (Fin 3)) = {2} := by
  have h : F ({1, 2} : Set (Fin 3)) ⊆ JustOn (contract S) ({1, 2} : Set (Fin 3)) :=
    fixedOn_subset_just (instS S) (-10) (minW g s) voters _
  rw [J_wz] at h
  exact (Set.Nonempty.subset_singleton_iff (F_ne _ (Set.toFinite _) ⟨1, by simp⟩)).1 h

def rkU (x : Fin 3) : ℕ := if x = 0 then 0 else if x = 1 then 2 else 1

theorem layersU : ∀ k ≤ 2, F {x | x ∈ (Set.univ : Set (Fin 3)) ∧ k ≤ rkU x} =
    {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 0 ≤ rkU x} = Set.univ := by ext x; simp
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 0} = {0} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, fixed_univ]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 1 ≤ rkU x} = {1, 2} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 1} = {2} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, F_wz]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 2 ≤ rkU x} = {1} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 2} = {1} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankU (x : Fin 3) : rank F Set.univ x = rkU x :=
  rank_eq_of_layers (K := 2) (fun x _ => by fin_cases x <;> simp [rkU]) layersU (Set.mem_univ x)

def rkXW (x : Fin 3) : ℕ := if x = 1 then 0 else 1

theorem layersXW : ∀ k ≤ 1, F {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ k ≤ rkXW x} =
    {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ rkXW x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ 0 ≤ rkXW x} = {0, 1} := by ext x; fin_cases x <;> simp [rkXW]
    have e2 : {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ rkXW x = 0} = {1} := by ext x; fin_cases x <;> simp [rkXW]
    rw [e1, e2, fixed_xw]
  · have e1 : {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ 1 ≤ rkXW x} = {0} := by ext x; fin_cases x <;> simp [rkXW]
    have e2 : {x | x ∈ ({0, 1} : Set (Fin 3)) ∧ rkXW x = 1} = {0} := by ext x; fin_cases x <;> simp [rkXW]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankXW {x : Fin 3} (hx : x ∈ ({0, 1} : Set (Fin 3))) : rank F ({0, 1} : Set (Fin 3)) x = rkXW x :=
  rank_eq_of_layers (K := 1) (fun x _ => by fin_cases x <;> simp [rkXW]) layersXW hx

theorem reversal :
    rank F ({0, 1} : Set (Fin 3)) 1 < rank F ({0, 1} : Set (Fin 3)) 0 ∧ rank F Set.univ 0 < rank F Set.univ 1 ∧
      (2 : Fin 3) ∉ F Set.univ ∧ ChoiceConsistency.Beats (contract S) voters 1 0 := by
  refine ⟨?_, ?_, ?_, (margin_pos 1 0).2 (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [rankXW (by simp), rankXW (by simp)]; decide
  · rw [rankU, rankU]; decide
  · rw [fixed_univ]; simp

theorem no_stable_order : ¬ ∃ R : Fin 3 → Fin 3 → Prop,
    F Set.univ = bestOn R Set.univ ∧ F ({0, 1} : Set (Fin 3)) = bestOn R {0, 1} := by
  rintro ⟨R, hU, hXW⟩
  have h0 : (0 : Fin 3) ∈ bestOn R Set.univ := by rw [← hU, fixed_univ]; simp
  have h0' : (0 : Fin 3) ∈ bestOn R ({0, 1} : Set (Fin 3)) := ⟨by simp, fun y _ => h0.2 y (Set.mem_univ y)⟩
  rw [← hXW, fixed_xw] at h0'
  simp at h0'

theorem not_warpIn : ¬ WARPIn F (Set.univ : Set (Fin 3)) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.subset_univ _) le_rfl ⟨0, by rw [fixed_univ]; simp, by simp⟩
  rw [fixed_xw, fixed_univ] at this
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) ∩ {0, 1} := this ▸ rfl
  simp at h1

theorem not_stable : ¬ ∀ U ⊆ (Set.univ : Set (Fin 3)), ∀ x ∈ U, ∀ y ∈ U,
    (rank F U x ≤ rank F U y ↔ rank F Set.univ x ≤ rank F Set.univ y) := fun h =>
  not_warpIn ((stable_iff_warp fixed_sub F_ne (Set.toFinite _)).1 h)

theorem no_grade (gr : Fin 3 → ℝ) (hB : ∀ a b, ChoiceConsistency.Beats (contract S) voters a b → gr b < gr a)
    (hS : ∀ a b, (contract S).Superior a b → gr b < gr a) : False := by
  have h1 := hB 1 0 ((margin_pos 1 0).2 (Or.inl ⟨rfl, rfl⟩))
  have h2 := hB 0 2 ((margin_pos 0 2).2 (Or.inr ⟨rfl, rfl⟩))
  have h3 := hS 2 1 sup21
  linarith

theorem article_disagrees :
    peelChoice F Set.univ ({0, 1} : Set (Fin 3)) = {0} ∧ F ({0, 1} : Set (Fin 3)) = {1} := by
  refine ⟨?_, fixed_xw⟩
  rw [peel_slice fixed_sub F_ne (Set.toFinite _) (c := (0 : Fin 3)) (by rw [fixed_univ]; simp) (by simp)
    (Set.subset_univ _), fixed_univ]
  ext x; fin_cases x <;> simp

end X3

namespace CE2

open Lex.ChoiceConsistency.Models.CE2

local notation "F" => fixedOn (contract S) (instS S) (-10) (minW g s) voters

theorem F_ne : ∀ M : Set (Fin 3), M.Finite → M.Nonempty → (F M).Nonempty :=
  fun _ hM hne => fixedOn_nonempty _ _ _ _ hM hne

theorem J_univ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, ChoiceConsistency.maxOn, sup_iff]

theorem F_univ : F (Set.univ : Set (Fin 3)) = {0} := by
  rw [fixed_S]; unfold s1In; rw [J_univ, step1_01]; exact step6Smith_single _ _

def rkU (x : Fin 3) : ℕ := x.val

theorem layersU : ∀ k ≤ 2, F {x | x ∈ (Set.univ : Set (Fin 3)) ∧ k ≤ rkU x} =
    {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 0 ≤ rkU x} = Set.univ := by ext x; simp
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 0} = {0} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, F_univ]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 1 ≤ rkU x} = {1, 2} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 1} = {1} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, fixed_12]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 2 ≤ rkU x} = {2} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 2} = {2} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankU (x : Fin 3) : rank F Set.univ x = rkU x :=
  rank_eq_of_layers (K := 2) (fun x _ => by fin_cases x <;> simp [rkU]) layersU (Set.mem_univ x)

theorem article_disagrees :
    peelChoice F Set.univ ({2, 0} : Set (Fin 3)) = {0} ∧ F ({2, 0} : Set (Fin 3)) = {2} := by
  refine ⟨?_, fixed_20⟩
  rw [peel_slice fixed_sub F_ne (Set.toFinite _) (c := (0 : Fin 3)) (by rw [F_univ]; simp) (by simp)
    (Set.subset_univ _), F_univ]
  ext x; fin_cases x <;> simp

end CE2

namespace CE3

open Lex.ChoiceConsistency.Models.CE3

local notation "F" => fixedOn (contract S) (instS S) (-10) (minW g s) voters

theorem F_ne : ∀ M : Set (Fin 4), M.Finite → M.Nonempty → (F M).Nonempty :=
  fun _ hM hne => fixedOn_nonempty _ _ _ _ hM hne

def rkU (x : Fin 4) : ℕ := if x = 3 then 1 else 0

theorem layersU : ∀ k ≤ 1, F {x | x ∈ (Set.univ : Set (Fin 4)) ∧ k ≤ rkU x} =
    {x | x ∈ (Set.univ : Set (Fin 4)) ∧ rkU x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 4)) ∧ 0 ≤ rkU x} = Set.univ := by ext x; simp
    have e2 : {x | x ∈ (Set.univ : Set (Fin 4)) ∧ rkU x = 0} = {0, 1, 2} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, fixed_univ]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 4)) ∧ 1 ≤ rkU x} = {3} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 4)) ∧ rkU x = 1} = {3} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankU (x : Fin 4) : rank F Set.univ x = rkU x :=
  rank_eq_of_layers (K := 1) (fun x _ => by fin_cases x <;> simp [rkU]) layersU (Set.mem_univ x)

theorem article_disagrees :
    peelChoice F Set.univ ({0, 1} : Set (Fin 4)) = {0, 1} ∧ F ({0, 1} : Set (Fin 4)) = {1} := by
  refine ⟨?_, fixed_AB⟩
  rw [peel_slice fixed_sub F_ne (Set.toFinite _) (c := (0 : Fin 4)) (by rw [fixed_univ]; simp) (by simp)
    (Set.subset_univ _), fixed_univ]
  ext x; fin_cases x <;> simp

end CE3

namespace M1

open Lex.ChoiceConsistency.Models.M1

local notation "F" => fixedOn (contract S) (instS S) (-10) (minW g s) voters

theorem F_ne : ∀ M : Set (Fin 3), M.Finite → M.Nonempty → (F M).Nonempty :=
  fun _ hM hne => fixedOn_nonempty _ _ _ _ hM hne

theorem F_univ : F (Set.univ : Set (Fin 3)) = {0, 2} := by
  rw [fixed_S, s1In_S]
  have hJ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 2} := by
    ext l; fin_cases l <;> simp [JustOn, ChoiceConsistency.maxOn, sup_iff]
  rw [hJ]
  have hm : ChoiceConsistency.maxOn (ChoiceConsistency.Beats (contract S) voters) ({0, 2} : Set (Fin 3)) = {0, 2} := by
    ext l; fin_cases l <;> simp [ChoiceConsistency.maxOn, ChoiceConsistency.Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact ⟨0, by simp⟩), hm]

theorem F_xy : F ({0, 1} : Set (Fin 3)) = {0, 1} := by
  rw [fixed_S, s1In_S]
  have hJ : JustOn (contract S) ({0, 1} : Set (Fin 3)) = {0, 1} := by
    ext l; fin_cases l <;> simp [JustOn, ChoiceConsistency.maxOn, sup_iff]
  rw [hJ]
  have hm : ChoiceConsistency.maxOn (ChoiceConsistency.Beats (contract S) voters) ({0, 1} : Set (Fin 3)) = {0, 1} := by
    ext l; fin_cases l <;> simp [ChoiceConsistency.maxOn, ChoiceConsistency.Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact ⟨0, by simp⟩), hm]

def rkU (x : Fin 3) : ℕ := if x = 1 then 1 else 0

theorem layersU : ∀ k ≤ 1, F {x | x ∈ (Set.univ : Set (Fin 3)) ∧ k ≤ rkU x} =
    {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 0 ≤ rkU x} = Set.univ := by ext x; simp
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 0} = {0, 2} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, F_univ]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 1 ≤ rkU x} = {1} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 1} = {1} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankU (x : Fin 3) : rank F Set.univ x = rkU x :=
  rank_eq_of_layers (K := 1) (fun x _ => by fin_cases x <;> simp [rkU]) layersU (Set.mem_univ x)

theorem article_disagrees :
    peelChoice F Set.univ ({0, 1} : Set (Fin 3)) = {0} ∧ F ({0, 1} : Set (Fin 3)) = {0, 1} := by
  refine ⟨?_, F_xy⟩
  rw [peel_slice fixed_sub F_ne (Set.toFinite _) (c := (0 : Fin 3)) (by rw [F_univ]; simp) (by simp)
    (Set.subset_univ _), F_univ]
  ext x; fin_cases x <;> simp

end M1

namespace CE1

open Lex.ChoiceConsistency.Models.CE1

local notation "F" => fixedOn (contract S) (instS S) (-10) (minW g s) voters

theorem J_ad : JustOn (contract S) ({0, 2} : Set (Fin 3)) = {0, 2} := by
  ext l; fin_cases l <;> simp [JustOn, ChoiceConsistency.maxOn, sup_iff]

theorem step1_ad : filterOr (contract S) ({0, 2} : Set (Fin 3)) (VPOn (contract S) {0, 2}) = {2} := by
  have hd : VPOn (contract S) ({0, 2} : Set (Fin 3)) 2 := vpOn_of fun l' hl' => by
    rcases hl' with rfl | rfl
    · exact not_vsup_of (by intro x; fin_cases x <;> norm_num [s])
    · exact vSuperior_irrefl _
  have hv : VSuperior (contract S) (2 : Fin 3) (0 : Fin 3) :=
    vsup_of (by intro x; fin_cases x <;> norm_num [s]) 0 (by norm_num [s])
  have ha : ¬ VPOn (contract S) ({0, 2} : Set (Fin 3)) 0 := not_vpOn (by simp) hv 0 (by norm_num [s])
  rw [filterOr_eq_fallback, fallback_eq_of_exists ⟨2, by simp, hd⟩]
  ext l
  fin_cases l
  · simp [ha]
  · simp
  · simp [hd]

theorem F_ad : F ({0, 2} : Set (Fin 3)) = {2} := by
  rw [fixed_S]; unfold s1In; rw [J_ad, step1_ad]; exact step6Smith_single _ _

def rkU (x : Fin 3) : ℕ := if x = 1 then 0 else if x = 2 then 1 else 2

theorem layersU : ∀ k ≤ 2, F {x | x ∈ (Set.univ : Set (Fin 3)) ∧ k ≤ rkU x} =
    {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = k} := by
  intro k hk
  interval_cases k
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 0 ≤ rkU x} = Set.univ := by ext x; simp
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 0} = {1} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, fixed_univ]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 1 ≤ rkU x} = {0, 2} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 1} = {2} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2, F_ad]
  · have e1 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ 2 ≤ rkU x} = {0} := by ext x; fin_cases x <;> simp [rkU]
    have e2 : {x | x ∈ (Set.univ : Set (Fin 3)) ∧ rkU x = 2} = {0} := by ext x; fin_cases x <;> simp [rkU]
    rw [e1, e2]
    exact fixedOn_single _ _ _ _ _

theorem rankU (x : Fin 3) : rank F Set.univ x = rkU x :=
  rank_eq_of_layers (K := 2) (fun x _ => by fin_cases x <;> simp [rkU]) layersU (Set.mem_univ x)

end CE1

end Lex.OneMenu.Models
