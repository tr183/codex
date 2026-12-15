import Lex.Revision.TestPriority
import Lex.StepsMin
import Lex.CharacterizationCore
import Lex.Environment

open Finset

namespace Lex.Revision.TestPriorityCore

open Lex Lex.Characterization Lex.ArchitectureAxioms Lex.MinCascade Lex.Revision.TestPriority

section Generic

variable {α : Type*}

theorem dom_ofFn_iff {n : ℕ} (t : Fin n → α → Prop) (a b : α) :
    Dom (List.ofFn t) a b ↔ prof t a ⊂ prof t b := by
  constructor
  · rintro ⟨h1, P, hP, hPb, hPa⟩
    obtain ⟨i, rfl⟩ : ∃ i, t i = P := by simpa using hP
    refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, mem_prof.2 hPb, fun h => hPa (mem_prof.1 h)⟩
    exact mem_prof.2 (h1 (t j) (by simp) (mem_prof.1 hj))
  · intro h
    obtain ⟨i, hib, hia⟩ := (Finset.ssubset_iff_of_subset h.subset).1 h
    refine ⟨fun P hP hPa => ?_, t i, by simp, mem_prof.1 hib, fun h' => hia (mem_prof.2 h')⟩
    obtain ⟨j, rfl⟩ : ∃ j, t j = P := by simpa using hP
    exact mem_prof.1 (h.subset (mem_prof.2 hPa))

theorem undom_ofFn_eq {n : ℕ} (t : Fin n → α → Prop) (S : Set α) :
    undom (List.ofFn t) S = undominated (prof t) S := by
  ext a
  simp only [undom, undominated, Set.mem_setOf_eq, dom_ofFn_iff]

theorem dom_iff (Ps : List (α → Prop)) (a b : α) : Dom Ps a b ↔ prof Ps.get a ⊂ prof Ps.get b := by
  have := dom_ofFn_iff Ps.get a b
  rwa [List.ofFn_get] at this

theorem undom_eq_undominated (Ps : List (α → Prop)) (S : Set α) : undom Ps S = undominated (prof Ps.get) S := by
  have := undom_ofFn_eq Ps.get S
  rwa [List.ofFn_get] at this

theorem undom_eq_iUnion_runG (Ps : List (α → Prop)) (S : Set α) :
    undom Ps S = ⋃ σ : Equiv.Perm (Fin Ps.length), runG S (List.ofFn (Ps.get ∘ σ)) := by
  rw [undom_eq_undominated, undominated_eq_iUnion_runG]

theorem undom_all_iff (Ps : List (α → Prop)) {P : α → Prop} (hP : P ∈ Ps) {S : Set α} (hS : S.Finite) :
    (∀ a ∈ undom Ps S, P a) ↔ ∀ a ∈ S, ¬ P a → ∃ b ∈ S, P b ∧ Dom Ps a b := by
  obtain ⟨k, rfl⟩ := List.get_of_mem hP
  rw [undom_eq_undominated]
  have key := undominated_all_iff (prof Ps.get) hS k
  constructor
  · intro h a ha hPa
    obtain ⟨b, hb, hkb, hab⟩ := key.1 (fun a ha => mem_prof.2 (h a ha)) a ha (fun h' => hPa (mem_prof.1 h'))
    exact ⟨b, hb, mem_prof.1 hkb, (dom_iff Ps a b).2 hab⟩
  · intro h a ha
    refine mem_prof.1 (key.2 (fun a ha hk => ?_) a ha)
    obtain ⟨b, hb, hPb, hab⟩ := h a ha (fun h' => hk (mem_prof.2 h'))
    exact ⟨b, hb, mem_prof.2 hPb, (dom_iff Ps a b).1 hab⟩

end Generic

variable {W : World} (C : Contract W)

theorem undom_eq_iUnion_run (Ps : List (C.Law → Prop)) (S : Set C.Law) :
    undom Ps S = ⋃ σ : Equiv.Perm (Fin Ps.length), CascadeOrder.run C S (List.ofFn (Ps.get ∘ σ)) := by
  rw [undom_eq_iUnion_runG]
  simp only [CharacterizationCore.run_eq_runG]

theorem orderMin_eq_iUnion_cascade (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (t : ℝ) :
    StepsMin.orderMin C compt lift t =
      ⋃ σ : Equiv.Perm (Fin (StepsMin.tests4 C compt lift t).length),
        CascadeOrder.run C (StepOrder.J C) (List.ofFn ((StepsMin.tests4 C compt lift t).get ∘ σ)) :=
  undom_eq_iUnion_run C _ _

theorem orderMin_excluded_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (t : ℝ) (l : C.Law) :
    l ∉ StepsMin.orderMin C compt lift t ↔
      ∀ σ : Equiv.Perm (Fin (StepsMin.tests4 C compt lift t).length),
        l ∉ CascadeOrder.run C (StepOrder.J C) (List.ofFn ((StepsMin.tests4 C compt lift t).get ∘ σ)) := by
  rw [orderMin_eq_iUnion_cascade]
  simp

theorem floor_mem_tests4 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    C.Floor t ∈ StepsMin.tests4 C compt lift t := by
  unfold StepsMin.tests4
  simp

theorem orderMin_floor_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (hfin : (StepOrder.J C).Finite) :
    (∀ l ∈ StepsMin.orderMin C compt lift t, C.Floor t l) ↔
      ∀ l ∈ StepOrder.J C, ¬ C.Floor t l →
        ∃ l' ∈ StepOrder.J C, C.Floor t l' ∧ Dom (StepsMin.tests4 C compt lift t) l l' :=
  undom_all_iff _ (floor_mem_tests4 C compt lift t) hfin

theorem orderMin_floor_exists (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (t : ℝ) (hfin : (StepOrder.J C).Finite) (hne : (StepOrder.J C).Nonempty)
    (hcrit : ∀ l ∈ StepOrder.J C, ¬ C.Floor t l →
        ∃ l' ∈ StepOrder.J C, C.Floor t l' ∧ Dom (StepsMin.tests4 C compt lift t) l l') :
    (StepsMin.orderMin C compt lift t).Nonempty ∧ ∀ l ∈ StepsMin.orderMin C compt lift t, C.Floor t l := by
  refine ⟨?_, (orderMin_floor_iff C compt lift t hfin).2 hcrit⟩
  unfold StepsMin.orderMin
  rw [undom_eq_undominated]
  exact undominated_nonempty _ hfin hne

theorem orderMin_protectsEnv {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {e0 t a c ρ : ℝ} (hE : Environment.OneEarth C) (hP : PresentEnv C e0)
    (hM : Environment.MattersEnough C e0 t a c ρ) (ha : 0 < a) (hfin : (StepOrder.J C).Finite)
    (hcrit : ∀ l ∈ StepOrder.J C, ¬ C.Floor t l →
        ∃ l' ∈ StepOrder.J C, C.Floor t l' ∧ Dom (StepsMin.tests4 C compt lift t) l l')
    {l : C.Law} (hl : l ∈ StepsMin.orderMin C compt lift t) : C.ProtectsEnv l :=
  Environment.protectsEnv_of_floor hE hP.present hM ha ((orderMin_floor_iff C compt lift t hfin).2 hcrit l hl)

end Lex.Revision.TestPriorityCore
