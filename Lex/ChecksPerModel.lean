import Lex.CoreOD
import Lex.CoreAPGCases

open Finset Filter

namespace Lex.ChecksPerModel

open Contract MinCascade CoreOD

section General

variable {W : World} (C : Contract W) {Θ : Type*}

def CheckedEach (M : Finset Θ) (p : Θ → C.State → ℝ) (holder : C.Office → W.Being) (K : Control C)
    (l : C.Law) : Prop :=
  ∀ θ ∈ M, CheckedBy C (AdmittedPriors.SuperiorP C (p θ)) holder K l

theorem deletion_in_model (q : C.State → ℝ) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (holder : C.Office → W.Being)
    (K : Control C) (t : ℝ) :
    undom [SufferingTest C A (JBy C (AdmittedPriors.SuperiorP C q)), WeighedFreedomStrict C compt lift,
      CheckedBy C (AdmittedPriors.SuperiorP C q) holder K, RightsTest C, Floor C t]
        (JBy C (AdmittedPriors.SuperiorP C q)) =
      OrderOfDecision C A (JBy C (AdmittedPriors.SuperiorP C q)) compt lift t :=
  deletion_eq C _ A compt lift holder K t

variable {C}

theorem checkedEach_of_justified_every {M : Finset Θ} {p : Θ → C.State → ℝ} {holder : C.Office → W.Being}
    {K : Control C} {l : C.Law} (h : ∀ θ ∈ M, AdmittedPriors.JustifiedP C (p θ) l) :
    CheckedEach C M p holder K l :=
  fun θ hθ => checkedBy_of_mem (h θ hθ)

theorem split_of_not_checkedEach {M : Finset Θ} {p : Θ → C.State → ℝ} {holder : C.Office → W.Being}
    {K : Control C} {l : C.Law} (hJ : AdmittedPriors.JustifiedAcross C M p l)
    (h : ¬ CheckedEach C M p holder K l) :
    ∃ θ ∈ M, ∃ l' ∈ C.feasible, AdmittedPriors.SuperiorP C (p θ) l' l ∧ AdmittedPriors.Split C M p l l' := by
  by_contra hn
  push Not at hn
  refine h (checkedEach_of_justified_every fun θ hθ => ⟨hJ.1, fun l' hl' hs => ?_⟩)
  exact hn θ hθ l' hl' hs (AdmittedPriors.split_of_rejected_somewhere C hJ hl' hθ hs)

variable (C)

theorem deletion_each_of_unsplit (M : Finset Θ) (p : Θ → C.State → ℝ)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (holder : C.Office → W.Being) (K : Control C) (t : ℝ)
    (hu : ∀ l ∈ JBy C (AdmittedPriors.Beats C M p), ∀ θ ∈ M, AdmittedPriors.JustifiedP C (p θ) l) :
    undom [SufferingTest C A (JBy C (AdmittedPriors.Beats C M p)), WeighedFreedomStrict C compt lift,
      CheckedEach C M p holder K, RightsTest C, Floor C t] (JBy C (AdmittedPriors.Beats C M p)) =
      OrderOfDecision C A (JBy C (AdmittedPriors.Beats C M p)) compt lift t :=
  StepsMin.undom_erase_const [SufferingTest C A (JBy C (AdmittedPriors.Beats C M p)), WeighedFreedomStrict C compt lift]
    [RightsTest C, Floor C t] (CheckedEach C M p holder K)
    fun _ ha _ hb => iff_of_true (checkedEach_of_justified_every (hu _ ha))
      (checkedEach_of_justified_every (hu _ hb))

end General

namespace Witness

open CoreAPGCases (world upto_univ)

noncomputable def g : Fin 3 → Fin 2 → ℝ := ![fun _ => 1, ![2, 0], ![0, 2]]

noncomputable def tab : Fin 3 → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b => if b = 0 then g l s.2 else 0

theorem g_nonneg (l : Fin 3) (e : Fin 2) : 0 ≤ g l e := by
  fin_cases l <;> fin_cases e <;> simp [g]

noncomputable abbrev C : Contract world :=
  Assemble.assemble (Fin 3) Set.univ
    { State := Fin 2 × Fin 2, states := Finset.univ
      bad := fun s b => b = s.1, some_bad := fun s => ⟨s.1, rfl⟩
      some_good := fun s => ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
      bad_possible := fun b _ => ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp
      animal_lower := fun _ _ h _ => absurd h (show ¬ (Kind.human = Kind.animal) by decide) }
    (.table tab fun _ _ _ h => absurd trivial h)
    (N := { Office := Bool, checks := fun l _ _ => l ≠ 0, needs := fun _ _ => Set.univ })

def p : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun θ s => if s.2 = θ then 1 else 0

abbrev M : Finset (Fin 2) := Finset.univ

def holder : Bool → Fin 2 := fun o => if o then 1 else 0

def K : Control C := ⟨Sum.elim id (fun _ => 0), fun _ => Set.mem_univ _⟩

theorem valueP_eq (θ : Fin 2) (T : ℕ) (φ : ℝ → ℝ) (l : Fin 3) :
    AdmittedPriors.valueP C (p θ) T φ l = 2 * (φ (g l θ) + φ 0) := by
  unfold AdmittedPriors.valueP
  rw [upto_univ]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases θ <;> simp [p, tab] <;> ring

theorem superior_of_lt {θ : Fin 2} {a b : Fin 3} (hlt : g b θ < g a θ) :
    AdmittedPriors.SuperiorP C (p θ) a b := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [valueP_eq, valueP_eq]
    have := hφ.1 hlt.le
    linarith
  · rw [valueP_eq, valueP_eq]
    simp only [id]
    linarith

theorem not_beats_of_lt {θ : Fin 2} {a b : Fin 3} (hlt : g a θ < g b θ) : ¬ AdmittedPriors.Beats C M p a b := by
  rintro ⟨hw, -⟩
  obtain ⟨T, hT⟩ := hw.exists
  have h := hT θ (Finset.mem_univ _) id chooser_id
  rw [valueP_eq, valueP_eq] at h
  simp only [id] at h
  linarith

theorem not_beats_self (a : Fin 3) : ¬ AdmittedPriors.Beats C M p a a := by
  rintro ⟨-, θ, -, φ, -, hs⟩
  obtain ⟨T, hT⟩ := hs.exists
  exact lt_irrefl _ hT

theorem justified_all (l : Fin 3) : l ∈ JBy C (AdmittedPriors.Beats C M p) := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  by_cases h : l' = l
  · subst h; exact not_beats_self l'
  · fin_cases l <;> fin_cases l'
    · exact absurd rfl h
    · exact not_beats_of_lt (θ := 1) (by simp [g])
    · exact not_beats_of_lt (θ := 0) (by simp [g])
    · exact not_beats_of_lt (θ := 0) (by simp [g])
    · exact absurd rfl h
    · exact not_beats_of_lt (θ := 0) (by simp [g])
    · exact not_beats_of_lt (θ := 1) (by simp [g])
    · exact not_beats_of_lt (θ := 1) (by simp [g])
    · exact absurd rfl h

theorem not_same : ¬ K.Same (holder true) (holder false) := by
  simp [Control.Same, holder, K]

theorem checks_vw {l : Fin 3} (hl : l ≠ 0) (o : Bool) :
    ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o :=
  ⟨!o, by cases o <;> simp [Control.Same, holder, K], hl⟩

theorem checkedEach_vw {l : Fin 3} (hl : l ≠ 0) : CheckedEach C M p holder K l :=
  fun _ _ => ⟨fun o _ => checks_vw hl o, fun _ _ h => h.elim⟩

theorem worth_each (θ : Fin 2) :
    WorthOfficeBy C (AdmittedPriors.SuperiorP C (p θ)) holder K false := by
  intro l _ hn
  have hl : l = 0 := by
    by_contra h
    exact hn (checks_vw h false)
  subst hl
  fin_cases θ
  · exact ⟨1, Set.mem_univ _, superior_of_lt (by simp [g])⟩
  · exact ⟨2, Set.mem_univ _, superior_of_lt (by simp [g])⟩

theorem not_worth_across (o : Bool) : ¬ WorthOfficeBy C (AdmittedPriors.Beats C M p) holder K o := by
  intro h
  obtain ⟨l', -, hb⟩ := h 0 (Set.mem_univ _) fun ⟨_, _, hc⟩ => hc rfl
  exact (justified_all 0).2 l' (Set.mem_univ _) hb

theorem not_checkedEach_u : ¬ CheckedEach C M p holder K 0 := by
  intro h
  obtain ⟨o', -, hc⟩ := (h 0 (Finset.mem_univ _)).1 false (worth_each 0)
  exact hc rfl

theorem suffering_const (A : (C.State → Fin 2 → ℝ) → C.State → Fin 2 → ℝ) (S : Set (Fin 3)) (l : Fin 3) :
    SufferingTest C A S l :=
  sufferingTest_of_const fun l' _ => by
    funext s b
    show -max (-(tab l' s b)) 0 = -max (-(tab l s b)) 0
    have h0 : ∀ l, 0 ≤ tab l s b := fun l => by unfold tab; split_ifs <;> simp [g_nonneg]
    rw [max_eq_right (by linarith [h0 l']), max_eq_right (by linarith [h0 l])]

theorem floor_iff (t : ℝ) (l : Fin 3) : Floor C t l ↔ t ≤ 0 := by
  constructor
  · intro h
    have := h (0, 0) 1
    simpa [C, tab] using this
  · intro ht s b
    show t ≤ tab l s b
    unfold tab
    split_ifs <;> linarith [g_nonneg l s.2]

theorem per_model_not_idle (A : (C.State → Fin 2 → ℝ) → C.State → Fin 2 → ℝ) (compt : C.State → Fin 2 → Prop)
    (lift : C.Law → Fin 2 → Unit → C.Law) (t : ℝ) :
    (0 : Fin 3) ∈ OrderOfDecision C A (JBy C (AdmittedPriors.Beats C M p)) compt lift t ∧
      (0 : Fin 3) ∉ undom [SufferingTest C A (JBy C (AdmittedPriors.Beats C M p)), WeighedFreedomStrict C compt lift,
        CheckedEach C M p holder K, RightsTest C, Floor C t] (JBy C (AdmittedPriors.Beats C M p)) := by
  have tf : ∀ l, WeighedFreedomStrict C compt lift l := fun _ => weighedFreedomStrict_of_free fun _ _ => trivial
  have rr : ∀ l, RightsTest C l := fun _ => StepsMin.rights_of_holds fun _ _ => trivial
  have fl : ∀ l l', Floor C t l → Floor C t l' := fun l l' h => (floor_iff t l').2 ((floor_iff t l).1 h)
  refine ⟨⟨justified_all 0, fun b _ => StepsMin.not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_⟩
  · simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact suffering_const A _ _
    · exact tf _
    · exact rr _
    · exact fl b _ hPb
  · refine h.2 1 (justified_all 1) ⟨fun P hP hP0 => ?_, CheckedEach C M p holder K,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      checkedEach_vw (by decide), not_checkedEach_u⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact suffering_const A _ _
    · exact tf _
    · exact checkedEach_vw (by decide)
    · exact rr _
    · exact fl 0 1 hP0

end Witness

end Lex.ChecksPerModel

#print axioms Lex.ChecksPerModel.deletion_in_model
#print axioms Lex.ChecksPerModel.checkedEach_of_justified_every
#print axioms Lex.ChecksPerModel.split_of_not_checkedEach
#print axioms Lex.ChecksPerModel.deletion_each_of_unsplit
#print axioms Lex.ChecksPerModel.Witness.justified_all
#print axioms Lex.ChecksPerModel.Witness.worth_each
#print axioms Lex.ChecksPerModel.Witness.not_worth_across
#print axioms Lex.ChecksPerModel.Witness.per_model_not_idle
