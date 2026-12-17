import Lex.Organs

namespace Lex.PermitOD

open Contract MinCascade

variable {W : World}

theorem sufferingTest_of_welfare_neg (C : Contract W) (hw : ∀ l s b, C.welfare l s b = -C.suffering l s b)
    {S : Set C.Law} {l : C.Law} (hS : ∀ l' ∈ S, ¬ C.Superior l' l) : SufferingTest C id S l := by
  intro l' hl' hsup
  have e : ∀ k, negS C k = C.welfare k := fun k => funext fun s => funext fun b => by simp [negS, hw]
  simp only [id, e] at hsup
  exact absurd hsup (hS l' hl')

theorem undom_of_const {α : Type*} (Ps : List (α → Prop)) {S : Set α}
    (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : undom Ps S = S := by
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, fun b hb ⟨_, P, hP, hPb, hPa⟩ => hPa ((hc P hP a h b hb).2 hPb)⟩⟩

theorem orderOfDecision_subset (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    OrderOfDecision C A S compt lift t ⊆ S := fun _ h => h.1

theorem orderOfDecision_eq_of_tie (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (h : ∀ P ∈ odTests C A S compt lift t, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) :
    OrderOfDecision C A S compt lift t = S :=
  undom_of_const _ h

theorem orderOfDecision_eq_of_twins (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (hfree : ∀ l b x, C.free l b x) (hholds : ∀ l b r, C.holds l b r)
    (hw : ∀ l ∈ S, ∀ l' ∈ S, C.welfare l = C.welfare l') (hs : ∀ l ∈ S, ∀ l' ∈ S, negS C l = negS C l') :
    OrderOfDecision C A S compt lift t = S := by
  refine orderOfDecision_eq_of_tie C A S compt lift t fun P hP a ha b hb => ?_
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · unfold SufferingTest ExcusedV
    rw [hs a ha b hb, hw a ha b hb]
  · exact iff_of_true (weighedFreedomStrict_of_free (C := C) fun _ _ => hfree _ _ _)
      (weighedFreedomStrict_of_free (C := C) fun _ _ => hfree _ _ _)
  · exact iff_of_true (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
      (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
  · unfold Floor
    rw [hw a ha b hb]

open Organs Organs.Models

theorem delC_J : {l | delC.Justified l} = ({0, 1} : Set (Fin 3)) := by
  ext l
  fin_cases l
  · simpa using deleg_statute_justified
  · simpa using deleg_bounded_justified
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => absurd h deleg_open_not_justified, fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩

theorem floor_statute (t : ℝ) : Floor delC t 0 ↔ t ≤ -1 := by
  constructor
  · intro h
    have := h (0 : Fin 3) (0 : Fin 3)
    simpa [delσ, idl] using this
  · intro h s b
    show t ≤ -delσ 0 s b
    fin_cases s <;> simp [delσ, idl] <;> norm_num <;> linarith

theorem floor_bounded (t : ℝ) : Floor delC t 1 ↔ t ≤ -2 := by
  constructor
  · intro h
    have := h (0 : Fin 3) (0 : Fin 3)
    simpa [delσ, idl] using this
  · intro h s b
    show t ≤ -delσ 1 s b
    fin_cases s <;> simp [delσ, idl] <;> linarith

theorem delC_first_three (compt : delC.State → (Worlds.humans 3).Being → Prop)
    (lift : delC.Law → (Worlds.humans 3).Being → (Worlds.humans 3).Liberty → delC.Law) {l : Fin 3}
    (hl : l ∈ ({0, 1} : Set (Fin 3))) :
    SufferingTest delC id ({0, 1} : Set (Fin 3)) l ∧ WeighedFreedomStrict delC compt lift l ∧ RightsTest delC l := by
  have hj : delC.Justified l := by rw [← delC_J] at hl; exact hl
  refine ⟨sufferingTest_of_welfare_neg delC (fun _ _ _ => rfl) fun l' hl' => hj.2 l' (Set.mem_univ _),
    weighedFreedomStrict_of_free (C := delC) (fun _ _ => trivial), fun _ _ _ _ _ _ => Iff.rfl⟩

theorem delC_order_low (compt : delC.State → (Worlds.humans 3).Being → Prop)
    (lift : delC.Law → (Worlds.humans 3).Being → (Worlds.humans 3).Liberty → delC.Law) {t : ℝ} (ht : t ≤ -2) :
    OrderOfDecision delC id {k | delC.Justified k} compt lift t = ({0, 1} : Set (Fin 3)) := by
  have hall : ∀ l ∈ ({0, 1} : Set (Fin 3)), ∀ P ∈ odTests delC id ({0, 1} : Set (Fin 3)) compt lift t, P l := by
    intro l hl P hP
    obtain ⟨h1, h2, h3⟩ := delC_first_three compt lift hl
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · rcases hl with rfl | rfl
      · exact (floor_statute t).2 (by linarith)
      · exact (floor_bounded t).2 ht
  unfold OrderOfDecision
  rw [delC_J]
  exact undom_of_const _ fun P hP a ha b hb => ⟨fun _ => hall b hb P hP, fun _ => hall a ha P hP⟩

theorem delC_order_high (compt : delC.State → (Worlds.humans 3).Being → Prop)
    (lift : delC.Law → (Worlds.humans 3).Being → (Worlds.humans 3).Liberty → delC.Law) {t : ℝ} (ht : -1 < t) :
    OrderOfDecision delC id {k | delC.Justified k} compt lift t = ({0, 1} : Set (Fin 3)) := by
  have hf : ∀ l ∈ ({0, 1} : Set (Fin 3)), ¬ Floor delC t l := by
    intro l hl
    rcases hl with rfl | rfl
    · rw [floor_statute]; linarith
    · rw [floor_bounded]; linarith
  unfold OrderOfDecision
  rw [delC_J]
  refine undom_of_const _ fun P hP a ha b hb => ?_
  obtain ⟨a1, a2, a3⟩ := delC_first_three compt lift ha
  obtain ⟨b1, b2, b3⟩ := delC_first_three compt lift hb
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact iff_of_true a1 b1
  · exact iff_of_true a2 b2
  · exact iff_of_true a3 b3
  · exact iff_of_false (hf a ha) (hf b hb)

theorem delC_order_band (compt : delC.State → (Worlds.humans 3).Being → Prop)
    (lift : delC.Law → (Worlds.humans 3).Being → (Worlds.humans 3).Liberty → delC.Law) {t : ℝ} (h1 : -2 < t)
    (h2 : t ≤ -1) :
    OrderOfDecision delC id {k | delC.Justified k} compt lift t = ({0} : Set (Fin 3)) := by
  have m0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have m1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  obtain ⟨a1, a2, a3⟩ := delC_first_three compt lift m0
  have a4 : Floor delC t 0 := (floor_statute t).2 h2
  have b4 : ¬ Floor delC t 1 := by rw [floor_bounded]; linarith
  have pass0 : ∀ P ∈ odTests delC id ({0, 1} : Set (Fin 3)) compt lift t, P 0 := by
    intro P hP
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  unfold OrderOfDecision
  rw [delC_J]
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hnd⟩
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact absurd ⟨fun P hP _ => pass0 P hP, Floor delC t, by simp [odTests], a4, b4⟩ (hnd 0 m0)
  · rintro rfl
    exact ⟨m0, fun b _ ⟨_, P, hP, _, hn⟩ => hn (pass0 P hP)⟩

end Lex.PermitOD
