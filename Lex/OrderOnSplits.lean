import Lex.PermitOD
import Lex.Transitions
import Lex.CopiesPair
import Lex.Rectification

namespace Lex.OrderOnSplits

open Contract MinCascade

variable {W : World}

theorem not_superiorP_self (C : Contract W) (w : C.State → W.Being → ℝ) : ¬ SuperiorP C w w := by
  rintro ⟨_, φ, _, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem sufferingTest_of_negS_eq (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    {S : Set C.Law} {l : C.Law} (h : ∀ l' ∈ S, negS C l' = negS C l) : SufferingTest C A S l := by
  intro l' hl' hsup
  rw [h l' hl'] at hsup
  exact absurd hsup (not_superiorP_self C _)

theorem orderOfDecision_of_floor_tie (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ)
    (h3 : ∀ l ∈ S, SufferingTest C A S l ∧ WeighedFreedomStrict C compt lift l ∧ RightsTest C l)
    (hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor C t a ↔ Floor C t b)) :
    OrderOfDecision C A S compt lift t = S := by
  refine PermitOD.orderOfDecision_eq_of_tie C A S compt lift t fun P hP a ha b hb => ?_
  obtain ⟨a1, a2, a3⟩ := h3 a ha
  obtain ⟨b1, b2, b3⟩ := h3 b hb
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact iff_of_true a1 b1
  · exact iff_of_true a2 b2
  · exact iff_of_true a3 b3
  · exact hfl a ha b hb

theorem orderOfDecision_of_floor_alone (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) {a b : C.Law}
    (h3 : ∀ l ∈ ({a, b} : Set C.Law),
      SufferingTest C A {a, b} l ∧ WeighedFreedomStrict C compt lift l ∧ RightsTest C l)
    (ha : Floor C t a) (hb : ¬ Floor C t b) :
    OrderOfDecision C A {a, b} compt lift t = {a} := by
  have ma : a ∈ ({a, b} : Set C.Law) := Or.inl rfl
  have mb : b ∈ ({a, b} : Set C.Law) := Or.inr rfl
  have pass : ∀ P ∈ odTests C A {a, b} compt lift t, P a := by
    intro P hP
    obtain ⟨a1, a2, a3⟩ := h3 a ma
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact ha
  unfold OrderOfDecision
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hnd⟩
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact absurd ⟨fun P hP _ => pass P hP, Floor C t, by simp [odTests], ha, hb⟩ (hnd a ma)
  · rintro rfl
    exact ⟨ma, fun _ _ ⟨_, P, hP, _, hn⟩ => hn (pass P hP)⟩

section Uninsurable

open Worlds.Space4 Transitions.Models

noncomputable abbrev cU := spaceC Bool Set.univ wU fun _ _ => 2

theorem wU_nonneg (l : Bool) (s : Fin 4) (b : B4) : 0 ≤ wU l s b := by
  unfold wU; split_ifs <;> norm_num

theorem uninsurable_J : {l | cU.Justified l} = ({true, false} : Set Bool) := by
  ext l
  cases l <;> simp [uninsurable_split.1, uninsurable_split.2]

theorem uninsurable_floor (l : Bool) (t : ℝ) : Floor cU t l ↔ t ≤ 0 := by
  constructor
  · intro h
    have := h (0 : Fin 4) (2 : B4)
    cases l <;> simpa [wU] using this
  · intro h s b
    exact h.trans (wU_nonneg l s b)

theorem uninsurable_three (compt : cU.State → sw.Being → Prop) (lift : cU.Law → sw.Being → sw.Liberty → cU.Law)
    (A : (cU.State → sw.Being → ℝ) → cU.State → sw.Being → ℝ) (l : Bool) :
    SufferingTest cU A ({true, false} : Set Bool) l ∧ WeighedFreedomStrict cU compt lift l ∧ RightsTest cU l := by
  refine ⟨sufferingTest_of_negS_eq cU A fun l' _ => ?_, weighedFreedomStrict_of_free (C := cU) (fun _ _ => trivial),
    fun _ _ _ _ _ _ => Iff.rfl⟩
  funext s b
  show -max (-(wU l' s b)) 0 = -max (-(wU l s b)) 0
  rw [max_eq_right (by linarith [wU_nonneg l' s b]), max_eq_right (by linarith [wU_nonneg l s b])]

theorem uninsurable_order (A : (cU.State → sw.Being → ℝ) → cU.State → sw.Being → ℝ)
    (compt : cU.State → sw.Being → Prop) (lift : cU.Law → sw.Being → sw.Liberty → cU.Law) (t : ℝ) :
    OrderOfDecision cU A {l | cU.Justified l} compt lift t = ({true, false} : Set Bool) := by
  rw [uninsurable_J]
  exact orderOfDecision_of_floor_tie cU A _ compt lift t (fun l _ => uninsurable_three compt lift A l)
    fun a _ b _ => by rw [uninsurable_floor, uninsurable_floor]

end Uninsurable

section Support

open CopiesPair CopiesPair.Models

theorem support_J : {l | supportC.Justified l} = ({1, 0} : Set (Fin 2)) := by
  ext l
  fin_cases l <;> simp [support_results.2.2.2.1, support_results.2.2.2.2]

theorem support_floor0 (t : ℝ) : Floor supportC t 0 ↔ t ≤ -2 := by
  constructor
  · intro h
    have := h (0 : Fin 4) (3 : B)
    simpa [supportσ] using this
  · intro h s b
    show t ≤ -supportσ 0 s b
    unfold supportσ; split_ifs <;> norm_num at * <;> linarith

theorem support_floor1 (t : ℝ) : Floor supportC t 1 ↔ t ≤ -1 := by
  constructor
  · intro h
    have := h (0 : Fin 4) (3 : B)
    simpa [supportσ] using this
  · intro h s b
    show t ≤ -supportσ 1 s b
    unfold supportσ; split_ifs <;> norm_num at * <;> linarith

theorem support_three (compt : supportC.State → world.Being → Prop)
    (lift : supportC.Law → world.Being → world.Liberty → supportC.Law) {l : Fin 2}
    (hl : l ∈ ({1, 0} : Set (Fin 2))) :
    SufferingTest supportC id ({1, 0} : Set (Fin 2)) l ∧ WeighedFreedomStrict supportC compt lift l ∧
      RightsTest supportC l := by
  have hj : supportC.Justified l := by rw [← support_J] at hl; exact hl
  exact ⟨PermitOD.sufferingTest_of_welfare_neg supportC (fun _ _ _ => rfl) fun l' _ => hj.2 l' (Set.mem_univ _),
    weighedFreedomStrict_of_free (C := supportC) (fun _ _ => trivial), fun _ _ _ _ _ _ => Iff.rfl⟩

theorem support_order_low (compt : supportC.State → world.Being → Prop)
    (lift : supportC.Law → world.Being → world.Liberty → supportC.Law) {t : ℝ} (ht : t ≤ -2) :
    OrderOfDecision supportC id {l | supportC.Justified l} compt lift t = ({1, 0} : Set (Fin 2)) := by
  rw [support_J]
  refine orderOfDecision_of_floor_tie supportC id _ compt lift t (fun l hl => support_three compt lift hl)
    fun a ha b hb => ?_
  have hall : ∀ l ∈ ({1, 0} : Set (Fin 2)), Floor supportC t l := by
    rintro l (rfl | hl)
    · exact (support_floor1 t).2 (by linarith)
    · rw [Set.mem_singleton_iff] at hl; subst hl; exact (support_floor0 t).2 ht
  exact iff_of_true (hall a ha) (hall b hb)

theorem support_order_high (compt : supportC.State → world.Being → Prop)
    (lift : supportC.Law → world.Being → world.Liberty → supportC.Law) {t : ℝ} (ht : -1 < t) :
    OrderOfDecision supportC id {l | supportC.Justified l} compt lift t = ({1, 0} : Set (Fin 2)) := by
  rw [support_J]
  refine orderOfDecision_of_floor_tie supportC id _ compt lift t (fun l hl => support_three compt lift hl)
    fun a ha b hb => ?_
  have hnone : ∀ l ∈ ({1, 0} : Set (Fin 2)), ¬ Floor supportC t l := by
    rintro l (rfl | hl)
    · rw [support_floor1]; linarith
    · rw [Set.mem_singleton_iff] at hl; subst hl; rw [support_floor0]; linarith
  exact iff_of_false (hnone a ha) (hnone b hb)

theorem support_order_band (compt : supportC.State → world.Being → Prop)
    (lift : supportC.Law → world.Being → world.Liberty → supportC.Law) {t : ℝ} (h1 : -2 < t) (h2 : t ≤ -1) :
    OrderOfDecision supportC id {l | supportC.Justified l} compt lift t = ({1} : Set (Fin 2)) := by
  rw [support_J]
  exact orderOfDecision_of_floor_alone supportC id compt lift t (fun l hl => support_three compt lift hl)
    ((support_floor1 t).2 h2) (by rw [support_floor0]; linarith)

end Support

section Heir

open Worlds.Space4 Rectification Rectification.Models

noncomputable abbrev cD := spaceC Bool Set.univ wD fun _ _ => 2

theorem wD_nonneg (l : Bool) (s : Fin 4) (b : B4) : 0 ≤ wD l s b := by
  unfold wD row; cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> norm_num

theorem heir_J : {l | cD.Justified l} = ({true, false} : Set Bool) := by
  ext l
  cases l <;> simp [heir_split.1, heir_split.2]

theorem heir_floor_true (t : ℝ) : Floor cD t true ↔ t ≤ 5 := by
  constructor
  · intro h
    have := h (0 : Fin 4) (0 : B4)
    simpa [wD, row] using this
  · intro h s b
    show t ≤ wD true s b
    unfold wD row; simp only [↓reduceIte]; split_ifs <;> linarith

theorem heir_floor_false (t : ℝ) : Floor cD t false ↔ t ≤ 0 := by
  constructor
  · intro h
    have := h (0 : Fin 4) (2 : B4)
    simpa [wD, row] using this
  · intro h s b
    exact h.trans (wD_nonneg false s b)

theorem heir_three (compt : cD.State → sw.Being → Prop) (lift : cD.Law → sw.Being → sw.Liberty → cD.Law)
    (A : (cD.State → sw.Being → ℝ) → cD.State → sw.Being → ℝ) (l : Bool) :
    SufferingTest cD A ({true, false} : Set Bool) l ∧ WeighedFreedomStrict cD compt lift l ∧ RightsTest cD l := by
  refine ⟨sufferingTest_of_negS_eq cD A fun l' _ => ?_, weighedFreedomStrict_of_free (C := cD) (fun _ _ => trivial),
    fun _ _ _ _ _ _ => Iff.rfl⟩
  funext s b
  show -max (-(wD l' s b)) 0 = -max (-(wD l s b)) 0
  rw [max_eq_right (by linarith [wD_nonneg l' s b]), max_eq_right (by linarith [wD_nonneg l s b])]

theorem heir_order_low (A : (cD.State → sw.Being → ℝ) → cD.State → sw.Being → ℝ)
    (compt : cD.State → sw.Being → Prop) (lift : cD.Law → sw.Being → sw.Liberty → cD.Law) {t : ℝ} (ht : t ≤ 0) :
    OrderOfDecision cD A {l | cD.Justified l} compt lift t = ({true, false} : Set Bool) := by
  rw [heir_J]
  refine orderOfDecision_of_floor_tie cD A _ compt lift t (fun l _ => heir_three compt lift A l) fun a _ b _ => ?_
  have hall : ∀ l, Floor cD t l := by
    intro l; cases l
    · exact (heir_floor_false t).2 ht
    · exact (heir_floor_true t).2 (by linarith)
  exact iff_of_true (hall a) (hall b)

theorem heir_order_high (A : (cD.State → sw.Being → ℝ) → cD.State → sw.Being → ℝ)
    (compt : cD.State → sw.Being → Prop) (lift : cD.Law → sw.Being → sw.Liberty → cD.Law) {t : ℝ} (ht : 5 < t) :
    OrderOfDecision cD A {l | cD.Justified l} compt lift t = ({true, false} : Set Bool) := by
  rw [heir_J]
  refine orderOfDecision_of_floor_tie cD A _ compt lift t (fun l _ => heir_three compt lift A l) fun a _ b _ => ?_
  have hnone : ∀ l, ¬ Floor cD t l := by
    intro l; cases l
    · rw [heir_floor_false]; linarith
    · rw [heir_floor_true]; linarith
  exact iff_of_false (hnone a) (hnone b)

theorem heir_order_band (A : (cD.State → sw.Being → ℝ) → cD.State → sw.Being → ℝ)
    (compt : cD.State → sw.Being → Prop) (lift : cD.Law → sw.Being → sw.Liberty → cD.Law) {t : ℝ} (h1 : 0 < t)
    (h2 : t ≤ 5) :
    OrderOfDecision cD A {l | cD.Justified l} compt lift t = ({true} : Set Bool) := by
  rw [heir_J]
  exact orderOfDecision_of_floor_alone cD A compt lift t (fun l _ => heir_three compt lift A l)
    ((heir_floor_true t).2 h2) (by rw [heir_floor_false]; linarith)

end Heir

end Lex.OrderOnSplits
