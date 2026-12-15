import Lex.ConstGaps
import Lex.ConstGapsIII
import Lex.SettledFamilies
import Lex.Bridges

open Finset Filter

namespace Lex.NYDConstMenu

open Contract

variable {W : World} {C : Contract W}

section Cascade

theorem subset_filterOr_iff {R S : Set C.Law} {P : C.Law → Prop} :
    R ⊆ filterOr C S P ↔ R ⊆ S ∧ ((∀ l ∈ R, P l) ∨ ∀ l ∈ S, ¬ P l) := by
  constructor
  · intro h
    refine ⟨fun l hl => (h hl).1, ?_⟩
    by_cases hall : ∀ l ∈ R, P l
    · exact Or.inl hall
    · refine Or.inr ?_
      obtain ⟨l, hl, hn⟩ : ∃ l ∈ R, ¬ P l := by
        by_contra hc
        exact hall fun l hl => by_contra fun hn => hc ⟨l, hl, hn⟩
      exact (h hl).2.resolve_left hn
  · rintro ⟨hS, h⟩ l hl
    rcases h with h | h
    · exact ⟨hS hl, Or.inl (h l hl)⟩
    · exact ⟨hS hl, Or.inr h⟩

def StepsKeep (C : Contract W) (I : Institutions C) (t : ℝ) (R : Set C.Law) : Prop :=
  ((∀ l ∈ R, VeiledProtects C l) ∨ ∀ l ∈ {l | C.Justified l}, ¬ VeiledProtects C l) ∧
  ((∀ l ∈ R, WeighedFreedomStrict C I.competent I.lift l) ∨
    ∀ l ∈ stepSuffering C {l | C.Justified l}, ¬ WeighedFreedomStrict C I.competent I.lift l) ∧
  ((∀ l ∈ R, CheckedC C I.holder I.toControl l) ∨
    ∀ l ∈ stepFreedom C I {l | C.Justified l}, ¬ CheckedC C I.holder I.toControl l) ∧
  ((∀ l ∈ R, EqualRightsAmong C (Alike C l) l) ∨
    ∀ l ∈ stepChecks C I {l | C.Justified l}, ¬ EqualRightsAmong C (Alike C l) l) ∧
  ((∀ l ∈ R, Floor C t l) ∨ ∀ l ∈ stepRights C I {l | C.Justified l}, ¬ Floor C t l)

theorem subset_cascade_iff {I : Institutions C} {t : ℝ} {R : Set C.Law} :
    R ⊆ C.Cascade I t ↔ (∀ l ∈ R, C.Justified l) ∧ StepsKeep C I t R := by
  unfold Cascade cascadeFloor stepFloor StepsKeep
  unfold stepRights
  rw [subset_filterOr_iff, subset_filterOr_iff]
  unfold stepChecks
  rw [subset_filterOr_iff]
  unfold stepFreedom
  rw [subset_filterOr_iff]
  unfold stepSuffering
  rw [subset_filterOr_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hJ, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨fun l hl => hJ hl, h0, h1, h2, h3, h4⟩
  · rintro ⟨hJ, h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨⟨⟨fun l hl => hJ l hl, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩

theorem stepsKeep_of_all {I : Institutions C} {t : ℝ} {R : Set C.Law} (h0 : ∀ l ∈ R, VeiledProtects C l)
    (h1 : ∀ l ∈ R, WeighedFreedomStrict C I.competent I.lift l) (h2 : ∀ l ∈ R, CheckedC C I.holder I.toControl l)
    (h3 : ∀ l ∈ R, EqualRightsAmong C (Alike C l) l) (h4 : ∀ l ∈ R, Floor C t l) : StepsKeep C I t R :=
  ⟨Or.inl h0, Or.inl h1, Or.inl h2, Or.inl h3, Or.inl h4⟩

theorem family_subset_cascade_iff {I : Institutions C} {t : ℝ} {F R : Set C.Law}
    (hW : ∀ l ∈ R, C.JustifiedWithin F l) :
    R ⊆ C.Cascade I t ↔
      (∀ l ∈ R, ∀ l'' ∈ C.feasible, l'' ∉ F → ¬ C.Superior l'' l) ∧ StepsKeep C I t R := by
  rw [subset_cascade_iff]
  constructor
  · rintro ⟨hJ, hS⟩
    exact ⟨fun l hl => (Bridges.justified_iff_of_family (hW l hl)).1 (hJ l hl), hS⟩
  · rintro ⟨hO, hS⟩
    exact ⟨fun l hl => (Bridges.justified_iff_of_family (hW l hl)).2 (hO l hl), hS⟩

theorem pair_survives_iff {I : Institutions C} {t : ℝ} {lB lP : C.Law}
    (hB : C.JustifiedWithin {lB, lP} lB) (hP : C.JustifiedWithin {lB, lP} lP) :
    (lB ∈ C.Cascade I t ∧ lP ∈ C.Cascade I t) ↔
      (∀ l'' ∈ C.feasible, l'' ≠ lB → l'' ≠ lP → ¬ C.Superior l'' lB ∧ ¬ C.Superior l'' lP) ∧
        StepsKeep C I t {lB, lP} := by
  have hW : ∀ l ∈ ({lB, lP} : Set C.Law), C.JustifiedWithin {lB, lP} l := by
    intro l hl
    rcases hl with rfl | hl
    · exact hB
    · rw [Set.mem_singleton_iff] at hl; subst hl; exact hP
  have key := family_subset_cascade_iff (I := I) (t := t) hW
  have hsub : ({lB, lP} : Set C.Law) ⊆ C.Cascade I t ↔ lB ∈ C.Cascade I t ∧ lP ∈ C.Cascade I t := by
    simp [Set.insert_subset_iff]
  rw [← hsub, key]
  constructor
  · rintro ⟨hO, hS⟩
    refine ⟨fun l'' hl'' h1 h2 => ?_, hS⟩
    have hout : l'' ∉ ({lB, lP} : Set C.Law) := by
      rintro (h | h)
      · exact h1 h
      · exact h2 h
    exact ⟨hO lB (Or.inl rfl) l'' hl'' hout, hO lP (Or.inr rfl) l'' hl'' hout⟩
  · rintro ⟨hO, hS⟩
    refine ⟨fun l hl l'' hl'' hout => ?_, hS⟩
    have h1 : l'' ≠ lB := fun h => hout (Or.inl h)
    have h2 : l'' ≠ lP := fun h => hout (Or.inr h)
    rcases hl with rfl | hl
    · exact (hO l'' hl'' h1 h2).1
    · rw [Set.mem_singleton_iff] at hl; subst hl; exact (hO l'' hl'' h1 h2).2

theorem not_subset_of_outside {I : Institutions C} {t : ℝ} {R : Set C.Law} {l l'' : C.Law} (hl : l ∈ R)
    (hl'' : l'' ∈ C.feasible) (hs : C.Superior l'' l) : ¬ R ⊆ C.Cascade I t :=
  fun h => (cascade_justified (h hl)).2 l'' hl'' hs

end Cascade

section Animals

theorem protection_justified_iff (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) {unprot : C.Law → Prop} :
    ((∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l) ↔
      ∀ l ∈ C.feasible, unprot l → ∃ l' ∈ C.feasible, C.Superior l' l := by
  constructor
  · rintro ⟨-, h⟩ l hl hu
    by_contra hc
    exact h l ⟨hl, fun l' hl' hs => hc ⟨l', hl', hs⟩⟩ hu
  · intro h
    have hnot : ∀ l, C.Justified l → ¬ unprot l := fun l hl hu => by
      obtain ⟨l', hl', hs⟩ := h l hl.1 hu
      exact hl.2 l' hl' hs
    obtain ⟨l, hl⟩ := exists_justified hfin hne
    exact ⟨⟨l, hl, hnot l hl⟩, hnot⟩

theorem unprotected_justified_of_unbeaten {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, ¬ C.Superior l' l) : C.Justified l :=
  ⟨hl, h⟩

theorem beaten_of_protectsEverywhere {unprot : C.Law → Prop} {lift : C.Law → C.Law}
    {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ConstGaps.ProtectsEverywhere C unprot lift cost concern) :
    ∀ l ∈ C.feasible, unprot l → ∃ l' ∈ C.feasible, C.Superior l' l := by
  intro l hl hu
  obtain ⟨hlift, hAW, hle, hlt⟩ := h l hl hu
  exact ⟨lift l, hlift, hAW.superior hle hlt⟩

theorem protection_justified_of_mixed (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ∀ l ∈ C.feasible, unprot l →
      (lift l ∈ C.feasible ∧ HumansOnly.AnimalConcern C (lift l) l (cost l) (concern l) ∧
        (∀ s b, cost l s b ≤ concern l s b) ∧ ∃ s b, cost l s b < concern l s b) ∨
      ∃ l' ∈ C.feasible, C.Superior l' l) :
    (∃ l, C.Justified l ∧ ¬ unprot l) ∧ ∀ l, C.Justified l → ¬ unprot l := by
  refine (protection_justified_iff hfin hne).2 fun l hl hu => ?_
  rcases h l hl hu with ⟨hlift, hAW, hle, hlt⟩ | hb
  · exact ⟨lift l, hlift, hAW.superior hle hlt⟩
  · exact hb

theorem cascade_protects_of_beaten (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (I : Institutions C)
    (t : ℝ) {unprot : C.Law → Prop} (h : ∀ l ∈ C.feasible, unprot l → ∃ l' ∈ C.feasible, C.Superior l' l) :
    (C.Cascade I t).Nonempty ∧ ∀ l ∈ C.Cascade I t, ¬ unprot l :=
  ⟨cascade_nonempty I t hfin hne, fun _ hl => ((protection_justified_iff hfin hne).2 h).2 _ (cascade_justified hl)⟩

end Animals

section Derogation

open ConstGapsIII

variable {lD lR lS : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
  {hon : C.State → ℝ}

def Compared (C : Contract W) (lD lR lS : C.Law) : Set C.Law :=
  {l | l = lR ∨ l = lS ∨ ∀ s b, C.welfare l s b ≤ C.welfare lD s b}

theorem justifiedWithin_compared (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hS : SelfVsIndep C lD lR lS o d E) (hfe : lD ∈ C.feasible) :
    C.JustifiedWithin (Compared C lD lR lS) lD := by
  refine ⟨hfe, Or.inr (Or.inr fun _ _ => le_rfl), fun l _ hl => ?_⟩
  rcases hl with h | h | h
  · rw [h]; exact hD.not_rejected hA hgt
  · exact not_superior_of_le fun s b => by rw [h]; exact self_le_independent hS s b
  · exact not_superior_of_le h

theorem derogation_justified_iff (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hS : SelfVsIndep C lD lR lS o d E) (hfe : lD ∈ C.feasible) :
    C.Justified lD ↔ ∀ l ∈ C.feasible, l ∉ Compared C lD lR lS → ¬ C.Superior l lD :=
  Bridges.justified_iff_of_family (justifiedWithin_compared hD hA hgt hS hfe)

theorem derogation_justified_of_covers (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : BelowIndep C o d E A hon) (hS : SelfVsIndep C lD lR lS o d E) (hfe : lD ∈ C.feasible)
    (hcov : Bridges.Covers C (Compared C lD lR lS)) : C.Justified lD :=
  Bridges.justified_of_family hcov (justifiedWithin_compared hD hA hgt hS hfe)

end Derogation

end Lex.NYDConstMenu
