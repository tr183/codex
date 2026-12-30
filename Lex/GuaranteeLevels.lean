import Lex.Guarantees

noncomputable section

namespace Lex.GuaranteeLevels

open Guarantees MinCascade
open Classical

variable {α : Type*} {g : α → ℝ} {Q : Fin 3 → α → Prop} {Fl : ℝ → α → Prop} {S : Set α}

def counting (g : α → ℝ) (Q : Fin 3 → α → Prop) (S : Set α) (h : ℝ) (B : Finset (Fin 3)) : Set α :=
  if ∃ l ∈ group Q S B, h ≤ g l then {l | l ∈ group Q S B ∧ h ≤ g l} else group Q S B

def lowAt (g : α → ℝ) (Q : Fin 3 → α → Prop) (S : Set α) (h : ℝ) (B : Finset (Fin 3)) : ℝ := sInf (g '' counting g Q S h B)

theorem counting_subset {h : ℝ} {B : Finset (Fin 3)} : counting g Q S h B ⊆ group Q S B := by
  unfold counting
  split_ifs
  · exact fun _ hl => hl.1
  · exact subset_rfl

theorem counting_nonempty {h : ℝ} {B : Finset (Fin 3)} (hB : MaxComb Q S B) : (counting g Q S h B).Nonempty := by
  unfold counting
  split_ifs with hx
  · obtain ⟨l, hl, hh⟩ := hx; exact ⟨l, hl, hh⟩
  · exact group_nonempty hB

theorem counting_permitted (hs : Setup g Fl S) {h : ℝ} {B : Finset (Fin 3)} (hB : MaxComb Q S B) :
    counting g Q S h B ⊆ Perm Q Fl S h := by
  intro l hl
  unfold counting at hl
  split_ifs at hl with hx
  · exact mem_undom_of_maxComb hB hl.1 (Or.inl ((hs.floor l hl.1.1 h).2 hl.2))
  · push Not at hx
    exact mem_undom_of_maxComb hB hl (Or.inr fun l' hl' hP => absurd ((hs.floor l' hl'.1 h).1 hP) (not_le.2 (hx l' hl')))

theorem exists_counting_le (hs : Setup g Fl S) {h : ℝ} {a : α} (ha : a ∈ Perm Q Fl S h) :
    ∃ B, MaxComb Q S B ∧ ∃ l ∈ counting g Q S h B, g l ≤ g a := by
  obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q ha.1
  refine ⟨B, hB, ?_⟩
  have hdom : ∀ b ∈ group Q S B, (h ≤ g a → h ≤ g b) → (prof Q a ≠ B ∨ (h ≤ g b ∧ ¬ h ≤ g a)) → False := by
    intro b hb h1 h2
    refine ha.2 b hb.1 ((dom_iff Q (Fl h) a b).2 ⟨hb.2 ▸ hsub, ?_, ?_⟩)
    · rw [hs.floor a ha.1, hs.floor b hb.1]; exact h1
    · rw [hs.floor a ha.1, hs.floor b hb.1, hb.2]; exact h2
  by_cases hx : ∃ l ∈ group Q S B, h ≤ g l
  · obtain ⟨b, hb, hhb⟩ := hx
    have h1 : h ≤ g a := by
      by_contra hn; exact hdom b hb (fun _ => hhb) (Or.inr ⟨hhb, hn⟩)
    have h2 : prof Q a = B := by
      by_contra hn; exact hdom b hb (fun _ => hhb) (Or.inl hn)
    refine ⟨a, ?_, le_rfl⟩
    unfold counting
    rw [ite_eq_left ⟨b, hb, hhb⟩]
    exact ⟨⟨ha.1, h2⟩, h1⟩
  · have hc : counting g Q S h B = group Q S B := by unfold counting; exact ite_eq_right hx
    rw [hc]
    push Not at hx
    by_cases h1 : h ≤ g a
    · obtain ⟨b, hb⟩ := group_nonempty hB
      exact ⟨b, hb, ((hx b hb).trans_le h1).le⟩
    · refine ⟨a, ⟨ha.1, ?_⟩, le_rfl⟩
      by_contra hn
      obtain ⟨b, hb⟩ := group_nonempty hB
      exact hdom b hb (fun h' => absurd h' h1) (Or.inl hn)

theorem Wv_eq (hs : Setup g Fl S) (h : ℝ) : Wv g Q Fl S h = sInf (lowAt g Q S h '' {B | MaxComb Q S B}) := by
  have hb : ∀ X ⊆ S, BddBelow (g '' X) := fun X hX => hs.bddBelow.mono (Set.image_mono hX)
  refine le_antisymm ?_ ?_
  · refine le_csInf ((maxComb_nonempty hs).image _) ?_
    rintro _ ⟨B, hB, rfl⟩
    exact csInf_le_csInf (hb _ (Perm_subset h)) ((counting_nonempty hB).image g) (Set.image_mono (counting_permitted hs hB))
  · refine le_csInf ((Perm_nonempty hs h).image g) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, l, hl, hle⟩ := exists_counting_le hs ha
    exact (csInf_le ((Set.toFinite _).image _).bddBelow ⟨B, hB, rfl⟩).trans
      ((csInf_le (hb _ (counting_subset.trans (group_subset B))) ⟨l, hl, rfl⟩).trans hle)

theorem Wv_attained (hs : Setup g Fl S) (hfin : S.Finite) (h : ℝ) :
    ∃ B, MaxComb Q S B ∧ ∃ l ∈ counting g Q S h B, l ∈ Perm Q Fl S h ∧ g l = Wv g Q Fl S h := by
  obtain ⟨a, ha, he⟩ := ((Perm_nonempty (Q := Q) hs h).image g).csInf_mem ((hfin.subset (Perm_subset h)).image g)
  obtain ⟨B, hB, l, hl, hle⟩ := exists_counting_le hs ha
  have hp := counting_permitted hs hB hl
  refine ⟨B, hB, l, hl, hp, le_antisymm (hle.trans he.le) ?_⟩
  exact csInf_le (hs.bddBelow.mono (Set.image_mono (Perm_subset h))) ⟨l, hp, rfl⟩

open Guarantees.Example in

example : sInf (lowAt g4 Q4 Set.univ (4 / 5) '' {B | MaxComb Q4 Set.univ B}) = 4 / 5 ∧
    sInf (lowAt g4 Q4 Set.univ 1 '' {B | MaxComb Q4 Set.univ B}) = 0 := by
  rw [← Wv_eq setup4, ← Wv_eq setup4]
  exact ⟨W_four_fifths, W_one⟩

end Lex.GuaranteeLevels
