import Lex.Lineages

open Finset

namespace Lex.Mergers

variable {W W' : World} {C : Contract W} {C' : Contract W'}

theorem merged_share (E : LifeEvent C C') {m : W'.Being} (hm : W'.kind m ≠ .animal) :
    C'.chance m = C.chance E.h / copies m := by
  rw [Contract.copy_chance (C := C') hm E.human' E.single', ← E.unit]

theorem merged_share_standing (m : W'.Being) : C'.chance m = C'.standing (W'.lineage m) / copies m := by
  have hk : (0 : ℝ) < copies m := by exact_mod_cast copies_pos m
  rw [eq_div_iff hk.ne', mul_comm]
  exact Contract.copies_mul_chance (C := C') m

theorem merged_eq_copy {m c : W'.Being} (hc : W'.lineage c = W'.lineage m) : C'.chance c = C'.chance m :=
  C'.copies_equal c m hc

theorem continued_standing (E : LifeEvent C C') {a : W.Being} {m : W'.Being} (ha : W.kind a ≠ .animal)
    (hm : W'.kind m ≠ .animal) : C'.standing (W'.lineage m) = C.standing (W.lineage a) := by
  rw [← Contract.copies_mul_chance (C := C'), ← Contract.copies_mul_chance (C := C)]
  exact E.keeps_standing ha hm

theorem sum_rule_exceeds (E : LifeEvent C C') {a₁ a₂ : W.Being} {m : W'.Being} (ha₁ : W.kind a₁ ≠ .animal)
    (hm : W'.kind m ≠ .animal) (hk : copies a₁ ≤ copies m) (h2 : 2 ≤ copies m) :
    C'.chance m < Lineages.mergedStanding (C.chance E.h) [C.chance a₁, C.chance a₂] := by
  have hσ := C.chance_pos E.h
  have h1 : (0 : ℝ) < copies a₁ := by exact_mod_cast copies_pos a₁
  have hk' : (copies a₁ : ℝ) ≤ copies m := by exact_mod_cast hk
  have h2' : (2 : ℝ) ≤ copies m := by exact_mod_cast h2
  have e₁ : C.chance a₁ = C.chance E.h / copies a₁ := Contract.copy_chance ha₁ E.human E.single
  rw [merged_share E hm]
  unfold Lineages.mergedStanding
  simp only [List.sum_cons, List.sum_nil, add_zero]
  refine lt_min ?_ ?_
  · have : C.chance E.h / copies m ≤ C.chance a₁ := by
      rw [e₁]; exact div_le_div_of_nonneg_left hσ.le h1 hk'
    linarith [C.chance_pos a₂]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

theorem whole_merger_agrees (E : LifeEvent C C') {m : W'.Being} (hm : W'.kind m ≠ .animal) (h1 : copies m = 1)
    {parts : List ℝ} (hp : C.chance E.h ≤ parts.sum) :
    C'.chance m = Lineages.mergedStanding (C.chance E.h) parts := by
  rw [Lineages.mergedStanding_of_individual hp, merged_share E hm, h1, Nat.cast_one, div_one]

theorem total_after [DecidableEq W'.Lineage] (E : LifeEvent C C') {V' : Finset W'.Being}
    (hV' : ∀ b ∈ V', W'.kind b ≠ .animal) (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') :
    ∑ b ∈ V', C'.chance b = (V'.image W'.lineage).card * C.chance E.h := by
  rw [Contract.total_eq_card hV' hcl' E.human' E.single', E.unit]

theorem total_before [DecidableEq W.Lineage] (E : LifeEvent C C') {V : Finset W.Being}
    (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B}) :
    ∑ b ∈ V, C.chance b = 2 * C.chance E.h := by
  rw [Contract.total_eq_card hV hcl E.human E.single, himg, Finset.card_pair hAB]
  norm_num

theorem new_lineage_adds [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} (hAB' : A' ≠ B') {m : W'.Being} (himg' : V'.image W'.lineage = insert (W'.lineage m) {A', B'})
    (hnew : W'.lineage m ≠ A' ∧ W'.lineage m ≠ B') :
    ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b + C.chance E.h := by
  rw [total_after E hV' hcl', total_before E hV hcl hAB himg, himg',
    Finset.card_insert_of_notMem (by simp [hnew.1, hnew.2]), Finset.card_pair hAB']
  push_cast
  ring

theorem continued_le [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} {m : W'.Being} {R : Finset W'.Lineage} (hR : R ⊆ {A', B'})
    (himg' : V'.image W'.lineage = insert (W'.lineage m) R) (hcont : W'.lineage m = A' ∨ W'.lineage m = B') :
    ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b := by
  rw [total_after E hV' hcl', total_before E hV hcl hAB himg, himg']
  have hsub : insert (W'.lineage m) R ⊆ {A', B'} :=
    Finset.insert_subset (by rcases hcont with h | h <;> simp [h]) hR
  have hc : ((insert (W'.lineage m) R).card : ℝ) ≤ 2 := by
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc (C.chance_pos E.h).le

theorem continued_eq [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} (hAB' : A' ≠ B') (himg' : V'.image W'.lineage = {A', B'}) :
    ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b := by
  rw [total_after E hV' hcl', total_before E hV hcl hAB himg, himg', Finset.card_pair hAB']
  norm_num

theorem merger_two_lineages [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} (hAB' : A' ≠ B') {m : W'.Being}
    (himg' : V'.image W'.lineage = insert (W'.lineage m) {A', B'}) :
    (∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b ↔ W'.lineage m = A' ∨ W'.lineage m = B') := by
  constructor
  · intro heq
    by_contra hno
    push Not at hno
    have := new_lineage_adds E hV hcl hAB himg hV' hcl' hAB' himg' hno
    linarith [C.chance_pos E.h]
  · intro hcont
    have himg'' : V'.image W'.lineage = {A', B'} := by
      rw [himg']
      rcases hcont with h | h <;> simp [h]
    exact continued_eq E hV hcl hAB himg hV' hcl' hAB' himg''

theorem leaving_reshares (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) (hk : copies b' < copies b) : C.chance b < C'.chance b' := by
  rw [Contract.copy_chance hb E.human E.single, Contract.copy_chance (C := C') hb' E.human' E.single', ← E.unit]
  have h0 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b' : ℝ) < copies b := by exact_mod_cast hk
  exact div_lt_div_of_pos_left (C.chance_pos E.h) h0 hk'

theorem kind_of_continued {m c : W'.Being} (hc : W'.lineage m = W'.lineage c) : W'.kind m = W'.kind c :=
  W'.lineage_kind m c hc

end Lex.Mergers
