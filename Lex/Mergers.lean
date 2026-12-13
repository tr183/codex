/-
Lex.Mergers: what the core fixes about a merger of humans, copies included (an outside review of the foundations, 13
December 2026).

The drafted rule (Const. Art. 6(3) before the fix, `Lineages.mergedStanding`) gave a merged being "the sum of the
standings of the humans that merged into it, and never more than one being's standing". For a merger of copies that
conflicts with the core: a being that continues a lineage shares that lineage's standing equally with its other copies
(`Contract.copies_equal`, `Contract.standing_split`), and every lineage of persons weighs one individual
(`Contract.persons_equal`). Across a life event (`LifeEvent`: the world before and after, with a common unit, an
individual's chance), this module proves:

1. **The share** (`merged_share`, `merged_share_standing`, `merged_eq_copy`, `continued_standing`). A merged being
   that continues a lineage with `k′` copies holds `1/k′` of an individual's standing, the same as each other copy of
   that lineage; the continued lineage's standing is the same before and after the event.
2. **The sum rule is not the core's** (`sum_rule_exceeds`). Where the merged being continues a lineage of at least two
   copies that has no fewer copies than the merging copy's lineage had, its chance is strictly below
   `mergedStanding σ [chance a₁, chance a₂]`: the "sum" would add standing. The rule agrees with the core only where
   the merged being is a lineage of one (`whole_merger_agrees`: then it holds one individual's standing, which is
   `mergedStanding` whenever the parts add up to at least that).
3. **No new lineage by merger; standing never grows** (`total_after`, `merger_two_lineages`). A copy merger of two
   lineages whose remaining copies keep their lineages: if the merged being formed a new lineage, the persons concerned
   would weigh three individuals where they weighed two (`new_lineage_adds`), so standing would be created, which
   Art. 6(4) bars; if it continues one of the two lineages, they weigh at most two (`continued_le`), exactly two when
   both lineages still have a member (`continued_eq`), and one when the merging copy was its lineage's last and the
   merged being continues the other (that lineage ends).
4. **Leaving re-shares** (`leaving_reshares`). A lineage whose copy merged away has fewer copies after the event, and
   each remaining copy's chance rises: the lineage's standing is re-shared, not lost.
5. **Kind** (`kind_of_continued`). Under W7 (`World.lineage_kind`) a merged being continuing a lineage is of that
   lineage's kind: the reading the text takes (no core change).

Which lineage a merged being continues is not derived (a DEFAULT: the merging beings' choice). Nothing here mentions
`Contract.Prefers`, so every result holds under either order of horizons and choosers. Imports Lex.Lineages (for
`Lineages.mergedStanding`).
-/
import Lex.Lineages

open Finset

namespace Lex.Mergers

variable {W W' : World} {C : Contract W} {C' : Contract W'}

/-! ## 1. The share of a merged being -/

/-- **A merged being holds `1/k′` of an individual's standing.** After a life event `E`, a being `m` that is not an
animal (a merged being among them) and whose lineage has `copies m = k′` copies has the chance of an individual of the
world before, divided by `k′`. -/
theorem merged_share (E : LifeEvent C C') {m : W'.Being} (hm : W'.kind m ≠ .animal) :
    C'.chance m = C.chance E.h / copies m := by
  rw [Contract.copy_chance (C := C') hm E.human', ← E.unit]

/-- **A merged being holds its lineage's standing shared with its other copies**: `standing / k′`. -/
theorem merged_share_standing (m : W'.Being) : C'.chance m = C'.standing (W'.lineage m) / copies m := by
  have hk : (0 : ℝ) < copies m := by exact_mod_cast copies_pos m
  rw [eq_div_iff hk.ne', mul_comm]
  exact Contract.copies_mul_chance (C := C') m

/-- **A merged being that continues a lineage weighs what each other copy weighs** (`Contract.copies_equal`). -/
theorem merged_eq_copy {m c : W'.Being} (hc : W'.lineage c = W'.lineage m) : C'.chance c = C'.chance m :=
  C'.copies_equal c m hc

/-- **The continued lineage keeps its standing.** A lineage of persons (not animals) weighs one individual before and
after the event, so the standing of the lineage a merged being continues is that of any lineage of persons before. -/
theorem continued_standing (E : LifeEvent C C') {a : W.Being} {m : W'.Being} (ha : W.kind a ≠ .animal)
    (hm : W'.kind m ≠ .animal) : C'.standing (W'.lineage m) = C.standing (W.lineage a) := by
  rw [← Contract.copies_mul_chance (C := C'), ← Contract.copies_mul_chance (C := C)]
  exact E.keeps_standing ha hm

/-! ## 2. The sum rule is not the core's -/

/-- **The sum rule would add standing.** A copy `a₁` (lineage of `copies a₁` copies) and any being `a₂` merge into
`m`, which continues a lineage of at least two copies and no fewer than `a₁`'s lineage had. Then `m`'s chance under the
core is strictly below what `Lineages.mergedStanding` gives it (the parts' sum, capped at one individual's standing
`σ = chance E.h`): the drafted rule conflicts with `Contract.copies_equal`. -/
theorem sum_rule_exceeds (E : LifeEvent C C') {a₁ a₂ : W.Being} {m : W'.Being} (ha₁ : W.kind a₁ ≠ .animal)
    (hm : W'.kind m ≠ .animal) (hk : copies a₁ ≤ copies m) (h2 : 2 ≤ copies m) :
    C'.chance m < Lineages.mergedStanding (C.chance E.h) [C.chance a₁, C.chance a₂] := by
  have hσ := C.chance_pos E.h
  have h1 : (0 : ℝ) < copies a₁ := by exact_mod_cast copies_pos a₁
  have hk' : (copies a₁ : ℝ) ≤ copies m := by exact_mod_cast hk
  have h2' : (2 : ℝ) ≤ copies m := by exact_mod_cast h2
  have e₁ : C.chance a₁ = C.chance E.h / copies a₁ := Contract.copy_chance ha₁ E.human
  rw [merged_share E hm]
  unfold Lineages.mergedStanding
  simp only [List.sum_cons, List.sum_nil, add_zero]
  refine lt_min ?_ ?_
  · have : C.chance E.h / copies m ≤ C.chance a₁ := by
      rw [e₁]; exact div_le_div_of_nonneg_left hσ.le h1 hk'
    linarith [C.chance_pos a₂]
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- **Where the merged being is a lineage of one, the rule agrees with the core**: it holds one individual's standing
`σ`, which is `mergedStanding σ parts` whenever the parts add up to at least `σ` (a whole individual merged). -/
theorem whole_merger_agrees (E : LifeEvent C C') {m : W'.Being} (hm : W'.kind m ≠ .animal) (h1 : copies m = 1)
    {parts : List ℝ} (hp : C.chance E.h ≤ parts.sum) :
    C'.chance m = Lineages.mergedStanding (C.chance E.h) parts := by
  rw [Lineages.mergedStanding_of_individual hp, merged_share E hm, h1, Nat.cast_one, div_one]

/-! ## 3. No new lineage by merger -/

/-- **The persons after the event weigh one individual per lineage** (`Contract.total_eq_card` with the event's
unit). -/
theorem total_after [DecidableEq W'.Lineage] (E : LifeEvent C C') {V' : Finset W'.Being}
    (hV' : ∀ b ∈ V', W'.kind b ≠ .animal) (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') :
    ∑ b ∈ V', C'.chance b = (V'.image W'.lineage).card * C.chance E.h := by
  rw [Contract.total_eq_card hV' hcl' E.human', E.unit]

/-- The persons of two lineages before the event weigh two individuals. -/
theorem total_before [DecidableEq W.Lineage] (E : LifeEvent C C') {V : Finset W.Being}
    (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B}) :
    ∑ b ∈ V, C.chance b = 2 * C.chance E.h := by
  rw [Contract.total_eq_card hV hcl E.human, himg, Finset.card_pair hAB]
  norm_num

/-- **A merger forming a new lineage adds a whole standing.** Copies of two lineages `A ≠ B` (all their copies, `V`)
merge one copy each, or one copy of one, into `m`; after the event (`V'`, closed under lineages) the remaining copies
are in the lineages `A′ ≠ B′` (both keep copies, `R = {A′, B′}`) and `m`'s lineage is neither: a new lineage. Then the
persons concerned weigh three individuals where they weighed two. -/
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

/-- **A merger continuing one of the merging lineages never adds standing.** As in `new_lineage_adds`, but `m`
continues `A′` or `B′`, and the remaining copies' lineages `R` lie among `A′, B′`: the persons concerned weigh at most
two individuals, what they weighed before. -/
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

/-- **Standing is conserved exactly when both lineages still have a member.** As in `continued_le`, with the lineages
after the event exactly `A′ ≠ B′` (each holds a remaining copy or the merged being): the persons concerned weigh two
individuals, as before. -/
theorem continued_eq [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {A' B' : W'.Lineage} (hAB' : A' ≠ B') (himg' : V'.image W'.lineage = {A', B'}) :
    ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b := by
  rw [total_after E hV' hcl', total_before E hV hcl hAB himg, himg', Finset.card_pair hAB']
  norm_num

/-- **The two-lineage merger, in one statement.** A merged being `m` and remaining copies in the lineages `A′ ≠ B′`
(both keep copies): standing is conserved if and only if `m` continues one of the two lineages; if it forms a new one,
the persons concerned gain a whole individual's standing. -/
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

/-! ## 4. Leaving re-shares, and kind -/

/-- **A copy that merges away leaves its lineage's standing to the others.** If a being `b'` after the event belongs
to a lineage of persons with fewer copies than `b`'s had before, each remaining copy weighs strictly more than each
copy did: the lineage's standing (one individual's) is re-shared among fewer copies. -/
theorem leaving_reshares (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) (hk : copies b' < copies b) : C.chance b < C'.chance b' := by
  rw [Contract.copy_chance hb E.human, Contract.copy_chance (C := C') hb' E.human', ← E.unit]
  have h0 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b' : ℝ) < copies b := by exact_mod_cast hk
  exact div_lt_div_of_pos_left (C.chance_pos E.h) h0 hk'

/-- **Kind (W7).** A merged being that continues a lineage with another copy `c` is of `c`'s kind: the reading of
Art. 6(3) taken in the text (no change to the core). -/
theorem kind_of_continued {m c : W'.Being} (hc : W'.lineage m = W'.lineage c) : W'.kind m = W'.kind c :=
  W'.lineage_kind m c hc

end Lex.Mergers
