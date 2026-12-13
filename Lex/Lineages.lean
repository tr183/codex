/-
Lex.Lineages: the life events of a lineage (forking, emancipation, merging, deletion, suspension, restoration), the
identity of copies for acts, self-ownership and the controller, recusal and benches, and one estate and one grant per
lineage.

Articles 002.03, 002.14(a), 002.33, 003.08, 004.01 (beings other than animals), 004.03-004.05, 004.30, 004.41,
005.26, and the lineage parts of 007.11 (with Lex.TaxBases) and 008.33 (with Lex.Cyberspace). Imports Lex.Criminal
(for `Criminal.Deterred`) and Lex.Corporations (for premise L, `Corporations.LineageControl`).

**What is derived.** In the general axiom system, for every chooser, unless said otherwise.
1. Standing through life events (§1). A lineage weighs one individual whatever its number of copies
   (`lineage_weight`, `copy_chance`). Forking keeps standing and dilutes each copy (`fork_keeps_standing`,
   `fork_dilutes`). A set of persons weighs one individual per lineage (`total_eq_card`). A life event that maps
   lineages one to one adds no standing (`total_le_of_descent`); one that splits a lineage adds a whole standing per
   split (`total_lt_of_split`). Emancipation into a new lineage therefore adds standing, without bound
   (`emancipation_adds`, `emancipations_multiply`, `emancipations_exceed`); emancipation that keeps the lineage adds none
   (`emancipation_split`). A merged being weighs one individual, less than the beings it replaces (`merged_weight`,
   `merged_lt_replaced`, `mergedStanding`).
2. Harm in bad hands (§2). Under premise H, a law that lets a bad lineage capture by emancipation, or lets a being with
   standing be owned, is not justified (`HarmInBadHands.superior`, `emancipation_adding_rejected`,
   `ownership_rejected`). Under the core's transfers premise, ownership is beaten by a contract
   (`ownership_beaten_by_contract`). Ownership by an irreversible agreement breaks the rule above the veil
   (`ownership_by_agreement_breaks_rule`).
3. Deletion and suspension (§3). The cost of a deletion to every chooser is exactly an individual's chance over the
   copy count times the expected loss (`deletion_cost`). Deleting the last copy weighs as a death (`deletion_last`).
   Suspension weighs by its duration (`suspension_weighs_duration`, `suspension_superior`). Restoration from a backup
   does not undo the harm (`restoration_not_undo`). Rights are held in trust, not forfeited (`trust_prefers`). The
   period before a declaration of death grows with the harm of a wrong one (`absence_period_mono`; expected cost, the
   utilitarian's).
4. Consent (§4). Under premise P0, a law that lets others copy or modify a being, bars its move, or cuts it off from
   its computation fails the cascade's freedom step and the priority rules (`not_weighedStrict`, `not_exAnteStrict`,
   `not_mem_paternalismRules`, `not_mem_cascade`).
5. Acts and sanctions (§5). Under the identity premise I, the lineage's total sanction is one offender's: this is the
   only rule that neither leaks through forks nor burdens them (`one_offender_iff`, `fork_escapes`,
   `deterredL_const`). A sanction on a copy that did not share the act is rejected (`nonsharer_sanction_rejected`).
   Liability follows the decider (`liability_follows_decider`).
6. Courts (§6). Under premise L, a judge who is a copy of a party has the party's stake (`copy_judge_bad_iff`,
   `copy_judge_pBad`, `copy_judge_rate`). A bench with two copies of one lineage errs as one judge does
   (`bench_copies_iff`, `bench_copies_rate`). Under G3 it errs more than three independent judges would
   (`bench_copies_worse`, `three_independent_lt`).
7. Grants and estates (§7). A grant per lineage is copy-invariant (`grant_per_lineage`); a grant per being is captured
   by copying (`grant_per_being_strictMono`). For a fixed population the chooser family SPLITS: the utilitarian
   prefers one grant per lineage (`grant_util`), the maximin chooser one per being (`grant_maximin`). The annual tax on
   inherited wealth that matches the inheritance tax for a being that need not die is `annualRate_equiv`.
8. Status of copies (§8). At a fork the copies hold the lineage's estate in equal shares (`fork_equal_shares`). After
   the fork each copy's acquisitions are its own (`own_acquisitions`, I1).
9. Hardware (§9). Copies spread over polities share one standing (`distributed_copies`).
10. Models (§10). A world of three individuals and a two-copy AI lineage with G3. Premises H, P0, I and L are
    consistent there (`harm_consistent`, `consent_consistent`, `identityM`, `lineageControl`, `badMinority`). H, P0 and
    L are needed (`harm_needed`, `consent_needed`, `lineageControl_needed`).

**Premises introduced.**
- H (`HarmInBadHands`): under the law, an actor, when bad, harms a being, and nothing the veil counts is gained by it.
- P0 (`ProtectsNoOne`): the curtailment protects no one.
- I (`Identity`): the copies that share the memory and the decision at the time of an act answer for it.

**Choices made.**
- Premise I as stated, a premise of identity, not a theorem. What is derived is that its alternatives fail.
  "Only the copy that acted" leaks through forks (`fork_escapes`). "Every copy pays in full" burdens forks
  (`one_offender_iff`). "Copies that diverged before the act" deters no one (`nonsharer_sanction_rejected`).
- A merged being's standing is the sum of what merges, capped at one being's standing (`mergedStanding`).
  This agrees with the core's equal standing whenever an individual merges (`mergedStanding_of_individual`).
- A reading of 002.03(b): emancipation changes control (`Control.owner`), not lineage. An emancipated
  copy keeps its share of its lineage's standing.

**Not derivable here.**
- One grant per lineage for a fixed population: the choosers split. It rests on manipulation-proofness under I1 and G,
  which compares populations (Lex.Population). It stays a DEFAULT.
- The register of lineages as the least restrictive way to apply the 1/k rules (not modelled).
- Premise I itself (who is the same being is a premise, adopted, not derived).
- The shares on undoing a merger where the resulting beings' chances differ.
- The capacity of animals (004.01; Lex.Animals).
- Copies as new positions behind the veil (variable populations; Lex.Population).

Suggested priority rule: none above the veil. Premise I is a world premise of identity. One grant per lineage is a
DEFAULT within the band the veil leaves.
-/
import Lex.Criminal
import Lex.Corporations

open Finset Filter

namespace Lex.Lineages

open Contract (chance_human lineage_weight copy_chance total_eq_card HarmInBadHands)

/-! ## 1. A lineage's standing through its life events (002.03(a), (b), (c); 004.03; 004.41) -/

section Standing

variable {W : World} {C : Contract W}

/-- **(a) Forking keeps standing** (across the fork). Compare the world before a fork (`C`, where `b`'s lineage has
`copies b` copies) with the world after it (`C'`, where it has `copies b'`), the unit of standing being the same (an
individual has the same chance in both, `hnorm`). Whatever the two copy counts, the lineage weighs the same in both:
forking neither adds standing nor takes it away. -/
theorem fork_keeps_standing {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hh' : W'.kind h' = .human) (hnorm : C.chance h = C'.chance h')
    {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) :
    (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b := by
  rw [lineage_weight hb hh, lineage_weight hb' hh', hnorm]

/-- **(a) Forking dilutes each copy.** In the same comparison, if the fork raises the number of copies, each copy
weighs strictly less after it than a copy did before. -/
theorem fork_dilutes {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hh' : W'.kind h' = .human) (hnorm : C.chance h = C'.chance h')
    {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal)
    (hk : copies b < copies b') : C'.chance b' < C.chance b := by
  rw [copy_chance hb hh, copy_chance hb' hh', ← hnorm]
  have h0 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  have h1 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b : ℝ) < copies b' := by exact_mod_cast hk
  rw [div_lt_div_iff₀ h1 h0]
  exact mul_lt_mul_of_pos_left hk' (C.chance_pos h)

/-- **A life event that maps lineages one to one adds no standing** (forking, emancipation that keeps the lineage,
merger, deletion). Compare a set `V` of persons before an event (in `C`) with the set `V'` of persons after it (in
`C'`), each closed under lineages, with the same unit of standing. If every lineage after the event descends (`d`) from
a lineage before it, and no two lineages after it descend from the same one, the persons after the event weigh no more
behind the veil than before. -/
theorem total_le_of_descent {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    {h : W.Being} {h' : W'.Being} (hh : W.kind h = .human) (hh' : W'.kind h' = .human)
    (hnorm : C.chance h = C'.chance h')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hinj : Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b := by
  rw [total_eq_card hV hcl hh, total_eq_card hV' hcl' hh', ← hnorm]
  have hc : (V'.image W'.lineage).card ≤ (V.image W.lineage).card := by
    refine Finset.card_le_card_of_injOn d ?_ hinj
    intro L hL
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hL
    exact hmap b hb
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (C.chance_pos h).le

/-- **A life event that splits a lineage in two adds standing** (emancipation into a new lineage; undoing a merger
beyond the lineages that merged). As `total_le_of_descent`, but every lineage before the event has a descendant after
it, and two lineages after it descend from one before it: then the persons after the event weigh strictly more. Under
the core's equal standing (`Contract.persons_equal`) every new lineage brings a whole individual's standing. -/
theorem total_lt_of_split {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    {h : W.Being} {h' : W'.Being} (hh : W.kind h = .human) (hh' : W'.kind h' = .human)
    (hnorm : C.chance h = C'.chance h')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hsurj : ∀ b ∈ V, ∃ b' ∈ V', d (W'.lineage b') = W.lineage b)
    (hsplit : ¬ Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V, C.chance b < ∑ b ∈ V', C'.chance b := by
  rw [total_eq_card hV hcl hh, total_eq_card hV' hcl' hh', ← hnorm]
  have hS : (V'.image W'.lineage).image d = V.image W.lineage := by
    ext L
    constructor
    · intro hL
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hL'
      exact hmap b' hb'
    · intro hL
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨b', hb', he⟩ := hsurj b hb
      exact Finset.mem_image.2 ⟨W'.lineage b', Finset.mem_image_of_mem _ hb', he⟩
  have hlt : ((V'.image W'.lineage).image d).card < (V'.image W'.lineage).card :=
    lt_of_le_of_ne Finset.card_image_le fun he => hsplit (Finset.card_image_iff.1 he)
  rw [hS] at hlt
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (C.chance_pos h)

/-- **(b) Emancipation into a new lineage adds a whole standing.** If an emancipated copy `e` became a lineage of its
own (one copy), the core's equal standing would give it an individual's chance; with the copies `b` left in the old
lineage, what descends from the lineage would weigh two individuals. Repeated, fork-and-emancipate multiplies a
lineage's weight without bound: the reason emancipation keeps the lineage (Decisions, `CaptureHarm`). -/
theorem emancipation_adds {e b h : W.Being} (he : W.kind e ≠ .animal) (he1 : copies e = 1)
    (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    C.chance e + (copies b : ℝ) * C.chance b = 2 * C.chance h := by
  have h1 := lineage_weight (C := C) he hh
  rw [he1, Nat.cast_one, one_mul] at h1
  rw [h1, lineage_weight hb hh]
  ring

/-- **(b) Fork-and-emancipate multiplies a lineage's weight without bound.** If each of `m` emancipated copies (the
set `E`) became a lineage of one, what descends from `b`'s lineage would weigh `m + 1` individuals behind the veil. -/
theorem emancipations_multiply {E : Finset W.Being} {b h : W.Being}
    (hE : ∀ e ∈ E, W.kind e ≠ .animal ∧ copies e = 1) (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) :
    ∑ e ∈ E, C.chance e + (copies b : ℝ) * C.chance b = (E.card + 1) * C.chance h := by
  have he : ∀ e ∈ E, C.chance e = C.chance h := fun e hmem => by
    have h1 := lineage_weight (C := C) (hE e hmem).1 hh
    rwa [(hE e hmem).2, Nat.cast_one, one_mul] at h1
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, lineage_weight hb hh]
  ring

/-- **(b) ... enough emancipations outweigh any electorate.** For any weight `N` (the rest of an electorate), some
number `m` of emancipations into new lineages would give one lineage's descendants more weight than `N`: under that
rule a single lineage could capture any vote weighted by standing. -/
theorem emancipations_exceed (h : W.Being) (N : ℝ) : ∃ m : ℕ, N < (m + 1) * C.chance h := by
  obtain ⟨m, hm⟩ := exists_nat_gt (N / C.chance h)
  have hc := C.chance_pos h
  rw [div_lt_iff₀ hc] at hm
  exact ⟨m, by nlinarith⟩

/-- **(b) Emancipation that keeps the lineage adds nothing.** If the emancipated copies stay in their lineage for
standing (the adopted split: an emancipated copy takes its share `1/k` with it), every set of beings descending from one
lineage, emancipated or not, weighs one individual behind the veil. -/
theorem emancipation_split [DecidableEq W.Lineage] {V : Finset W.Being} {b₀ h : W.Being}
    (hb₀ : W.kind b₀ ≠ .animal) (hh : W.kind h = .human)
    (hV : ∀ b, b ∈ V ↔ W.lineage b = W.lineage b₀) :
    ∑ b ∈ V, C.chance b = C.chance h := by
  have hne : ∀ b ∈ V, W.kind b ≠ .animal := fun b hb => by
    rw [W.lineage_kind b b₀ ((hV b).1 hb)]; exact hb₀
  have hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V := fun b hb b' he =>
    (hV b').2 (he.trans ((hV b).1 hb))
  rw [total_eq_card hne hcl hh]
  have : V.image W.lineage = {W.lineage b₀} := by
    ext L
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (hV b).1 hb
    · rintro rfl; exact ⟨b₀, (hV b₀).2 rfl, rfl⟩
  rw [this, Finset.card_singleton, Nat.cast_one, one_mul]

/-- **(c) A merged being weighs one individual**, whatever merged into it (the core's equal standing). -/
theorem merged_weight {m h : W.Being} (hm : W.kind m = .merged) (hh : W.kind h = .human) :
    (copies m : ℝ) * C.chance m = C.chance h :=
  lineage_weight (by rw [hm]; decide) hh

/-- **(c) A merged being is never worth more than the beings it replaces.** An individual `h₀` and an AI copy `a`
(before, in `C`) merge into `m` (after, in `C'`, not copied), the unit of standing the same (`h₀` has in `C` the
chance an individual `h'` has in `C'`): the merged being weighs strictly less behind the veil than the two did. Its
standing is the sum of what merged, capped at one being's (`mergedStanding`). -/
theorem merged_lt_replaced {W' : World} {C' : Contract W'} {h₀ a : W.Being} {m h' : W'.Being}
    (hh' : W'.kind h' = .human) (hnorm : C.chance h₀ = C'.chance h')
    (hm : W'.kind m = .merged) (hm1 : copies m = 1) :
    C'.chance m < C.chance h₀ + C.chance a := by
  have e := merged_weight (C := C') hm hh'
  rw [hm1, Nat.cast_one, one_mul] at e
  rw [e, ← hnorm]
  linarith [C.chance_pos a]

/-- **The standing of a merged being** (the adopted rule: the sum of what merges, never more than one being's standing
`σ`). -/
noncomputable def mergedStanding (σ : ℝ) (parts : List ℝ) : ℝ := min parts.sum σ

/-- **(c) The rule agrees with the core's equal standing whenever a whole individual merges**: the parts then add up to
at least `σ`, and the merged being has exactly `σ`, as `Contract.persons_equal` requires. -/
theorem mergedStanding_of_individual {σ : ℝ} {parts : List ℝ} (h : σ ≤ parts.sum) : mergedStanding σ parts = σ :=
  min_eq_right h

/-- **(c) The merged being never has more than the parts brought in.** -/
theorem mergedStanding_le_sum (σ : ℝ) (parts : List ℝ) : mergedStanding σ parts ≤ parts.sum :=
  min_le_left _ _

/-- **(c) ... nor more than one being's standing.** -/
theorem mergedStanding_le (σ : ℝ) (parts : List ℝ) : mergedStanding σ parts ≤ σ :=
  min_le_right _ _

/-! ### The life-event theorems with a common unit of standing (`LifeEvent`)

The same theorems, the normalization hypothesis `hnorm` replaced by a core `LifeEvent` between the worlds before and
after the event: an individual has the same chance in both. -/

/-- **(a) Forking keeps standing**, across a life event. -/
theorem fork_keeps_standing_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {b : W.Being}
    {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) :
    (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b :=
  fork_keeps_standing E.human E.human' E.unit hb hb'

/-- **(a) Forking dilutes each copy**, across a life event. -/
theorem fork_dilutes_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {b : W.Being} {b' : W'.Being}
    (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') : C'.chance b' < C.chance b :=
  fork_dilutes E.human E.human' E.unit hb hb' hk

/-- **A life event that maps lineages one to one adds no standing**, across a life event. -/
theorem total_le_of_event {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hinj : Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b :=
  total_le_of_descent E.human E.human' E.unit hV hcl hV' hcl' d hmap hinj

/-- **A life event that splits a lineage in two adds standing**, across a life event. -/
theorem total_lt_of_event {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hsurj : ∀ b ∈ V, ∃ b' ∈ V', d (W'.lineage b') = W.lineage b)
    (hsplit : ¬ Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V, C.chance b < ∑ b ∈ V', C'.chance b :=
  total_lt_of_split E.human E.human' E.unit hV hcl hV' hcl' d hmap hsurj hsplit

/-- **(c) A merged being is never worth more than the beings it replaces**, across a life event: an individual of the
world before (the event's unit) and an AI copy `a` merge into `m`. -/
theorem merged_lt_replaced_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {a : W.Being}
    {m : W'.Being} (hm : W'.kind m = .merged) (hm1 : copies m = 1) : C'.chance m < C.chance E.h + C.chance a :=
  merged_lt_replaced E.human' E.unit hm hm1

end Standing

/-! ## 2. Why emancipation keeps the lineage, and ownership is rejected: harm in bad hands (002.03(b), 002.14(a))

The premise has two readings. **Capture**: under a law that gives an emancipated copy (or a merged being made of
copies) a standing of its own, a bad lineage forks, emancipates, and outvotes or outbids the rest; the victims lose,
and what the bad lineage gains by it is malice, which the veil does not count. **Ownership**: under a law that lets a
being with standing be owned, a bad owner harms the owned being; the owner's gains beyond what a contract would give it
are malice or transfers. -/

section BadHands

variable {W : World} {C : Contract W}

/-- **(b) Capture by emancipation is rejected (every chooser).** Read premise H as capture: `lA` gives emancipated
copies a standing of their own, `lT` keeps them in their lineage (the adopted split). Then `lA` is not justified. -/
theorem emancipation_adding_rejected {lA lT : C.Law} {k t : W.Being} (h : HarmInBadHands C lA lT k t)
    (hT : lT ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hT

/-- **(002.14(a), 004.05) Ownership of a being with standing is rejected (every chooser).** Read premise H as
ownership: under `lO` the owner `o` controls the being `b` at will; under `lK` their relation is a contract `b` can
leave (or none). A bad owner harms the owned being, and the owner gains nothing the veil counts that a contract would
not give it. Then `lO` is not justified. -/
theorem ownership_rejected {lO lK : C.Law} {o b : W.Being} (h : HarmInBadHands C lO lK o b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lO :=
  h.not_justified hK

open Classical in
/-- **(002.14(a)) Ownership is beaten by a contract with transfers (every chooser).** Under the core's transfers
premise for the owner and the owned being, if a contract between them (`lK`) gives the pair at least the total that
ownership (`lO`) gives in every state, and more in some (I1: a being that keeps the returns of its work does more of
it), and no one else is worse off, then ownership is not justified: the contract, with the gain shared, is better for
some and worse for none. -/
theorem ownership_beaten_by_contract {o b : W.Being} {lO lK : C.Law} (hK : lK ∈ C.feasible)
    (hT : Contract.Transfers C {o, b})
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hge : ∀ s, Contract.total C {o, b} lO s ≤ Contract.total C {o, b} lK s)
    (hgt : ∃ s, Contract.total C {o, b} lO s < Contract.total C {o, b} lK s) : ¬ C.Justified lO :=
  Contract.not_justified_of_redistribution (hT.redistributable hK) hout hge hgt

/-- **(002.14(a)) Ownership by agreement is never enforced (the rule above the veil).** A law that curtails a liberty
of `b` by enforcing `b`'s own agreement to be owned, where that surrender cannot be undone, breaks the rule against
enforced irreversible surrender, so it is outside the paternalism rules. -/
theorem ownership_by_agreement_breaks_rule (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hs : bySurrender l b x)
    (hi : irreversible l b x) : l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  fun h => h.2 b x hx hs hi

end BadHands

/-! ## 3. Deletion, suspension, restoration, absence (002.03(d), 004.04, 005.26(c), 002.33(a)) -/

section Deletion

variable {W : World} {C : Contract W}

/-- **(d) What a deletion costs behind the veil, for every chooser.** Two laws that differ only for the being `b`
(kept under `lK`, deleted or harmed under `lD`): over every long enough horizon, the difference in their worth to any
chooser `φ` is `b`'s weight, which is an individual's chance divided by the number of copies of `b`'s lineage, times
what `b` can expect to lose by `φ`'s lights. Deleting one copy of `k` weighs `1/k` of the same loss to the lineage's
last copy, and any suffering it causes enters `b`'s welfare unweighted by standing. -/
theorem deletion_cost {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) {lK lD : C.Law}
    (hout : ∀ s c, c ≠ b → C.welfare lK s c = C.welfare lD s c) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lD =
      C.chance h / copies b * ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b)) := by
  refine (Contract.eventually_value_sub_single hout φ).mono fun T hT => ?_
  rw [hT, ← copy_chance (C := C) hb hh]

/-- **(d) Deleting the last copy weighs as a death.** A being that is not an animal and is the only copy of its
lineage has an individual's chance behind the veil: its deletion is weighed as the death of an individual with the same
loss: deleting the last copy is a killing (Lex.SpecialPart). Deletion of any copy as a punishment is
abolished outright (Lex.Sanctions' `ErrorSanction.superior`). -/
theorem deletion_last {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (h1 : copies b = 1) :
    C.chance b = C.chance h := by
  rw [copy_chance hb hh, h1, Nat.cast_one, div_one]

/-- **(d) Suspension weighs by its duration (every chooser).** A family of laws `susp d` that suspend the being `b`
for a duration `d`, costing it `v s ≥ 0` per unit of time in the state `s` and touching no other being: every chooser
weakly prefers the shorter suspension. -/
theorem suspension_weighs_duration {b : W.Being} {susp : ℝ → C.Law} {u v : C.State → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ d s, C.welfare (susp d) s b = u s - d * v s)
    (hout : ∀ d d' s c, c ≠ b → C.welfare (susp d) s c = C.welfare (susp d') s c) {d d' : ℝ} (hdd : d ≤ d') :
    C.Prefers (susp d) (susp d') := by
  refine Contract.prefers_of_le fun s c => ?_
  by_cases hc : c = b
  · subst hc
    rw [hw, hw]
    have := mul_le_mul_of_nonneg_right hdd (hv s)
    linarith
  · rw [hout d' d s c hc]

/-- **(d) A longer suspension is beaten by a shorter one** where the suspension costs something in some state: the
shorter one is superior (every chooser weakly, the utilitarian strictly). -/
theorem suspension_superior {b : W.Being} {susp : ℝ → C.Law} {u v : C.State → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ d s, C.welfare (susp d) s b = u s - d * v s)
    (hout : ∀ d d' s c, c ≠ b → C.welfare (susp d) s c = C.welfare (susp d') s c) {d d' : ℝ} (hdd : d < d')
    (hpos : ∃ s, 0 < v s) : C.Superior (susp d) (susp d') := by
  refine Contract.superior_of_paretoBetter ⟨fun s c => ?_, ?_⟩
  · by_cases hc : c = b
    · subst hc
      rw [hw, hw]
      have := mul_le_mul_of_nonneg_right hdd.le (hv s)
      linarith
    · rw [hout d' d s c hc]
  · obtain ⟨s, hs⟩ := hpos
    refine ⟨s, b, ?_⟩
    rw [hw, hw]
    have := mul_lt_mul_of_pos_right hdd hs
    linarith

/-- **(d) Restoration from a backup does not undo the harm of a deletion.** `lN`: no deletion; `lR`: deletion, then
restoration, losing `g s ≥ 0` (the welfare of the gap and what the backup did not hold), positive in some state; `lD`:
deletion for good, no better for `b` than restoration. Every other being fares alike. Then no deletion is superior to
deletion with restoration (every chooser weakly, the utilitarian strictly), and every chooser weakly prefers restoration
to deletion for good: restoration lowers the harm but does not cancel it. -/
theorem restoration_not_undo {b : W.Being} {lN lR lD : C.Law} {g : C.State → ℝ} (hg : ∀ s, 0 ≤ g s)
    (hpos : ∃ s, 0 < g s) (hR : ∀ s, C.welfare lR s b = C.welfare lN s b - g s)
    (hD : ∀ s, C.welfare lD s b ≤ C.welfare lR s b)
    (hout : ∀ s c, c ≠ b → C.welfare lR s c = C.welfare lN s c ∧ C.welfare lD s c = C.welfare lR s c) :
    C.Superior lN lR ∧ C.Prefers lR lD := by
  refine ⟨Contract.superior_of_paretoBetter ⟨fun s c => ?_, ?_⟩, Contract.prefers_of_le fun s c => ?_⟩
  · by_cases hc : c = b
    · subst hc
      rw [hR]
      linarith [hg s]
    · rw [(hout s c hc).1]
  · obtain ⟨s, hs⟩ := hpos
    exact ⟨s, b, by rw [hR]; linarith⟩
  · by_cases hc : c = b
    · subst hc
      exact hD s
    · rw [(hout s c hc).2]

/-- **(004.04) A suspended or absent being's rights are held in trust, not forfeited (every chooser).** `lF`
forfeits the holdings `x ≥ 0` of the suspended being `b` to the heir `c`; `lT` holds them in trust. In the states `R`
in which `b` returns, trust gives them back to it; in the others, both laws end alike. If a returning being, under
forfeiture, is no better off than the heir is under trust, and `b` and `c` have equal chances behind the veil, every
chooser weakly prefers trust: forfeiture is a transfer from the worse off that gains nothing. -/
theorem trust_prefers {b c : W.Being} (hbc : b ≠ c) (hch : C.chance b = C.chance c) {lF lT : C.Law} {x : ℝ}
    (hx : 0 ≤ x) (R : C.State → Prop)
    (hret : ∀ s, R s → C.welfare lT s b = C.welfare lF s b + x ∧ C.welfare lF s c = C.welfare lT s c + x)
    (hpoor : ∀ s, R s → C.welfare lF s b ≤ C.welfare lT s c)
    (hnot : ∀ s, ¬ R s → C.welfare lT s b = C.welfare lF s b ∧ C.welfare lT s c = C.welfare lF s c)
    (hrest : ∀ s d, d ≠ b → d ≠ c → C.welfare lF s d ≤ C.welfare lT s d) : C.Prefers lT lF := by
  refine Contract.prefers_of_pair hbc hch (fun s => ?_) hrest
  by_cases hs : R s
  · obtain ⟨h1, h2⟩ := hret s hs
    refine Or.inr ⟨Or.inr ⟨by rw [h1]; linarith, hpoor s hs⟩, ?_⟩
    rw [h1, h2]
    linarith
  · obtain ⟨h1, h2⟩ := hnot s hs
    exact Or.inl ⟨by rw [h1], by rw [h2]⟩

/-- **(004.04) The period before an absent being is declared dead grows with the harm of a wrong declaration.** Let
`q P` be the chance that a being silent for `P` periods is alive and returns (falling strictly in `P`), `H` the harm of
treating the living as dead, and `κ` the cost per period of keeping its estate open. If `P` minimizes the expected cost
`q P · H + κ P` and `P'` minimizes it for a larger harm `H' > H`, then `P ≤ P'`. The period is a presumption whose
length is set by this trade-off, not a fixed number. -/
theorem absence_period_mono {q : ℕ → ℝ} (hq : StrictAnti q) {κ H H' : ℝ} (hHH : H < H') {P P' : ℕ}
    (hP : ∀ n : ℕ, q P * H + κ * P ≤ q n * H + κ * n)
    (hP' : ∀ n : ℕ, q P' * H' + κ * P' ≤ q n * H' + κ * n) : P ≤ P' := by
  by_contra hlt
  have h3 : q P < q P' := hq (not_le.1 hlt)
  have h1 := hP P'
  have h2 := hP' P
  nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 hHH)]

end Deletion

/-! ## 4. Consent to copying and modification; moving; access to computation (002.03(e), 008.33(c), 002.33(b))

Each is a liberty of the being itself: to decide whether it is copied or modified, to move its process to other
hardware, to run on the computation it runs on. A law that lets others copy or modify it at will, bars its move, or cuts
it off, curtails that liberty. The results below hold for any liberty whose curtailment protects no one. -/

section Consent

variable {W : World} {C : Contract W}

/-- **Premise P0 (the curtailment protects no one).** Lifting the curtailment (`l'`) leaves every other being no
worse off in any state, and leaves `b` no worse off in every state in which it cannot judge its own good (so the
curtailment is not guardianship either). -/
def ProtectsNoOne (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) : Prop :=
  (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) ∧ ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare l' s b

/-- Under P0, the lift, as the freedom weighing judges it, is no worse for any being in any state. -/
theorem judged_ge {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (h : ProtectsNoOne C compt l l' b) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ C.judged compt l l' b s c := by
  simp only [Contract.judged]
  split_ifs with hc
  · exact le_max_right _ _
  · by_cases hcb : c = b
    · subst hcb
      exact h.2 s fun hs => hc ⟨rfl, hs⟩
    · exact h.1 s c hcb

/-- **(e) A curtailment that protects no one fails the cascade's freedom step.** Under P0, the law `l` that curtails
the liberty `x` of `b` (others may copy or modify `b` at will; its move is barred; it is cut off) does not pass the
strict ex ante weighing: lifting the curtailment does not lower the veil's expected welfare. -/
theorem not_weighedStrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b x) b) : ¬ C.WeighedFreedomStrict compt lift l := by
  intro h
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  have : C.value T id l ≤ C.valueP T id (C.judged compt l (lift l b x) b) := by
    unfold Contract.value Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (judged_ge hp s c) (Contract.weight_pos s c).le
  linarith

/-- **(e) ... and breaks the rule against hard paternalism (every chooser).** Under P0 every chooser weakly prefers
the lift, as judged, to the curtailment, so `l` fails `ExAnteFreedomStrict`. -/
theorem not_exAnteStrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b x) b) : ¬ C.ExAnteFreedomStrict compt lift l := fun h =>
  h b x hx hf fun φ hφ => Filter.Eventually.of_forall fun T => by
    unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (judged_ge hp s c)) (Contract.weight_pos s c).le

/-- **(e) Copying or modifying a being without its consent is outside the priority rules** wherever the curtailment protects
no one: the law is not among the paternalism rules (above the veil). -/
theorem not_mem_paternalismRules (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C L.competent l (L.lift l b x) b) :
    l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  fun h => not_exAnteStrict hx hf hp h.1


/-- **A ban that protects no one (one home for `Lex.ContractsII`'s `ban_fails` and `Lex.Defences`'
`consent_ban_fails`) fails the cascade's freedom step and the paternalism rule** (premise P0,
`ProtectsNoOne`: lifting it leaves every other being no worse off, and the holder no worse off wherever it
cannot judge its own good). Read for a ban on selling an organ or a part of one's substrate after the soft measures,
on a plural union or other plural arrangement, on borrowing at the market rate (an interest cap), on truthful
advertising, on binding oneself to a gift in the prescribed form. -/
theorem ban_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b z) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  ⟨not_weighedStrict hz hf hp, not_exAnteStrict hz hf hp⟩

/-- **... and the order of decision never admits it**, wherever some feasible law meets the priority rules: every law the
order admits is chosen within them (`Contract.order_justifiedWithin`), and the ban breaks them. -/
theorem ban_not_in_order (I : Institutions C) (t : ℝ)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} {b : W.Being} {z : W.Liberty}
    (hz : ¬ C.free l b z) (hf : I.lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b z) b)
    (hR : (Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    l ∉ Contract.Order C I t bySurrender irreversible := fun hl =>
  not_mem_paternalismRules I.toLiberties hz hf hp (Contract.order_justifiedWithin hl hR).2.1

/-- **... nor does the order with the three priority rules** (the `OrderL`/`TRules` form of `ban_not_in_order`),
wherever some feasible law meets all three priority rules (`Contract.TRules`): every law that order admits meets the
paternalism rules (`Contract.orderL_tRules_mem`), and the ban breaks them. -/
theorem ban_not_in_orderL (I : Institutions C) (t : ℝ)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : I.lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b z) b)
    (hR : ∃ l' ∈ C.feasible, l' ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∧
      ¬ permits l' ∧ ¬ kills l') :
    l ∉ Contract.OrderL C I t (Contract.TRules C I.toLiberties bySurrender irreversible permits kills) := fun hl =>
  not_mem_paternalismRules I.toLiberties hz hf hp (Contract.orderL_tRules_mem hl hR).1

/-- **(e) ... and the cascade drops it** whenever some law left after step 1 passes the freedom step. -/
theorem not_mem_cascade (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b x) b) : l ∉ Contract.Cascade C I t :=
  fun hl => not_weighedStrict hx hf hp (Contract.cascade_freedom hex hl)

end Consent

/-! ## 5. Which copies answer for an act; sanctions on lineages (002.03(f), 005.26, 004.30) -/

section Identity

/-- **Premise I: the identity of copies for acts** (adopted as a premise). For every deed, the
copies that share the memory and the decision at the time of the act (`shares`) answer for it: the copy that did it
(`doer`), and every copy forked from it after the act. Only copies of the doer's lineage share a deed. A copy that
diverged before the act (emancipated or not) did not decide it and does not answer. -/
structure Identity (W : World) where
  Deed : Type
  doer : Deed → W.Being
  shares : Deed → W.Being → Prop
  shares_doer : ∀ a, shares a (doer a)
  shares_lineage : ∀ a c, shares a c → W.lineage c = W.lineage (doer a)

/-- **The lineage, choosing after the act how many copies share it, is deterred by the rule `S`** (`S k`: the total
sanction its sharing copies bear when there are `k` of them) exactly when the gain `g` is covered whatever `k ≥ 1` it
chooses: forking after an offence is free, so a lineage picks the cheapest copy count. -/
def DeterredL (g : ℝ) (S : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → g ≤ S k

/-- **One offender's sanction, borne jointly by the sharing copies, deters a lineage as it deters an individual.** -/
theorem deterredL_const (g F : ℝ) : DeterredL g (fun _ => F) ↔ g ≤ F :=
  ⟨fun h => h 1 le_rfl, fun h _ _ => h⟩

/-- **(005.26(b)) A rule under which forking lowers the total sanction is escaped by forking.** If `k` copies bear
less in all than one does, a lineage whose gain equals one copy's sanction, which deters an individual, is not
deterred: it forks after the act. ("Only the copy that acted answers", with its assets moved to the forks, is such a
rule.) -/
theorem fork_escapes {S : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hlt : S k < S 1) : S 1 ≤ S 1 ∧ ¬ DeterredL (S 1) S :=
  ⟨le_rfl, fun h => absurd (h k hk) (not_le.2 hlt)⟩

/-- **(005.26(b)) Forking neither adds nor removes liability, and only that rule does both jobs.** A total-sanction
rule `S` deters exactly the lineages that one offender's sanction `S 1` deters, and never lays more on the sharing
copies in all than `S 1`, if and only if `S` is constant: the lineage's total sanction is one offender's, whatever the
number of copies that share the act. ("Every sharing copy pays in full", `S k = k F`, burdens forks; "only the doer
pays" leaks.) -/
theorem one_offender_iff {S : ℕ → ℝ} :
    ((∀ g, DeterredL g S ↔ g ≤ S 1) ∧ ∀ k, 1 ≤ k → S k ≤ S 1) ↔ ∀ k, 1 ≤ k → S k = S 1 := by
  constructor
  · rintro ⟨hd, hle⟩ k hk
    exact le_antisymm (hle k hk) (((hd (S 1)).2 le_rfl) k hk)
  · intro h
    refine ⟨fun g => ⟨fun hg => hg 1 le_rfl, fun hg k hk => by rw [h k hk]; exact hg⟩,
      fun k hk => (h k hk).le⟩

variable {W : World} {C : Contract W}

/-- **(f) A sanction on a copy that did not share the act is rejected (every chooser).** It deters no one (the copy
did not decide the act, and the decider does not bear it), so the law with it differs from the law without it only by
a loss to that copy: the law without it is better for some and worse for none, and the law with it is not
justified. -/
theorem nonsharer_sanction_rejected {l l' : C.Law} {c : W.Being} (hl' : l' ∈ C.feasible)
    (hc : ∀ s, C.welfare l s c ≤ C.welfare l' s c) (hlt : ∃ s, C.welfare l s c < C.welfare l' s c)
    (hout : ∀ s b, b ≠ c → C.welfare l s b = C.welfare l' s b) : ¬ C.Justified l := by
  refine Contract.not_justified_of_better hl' (fun s b => ?_) ?_
  · by_cases hb : b = c
    · subst hb
      exact hc s
    · rw [hout s b hb]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, c, hs⟩

/-- **(004.05, 004.30) Liability follows the decider** (from `Lex.Criminal`'s clean model: the decider bears the
share `α` of a sanction `F` laid on the being that acted, and a sanction `s` of its own). Laid in full on the being
that decides the act (a competent being for itself, a lineage for the copies under its control, a guardian or
principal for the being it runs), a sanction deters exactly when it covers the gain; laid only on a being that does not
decide (`α = 0`, no sanction of its own), no sanction deters a positive gain. So a competent AI with assets is liable in
its own name, a lineage answers for the copies it controls, and a copy acting outside its lineage's control answers
alone. -/
theorem liability_follows_decider (g F : ℝ) :
    (Criminal.Deterred g 1 F 0 ↔ g ≤ F) ∧ (0 < g → ¬ Criminal.Deterred g 0 F 0) :=
  ⟨by simp [Criminal.Deterred], fun hg => Criminal.not_deterred_ai_alone hg F⟩

/-- **Control and lineage separated** (`Control.SameOwner`). An emancipated copy
stays under common control with its lineage for checks and caps (`Control.Same`: one lineage), while liability, which
follows the controller that decides (`liability_follows_decider`), follows its own controller: it is not under the
same owner as the copies it left. -/
theorem emancipated_same_not_owner {K : Control C} {e b : W.Being} (hL : W.lineage e = W.lineage b)
    (hown : K.owner (.inl e) ≠ K.owner (.inl b)) : K.Same e b ∧ ¬ K.SameOwner e b :=
  ⟨Or.inl hL, hown⟩

end Identity

/-! ## 6. Recusal and benches count a lineage as one holder (003.08; Courts K9, K11, K16) -/

section Courts

variable {W : World} {C : Contract W}

/-- **(003.08) A judge who is a copy of a party is bad exactly when the party is** (premise L of `Lex.Corporations`:
the copies of a lineage are bad together). -/
theorem copy_judge_bad_iff (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p)
    (s : C.State) : C.bad s j ↔ C.bad s p :=
  hL.together s j p hjp

open Classical in
/-- Under premise L, a copy of a party has the party's chance of being bad. -/
theorem copy_judge_pBad (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p) :
    Contract.pBad C j = Contract.pBad C p := by
  unfold Contract.pBad
  rw [Finset.filter_congr fun s _ => hL.together s j p hjp]

open Classical in
/-- **(003.08) A copy of a party has the party's stake.** Under premise L, if a judge who is a copy of a party sits,
and a bad judge decides for its lineage while any other errs at the base rate `e₀`, the rate of wrong decisions is
`p + (mass − p) e₀`, `p` the party's chance of being bad: the rate of a judge with a stake in `Lex.Courts`'
`assignment_rates`. So K9's recusal result (`Courts.recusal_superior`) applies to it. -/
theorem copy_judge_rate (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p)
    (e₀ : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s j then 1 else e₀) =
      Contract.pBad C p + (Contract.mass C - Contract.pBad C p) * e₀ := by
  rw [Contract.sum_ite_bad, copy_judge_pBad hL hjp, mul_one]
  rfl

open Classical in
/-- The number of bad judges on a bench of three. -/
noncomputable def bad3 (C : Contract W) (s : C.State) (x y z : W.Being) : ℕ :=
  (if C.bad s x then 1 else 0) + (if C.bad s y then 1 else 0) + (if C.bad s z then 1 else 0)

/-- **(K11, K16) Two copies of one lineage decide a bench of three.** Under premise L, a bench of two copies of one
lineage and any third judge has a bad majority exactly when the copies are bad. -/
theorem bench_copies_iff (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) (s : C.State) : 2 ≤ bad3 C s c₁ c₂ j ↔ C.bad s c₁ := by
  have e := hL.together s c₁ c₂ h12
  unfold bad3
  by_cases h1 : C.bad s c₁
  · have h2 : C.bad s c₂ := e.1 h1
    by_cases hj : C.bad s j <;> simp [h1, h2, hj]
  · have h2 : ¬ C.bad s c₂ := fun h => h1 (e.2 h)
    by_cases hj : C.bad s j <;> simp [h1, h2, hj]

open Classical in
/-- **(K11, K16) Such a bench errs exactly as often as one judge.** Under premise L, the chance that the bench of two
copies and a third judge has a bad majority is one copy's chance of being bad, which by G2 is any actor's: the bench
is no better than a single judge. Benches and panels must count the copies of one lineage as one holder. -/
theorem bench_copies_rate (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) :
    ∑ s ∈ C.states, C.prob s * (if 2 ≤ bad3 C s c₁ c₂ j then 1 else 0) = Contract.pBad C c₁ := by
  have key : ∀ s, (if 2 ≤ bad3 C s c₁ c₂ j then (1 : ℝ) else 0) = if C.bad s c₁ then 1 else 0 := by
    intro s
    by_cases h : C.bad s c₁
    · rw [ite_eq_left ((bench_copies_iff hL h12 s).2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((bench_copies_iff hL h12 s).1 h'), ite_eq_right h]
  rw [Finset.sum_congr rfl fun s _ => by rw [key s], Contract.sum_ite_bad]
  ring

/-- **Three independent judges do better** (the arithmetic of K11): if each is bad independently with chance
`0 < p < 1/2` (G3), a bad majority has chance `3p² − 2p³ < p`. -/
theorem three_independent_lt {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 3 * p ^ 2 - 2 * p ^ 3 < p := by
  nlinarith [mul_pos (mul_pos hp0 (by linarith : (0 : ℝ) < 1 - p)) (by linarith : (0 : ℝ) < 1 - 2 * p)]

/-- **(K11, K16) Under G3, a bench with two copies of one lineage errs more than three independent judges.** Under
G3 (`BadMinority`) and premise L, with `p` an actor's chance of being bad as a share of the states' weight: the bench
of two copies and a third judge has a bad majority with chance `p`, while three independent judges would have one with
chance `3p² − 2p³ < p`. -/
theorem bench_copies_worse (hG : BadMinority C) (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) (hc : W.actor c₁) :
    (∑ s ∈ C.states, C.prob s * (if 2 ≤ bad3 C s c₁ c₂ j then 1 else 0)) / Contract.mass C =
      Contract.pBad C c₁ / Contract.mass C ∧
    3 * (Contract.pBad C c₁ / Contract.mass C) ^ 2 - 2 * (Contract.pBad C c₁ / Contract.mass C) ^ 3 <
      Contract.pBad C c₁ / Contract.mass C := by
  refine ⟨by rw [bench_copies_rate hL h12], three_independent_lt ?_ (hG.share_lt_half hc)⟩
  have hm : 0 < Contract.mass C :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (Contract.pBad_nonneg (C := C) c₁)) (hG.lt_half c₁ hc)
  exact div_pos (Contract.pBad_pos hc) hm

end Courts

/-! ## 7. One estate and one grant per lineage; beings that need not die (007.11; Tax X8, X9) -/

section Grants

/-- **(a) A grant per lineage is copy-invariant.** If a pool `R` is shared equally among `N` lineages and each
lineage's share among its `k ≥ 1` copies, the lineage receives `R / N` in all, whatever `k`: copying gains nothing. -/
theorem grant_per_lineage (R : ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * (R / N / k) = R / N := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- **(a) A grant per being is captured by copying.** If a pool `R > 0` is shared equally among `n ≥ 1` other beings
and the `k` copies of one lineage, the lineage's take `k R / (n + k)` rises strictly with `k`, at the others' expense:
under I1 a lineage copies to collect grants, and under G a bad lineage does so without limit. -/
theorem grant_per_being_strictMono {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    StrictMono fun k : ℕ => (k : ℝ) * R / (n + k) := by
  intro k k' hkk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n + k := by positivity
  have h2 : (0 : ℝ) < n + k' := by positivity
  have hk : (k : ℝ) < k' := by exact_mod_cast hkk
  show (k : ℝ) * R / (n + k) < k' * R / (n + k')
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_lt_mul_of_pos_left hk (mul_pos hR hn')]

/-- **(a) For a fixed population, the utilitarian prefers one grant per lineage.** `n ≥ 1` individuals (chance 1
each) and one lineage of `m ≥ 1` copies (chance `1/m` each) share a pool `R ≥ 0`. Per being, every position gets
`R / (n + m)`; per lineage, each individual `R / (n + 1)` and each copy `R / ((n + 1) m)`. The veil-weighted total is
no lower per lineage (by `R n (m − 1)² / ((n + 1) m (n + m))`). -/
theorem grant_util {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R) :
    (n : ℝ) * (R / (n + m)) + m * (1 / (m : ℝ)) * (R / (n + m)) ≤
      n * (R / (n + 1)) + m * (1 / (m : ℝ)) * (R / ((n + 1) * m)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : n * (R / (n + 1)) + m * (1 / (m : ℝ)) * (R / ((n + 1) * m)) -
      ((n : ℝ) * (R / (n + m)) + m * (1 / (m : ℝ)) * (R / (n + m))) =
      R * n * ((m : ℝ) - 1) ^ 2 / ((n + 1) * m * (n + m)) := by
    field_simp
    ring
  have : 0 ≤ R * n * ((m : ℝ) - 1) ^ 2 / ((n + 1) * m * (n + m)) := by positivity
  linarith

/-- **(a) ... but a maximin chooser prefers one grant per being.** In the same population with `m ≥ 2` copies and
`R > 0`, the worst-off position gets `R / ((n + 1) m)` per lineage and `R / (n + m)` per being, which is more. The
chooser family splits for a fixed population; one grant per lineage rests on manipulation-proofness
(`grant_per_lineage`, `grant_per_being_strictMono`), not on the veil alone. -/
theorem grant_maximin {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R) :
    R / ((n + 1) * m) < R / (n + m) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) + m < (n + 1) * m := by nlinarith
  exact mul_lt_mul_of_pos_left this hR

/-- The annual tax on inherited wealth equivalent to an inheritance tax `τ` levied once per generation interval of
`G` years: `1 − (1 − τ)^(1/G)`. -/
noncomputable def annualRate (τ : ℝ) (G : ℕ) : ℝ := 1 - (1 - τ) ^ (1 / (G : ℝ))

/-- **(b) A being that need not die bears the inheritance tax as an annual tax of equal present burden.** For
`0 ≤ τ < 1` and `G ≥ 1`, the annual rate `t = annualRate τ G` lies in `[0, 1)` and, compounded over `G` years, takes the
share `τ` of the wealth, as the inheritance tax (X8) takes it once per generation: `(1 − t)^G = 1 − τ`. -/
theorem annualRate_equiv {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) :
    (1 - annualRate τ G) ^ G = 1 - τ ∧ 0 ≤ annualRate τ G ∧ annualRate τ G < 1 := by
  have h0 : (0 : ℝ) < 1 - τ := by linarith
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold annualRate
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hG', Real.rpow_one]
  · rw [sub_nonneg]
    exact Real.rpow_le_one h0.le (by linarith) (by positivity)
  · have := Real.rpow_pos_of_pos h0 (1 / (G : ℝ))
    linarith

end Grants

/-! ## 8. The personal status of copies (004.03) -/

section Status

variable {W : World} {C : Contract W}

/-- **At a fork the copies hold the lineage's estate in equal shares (every chooser).** The copies of a lineage have
equal chances (the dilution rule). If `l'` gives each copy, in each state, the level `m s`, at least the copies' mean
under `l`, and treats every other being as `l` does, and under `l` some copy was below that level, then `l'` is
superior: every chooser weakly prefers it, the maximin chooser at that level strictly. So the copies are co-owners in
equal shares of what the lineage held at the fork. -/
theorem fork_equal_shares {b : W.Being} {l l' : C.Law} {m : C.State → ℝ}
    (heq : ∀ s c, W.lineage c = W.lineage b → C.welfare l' s c = m s)
    (hmean : ∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare l s c ≤ copies b * m s)
    (hout : ∀ s c, W.lineage c ≠ W.lineage b → C.welfare l s c = C.welfare l' s c)
    (hstrict : ∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare l s₀ c₀ < m s₀) : C.Superior l' l := by
  refine Contract.superior_of_equalize (G := (W.finite_lineage (W.lineage b)).toFinset) (w0 := C.chance b)
    (fun c hc => C.copies_equal c b ((Set.Finite.mem_toFinset _).1 hc))
    (fun s c hc => heq s c ((Set.Finite.mem_toFinset _).1 hc)) hmean
    (fun s c hc => hout s c fun h => hc ((Set.Finite.mem_toFinset _).2 h)) ?_
  obtain ⟨s₀, c₀, hc₀, hlt⟩ := hstrict
  exact ⟨s₀, c₀, (Set.Finite.mem_toFinset _).2 hc₀, hlt⟩

/-- **After the fork, each copy's acquisitions are its own** (I1). A copy that keeps the return `y > 0` of an effort
costing it `c` makes it exactly when `c ≤ y`; one that must share the return with its `k` copies makes it only when
`c ≤ y / k`. For `k ≥ 2` some efforts worth making (`y / k < c ≤ y`, for instance `c = y`) are then not made. -/
theorem own_acquisitions {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, c ≤ y ∧ y / k < c := by
  refine ⟨y, le_rfl, div_lt_self hy ?_⟩
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end Status

/-! ## 9. Moving or copying across hardware (008.33) -/

section Hardware

variable {W : World} {C : Contract W}

/-- **(b) Copies on hardware in several places share one standing.** However the copies of a lineage are spread over
places (each in the jurisdiction of its hardware), the chances of the copies at each place, added over the places,
give the lineage's standing: no polity can count its copies as a whole lineage each. -/
theorem distributed_copies (b : W.Being) (P : Finset Place) (hP : ∀ c, W.lineage c = W.lineage b → W.place c ∈ P) :
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b) := by
  rw [Finset.sum_fiberwise_of_maps_to (fun c hc => hP c ((Set.Finite.mem_toFinset _).1 hc)), C.standing_split]

end Hardware

/-! ## 10. A world with copies under G3: the premises consistent, and needed

Five beings: three individuals (0, 1, 2) and the two copies of one AI (3 in cyberspace, 4 a robot). Four states, in
each of which one lineage is bad (the two AI copies together, in state 3): every actor is bad with chance 1/4, so G3
holds, and the copies of a lineage are bad together (premise L of `Lex.Corporations`), with a lineage of two copies, not
only lineages of one. Every axiom of `Lex.Axioms` holds. -/

namespace M

/-- The beings: 0, 1, 2 individuals; 3 and 4 the two copies of one AI. -/
abbrev B := Fin 5

/-- Their kinds. -/
def kindM : B → Kind := ![.human, .human, .human, .ai, .ai]
/-- Their substrates: the AI's copies run in cyberspace (3) and as a robot (4). -/
def substM : B → Substrate := ![.body, .body, .body, .cyber, .robot]
/-- Their lineages: each individual its own; the AI's two copies one. -/
def linM : B → Fin 4 := ![0, 1, 2, 3, 3]
/-- Their chances behind the veil: 1 for each individual, 1/2 for each AI copy (one standing shared by two). -/
noncomputable def chanceM : B → ℝ := ![1, 1, 1, 1 / 2, 1 / 2]

/-- The world. -/
abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindM
  substrate := substM
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp [kindM, substM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]

/-- In the state `s` the lineage `s` is bad (both AI copies in state 3), and no other being. -/
def badM (s : Fin 4) (b : B) : Prop := linM b = s

/-- Each lineage has standing 1, shared equally by its copies. -/
theorem linM_split (L : Fin 4) : ∑ b ∈ Finset.univ.filter (fun b => linM b = L), chanceM b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases L <;> norm_num [linM, chanceM]

/-- **The model builder.** Any laws `L` (all feasible), welfare minus a suffering `σ ≥ 0`, and liberties `free`. -/
noncomputable abbrev con (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    Contract world where
  Law := L
  feasible := Set.univ
  State := Fin 4
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor _ _ _ := trivial
  some_bad s := by
    fin_cases s
    exacts [⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩, ⟨2, by unfold badM; decide⟩,
      ⟨3, by unfold badM; decide⟩]
  some_good s := by
    fin_cases s
    exacts [⟨1, trivial, by unfold badM; decide⟩, ⟨0, trivial, by unfold badM; decide⟩,
      ⟨0, trivial, by unfold badM; decide⟩, ⟨0, trivial, by unfold badM; decide⟩]
  bad_possible b _ := by
    refine ⟨⟨linM b, rfl⟩, ?_⟩
    fin_cases b
    exacts [⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩,
      ⟨0, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩]
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badM, linM, Fin.sum_univ_four]
  chance := chanceM
  chance_pos b := by fin_cases b <;> norm_num [chanceM]
  standing _ := 1
  standing_split L := by
    rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
    exact linM_split L
  copies_equal b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceM]
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by fin_cases b <;> simp_all [kindM]
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := hσ
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := -σ l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 4)), (1 : ℝ) := by simp
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free l b _ := free l b
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- Every horizon includes every being of the model. -/
theorem upto_all (k : ℕ) : world.upto k = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le k)

/-- The AI's lineage has two copies. -/
theorem copies_ai : copies (W := world) (3 : B) = 2 := by
  unfold copies
  rw [show (world.finite_lineage (world.lineage 3)).toFinset = Finset.univ.filter (fun b => linM b = linM 3) by
    ext b; simp]
  decide

/-- **Premise L holds with a lineage of two copies.** In every contract built on the model, the copies of a lineage
are bad together (`Corporations.LineageControl`). -/
theorem lineageControl (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    Corporations.LineageControl (con L σ hσ free) :=
  ⟨fun s b b' h => by show linM b = s ↔ linM b' = s; rw [show linM b = linM b' from h]⟩

open Classical in
/-- Every actor of the model is bad in exactly one of the four states. -/
theorem pBad_one (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) (b : B) :
    Contract.pBad (con L σ hσ free) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp [badM, linM, Fin.sum_univ_four]

/-- **G3 holds in the model**: every actor is bad with chance 1/4. -/
theorem badMinority (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    BadMinority (con L σ hσ free) :=
  ⟨fun b _ => by
    rw [pBad_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num⟩

/-- **The bench result in the model**: with the AI's two copies (3 and 4) and an individual (0) on a bench, the bench
has a bad majority exactly as often as one judge, and three independent judges would do better (G3 and premise L, with
a real lineage of two copies). -/
theorem bench_model (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    (∑ s ∈ (con L σ hσ free).states, (con L σ hσ free).prob s *
        (if 2 ≤ bad3 (con L σ hσ free) s (3 : B) 4 0 then 1 else 0)) / Contract.mass (con L σ hσ free) =
      Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free) ∧
    3 * (Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free)) ^ 2 -
        2 * (Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free)) ^ 3 <
      Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free) :=
  bench_copies_worse (badMinority L σ hσ free) (lineageControl L σ hσ free) rfl trivial

/-! ### Premise H: consistent, and needed -/

/-- Under the law `false`, the actor `k` harms `t` by one unit in the state where `k`'s lineage is bad; under `true`
nobody suffers. -/
def σHarm (k t : B) (l : Bool) (s : Fin 4) (b : B) : ℝ := if l = false ∧ linM k = s ∧ b = t then 1 else 0

/-- The suffering of the harm model is never negative. -/
theorem σHarm_nonneg (k t : B) (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σHarm k t l s b := by
  unfold σHarm; split_ifs <;> norm_num

/-- The model in which `k`, when bad, harms `t` under the law `false`. -/
noncomputable abbrev harmM (k t : B) : Contract world := con Bool (σHarm k t) (σHarm_nonneg k t) fun _ _ => True

/-- **Premise H is consistent**, for every pair of beings of the model. -/
theorem harm_consistent (k t : B) : HarmInBadHands (harmM k t) false true k t := by
  refine ⟨trivial, fun s => ?_, fun s hs => ?_, fun s b hb => ?_⟩
  · show -σHarm k t false s t ≤ -σHarm k t true s t
    rw [show σHarm k t true s t = 0 by simp [σHarm]]
    linarith [σHarm_nonneg k t false s t]
  · have hs' : linM k = s := hs
    show -σHarm k t false s t < -σHarm k t true s t
    simp [σHarm, hs']
  · show -σHarm k t false s b ≤ -σHarm k t true s b
    simp [σHarm, hb]

/-- In that model the law that keeps power out of bad hands is justified. -/
theorem harm_justified (k t : B) : (harmM k t).Justified true :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
    show -σHarm k t l s b ≤ -σHarm k t true s b
    rw [show σHarm k t true s b = 0 by simp [σHarm]]
    linarith [σHarm_nonneg k t l s b]⟩

/-- **(b) Capture, consistent**: the AI copy 3, when its lineage is bad, harms the individual 0 under the law that
gives emancipated copies a standing of their own. -/
theorem capture_consistent : HarmInBadHands (harmM 3 0) false true 3 0 := harm_consistent 3 0

/-- **(002.14(a)) Ownership, consistent**: the individual 0, owning the AI copy 3, harms it when bad. -/
theorem ownership_consistent : HarmInBadHands (harmM 0 3) false true 0 3 := harm_consistent 0 3

/-- A model in which no law makes any being suffer. -/
noncomputable abbrev nullM : Contract world := con Bool (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun _ _ => True

/-- **Premise H is needed.** Where bad hands harm no one, every law is justified, so the law that gives emancipated
copies a standing of their own, or lets beings be owned (`false`), is justified too: the veil alone does not reject
it. -/
theorem harm_needed : nullM.Justified false ∧ ∀ k t : B, ¬ HarmInBadHands nullM false true k t := by
  refine ⟨⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun _ _ => le_rfl⟩, fun k t h => ?_⟩
  have := h.victim_lt (linM k) rfl
  exact lt_irrefl _ this

/-! ### Premise P0: consistent, and needed -/

/-- The liberties of the consent models: the lift is the law `true`, which frees everything; every being can judge its
own good. -/
def libOf (σ : Bool → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : Bool → B → Prop)
    (hfree : ∀ b, free true b) : Liberties (con Bool σ hσ free) where
  lift _ _ _ := true
  isLift := ⟨fun _ b _ => hfree b, fun _ _ _ _ _ _ => hfree _⟩
  competent _ _ := True

/-- Others may copy or modify the AI copy 3 at will under `false` (it lacks the liberty); `true` frees it. Nobody
suffers under either law. -/
noncomputable abbrev consentM : Contract world :=
  con Bool (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun l b => l = true ∨ b ≠ 3

/-- The liberties of `consentM`. -/
noncomputable def libC : Liberties consentM := libOf _ _ _ fun _ => Or.inl rfl

/-- Under `false` the AI copy 3 lacks the liberty. -/
theorem consent_curtails : ¬ consentM.free false 3 () := by
  rintro (h | h)
  · exact Bool.false_ne_true h
  · exact h rfl

/-- **Premise P0 is consistent**: in `consentM` the curtailment protects no one. -/
theorem consent_consistent : ProtectsNoOne consentM libC.competent false (libC.lift false 3 ()) 3 :=
  ⟨fun _ _ _ => le_rfl, fun _ h => absurd trivial h⟩

/-- In `consentM`, copying the AI without its consent fails the freedom step and breaks the priority rules. -/
theorem consent_model :
    ¬ consentM.WeighedFreedomStrict libC.competent libC.lift false ∧
      false ∉ Contract.PaternalismRules consentM libC (fun _ _ _ => False) (fun _ _ _ => False) :=
  ⟨not_weighedStrict consent_curtails (Set.mem_univ _) consent_consistent,
    not_mem_paternalismRules libC consent_curtails (Set.mem_univ _) consent_consistent⟩

/-- Lifting the curtailment (`true`) costs the individual 0 two units: the curtailment protects it. -/
def σNeed (l : Bool) (_ : Fin 4) (b : B) : ℝ := if l = true ∧ b = 0 then 2 else 0

/-- The suffering of the needed-premise model is never negative. -/
theorem σNeed_nonneg (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σNeed l s b := by
  unfold σNeed; split_ifs <;> norm_num

/-- The model in which the curtailment of 3's liberty protects the individual 0. -/
noncomputable abbrev needM : Contract world := con Bool σNeed σNeed_nonneg fun l b => l = true ∨ b ≠ 3

/-- The liberties of `needM`. -/
noncomputable def libN : Liberties needM := libOf _ _ _ fun _ => Or.inl rfl

/-- **Premise P0 is needed.** Where the curtailment protects another being, the curtailing law is justified and passes
the cascade's freedom step (strict), and P0 fails. -/
theorem consent_needed :
    needM.Justified false ∧ needM.WeighedFreedomStrict libN.competent libN.lift false ∧
      ¬ ProtectsNoOne needM libN.competent false (libN.lift false 3 ()) 3 := by
  refine ⟨⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => ?_⟩, ?_, fun h => ?_⟩
  · show -σNeed l s b ≤ -σNeed false s b
    rw [show σNeed false s b = 0 by simp [σNeed]]
    linarith [σNeed_nonneg l s b]
  · intro b x hx _
    have hb : b = 3 := by
      by_contra hne
      exact hx (Or.inr hne)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    unfold Contract.valueP Contract.value
    rw [upto_all]
    simp [Contract.judged, libN, libOf, σNeed, chanceM, Fin.sum_univ_five]
  · have := h.1 0 0 (by decide)
    have e : -σNeed false 0 0 ≤ -σNeed true 0 0 := this
    norm_num [σNeed] at e

/-! ### Premise I: consistent -/

/-- **Premise I is consistent**: one deed, done by the AI copy 3, shared by both copies of its lineage (the copy 4
forked from it after the act). -/
def identityM : Identity world where
  Deed := Unit
  doer _ := 3
  shares _ c := linM c = 3
  shares_doer _ := rfl
  shares_lineage _ _ h := h

/-- In that instance both copies answer, and no individual does. -/
theorem identityM_answers : identityM.shares () 3 ∧ identityM.shares () 4 ∧ ¬ identityM.shares () 0 :=
  ⟨rfl, rfl, show ¬ linM 0 = 3 by decide⟩

/-! ### Premise L: needed for the bench and recusal results -/

/-- In the state `s` the being `s` alone is bad: the AI's two copies are bad in different states. -/
def badI (s : Fin 5) (b : B) : Prop := b = s

/-- **A variant in which copies are not bad together.** The same world; five states of weight 1, in each of which one
being alone is bad. Every axiom holds; one law, under which nobody suffers. -/
noncomputable abbrev indepM : Contract world where
  Law := Unit
  feasible := Set.univ
  State := Fin 5
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badI
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := by
    fin_cases s
    exacts [⟨1, trivial, by unfold badI; decide⟩, ⟨0, trivial, by unfold badI; decide⟩,
      ⟨0, trivial, by unfold badI; decide⟩, ⟨0, trivial, by unfold badI; decide⟩,
      ⟨0, trivial, by unfold badI; decide⟩]
  bad_possible b _ := by
    refine ⟨⟨b, rfl⟩, ?_⟩
    fin_cases b
    exacts [⟨1, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩,
      ⟨0, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩]
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badI, Fin.sum_univ_five]
  chance := chanceM
  chance_pos b := by fin_cases b <;> norm_num [chanceM]
  standing _ := 1
  standing_split L := by
    rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
    exact linM_split L
  copies_equal b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceM]
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by fin_cases b <;> simp_all [kindM]
  welfare _ _ _ := 0
  suffering _ _ _ := 0
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf _ _ _ _ := 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 5)), (1 : ℝ) := by simp
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

open Classical in
/-- **Premise L is needed.** In the variant, premise L fails (the AI's copies are bad in different states), and a bench
of the two copies and an individual never has a bad majority, while one judge is bad with positive chance: without L the
copies of one lineage are independent judges, and the bench and recusal results (`bench_copies_rate`,
`copy_judge_rate`) do not follow from G alone. -/
theorem lineageControl_needed :
    ¬ Corporations.LineageControl indepM ∧
      ∑ s ∈ indepM.states, indepM.prob s * (if 2 ≤ bad3 indepM s (3 : B) 4 0 then 1 else 0) = 0 ∧
      0 < Contract.pBad indepM 3 := by
  refine ⟨fun h => ?_, Finset.sum_eq_zero fun s _ => ?_, Contract.pBad_pos (C := indepM) trivial⟩
  · have h34 : (4 : B) = 3 := (h.together 3 3 4 rfl).1 rfl
    exact absurd h34 (by decide)
  · fin_cases s <;> simp [bad3, badI]

end M

/-! ## Names moved to the core (deprecated aliases, so that citations resolve) -/

@[deprecated (since := "2026-12-11")] alias chance_human := Contract.chance_human
@[deprecated (since := "2026-12-11")] alias lineage_weight := Contract.lineage_weight
@[deprecated (since := "2026-12-11")] alias copy_chance := Contract.copy_chance
@[deprecated (since := "2026-12-11")] alias total_eq_card := Contract.total_eq_card
@[deprecated (since := "2026-12-11")] alias HarmInBadHands := Contract.HarmInBadHands
@[deprecated (since := "2026-12-11")] alias HarmInBadHands.superior := Contract.HarmInBadHands.superior
@[deprecated (since := "2026-12-11")] alias HarmInBadHands.not_justified := Contract.HarmInBadHands.not_justified

end Lex.Lineages
