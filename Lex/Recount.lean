/-
Lex.Recount: the cascade's suffering step does not count copies (an outside review of the
foundations, 13 December 2026).

`Contract.ProtectsExAnte` (step 1 of the cascade below the veil) compares beings one at a time: a law fails it only if
some non-consenting being, worse off ex ante, could be spared by a feasible law giving every being less expected
suffering than that being has. Nothing in it is added across beings, so the number of copies faring alike cannot
change its verdict. `Population.Recount` (premise R) proved this for every verdict of the veil itself (Stage 1:
`Recount.justified_iff`); it said nothing of the suffering step. Here premise R is extended by
`Population.Recount.Uniform`: under corresponding laws, in corresponding states, every copy of corresponding lineages
also suffers alike and consents alike, and every lineage has a copy in both societies. Then:

1. `Recount.protectsExAnte_iff`: a law protects ex ante in one society exactly when the corresponding law does in the
   other, whatever the copy counts. Both sides are shown equivalent to one statement about lineages
   (`Recount.ProtectsL`): `Recount.protectsL_iff₁`, `Recount.protectsL_iff₂`.
2. `Recount.cascadeSuffering_iff`: step 1 of the cascade keeps a law in one society exactly when it keeps the
   corresponding law in the other (with `Recount.justified_iff` for the justified laws it filters).
3. Consistent: `RecountModel.uniform` (the two-copy AI against its single-copy counterpart of `Lex.Population`, where
   nobody suffers and nobody consents).

No statement here mentions `Contract.Prefers`: the results hold whichever order of horizons and choosers the core
uses (the step-1 result through `Recount.justified_iff`, whose proof unfolds `Prefers` and rewrites the values only).
Imports Lex.Population.
-/
import Lex.Population

open Finset

namespace Lex.Population

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}

/-- **Premise R for suffering and consent.** Beside a recount `R`: under corresponding laws, in corresponding states,
every copy of corresponding lineages suffers the same `v` and consents alike (`c`), and every lineage has at least one
copy in each society. -/
structure Recount.Uniform (R : Recount C₁ C₂) where
  v : C₁.Law → C₁.State → W₁.Lineage → ℝ
  suffering₁ : ∀ l s b, C₁.suffering l s b = v l s (W₁.lineage b)
  suffering₂ : ∀ l s b, C₂.suffering (R.law l) s b = v l (R.state.symm s) (R.lin.symm (W₂.lineage b))
  c : C₁.Law → C₁.State → W₁.Lineage → Prop
  consents₁ : ∀ l s b, C₁.consents l s b ↔ c l s (W₁.lineage b)
  consents₂ : ∀ l s b, C₂.consents (R.law l) s b ↔ c l (R.state.symm s) (R.lin.symm (W₂.lineage b))
  inhabited₁ : ∀ L, ∃ b, W₁.lineage b = L
  inhabited₂ : ∀ L, ∃ b, W₂.lineage b = L

namespace Recount

variable (R : Recount C₁ C₂) (U : R.Uniform)

/-- A lineage's expected welfare under a law (every copy's, under premise R). -/
noncomputable def eW (l : C₁.Law) (L : W₁.Lineage) : ℝ := ∑ s ∈ C₁.states, C₁.prob s * R.u l s L

/-- A lineage's expected suffering under a law (every copy's, under `Recount.Uniform`). -/
noncomputable def eS (l : C₁.Law) (L : W₁.Lineage) : ℝ := ∑ s ∈ C₁.states, C₁.prob s * U.v l s L

/-- **The suffering step for lineages.** `ProtectsExAnte` with lineages in place of beings. -/
def ProtectsL (l : C₁.Law) : Prop :=
  ∀ s L, ∀ l' ∈ C₁.feasible, U.v l' s L < U.v l s L →
    U.c l s L ∨ R.eW l' L ≤ R.eW l L ∨ ∃ L', eS R U l L ≤ eS R U l' L'

variable {R}

theorem expWelfare₁ (l : C₁.Law) (b : W₁.Being) : C₁.expWelfare l b = R.eW l (W₁.lineage b) := by
  unfold Contract.expWelfare eW
  exact Finset.sum_congr rfl fun s _ => by rw [R.uniform₁]

theorem expSuffering₁ (l : C₁.Law) (b : W₁.Being) : Contract.expSuffering C₁ l b = eS R U l (W₁.lineage b) := by
  unfold Contract.expSuffering eS
  exact Finset.sum_congr rfl fun s _ => by rw [U.suffering₁]

theorem expWelfare₂ (l : C₁.Law) (b : W₂.Being) :
    C₂.expWelfare (R.law l) b = R.eW l (R.lin.symm (W₂.lineage b)) := by
  unfold Contract.expWelfare eW
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, R.uniform₂, Equiv.symm_apply_apply]

theorem expSuffering₂ (l : C₁.Law) (b : W₂.Being) :
    Contract.expSuffering C₂ (R.law l) b = eS R U l (R.lin.symm (W₂.lineage b)) := by
  unfold Contract.expSuffering eS
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, U.suffering₂, Equiv.symm_apply_apply]

/-- **The first society's suffering step is the lineage statement.** -/
theorem protectsL_iff₁ (l : C₁.Law) : C₁.ProtectsExAnte l ↔ ProtectsL R U l := by
  constructor
  · intro h s L l' hl' hlt
    obtain ⟨b, rfl⟩ := U.inhabited₁ L
    rw [← U.suffering₁, ← U.suffering₁] at hlt
    rcases h s b l' hl' hlt with hc | hw | ⟨b', hb'⟩
    · exact Or.inl ((U.consents₁ l s b).1 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₁, expWelfare₁] at hw))
    · exact Or.inr (Or.inr ⟨W₁.lineage b', by rwa [expSuffering₁ U, expSuffering₁ U] at hb'⟩)
  · intro h s b l' hl' hlt
    rw [U.suffering₁, U.suffering₁] at hlt
    rcases h s (W₁.lineage b) l' hl' hlt with hc | hw | ⟨L', hL'⟩
    · exact Or.inl ((U.consents₁ l s b).2 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₁, expWelfare₁]))
    · obtain ⟨b', rfl⟩ := U.inhabited₁ L'
      exact Or.inr (Or.inr ⟨b', by rwa [expSuffering₁ U, expSuffering₁ U]⟩)

/-- **The second society's suffering step is the same lineage statement**, whatever its copy counts. -/
theorem protectsL_iff₂ (l : C₁.Law) : C₂.ProtectsExAnte (R.law l) ↔ ProtectsL R U l := by
  constructor
  · intro h s L l' hl' hlt
    obtain ⟨b, hb⟩ := U.inhabited₂ (R.lin L)
    have hL : R.lin.symm (W₂.lineage b) = L := by rw [hb, Equiv.symm_apply_apply]
    have hlt' : C₂.suffering (R.law l') (R.state s) b < C₂.suffering (R.law l) (R.state s) b := by
      rw [U.suffering₂, U.suffering₂, Equiv.symm_apply_apply, hL]; exact hlt
    rcases h (R.state s) b (R.law l') ((R.feasible_iff l').2 hl') hlt' with hc | hw | ⟨b', hb'⟩
    · rw [U.consents₂, Equiv.symm_apply_apply, hL] at hc
      exact Or.inl hc
    · rw [expWelfare₂, expWelfare₂, hL] at hw
      exact Or.inr (Or.inl hw)
    · rw [expSuffering₂ U, expSuffering₂ U, hL] at hb'
      exact Or.inr (Or.inr ⟨_, hb'⟩)
  · intro h s b l₂ hl₂ hlt
    obtain ⟨l', rfl⟩ := R.law.surjective l₂
    have hl' : l' ∈ C₁.feasible := (R.feasible_iff l').1 hl₂
    rw [U.suffering₂, U.suffering₂] at hlt
    rcases h (R.state.symm s) (R.lin.symm (W₂.lineage b)) l' hl' hlt with hc | hw | ⟨L', hL'⟩
    · exact Or.inl ((U.consents₂ l s b).2 hc)
    · exact Or.inr (Or.inl (by rwa [expWelfare₂, expWelfare₂]))
    · obtain ⟨b', hb'⟩ := U.inhabited₂ (R.lin L')
      refine Or.inr (Or.inr ⟨b', ?_⟩)
      rw [expSuffering₂ U, expSuffering₂ U, hb', Equiv.symm_apply_apply]
      exact hL'

include U in
/-- **Copying changes nothing in the suffering step** (finding (1a)). Under a recount whose copies also suffer and
consent alike, a law protects ex ante (`Contract.ProtectsExAnte`, step 1 of the cascade) in one society exactly when the
corresponding law does in the other, whatever the number of copies in any lineage: the step compares beings one at a
time and adds nothing across them. -/
theorem protectsExAnte_iff (l : C₁.Law) : C₂.ProtectsExAnte (R.law l) ↔ C₁.ProtectsExAnte l :=
  (protectsL_iff₂ U l).trans (protectsL_iff₁ U l).symm

include U in
/-- **Step 1 of the cascade is invariant to copy counts.** Under a recount whose copies also suffer and consent alike,
step 1 (`Contract.cascadeSuffering`: of the justified laws, those that protect ex ante, or all of them if none does)
keeps a law in one society exactly when it keeps the corresponding law in the other. -/
theorem cascadeSuffering_iff (l : C₁.Law) :
    R.law l ∈ Contract.cascadeSuffering C₂ ↔ l ∈ Contract.cascadeSuffering C₁ := by
  unfold Contract.cascadeSuffering Contract.stepSuffering Contract.filterOr
  simp only [Set.mem_ofPred_eq]
  rw [R.justified_iff, protectsExAnte_iff U]
  constructor
  · rintro ⟨hj, hp | hall⟩
    · exact ⟨hj, Or.inl hp⟩
    · refine ⟨hj, Or.inr fun l' hl' hp => hall (R.law l') ((R.justified_iff l').2 hl') ?_⟩
      exact (protectsExAnte_iff U l').2 hp
  · rintro ⟨hj, hp | hall⟩
    · exact ⟨hj, Or.inl hp⟩
    · refine ⟨hj, Or.inr fun l₂ hl₂ hp => ?_⟩
      obtain ⟨l', rfl⟩ := R.law.surjective l₂
      exact hall l' ((R.justified_iff l').1 hl₂) ((protectsExAnte_iff U l').1 hp)

end Recount

end Lex.Population

/-! ### Consistency: the two-copy AI of `Lex.Population`'s recount model -/

namespace Lex.Population.RecountModel

open Lineages.M

/-- **Premise R for suffering is consistent, with different copy counts.** In `Population.RecountModel.recount` (the
AI with two copies against its single-copy counterpart) the copies suffer alike, nobody consents, and every lineage has
a copy in both societies. -/
noncomputable def uniform : recount.Uniform where
  v l _ L := if l = true ∧ L = 3 then 1 else 0
  suffering₁ _ _ _ := rfl
  suffering₂ _ _ _ := rfl
  c _ _ _ := False
  consents₁ _ _ _ := Iff.rfl
  consents₂ _ _ _ := Iff.rfl
  inhabited₁ L := by
    fin_cases L
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  inhabited₂ L := ⟨L, rfl⟩

/-- **The suffering step at work across the recount**: each law protects ex ante in the society with two copies of the
AI exactly when it does in the society with one. -/
theorem recount_protects (l : Bool) : C₂.ProtectsExAnte l ↔ C₁.ProtectsExAnte l :=
  recount.protectsExAnte_iff uniform l

end Lex.Population.RecountModel
