/-
Lex.Population: copy counts, the veil over variable populations, population principles, procreative and creative
liberty, no creation below the floor, and abortion. The lineage sums of §1 (`copiesOf`,
`lmean`, `sum_chance_lineage`, premise CG `CopiesShareGen`, `value_lineage`, `value_uniform`, …) moved to the core as
`Contract.*` (Lex.Axioms; deprecated aliases here). Articles 002.31 and the population
margin of 004.67 (with Lex.Family). Imports Lex.Lineages (its two-copy model `Lineages.M`), which brings in the core
and Lex.Worlds.

**What is derived** (every chooser unless said otherwise).
1. Copy counts (§1). `chance_tally` extended to every weighted sum (`Contract.sum_chance_lineage`): a lineage weighs its
   standing times the mean over its copies. Under premise CG the veil's value is a sum over lineages
   (`Contract.value_lineage`, `Contract.value_uniform`). Under premise R (two societies differing only in copy counts, copies faring
   alike) every value, preference, superiority and verdict is the same (`Recount.value_eq`, `prefers_iff`,
   `superior_iff`, `justified_iff`). Model: a two-copy AI against its single-copy counterpart (`RecountModel`).
2. Variable populations (§2). Over candidate lineages, with the dilution rule within each lineage (`mean`): the veil over
   candidates, a never-created candidate counted at a level `z`, IS the critical-level principle (`cand_eq`); the
   total principle is the case of `z` at the neutral level. The average principle is the veil conditioned on
   existing; the core's additive veil does not express it (a core change). At a fixed population every principle
   ranks as the core does (`cl_le_iff_fixed`, `avg_le_iff_fixed`, `cand_le_iff_fixed`): the code's results do not
   depend on the choice. Copy counts are invisible to every principle (`copies_invisible`), given copies fare alike
   (`unequal_fork_lowers`).
3. No creation below the floor: every critical-level principle at a level at or above the floor
   (`no_creation_below_floor_cl`, strict for strictly increasing choosers), the average principle where the law
   meets the floor (`no_creation_below_floor_avg`), copies below the floor (`copy_below_lowers`); in the axiom system
   under premise NC (`creation_below_rejected`, `creation_below_floor_rejected`, `value_eq_cl`).
4. The population principles (§2). Every critical-level principle meets the repugnant or the sadistic conclusion
   (`repugnant_or_sadistic`; strictly increasing choosers). The average principle avoids the repugnant conclusion
   (`avg_no_repugnant`) but meets the sadistic one (`avg_sadistic`) and is not separable (`avg_not_separable`); the
   critical-level principle is separable (`cl_adds`). The narrow person-affecting view is silent on non-identity and
   cannot condemn creation below the floor (`pa_silent_disjoint`, `pa_silent_creation`); the veil decides both
   (`veil_decides_nonidentity`).
5. Liberty (§2). A ban on creation that harms no one else, where the created being is at or above the level, is
   never better (`liberty_to_create`); support by the creator allows creation (`support_allows_creation`).
   Copying under per-being shares is paid by others (`per_being_pool_dilutes`). Note: the veil does not exclude a
   duty to create (`mandate_weakly_preferred`); under premise CC a mandate is rejected
   (`mandate_rejected_compelled`, `_strict`). The family splits on liberty: the average principle would ban creating
   beings above the floor but below the average (`family_splits_on_liberty`).
6. Abortion (§5). Before onset of standing a ban is rejected (`ban_before_onset_rejected`). After onset, protection
   wins for every chooser where the loss outweighs the burden (`protect_after_onset`), permission where the burden is
   at least the loss (`permit_when_burden_exceeds`); between, the choosers split (`abortion_split`).

**Premises introduced.** CG (`Contract.CopiesShareGen`, now in the core), R (`Recount`), NC (`NeverCreated`), CC (hypothesis `hcc` of
`mandate_rejected_compelled`). Consistent: `RecountModel.recount`, `CoreModel.nc`, `CoreModel.ncD`. Needed: R
(`unequal_fork_lowers`), the level of NC (`CoreModel.level_needed`), CC (`mandate_weakly_preferred`).

**Choices made.** The population principle is critical-level with the level at
the floor (P1), across lineages; within a lineage the dilution rule (an average over copies) stands. The alternatives
(total; average, a core change) are not adopted.

**Not derivable here.** The level itself (P1 is a choice of the code); "no duty to create" without premise CC; the onset
threshold (a parameter of the code, Lex.Standing). Suggested rank: none above the veil.
-/
import Lex.Lineages

open Finset

namespace Lex.Population

/-! ## 1. Copy counts are invisible to the veil (002.31(a))

The lineage sums of this section (`copiesOf`, `mem_copiesOf`, `copiesOf_nonempty`, `chance_eq_div`, `lmean`,
`lmean_of_const`, `sum_chance_lineage`, premise CG `CopiesShareGen`, `upto_closed`, `value_lineage`, `value_uniform`)
moved to the core: they are `Contract.copiesOf` … `Contract.value_uniform` (Lex.Axioms),
with `C` explicit as before (`Contract.sum_chance_lineage C …`). Deprecated aliases are at the end of this file. -/

/-! ### Two societies that differ only in copy counts -/

section Recount

/-- **Premise R: a recount.** Two contracts, `C₁` and `C₂` (over possibly different worlds), describe the same society
with possibly different numbers of copies in each lineage: their laws, states and lineages correspond one to one, with
the same feasibility, probabilities and standings; each horizon holds corresponding lineages; copies are counted in one
generation (CG) in both; and under corresponding laws, in corresponding states, every copy of corresponding lineages
has the same welfare `u`. Nothing is said about how many copies any lineage has in either. -/
structure Recount {W₁ W₂ : World} (C₁ : Contract W₁) (C₂ : Contract W₂) where
  law : C₁.Law ≃ C₂.Law
  feasible_iff : ∀ l, law l ∈ C₂.feasible ↔ l ∈ C₁.feasible
  state : C₁.State ≃ C₂.State
  prob_eq : ∀ s, C₂.prob (state s) = C₁.prob s
  lin : W₁.Lineage ≃ W₂.Lineage
  standing_eq : ∀ L, C₂.standing (lin L) = C₁.standing L
  horizon : ∀ T L, (∃ b, W₁.gen b ≤ T ∧ W₁.lineage b = L) ↔ ∃ b, W₂.gen b ≤ T ∧ W₂.lineage b = lin L
  gen₁ : Contract.CopiesShareGen W₁
  gen₂ : Contract.CopiesShareGen W₂
  u : C₁.Law → C₁.State → W₁.Lineage → ℝ
  uniform₁ : ∀ l s b, C₁.welfare l s b = u l s (W₁.lineage b)
  uniform₂ : ∀ l s b, C₂.welfare (law l) s b = u l (state.symm s) (lin.symm (W₂.lineage b))

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}

/-- **Copying changes no value** (every chooser). Under a recount, every law is worth the same to every chooser, over
every horizon, in both societies, whatever the copy counts. -/
theorem Recount.value_eq (R : Recount C₁ C₂) (T : ℕ) (φ : ℝ → ℝ) (l : C₁.Law) :
    C₂.value T φ (R.law l) = C₁.value T φ l := by
  classical
  rw [Contract.value_uniform C₂ R.gen₂ T φ (R.law l) (fun s L => R.u l (R.state.symm s) (R.lin.symm L)) (R.uniform₂ l),
    Contract.value_uniform C₁ R.gen₁ T φ l (R.u l) (R.uniform₁ l)]
  have himg : (W₂.upto T).image W₂.lineage = ((W₁.upto T).image W₁.lineage).map R.lin.toEmbedding := by
    ext L₂
    rw [Finset.mem_map_equiv, Finset.mem_image, Finset.mem_image]
    have h := R.horizon T (R.lin.symm L₂)
    rw [Equiv.apply_symm_apply] at h
    simp only [World.mem_upto]
    exact h.symm
  rw [himg]
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [R.standing_eq]

/-- **Copying changes no preference** (every chooser). -/
theorem Recount.prefers_iff (R : Recount C₁ C₂) (l l' : C₁.Law) :
    C₂.Prefers (R.law l) (R.law l') ↔ C₁.Prefers l l' := by
  unfold Contract.Prefers
  simp only [R.value_eq]

/-- **Copying changes no superiority** (every chooser). -/
theorem Recount.superior_iff (R : Recount C₁ C₂) (l l' : C₁.Law) :
    C₂.Superior (R.law l) (R.law l') ↔ C₁.Superior l l' := by
  unfold Contract.Superior Contract.Prefers
  simp only [R.value_eq]

/-- **Every verdict of the veil is invariant to copy counts** (002.31(a)). Under a recount, a law is justified in one
society exactly when the corresponding law is justified in the other: making or deleting copies, all else equal,
changes no verdict of the contract. -/
theorem Recount.justified_iff (R : Recount C₁ C₂) (l : C₁.Law) :
    C₂.Justified (R.law l) ↔ C₁.Justified l := by
  unfold Contract.Justified
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(R.feasible_iff l).1 h1, fun l' hl' hs =>
      h2 (R.law l') ((R.feasible_iff l').2 hl') ((R.superior_iff l' l).2 hs)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(R.feasible_iff l).2 h1, fun l'' hl'' hs => ?_⟩
    rw [← R.law.apply_symm_apply l''] at hl'' hs
    exact h2 _ ((R.feasible_iff _).1 hl'') ((R.superior_iff _ l).1 hs)

end Recount

/-! ### A recount between two models: a two-copy AI and its single-copy counterpart -/

namespace RecountModel

open Lineages.M

/-- Under the law `true` the AI's lineage (lineage 3) suffers one unit in every state; under `false` no one suffers.
Over `Lineages.M.world`, where the AI has two copies (beings 3 and 4). -/
def σ₁ (l : Bool) (_ : Fin 4) (b : B) : ℝ := if l = true ∧ linM b = 3 then 1 else 0

/-- The suffering `σ₁` is never negative. -/
theorem σ₁_nonneg (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σ₁ l s b := by
  unfold σ₁; split_ifs <;> norm_num

/-- The society with the two-copy AI (`Lineages.M.con`). -/
noncomputable abbrev C₁ : Contract world := con Bool σ₁ σ₁_nonneg fun _ _ => True

/-- The same suffering over four single beings (`Worlds.humans 4`), being 3 standing for the AI's lineage. -/
def σ₂ (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l = true ∧ b = 3 then 1 else 0

/-- The suffering `σ₂` is never negative. -/
theorem σ₂_nonneg (l : Bool) (s : Fin 4) (b : Fin 4) : 0 ≤ σ₂ l s b := by
  unfold σ₂; split_ifs <;> norm_num

/-- The society with one copy per lineage (`Worlds.buildOneBad` over four beings, one bad actor per state). -/
noncomputable abbrev C₂ : Contract (Worlds.humans 4) :=
  Worlds.buildOneBad (n := 4) (by norm_num) Bool Unit σ₂ σ₂_nonneg (fun _ _ _ => ()) (fun l s b _ => -σ₂ l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

/-- **Premise R is consistent, with different copy counts.** The two societies form a recount. -/
noncomputable def recount : Recount C₁ C₂ where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon T L := by
    constructor
    · intro _
      exact ⟨L, Nat.zero_le T, rfl⟩
    · intro _
      fin_cases L
      exacts [⟨0, Nat.zero_le T, rfl⟩, ⟨1, Nat.zero_le T, rfl⟩, ⟨2, Nat.zero_le T, rfl⟩, ⟨3, Nat.zero_le T, rfl⟩]
  gen₁ _ _ _ := rfl
  gen₂ _ _ _ := rfl
  u l _ L := -(if l = true ∧ L = 3 then 1 else 0)
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

/-- The two societies of the recount differ in copy counts: the AI has two copies in the first and one in the
second. -/
theorem recount_copies : copies (W := world) (3 : B) = 2 ∧ copies (W := Worlds.humans 4) (3 : Fin 4) = 1 :=
  ⟨copies_ai, Contract.copies_human rfl⟩

/-- **The recount at work.** The law `false` (no suffering) is justified in both societies, and the law `true` in
neither: copying the AI changes no verdict. -/
theorem recount_verdicts : (C₁.Justified false ↔ C₂.Justified false) ∧ (C₁.Justified true ↔ C₂.Justified true) :=
  ⟨(recount.justified_iff false).symm, (recount.justified_iff true).symm⟩

end RecountModel

/-! ## 2. The veil over variable populations (002.31(b))

The core's veil is over a fixed set of positions. Here the positions are CANDIDATE lineages `ι` (a finite type), each
with a standing `σ i`. A law brings about a prospect: which lineages exist (`ex`), how many copies each has (`k`), and
each copy's welfare (`u`). Within a lineage the dilution rule applies (each copy weighs `1/k` of its lineage), so a
lineage counts the mean of `φ` over its copies (`mean`), as in the core (`Contract.value_lineage`). What a candidate that is
never created counts is the open question: the principles below differ exactly there. One state; the core's states
enter the additive principles linearly. -/

section Pop

variable {ι : Type*}

/-- **A prospect**: the lineages that exist (`ex`), the number of copies of each (`k`), and the welfare of each copy
(`u i j` for the copy `j < k i` of lineage `i`). -/
structure Prospect (ι : Type*) where
  ex : Finset ι
  k : ι → ℕ
  u : ι → ℕ → ℝ

variable (σ : ι → ℝ) (φ : ℝ → ℝ)

/-- What lineage `i` counts for the chooser `φ`: the mean of `φ` over its copies (the dilution rule). -/
noncomputable def mean (P : Prospect ι) (i : ι) : ℝ := (∑ j ∈ range (P.k i), φ (P.u i j)) / P.k i

/-- The standing of the lineages that exist. -/
noncomputable def exMass (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i

/-- **The fixed-population value**: the core's veil over the lineages that exist (`Contract.value_lineage`). -/
noncomputable def total (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i * mean φ P i

/-- **The critical-level value** at level `z`: each existing lineage counts its value above `φ z`. With `z` the
neutral level (a life neither worth living nor not) this is the total principle. -/
noncomputable def cl (z : ℝ) (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i * (mean φ P i - φ z)

/-- **The veil over candidates**: every candidate lineage is a position; one never created counts as welfare `z`. -/
noncomputable def cand [Fintype ι] [DecidableEq ι] (z : ℝ) (P : Prospect ι) : ℝ := ∑ i, σ i * (if i ∈ P.ex then mean φ P i else φ z)

/-- **The average value**: the veil over the lineages that exist only (conditioned on existing). -/
noncomputable def avg (P : Prospect ι) : ℝ := total σ φ P / exMass σ P

/-- **The veil over candidates is the critical-level principle** (every chooser). Valuing a never-created candidate
at `z` gives the critical-level value at `z` plus a constant that no law changes. So the core's additive veil,
extended to candidates, supports exactly the critical-level family, the total principle being the case where `z` is
the neutral level. -/
theorem cand_eq [Fintype ι] [DecidableEq ι] (z : ℝ) (P : Prospect ι) : cand σ φ z P = cl σ φ z P + (∑ i, σ i) * φ z := by
  have e : ∀ i, σ i * (if i ∈ P.ex then mean φ P i else φ z) =
      σ i * φ z + (if i ∈ P.ex then σ i * (mean φ P i - φ z) else 0) := by
    intro i; split_ifs <;> ring
  rw [cand, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem,
    Finset.univ_inter, cl]
  ring

/-- The critical-level value is the fixed-population value less the existing standing times `φ z`. -/
theorem cl_eq_total (z : ℝ) (P : Prospect ι) : cl σ φ z P = total σ φ P - exMass σ P * φ z := by
  rw [cl, total, exMass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Fixed population: the critical-level principles rank as the core does** (every chooser, every level). Where two
laws bring about the same lineages, every critical-level principle compares them exactly as the fixed-population veil
does. -/
theorem cl_le_iff_fixed {P Q : Prospect ι} (h : P.ex = Q.ex) (z : ℝ) :
    cl σ φ z P ≤ cl σ φ z Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [cl_eq_total, cl_eq_total, exMass, exMass, h]
  constructor <;> intro <;> linarith

/-- **Fixed population: the average principle ranks as the core does** (every chooser). -/
theorem avg_le_iff_fixed {P Q : Prospect ι} (h : P.ex = Q.ex) (hm : 0 < exMass σ P) :
    avg σ φ P ≤ avg σ φ Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [avg, avg, show exMass σ Q = exMass σ P by rw [exMass, exMass, h]]
  exact div_le_div_iff_of_pos_right hm

/-- **Fixed population: the veil over candidates ranks as the core does** (every chooser, every level). -/
theorem cand_le_iff_fixed [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (h : P.ex = Q.ex) (z : ℝ) :
    cand σ φ z P ≤ cand σ φ z Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [cand_eq, cand_eq, ← cl_le_iff_fixed σ φ h z]
  constructor <;> intro <;> linarith

/-- **A lineage whose copies all fare alike counts their common value**, whatever its number of copies. -/
theorem mean_const {P : Prospect ι} {i : ι} {a : ℝ} (hk : 0 < P.k i) (h : ∀ j < P.k i, P.u i j = a) :
    mean φ P i = φ a := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)], Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Two prospects with the same lineages and the same lineage means are valued alike by every principle here. -/
theorem same_means [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (hex : P.ex = Q.ex) (hm : ∀ i ∈ P.ex, mean φ P i = mean φ Q i) :
    total σ φ P = total σ φ Q ∧ (∀ z, cl σ φ z P = cl σ φ z Q) ∧ (∀ z, cand σ φ z P = cand σ φ z Q) ∧
      avg σ φ P = avg σ φ Q := by
  have ht : total σ φ P = total σ φ Q := by
    rw [total, total, ← hex]; exact Finset.sum_congr rfl fun i hi => by rw [hm i hi]
  have hc : ∀ z, cl σ φ z P = cl σ φ z Q := fun z => by
    rw [cl_eq_total, cl_eq_total, ht, exMass, exMass, hex]
  refine ⟨ht, hc, fun z => by rw [cand_eq, cand_eq, hc z], ?_⟩
  rw [avg, avg, ht, exMass, exMass, hex]

/-- **Copy counts are invisible to every population principle here** (every chooser; 002.31(a) in the variable
veil). Two prospects with the same lineages, each lineage's copies faring alike at the same welfare in both, are
valued alike by the fixed-population, critical-level, candidate and average principles, whatever the copy counts. -/
theorem copies_invisible [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (hex : P.ex = Q.ex) (a : ι → ℝ)
    (hP : ∀ i ∈ P.ex, 0 < P.k i ∧ ∀ j < P.k i, P.u i j = a i)
    (hQ : ∀ i ∈ P.ex, 0 < Q.k i ∧ ∀ j < Q.k i, Q.u i j = a i) :
    total σ φ P = total σ φ Q ∧ (∀ z, cl σ φ z P = cl σ φ z Q) ∧ (∀ z, cand σ φ z P = cand σ φ z Q) ∧
      avg σ φ P = avg σ φ Q :=
  same_means σ φ hex fun i hi => by
    rw [mean_const φ (hP i hi).1 (hP i hi).2, mean_const φ (hQ i hi).1 (hQ i hi).2]

/-- **Why copies must fare alike for invariance (premise R needed).** A fork whose new copy fares worse (`b < a`)
lowers the lineage's mean for every strictly increasing chooser: copy counts matter through the copies' welfare. -/
theorem unequal_fork_lowers (hφ : StrictMono φ) {a b : ℝ} (hab : b < a) : (φ a + φ b) / 2 < φ a := by
  have := hφ hab; linarith

/-! ### Creation of a lineage -/

/-- `Q` adds the lineage `j` to `P`, leaving the mean of every lineage of `P` unchanged. -/
structure Adds [DecidableEq ι] (P Q : Prospect ι) (j : ι) : Prop where
  fresh : j ∉ P.ex
  ex_eq : Q.ex = insert j P.ex
  same : ∀ i ∈ P.ex, mean φ Q i = mean φ P i

variable {σ φ}

/-- **The critical-level principle is separable.** Adding a lineage changes the critical-level value by its own
standing times its value above `φ z`, whatever the others' welfare. -/
theorem cl_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + σ j * (mean φ Q j - φ z) := by
  rw [cl, h.ex_eq, Finset.sum_insert h.fresh, cl, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h.same i hi]

/-- Adding a lineage adds its standing times its mean to the fixed-population value. -/
theorem total_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) :
    total σ φ Q = total σ φ P + σ j * mean φ Q j := by
  rw [total, h.ex_eq, Finset.sum_insert h.fresh, total, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h.same i hi]

/-- Adding a lineage adds its standing to the existing standing. -/
theorem exMass_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) : exMass σ Q = exMass σ P + σ j := by
  rw [exMass, h.ex_eq, Finset.sum_insert h.fresh, exMass, add_comm]

/-- If every copy of a lineage is at or below `t`, its mean is at most `φ t` (every increasing chooser). -/
theorem mean_le (hφ : Monotone φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, P.u i j ≤ t) : mean φ P i ≤ φ t := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, div_le_iff₀ hk']
  calc ∑ j ∈ range (P.k i), φ (P.u i j) ≤ ∑ _j ∈ range (P.k i), φ t :=
        Finset.sum_le_sum fun j hj => hφ (h j (Finset.mem_range.1 hj))
    _ = φ t * P.k i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- If every copy of a lineage is below `t`, its mean is below `φ t` (every strictly increasing chooser). -/
theorem mean_lt (hφ : StrictMono φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, P.u i j < t) : mean φ P i < φ t := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, div_lt_iff₀ hk']
  calc ∑ j ∈ range (P.k i), φ (P.u i j) < ∑ _j ∈ range (P.k i), φ t :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hk.ne')
          fun j hj => hφ (h j (Finset.mem_range.1 hj))
    _ = φ t * P.k i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- If every copy of a lineage is at or above `t`, its mean is at least `φ t`. -/
theorem le_mean (hφ : Monotone φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, t ≤ P.u i j) : φ t ≤ mean φ P i := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, le_div_iff₀ hk']
  calc φ t * P.k i = ∑ _j ∈ range (P.k i), φ t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ range (P.k i), φ (P.u i j) := Finset.sum_le_sum fun j hj => hφ (h j (Finset.mem_range.1 hj))

/-- **No creation below the floor: every critical-level principle at or above the floor** (every chooser, weakly).
Creating a lineage whose every copy is at or below the floor `t`, all else unchanged, never raises the
critical-level value at any level `z ≥ t`. -/
theorem no_creation_below_floor_cl [DecidableEq ι] (hφ : Monotone φ) {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j)
    (hσ : 0 ≤ σ j) (hk : 0 < Q.k j) {t z : ℝ} (hb : ∀ m < Q.k j, Q.u j m ≤ t) (hz : t ≤ z) :
    cl σ φ z Q ≤ cl σ φ z P := by
  rw [cl_adds h]
  have : mean φ Q j - φ z ≤ 0 := by linarith [mean_le hφ hk hb, hφ hz]
  nlinarith

/-- **No creation below the floor, strictly** (every strictly increasing chooser). If every copy of the created
lineage is below the floor, the critical-level value falls at every level `z ≥ t`. -/
theorem no_creation_below_floor_cl_strict [DecidableEq ι] (hφ : StrictMono φ) {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j)
    (hσ : 0 < σ j) (hk : 0 < Q.k j) {t z : ℝ} (hb : ∀ m < Q.k j, Q.u j m < t) (hz : t ≤ z) :
    cl σ φ z Q < cl σ φ z P := by
  rw [cl_adds h]
  have : mean φ Q j - φ z < 0 := by linarith [mean_lt hφ hk hb, hφ.monotone hz]
  nlinarith

/-- Adding a lineage whose mean is at most the average never raises the average (every chooser). -/
theorem avg_adds_le [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (hσ : 0 < σ j) (hW : 0 < exMass σ P)
    (hlow : mean φ Q j ≤ avg σ φ P) : avg σ φ Q ≤ avg σ φ P := by
  have hm : mean φ Q j * exMass σ P ≤ total σ φ P := by rw [avg, le_div_iff₀ hW] at hlow; exact hlow
  rw [avg, avg, total_adds h, exMass_adds h, div_le_div_iff₀ (by linarith) hW]
  nlinarith [mul_le_mul_of_nonneg_left hm hσ.le]

/-- Adding a lineage whose mean is below the average lowers the average (every chooser). -/
theorem avg_adds_lt [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (hσ : 0 < σ j) (hW : 0 < exMass σ P)
    (hlow : mean φ Q j < avg σ φ P) : avg σ φ Q < avg σ φ P := by
  have hm : mean φ Q j * exMass σ P < total σ φ P := by rw [avg, lt_div_iff₀ hW] at hlow; exact hlow
  rw [avg, avg, total_adds h, exMass_adds h, div_lt_div_iff₀ (by linarith) hW]
  nlinarith [mul_lt_mul_of_pos_left hm hσ]

/-- If every existing lineage is at or above `c`, so is the average. -/
theorem le_avg {P : Prospect ι} (hσ : ∀ i, 0 < σ i) (hW : 0 < exMass σ P) {c : ℝ}
    (hf : ∀ i ∈ P.ex, c ≤ mean φ P i) : c ≤ avg σ φ P := by
  rw [avg, le_div_iff₀ hW, exMass, Finset.mul_sum, total]
  exact Finset.sum_le_sum fun i hi => by nlinarith [hf i hi, hσ i]

/-- **No creation below the floor: the average principle** (every chooser, weakly). Where every existing lineage is
at or above the floor (a law meeting the floor), creating a lineage whose copies are all at or below the floor never
raises the average. -/
theorem no_creation_below_floor_avg [DecidableEq ι] (hφ : Monotone φ) (hσ : ∀ i, 0 < σ i) {P Q : Prospect ι} {j : ι}
    (h : Adds φ P Q j) (hW : 0 < exMass σ P) {t : ℝ} (hfl : ∀ i ∈ P.ex, φ t ≤ mean φ P i) (hk : 0 < Q.k j)
    (hb : ∀ m < Q.k j, Q.u j m ≤ t) : avg σ φ Q ≤ avg σ φ P :=
  avg_adds_le h (hσ j) hW ((mean_le hφ hk hb).trans (le_avg hσ hW hfl))

/-- **No creation below the floor: the average principle, strictly** (every strictly increasing chooser). -/
theorem no_creation_below_floor_avg_strict [DecidableEq ι] (hφ : StrictMono φ) (hσ : ∀ i, 0 < σ i) {P Q : Prospect ι} {j : ι}
    (h : Adds φ P Q j) (hW : 0 < exMass σ P) {t : ℝ} (hfl : ∀ i ∈ P.ex, φ t ≤ mean φ P i) (hk : 0 < Q.k j)
    (hb : ∀ m < Q.k j, Q.u j m < t) : avg σ φ Q < avg σ φ P :=
  avg_adds_lt h (hσ j) hW ((mean_lt hφ hk hb).trans_le (le_avg hσ hW hfl))

/-- **A copy created below the floor lowers its lineage's mean** (every chooser). If a lineage gains one copy and
the new copy's `φ` is at most the lineage's old mean (in particular: old copies at or above the floor, the new one
below it), the lineage counts no more than before, for every principle here. -/
theorem copy_below_lowers {P Q : Prospect ι} {i : ι} (hk : 0 < P.k i) (hkQ : Q.k i = P.k i + 1)
    (hu : ∀ j < P.k i, Q.u i j = P.u i j) (hw : φ (Q.u i (P.k i)) ≤ mean φ P i) : mean φ Q i ≤ mean φ P i := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  have hS : ∑ j ∈ range (P.k i), φ (Q.u i j) = ∑ j ∈ range (P.k i), φ (P.u i j) :=
    Finset.sum_congr rfl fun j hj => by rw [hu j (Finset.mem_range.1 hj)]
  have hw' : φ (Q.u i (P.k i)) * P.k i ≤ ∑ j ∈ range (P.k i), φ (P.u i j) := by
    rw [mean, le_div_iff₀ hk'] at hw; exact hw
  rw [mean, mean, hkQ, Finset.sum_range_succ, hS, Nat.cast_succ, div_le_div_iff₀ (by linarith) hk']
  nlinarith

/-! ### The repugnant and the sadistic conclusions -/

/-- **Adding a homogeneous group.** If `Q` adds to `P` the lineages `N` (disjoint from `P`'s), each of standing `ω`
with mean `φ e`, the critical-level value rises by `|N| ω (φ e - φ z)`, whatever the others' welfare. -/
theorem cl_union_homog [DecidableEq ι] {P Q : Prospect ι} {N : Finset ι} (hd : Disjoint P.ex N) (hex : Q.ex = P.ex ∪ N)
    (hs : ∀ i ∈ P.ex, mean φ Q i = mean φ P i) {ω e : ℝ} (hσN : ∀ i ∈ N, σ i = ω)
    (hmN : ∀ i ∈ N, mean φ Q i = φ e) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + N.card * (ω * (φ e - φ z)) := by
  have hN : ∑ i ∈ N, σ i * (mean φ Q i - φ z) = ∑ _i ∈ N, ω * (φ e - φ z) :=
    Finset.sum_congr rfl fun i hi => by rw [hσN i hi, hmN i hi]
  have hP : ∑ i ∈ P.ex, σ i * (mean φ Q i - φ z) = ∑ i ∈ P.ex, σ i * (mean φ P i - φ z) :=
    Finset.sum_congr rfl fun i hi => by rw [hs i hi]
  rw [cl, hex, Finset.sum_union hd, cl, hN, hP, Finset.sum_const, nsmul_eq_mul]

/-- **The repugnant conclusion** for every critical-level principle whose level lies below the lives added
(every chooser with `φ z < φ e`): for every value `V`, however good the population it measures, enough lineages at
welfare `e` add more than `V`. -/
theorem repugnant {ω e z : ℝ} (hω : 0 < ω) (he : φ z < φ e) (V : ℝ) :
    ∃ m : ℕ, V < m * (ω * (φ e - φ z)) := by
  have hp : 0 < ω * (φ e - φ z) := mul_pos hω (sub_pos.2 he)
  obtain ⟨m, hm⟩ := exists_nat_gt (V / (ω * (φ e - φ z)))
  exact ⟨m, by rwa [div_lt_iff₀ hp] at hm⟩

/-- **No repugnant conclusion for lives at or below the level**: any number of lineages at `e` with `φ e ≤ φ z`
adds nothing. -/
theorem no_repugnant {ω e z : ℝ} (hω : 0 ≤ ω) (he : φ e ≤ φ z) (m : ℕ) : (m : ℝ) * (ω * (φ e - φ z)) ≤ 0 :=
  mul_nonpos_iff.2 (Or.inl ⟨Nat.cast_nonneg m, mul_nonpos_iff.2 (Or.inl ⟨hω, by linarith⟩)⟩)

/-- **The sadistic conclusion** for every critical-level principle whose level lies above lives worth living: if
`φ e < φ z`, then for every welfare `d`, however miserable, enough lineages at `e` are worse than one at `d`. -/
theorem sadistic {ω e z : ℝ} (hω : 0 < ω) (he : φ e < φ z) (d : ℝ) :
    ∃ m : ℕ, (m : ℝ) * (ω * (φ e - φ z)) < ω * (φ d - φ z) := by
  have hn : ω * (φ e - φ z) < 0 := mul_neg_of_pos_of_neg hω (sub_neg.2 he)
  obtain ⟨m, hm⟩ := exists_nat_gt ((ω * (φ d - φ z)) / (ω * (φ e - φ z)))
  exact ⟨m, by rwa [div_lt_iff_of_neg hn] at hm⟩

/-- **Every critical-level principle meets the repugnant or the sadistic conclusion** (every strictly increasing
chooser; Arrhenius's dilemma within the family). With `n₀` the neutral level (lives above it are worth living): if
the level `z` is at or below `n₀`, every life worth living, in enough numbers, outweighs any population; if it is
above `n₀`, some lives worth living, in enough numbers, are worse than one life at any welfare, however miserable. -/
theorem repugnant_or_sadistic (hφ : StrictMono φ) {ω : ℝ} (hω : 0 < ω) (n₀ z : ℝ) :
    (∀ e, n₀ < e → ∀ V, ∃ m : ℕ, V < m * (ω * (φ e - φ z))) ∨
      (∃ e, n₀ < e ∧ ∀ d, ∃ m : ℕ, (m : ℝ) * (ω * (φ e - φ z)) < ω * (φ d - φ z)) := by
  rcases le_or_gt z n₀ with h | h
  · exact Or.inl fun e he V => repugnant hω (hφ (h.trans_lt he)) V
  · exact Or.inr ⟨(n₀ + z) / 2, by linarith, fun d => sadistic hω (hφ (by linarith)) d⟩

/-- **The average principle never reaches the repugnant conclusion** (every chooser). Adding any standing `M' > 0`
of lives at `e` with `φ e < φ a` to a standing `M > 0` of lives at `a` leaves the average below `φ a`. -/
theorem avg_no_repugnant {M M' a e : ℝ} (hM : 0 < M) (hM' : 0 < M') (he : φ e < φ a) :
    (M * φ a + M' * φ e) / (M + M') < φ a := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The average principle meets the sadistic conclusion** (`φ = id`; standing 1 per lineage). With one lineage at
10: adding one lineage in misery (at -1) gives the average 9/2; adding four lives worth living (at 1) gives 14/5.
The average principle prefers the miserable life. -/
theorem avg_sadistic : ((10 : ℝ) + 4 * 1) / (1 + 4) < (10 + (-1)) / (1 + 1) := by norm_num

/-- **The average principle is not separable** (`φ = id`). Creating the same lineage at 4, all else unchanged, lowers
the average where the one existing lineage is at 10 (from 10 to 7) and raises it where that lineage is at 2 (from 2
to 3): whether to create a being depends on the welfare of beings it never affects (in another polity, a colony, a
past generation). The critical-level principle is separable (`cl_adds`). -/
theorem avg_not_separable : ((10 : ℝ) + 4) / 2 < 10 ∧ (2 : ℝ) < (2 + 4) / 2 := by norm_num

/-! ### Person-affecting comparison -/

/-- **The narrow person-affecting comparison**: `Q` is better than `P` when no lineage existing under both fares
worse under `Q` and some fares better. Lineages existing under one only do not count. -/
def PABetter [DecidableEq ι] (φ : ℝ → ℝ) (Q P : Prospect ι) : Prop :=
  (∀ i ∈ P.ex ∩ Q.ex, mean φ P i ≤ mean φ Q i) ∧ ∃ i ∈ P.ex ∩ Q.ex, mean φ P i < mean φ Q i

/-- **The person-affecting view is silent on non-identity.** Where two laws bring about disjoint populations (a
miserable child or a different, flourishing one), neither is better. -/
theorem pa_silent_disjoint [DecidableEq ι] {P Q : Prospect ι} (h : Disjoint P.ex Q.ex) : ¬ PABetter φ Q P ∧ ¬ PABetter φ P Q := by
  rw [Finset.disjoint_iff_inter_eq_empty] at h
  refine ⟨fun ⟨_, i, hi, _⟩ => by simp [h] at hi, fun ⟨_, i, hi, _⟩ => ?_⟩
  rw [Finset.inter_comm, h] at hi
  simp at hi

/-- **The person-affecting view cannot condemn creating a being below the floor.** If `Q` adds a lineage to `P`
leaving every other as it was, not creating it (`P`) is not person-affecting better than creating it (`Q`), however
miserable the created being; yet every critical-level principle at or above the floor strictly prefers `P`
(`no_creation_below_floor_cl_strict`). So the narrow person-affecting view cannot support the floor of P5, and the
veil does not reduce to it. -/
theorem pa_silent_creation [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) : ¬ PABetter φ P Q := by
  rintro ⟨_, i, hi, hlt⟩
  have hiP : i ∈ P.ex := by
    rw [Finset.mem_inter] at hi
    rcases Finset.mem_insert.1 (h.ex_eq ▸ hi.1) with rfl | hP
    · exact absurd hi.2 h.fresh
    · exact hP
  rw [h.same i hiP] at hlt
  exact lt_irrefl _ hlt

/-- **The veil decides non-identity** (every strictly increasing chooser; every level, every average). Of two laws
bringing about one lineage each, of equal standing, with disjoint populations, the one whose lineage fares better is
strictly better under every critical-level principle and under the average principle; the person-affecting view is
silent (`pa_silent_disjoint`). -/
theorem veil_decides_nonidentity {P Q : Prospect ι} {i j : ι} (hP : P.ex = {i}) (hQ : Q.ex = {j}) (hσ : σ i = σ j)
    (hpos : 0 < σ j) (hlt : mean φ P i < mean φ Q j) (z : ℝ) :
    cl σ φ z P < cl σ φ z Q ∧ avg σ φ P < avg σ φ Q := by
  have h1 : cl σ φ z P = σ j * (mean φ P i - φ z) := by rw [cl, hP, Finset.sum_singleton, hσ]
  have h2 : cl σ φ z Q = σ j * (mean φ Q j - φ z) := by rw [cl, hQ, Finset.sum_singleton]
  have h3 : avg σ φ P = mean φ P i := by
    rw [avg, total, exMass, hP, Finset.sum_singleton, Finset.sum_singleton, hσ]; field_simp
  have h4 : avg σ φ Q = mean φ Q j := by
    rw [avg, total, exMass, hQ, Finset.sum_singleton, Finset.sum_singleton]; field_simp
  refine ⟨?_, by rw [h3, h4]; exact hlt⟩
  rw [h1, h2]
  nlinarith

/-! ### Procreative and creative liberty; a duty to create -/

/-- **The change from creating one lineage while one existing lineage (the creator) changes.** -/
theorem cl_create_change [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex)
    (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + σ x * (mean φ Q x - mean φ P x) + σ j * (mean φ Q j - φ z) := by
  have hQ : ∑ i ∈ P.ex, σ i * (mean φ Q i - φ z) =
      σ x * (mean φ Q x - φ z) + ∑ i ∈ P.ex.erase x, σ i * (mean φ P i - φ z) := by
    rw [← Finset.add_sum_erase _ _ hx]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hs i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
  have hP : cl σ φ z P = σ x * (mean φ P x - φ z) + ∑ i ∈ P.ex.erase x, σ i * (mean φ P i - φ z) := by
    rw [cl, ← Finset.add_sum_erase _ _ hx]
  rw [cl, hex, Finset.sum_insert hj, hQ, hP]
  ring

/-- **Procreative and creative liberty** (every chooser, every critical level up to the created being's). A ban on
creating a lineage (`P`) is never better than leaving the creation free (`Q`) when the creator is no worse off for
creating (it chose to), no one else is affected, and the created lineage is at or above the level (`φ z ≤` its mean;
with the level at the floor: a created being at or above the floor, its support included). -/
theorem liberty_to_create [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) (hgain : mean φ P x ≤ mean φ Q x) {z : ℝ} (hab : φ z ≤ mean φ Q j) :
    cl σ φ z P ≤ cl σ φ z Q := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_nonneg hσx (sub_nonneg.2 hgain), mul_nonneg hσj (sub_nonneg.2 hab)]

/-- **Duties of support allow creation** (every chooser). A created being whose own welfare `w` would fall
below the level `z` is lifted to it by its creator's support `s` (`z ≤ w + s`); the creator, who chose to create,
gains `g ≥ s` from creating before paying. Then the ban is never better: creation is free on the condition of
support (with `Family.decider_duty`: the duty falls on the decider). Single-copy lineages. -/
theorem support_allows_creation [DecidableEq ι] (hφ : Monotone φ) {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) {a g s w z : ℝ} (hPx : mean φ P x = φ a) (hQx : mean φ Q x = φ (a + g - s))
    (hQj : mean φ Q j = φ (w + s)) (hgs : s ≤ g) (hz : z ≤ w + s) : cl σ φ z P ≤ cl σ φ z Q :=
  liberty_to_create hx hj hex hs hσx hσj (by rw [hPx, hQx]; exact hφ (by linarith)) (by rw [hQj]; exact hφ hz)

/-- **The veil does not exclude a duty to create** (every chooser, weakly). Under a critical-level
principle, compare liberty (`P`: the creator at `a`, no new lineage) with a mandate (`Q`: the creator bears a cost
`c ≥ 0`, a lineage is created at `u`). If the creator stays at or above the level after the cost (`z ≤ a - c`), the
created lineage gains over the level at least the cost (`z + c ≤ u`), and its standing is no less than the
creator's, every chooser weakly prefers the mandate. The intuitive absolute "no duty to procreate" is not derived
from the veil; see `mandate_rejected_compelled` for the premise under which it is. -/
theorem mandate_weakly_preferred [DecidableEq ι] {φ : ℝ → ℝ} (hφ : Chooser φ) {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex)
    (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    {a c u z : ℝ} (hPx : mean φ P x = φ a) (hQx : mean φ Q x = φ (a - c)) (hQj : mean φ Q j = φ u)
    (hc : 0 ≤ c) (hza : z ≤ a - c) (hcu : z + c ≤ u) (hσx : 0 ≤ σ x) (hσxj : σ x ≤ σ j) :
    cl σ φ z P ≤ cl σ φ z Q := by
  rw [cl_create_change hx hj hex hs z, hPx, hQx, hQj]
  have h1 : φ a - φ (a - c) ≤ φ (z + c) - φ z :=
    Contract.chooser_incr hφ hza (by linarith) (by ring)
  have h2 : φ (z + c) ≤ φ u := hφ.1 hcu
  have h3 : 0 ≤ φ a - φ (a - c) := sub_nonneg.2 (hφ.1 (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans (sub_le_sub_right h2 _)) hσx,
    mul_le_mul_of_nonneg_right hσxj (h3.trans (h1.trans (sub_le_sub_right h2 _)))]

/-- **Premise CC: compelled creation does not lift the created being above the level**, and a mandate is rejected
(every chooser, weakly). If under the mandate the created lineage is at or below the level (`mean ≤ φ z`: a being
created by an unwilling creator, unwanted and under-supported) and the creator loses (`mean` lower), liberty is
weakly better for every chooser. -/
theorem mandate_rejected_compelled [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) (hloss : mean φ Q x ≤ mean φ P x) {z : ℝ} (hcc : mean φ Q j ≤ φ z) :
    cl σ φ z Q ≤ cl σ φ z P := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_nonneg hσx (sub_nonneg.2 hloss), mul_nonneg hσj (sub_nonneg.2 hcc)]

/-- **Under premise CC the mandate is strictly rejected** where the creator's loss is real (every chooser). -/
theorem mandate_rejected_compelled_strict [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 < σ x) (hσj : 0 ≤ σ j) (hloss : mean φ Q x < mean φ P x) {z : ℝ} (hcc : mean φ Q j ≤ φ z) :
    cl σ φ z Q < cl σ φ z P := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_pos hσx (sub_pos.2 hloss), mul_nonneg hσj (sub_nonneg.2 hcc)]

/-- **The family splits on procreative liberty** (`φ = id`, standing 1, level 0 as the floor). Creating a lineage at
4 beside one at 10, no one else affected: the critical-level value at the floor rises (by 4), the average falls
(from 10 to 7). The average principle would ban creating beings above the floor but below the average. -/
theorem family_splits_on_liberty : (0 : ℝ) < 1 * (4 - 0) ∧ ((10 : ℝ) + 4) / 2 < 10 := by norm_num

/-- **Copying under per-being shares harms others** (002.31(a), with `Lineages.grant_per_being_strictMono`). A pool
`R > 0` shared per being among `n` beings and a lineage's `k` copies gives every other being `R / (n + k)`, which falls
strictly as the lineage copies: an unlimited right to copy, drawing on per-being entitlements, is paid by others.
Under shares per lineage the others' share does not depend on `k` (`Lineages.grant_per_lineage`). -/
theorem per_being_pool_dilutes {R : ℝ} (hR : 0 < R) (n : ℕ) {k k' : ℕ} (hn : 0 < n + k) (hk : k < k') :
    R / (n + k') < R / (n + k) := by
  have h1 : (0 : ℝ) < n + k := by exact_mod_cast hn
  have hk' : (k : ℝ) < k' := by exact_mod_cast hk
  exact div_lt_div_of_pos_left hR h1 (by linarith)

end Pop

/-! ## 3. In the axiom system: a candidate never created counts at a level (002.31(b), (c)) -/

section Core

variable {W : World} {C : Contract W}

/-- **Premise NC: a candidate never created counts at the level `z`.** The beings of the world include candidates
that exist under some laws only (`created`); under a law that does not create a being, its welfare is `z` in every
state. Read this way the core's veil is the critical-level principle at `z` (`value_eq_cl`). This premise fits
lineages of one (children, a new AI's first copy); for copies the dilution rule applies (§1, §2). -/
structure NeverCreated (C : Contract W) (z : ℝ) where
  created : C.Law → W.Being → Prop
  absent : ∀ l s b, ¬ created l b → C.welfare l s b = z

open Classical in
/-- **The core's veil over candidates is critical-level** (every chooser). Under premise NC, what a law is worth to
any chooser is the sum, over the beings it creates, of their value above `φ z`, plus a term no law changes. -/
theorem value_eq_cl {z : ℝ} (N : NeverCreated C z) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        (if N.created l b then φ (C.welfare l s b) - φ z else 0)) +
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b) * φ z := by
  rw [Contract.value, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · ring
  · rw [N.absent l s b h]; ring

/-- **No creation of a being below the level, in the axiom system** (every chooser weakly, the utilitarian strictly).
Under premise NC, if `lC` creates `b` at welfare at most `z` in every state and below it in some, `lN` does not create
it, and nobody else is worse off under `lN`, then `lN` is superior and `lC` is not justified. -/
theorem creation_below_rejected {z : ℝ} (N : NeverCreated C z) {lC lN : C.Law} {b : W.Being}
    (hN : lN ∈ C.feasible) (hnot : ¬ N.created lN b) (hle : ∀ s, C.welfare lC s b ≤ z)
    (hlt : ∃ s, C.welfare lC s b < z) (hrest : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) :
    C.Superior lN lC ∧ ¬ C.Justified lC := by
  have hp : C.ParetoBetter lN lC := by
    refine ⟨fun s c => ?_, ?_⟩
    · by_cases hc : c = b
      · subst hc; rw [N.absent lN s c hnot]; exact hle s
      · exact hrest s c hc
    · obtain ⟨s, hs⟩ := hlt
      exact ⟨s, b, by rw [N.absent lN s b hnot]; exact hs⟩
  exact ⟨Contract.superior_of_paretoBetter hp, fun h => h.2 lN hN (Contract.superior_of_paretoBetter hp)⟩

/-- **No creation of a being below the floor** (P5's case; every chooser weakly, the utilitarian strictly). With the
level at or above the floor `t`, a law creating a being below the floor in every state, all else no better, is not
justified. -/
theorem creation_below_floor_rejected {z t : ℝ} (N : NeverCreated C z) (hzt : t ≤ z) {lC lN : C.Law}
    {b : W.Being} (hN : lN ∈ C.feasible) (hnot : ¬ N.created lN b) (hb : ∀ s, C.welfare lC s b < t)
    (hrest : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) (s₀ : C.State) : ¬ C.Justified lC := by
  exact (creation_below_rejected N hN hnot (fun s => ((hb s).trans_le hzt).le)
    ⟨s₀, (hb s₀).trans_le hzt⟩ hrest).2

end Core

/-! ## 4. Models: premise NC consistent, and the level needed -/

namespace CoreModel

/-- Under the law `true` the candidate 2 is created and suffers one unit; under `false` it is never created. -/
def σC (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l = true ∧ b = 2 then 1 else 0

/-- The suffering `σC` is never negative. -/
theorem σC_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ σC l s b := by
  unfold σC; split_ifs <;> norm_num

/-- Three beings, one bad actor per state (G3 holds, `Worlds.oneBad_badMinority`). -/
noncomputable abbrev CC : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Unit σC σC_nonneg (fun _ _ _ => ()) (fun l s b _ => -σC l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

/-- **Premise NC is consistent** at the level 0: the candidate 2 is created only under `true`. -/
def nc : NeverCreated CC 0 where
  created l b := l = true ∨ b ≠ 2
  absent l s b h := by
    simp only [not_or, not_not] at h
    obtain ⟨hl, hb⟩ := h
    show -σC l s b = 0
    simp [σC, hl]

/-- **In the model, creating the candidate below the level is rejected**: the law `true` is not justified. -/
theorem model_creation_rejected : ¬ CC.Justified true :=
  (creation_below_rejected nc (lN := false) (b := 2) (Set.mem_univ _) (by simp [nc])
    (fun s => by show -σC true s 2 ≤ 0; simp [σC])
    ⟨0, by show -σC true 0 2 < 0; simp [σC]⟩
    (fun s c hc => by show -σC true s c ≤ -σC false s c; simp [σC, hc])).2

/-- Under `true` the candidate is created at -1; never created (`false`) it counts at -2. -/
def σD (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if b = 2 then (if l = true then 1 else 2) else 0

/-- The suffering `σD` is never negative. -/
theorem σD_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ σD l s b := by
  unfold σD; split_ifs <;> norm_num

/-- The model in which a candidate never created counts at -2. -/
noncomputable abbrev CD : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Unit σD σD_nonneg (fun _ _ _ => ()) (fun l s b _ => -σD l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

/-- Premise NC holds in it at the level -2. -/
def ncD : NeverCreated CD (-2) where
  created l b := l = true ∨ b ≠ 2
  absent l s b h := by
    simp only [not_or, not_not] at h
    obtain ⟨hl, hb⟩ := h
    show -σD l s b = -2
    simp [σD, hl, hb]

/-- **The level is needed** for "no creation below the floor". Where a never-created candidate counts at -2, creating
it at -1 (below the floor 0) is justified, and the ban is not: every axiom holds, NC holds, and the veil requires the
creation. So the level must be set at or above the floor (Decision P1). -/
theorem level_needed : CD.Justified true ∧ ¬ CD.Justified false := by
  have hle : ∀ s b, CD.welfare false s b ≤ CD.welfare true s b := fun s b => by
    show -σD false s b ≤ -σD true s b
    unfold σD; split_ifs <;> simp_all
  refine ⟨⟨Set.mem_univ _, fun l _ => ?_⟩, fun h => h.2 true (Set.mem_univ _)
    (Contract.superior_of_paretoBetter ⟨hle, 0, 2, by show -σD false 0 2 < -σD true 0 2; simp [σD]⟩)⟩
  cases l
  · exact Contract.not_superior_of_le hle
  · exact Contract.not_superior_of_le fun _ _ => le_rfl

end CoreModel

/-! ## 5. Abortion: bodily integrity against the standing of a being inside the body

Onset of standing is taken from Lex.Standing as given: standing begins at one capacity threshold for every kind
(`Standing.onset_threshold`; the recommended threshold, sentience, is a parameter of the code). Two cases. Before onset the
being inside the body holds no position behind the veil, so a ban protects no one and burdens the pregnant being.
After onset there are two positions: the pregnant being (burden `c` of continuing) and the being inside (loss `d` of
its life if ended). -/

section Abortion

variable {W : World} {C : Contract W}

/-- **Before onset a ban is rejected** (every chooser weakly, the utilitarian strictly). The being inside the body
holds no position yet, so it is not among the beings of the world. Under the permission `lA` the pregnant being `x` is
no worse off in any state and better off in some, and every other being fares as under the ban `lB` (no one the ban
could protect holds standing). Then the ban is not justified. -/
theorem ban_before_onset_rejected {lA lB : C.Law} {x : W.Being} (hA : lA ∈ C.feasible)
    (hx : ∀ s, C.welfare lB s x ≤ C.welfare lA s x) (hgain : ∃ s, C.welfare lB s x < C.welfare lA s x)
    (hrest : ∀ s b, b ≠ x → C.welfare lB s b ≤ C.welfare lA s b) : ¬ C.Justified lB := fun h =>
  h.2 lA hA (Contract.superior_of_paretoBetter
    ⟨fun s b => by_cases (fun hb : b = x => hb ▸ hx s) (fun hb => hrest s b hb), hgain.imp fun _s hs => ⟨x, hs⟩⟩)

/-- **After onset, protection wins where the loss of a life outweighs the burden** (every chooser; equal standing).
The pregnant being is at `a` and bears `c ≥ 0` if the pregnancy continues; the being inside is at `b` and loses
`d ≥ c` if it is ended, ending no higher than the burdened pregnant being (`b - d ≤ a - c`). Then every chooser
weakly prefers continuing: `φ a + φ (b - d) ≤ φ (a - c) + φ b`. -/
theorem protect_after_onset {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hlow : b - d ≤ a - c) : φ a + φ (b - d) ≤ φ (a - c) + φ b := by
  have h1 : φ a - φ (a - c) ≤ φ (b - d + c) - φ (b - d) :=
    Contract.chooser_incr hφ hlow (by linarith) (by ring)
  have h2 : φ (b - d + c) ≤ φ b := hφ.1 (by linarith)
  linarith

/-- **After onset, the pregnant being's life or health comes first where the burden is at least the loss** (every
chooser; equal standing). If continuing costs the pregnant being `c ≥ d` and leaves it no higher than the being
inside would end (`a - c ≤ b - d`), every chooser weakly prefers ending the pregnancy. -/
theorem permit_when_burden_exceeds {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c)
    (hlow : a - c ≤ b - d) : φ (a - c) + φ b ≤ φ a + φ (b - d) := by
  have := protect_after_onset hφ hd hdc hlow
  linarith

/-- **Between the two, the choosers split** (after onset). The pregnant being at 1 bears 1 (to 0); the being inside
at 3 would lose 2 (to 1). The utilitarian protects (0 + 3 > 1 + 1); a maximin chooser (`min · 1`) permits
(`min 0 1 + min 3 1 < min 1 1 + min 1 1`). -/
theorem abortion_split : (1 : ℝ) + 1 < 0 + 3 ∧ min (0 : ℝ) 1 + min 3 1 < min 1 1 + min 1 1 := by norm_num

end Abortion

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias copiesOf := Contract.copiesOf
@[deprecated (since := "2026-12-11")] alias mem_copiesOf := Contract.mem_copiesOf
@[deprecated (since := "2026-12-11")] alias copiesOf_nonempty := Contract.copiesOf_nonempty
@[deprecated (since := "2026-12-11")] alias chance_eq_div := Contract.chance_eq_div
@[deprecated (since := "2026-12-11")] alias lmean := Contract.lmean
@[deprecated (since := "2026-12-11")] alias lmean_of_const := Contract.lmean_of_const
@[deprecated (since := "2026-12-11")] alias sum_chance_lineage := Contract.sum_chance_lineage
@[deprecated (since := "2026-12-11")] alias CopiesShareGen := Contract.CopiesShareGen
@[deprecated (since := "2026-12-11")] alias upto_closed := Contract.upto_closed
@[deprecated (since := "2026-12-11")] alias value_lineage := Contract.value_lineage
@[deprecated (since := "2026-12-11")] alias value_uniform := Contract.value_uniform

end Lex.Population
