/-
Lex.VotingMath: voting mathematics that the Codex cited without proof (Articles 15, 18, 19 and 31b of the
constitution, Article I1(5) of the international chapter). Imports `Lex.Elections` (with it `Lex.Arrow` and
`Lex.WeightedVoting`) and re-uses their definitions: `Elections.Quota` for apportionment, `Arrow.SinglePeaked`,
`Arrow.IsMedian`, `WeightedVoting.SinglePeaked`, `WeightedVoting.IsWMedian`, `WeightedVoting.wfor` and
`WeightedVoting.WMaj` for voting.

1. **Quota against population monotonicity, in general** (Article 31b). No apportionment method for four regions
   satisfies quota at every house size and never moves a seat between two regions whose populations are both
   unchanged (`no_quota_and_monotone`); so in particular none satisfies quota and population monotonicity in
   either the absolute or the relative form (`no_quota_and_popMonotone`, `no_quota_and_relMonotone`). No order
   preservation, anonymity, neutrality or homogeneity is assumed. The comparisons use houses of 3, 5, 8 and 10 seats
   (a finite gadget of thirteen profiles; the construction is the four-state one in the literature on apportionment
   without order preservation). Whether the impossibility holds when only equal house sizes are compared is not
   settled here.
2. **The median rule is strategy-proof on single-peaked preferences** (Article 19). A voter whose preference is
   single-peaked can never obtain, by reporting a different peak, a median it strictly prefers to the median of the
   sincere reports: for head counts (`median_strategyProof`) and for votes weighted by standing
   (`wmedian_strategyProof`; with generic weights every weighted median qualifies, `wmedian_strategyProof_generic`).
3. **Schulze and ranked pairs** (Article 18). The Schulze relation (beatpath strength) is irreflexive and transitive
   for every margin function (`schulze_irrefl`, `schulze_trans`), so on finitely many options someone is unbeaten
   (`schulze_unbeaten_exists`); with antisymmetric margins it elects a Condorcet winner and nothing beats it
   (`schulze_condorcet`; weighted by standing, `schulze_condorcet_weighted`). Every locked set with the ranked-pairs
   property locks a Condorcet winner over every other option and nothing over it (`rankedPairs_condorcet`); a model
   shows the property is satisfiable (`Models.rp_lock`).
4. **One vote per polity depends on borders** (Article I1(5)). Whenever more beings vote yes than no and at least
   two vote no, some borders make one-vote-per-polity reject the measure, and splitting one polity into its members
   makes it pass, while the beings' head count is the same (`polity_split_flips`).

Not proved: the converse of Blackwell's theorem (Article 15), even with two states. It needs a separation (linear
programming duality) argument over the experiments' posterior distributions, which is not built here.
-/
import Lex.Elections

open Finset

namespace Lex.VotingMath

/-! ## 1. Quota against population monotonicity (Article 31b) -/

section Apportionment

open Elections (Quota)

/-- An **apportionment method** for regions `ι`: for each house size and each population vector, seats for each
region. -/
abbrev Method (ι : Type*) := ℕ → (ι → ℝ) → ι → ℕ

/-- **Population monotonicity** (absolute form, any two house sizes): a region whose population has not fallen never
loses a seat to a region whose population has not risen. -/
def PopMonotone {ι : Type*} (f : Method ι) : Prop :=
  ∀ h h' (p p' : ι → ℝ) (i j : ι), i ≠ j → p i ≤ p' i → p' j ≤ p j →
    ¬ (f h' p' i < f h p i ∧ f h p j < f h' p' j)

/-- **Relative population monotonicity** (any two house sizes): a region that has grown at least as fast as another
never loses a seat to it. -/
def RelMonotone {ι : Type*} (f : Method ι) : Prop :=
  ∀ h h' (p p' : ι → ℝ) (i j : ι), i ≠ j → p' j * p i ≤ p' i * p j →
    ¬ (f h' p' i < f h p i ∧ f h p j < f h' p' j)

/-- The weakest form: no seat moves between two regions whose populations are both unchanged. Each form of
population monotonicity implies it (`PopMonotone.unchanged`, `RelMonotone.unchanged`). -/
def NoUnchangedTransfer {ι : Type*} (f : Method ι) : Prop :=
  ∀ h h' (p p' : ι → ℝ) (i j : ι), i ≠ j → p' i = p i → p' j = p j →
    ¬ (f h' p' i < f h p i ∧ f h p j < f h' p' j)

theorem PopMonotone.unchanged {ι : Type*} {f : Method ι} (hf : PopMonotone f) : NoUnchangedTransfer f :=
  fun h h' p p' i j hij hi hj => hf h h' p p' i j hij hi.ge hj.le

theorem RelMonotone.unchanged {ι : Type*} {f : Method ι} (hf : RelMonotone f) : NoUnchangedTransfer f :=
  fun h h' p p' i j hij hi hj => hf h h' p p' i j hij (by rw [hi, hj, mul_comm])

/-- The method **satisfies quota**: at every house size and positive population vector it gives exactly the house,
and every region its exact share rounded down or up (`Elections.Quota`). -/
def SatisfiesQuota {ι : Type*} [Fintype ι] (f : Method ι) : Prop :=
  ∀ h (p : ι → ℝ), (∀ i, 0 < p i) → ∑ i, f h p i = h ∧ Quota p h (f h p)

/-- Quota keeps a region's seats within one of its share: with share between `lo` and `lo + 1`, the seats are
`lo` or `lo + 1`. -/
theorem quota_between {ι : Type*} [Fintype ι] {p : ι → ℝ} {h : ℕ} {a : ι → ℕ} (hq : Quota p h a) (i : ι) (lo : ℕ)
    (h1 : (lo : ℝ) ≤ h * p i / ∑ j, p j) (h2 : h * p i / ∑ j, p j ≤ lo + 1) : lo ≤ a i ∧ a i ≤ lo + 1 := by
  have q := abs_lt.1 (hq i)
  have l : (lo : ℝ) < a i + 1 := by linarith
  have u : (a i : ℝ) < lo + 1 + 1 := by linarith
  have l' : lo < a i + 1 := by exact_mod_cast l
  have u' : a i < lo + 1 + 1 := by exact_mod_cast u
  omega

/-- Quota gives a region with a whole-number share exactly that share. -/
theorem quota_exact {ι : Type*} [Fintype ι] {p : ι → ℝ} {h : ℕ} {a : ι → ℕ} (hq : Quota p h a) (i : ι) (k : ℕ)
    (h1 : h * p i / ∑ j, p j = k) : a i = k := by
  have := quota_between hq i k (by rw [h1]) (by rw [h1]; linarith)
  have q := abs_lt.1 (hq i)
  rw [h1] at q
  have l : (k : ℝ) < a i + 1 := by linarith
  have u : (a i : ℝ) < k + 1 := by linarith
  have l' : k < a i + 1 := by exact_mod_cast l
  have u' : a i < k + 1 := by exact_mod_cast u
  omega

/-- Populations of the profile `X` (house 3). -/
def pX : Fin 4 → ℝ := ![1, 1, 1, 6]

theorem posX : ∀ i, 0 < pX i := by intro i; fin_cases i <;> norm_num [pX]

/-- Populations of the profile `A` (house 8). -/
def pA : Fin 4 → ℝ := ![1, 1, 1, 9]

theorem posA : ∀ i, 0 < pA i := by intro i; fin_cases i <;> norm_num [pA]

/-- Populations of the profile `B` (house 8). -/
def pB : Fin 4 → ℝ := ![1, 1, 9, 1]

theorem posB : ∀ i, 0 < pB i := by intro i; fin_cases i <;> norm_num [pB]

/-- Populations of the profile `C` (house 8). -/
def pC : Fin 4 → ℝ := ![1, 9, 1, 1]

theorem posC : ∀ i, 0 < pC i := by intro i; fin_cases i <;> norm_num [pC]

/-- Populations of the profile `DA` (house 5). -/
def pDA : Fin 4 → ℝ := ![2, 1, 1, 6]

theorem posDA : ∀ i, 0 < pDA i := by intro i; fin_cases i <;> norm_num [pDA]

/-- Populations of the profile `DB` (house 5). -/
def pDB : Fin 4 → ℝ := ![2, 1, 6, 1]

theorem posDB : ∀ i, 0 < pDB i := by intro i; fin_cases i <;> norm_num [pDB]

/-- Populations of the profile `DC` (house 5). -/
def pDC : Fin 4 → ℝ := ![2, 6, 1, 1]

theorem posDC : ∀ i, 0 < pDC i := by intro i; fin_cases i <;> norm_num [pDC]

/-- Populations of the profile `RAB` (house 10). -/
def pRAB : Fin 4 → ℝ := ![2, 1, 6, 9]

theorem posRAB : ∀ i, 0 < pRAB i := by intro i; fin_cases i <;> norm_num [pRAB]

/-- Populations of the profile `RBA` (house 10). -/
def pRBA : Fin 4 → ℝ := ![2, 1, 9, 6]

theorem posRBA : ∀ i, 0 < pRBA i := by intro i; fin_cases i <;> norm_num [pRBA]

/-- Populations of the profile `RAC` (house 10). -/
def pRAC : Fin 4 → ℝ := ![2, 6, 1, 9]

theorem posRAC : ∀ i, 0 < pRAC i := by intro i; fin_cases i <;> norm_num [pRAC]

/-- Populations of the profile `RCA` (house 10). -/
def pRCA : Fin 4 → ℝ := ![2, 9, 1, 6]

theorem posRCA : ∀ i, 0 < pRCA i := by intro i; fin_cases i <;> norm_num [pRCA]

/-- Populations of the profile `RBC` (house 10). -/
def pRBC : Fin 4 → ℝ := ![2, 6, 9, 1]

theorem posRBC : ∀ i, 0 < pRBC i := by intro i; fin_cases i <;> norm_num [pRBC]

/-- Populations of the profile `RCB` (house 10). -/
def pRCB : Fin 4 → ℝ := ![2, 9, 6, 1]

theorem posRCB : ∀ i, 0 < pRCB i := by intro i; fin_cases i <;> norm_num [pRCB]

/-- **The gadget, in the branch where the first region takes the odd seat at `X`.** Twelve further profiles at
houses 5, 8 and 10 encode three bits, copy them across house sizes and link them in a cycle that returns with one bit
complemented; quota and the no-transfer condition cannot both hold. -/
theorem gadget_branch (f : Method (Fin 4)) (hQ : SatisfiesQuota f) (hn : NoUnchangedTransfer f)
    (hX : f 3 pX 0 = 1) : False := by
  have sX := (hQ 3 pX posX).1
  rw [Fin.sum_univ_four] at sX
  have bX0 := quota_between (hQ 3 pX posX).2 0 0 (by norm_num [pX, Fin.sum_univ_four]) (by norm_num [pX, Fin.sum_univ_four])
  have bX1 := quota_between (hQ 3 pX posX).2 1 0 (by norm_num [pX, Fin.sum_univ_four]) (by norm_num [pX, Fin.sum_univ_four])
  have bX2 := quota_between (hQ 3 pX posX).2 2 0 (by norm_num [pX, Fin.sum_univ_four]) (by norm_num [pX, Fin.sum_univ_four])
  have bX3 := quota_exact (hQ 3 pX posX).2 3 2 (by norm_num [pX, Fin.sum_univ_four])
  have sA := (hQ 8 pA posA).1
  rw [Fin.sum_univ_four] at sA
  have bA0 := quota_between (hQ 8 pA posA).2 0 0 (by norm_num [pA, Fin.sum_univ_four]) (by norm_num [pA, Fin.sum_univ_four])
  have bA1 := quota_between (hQ 8 pA posA).2 1 0 (by norm_num [pA, Fin.sum_univ_four]) (by norm_num [pA, Fin.sum_univ_four])
  have bA2 := quota_between (hQ 8 pA posA).2 2 0 (by norm_num [pA, Fin.sum_univ_four]) (by norm_num [pA, Fin.sum_univ_four])
  have bA3 := quota_exact (hQ 8 pA posA).2 3 6 (by norm_num [pA, Fin.sum_univ_four])
  have sB := (hQ 8 pB posB).1
  rw [Fin.sum_univ_four] at sB
  have bB0 := quota_between (hQ 8 pB posB).2 0 0 (by norm_num [pB, Fin.sum_univ_four]) (by norm_num [pB, Fin.sum_univ_four])
  have bB1 := quota_between (hQ 8 pB posB).2 1 0 (by norm_num [pB, Fin.sum_univ_four]) (by norm_num [pB, Fin.sum_univ_four])
  have bB2 := quota_exact (hQ 8 pB posB).2 2 6 (by norm_num [pB, Fin.sum_univ_four])
  have bB3 := quota_between (hQ 8 pB posB).2 3 0 (by norm_num [pB, Fin.sum_univ_four]) (by norm_num [pB, Fin.sum_univ_four])
  have sC := (hQ 8 pC posC).1
  rw [Fin.sum_univ_four] at sC
  have bC0 := quota_between (hQ 8 pC posC).2 0 0 (by norm_num [pC, Fin.sum_univ_four]) (by norm_num [pC, Fin.sum_univ_four])
  have bC1 := quota_exact (hQ 8 pC posC).2 1 6 (by norm_num [pC, Fin.sum_univ_four])
  have bC2 := quota_between (hQ 8 pC posC).2 2 0 (by norm_num [pC, Fin.sum_univ_four]) (by norm_num [pC, Fin.sum_univ_four])
  have bC3 := quota_between (hQ 8 pC posC).2 3 0 (by norm_num [pC, Fin.sum_univ_four]) (by norm_num [pC, Fin.sum_univ_four])
  have sDA := (hQ 5 pDA posDA).1
  rw [Fin.sum_univ_four] at sDA
  have bDA0 := quota_exact (hQ 5 pDA posDA).2 0 1 (by norm_num [pDA, Fin.sum_univ_four])
  have bDA1 := quota_between (hQ 5 pDA posDA).2 1 0 (by norm_num [pDA, Fin.sum_univ_four]) (by norm_num [pDA, Fin.sum_univ_four])
  have bDA2 := quota_between (hQ 5 pDA posDA).2 2 0 (by norm_num [pDA, Fin.sum_univ_four]) (by norm_num [pDA, Fin.sum_univ_four])
  have bDA3 := quota_exact (hQ 5 pDA posDA).2 3 3 (by norm_num [pDA, Fin.sum_univ_four])
  have sDB := (hQ 5 pDB posDB).1
  rw [Fin.sum_univ_four] at sDB
  have bDB0 := quota_exact (hQ 5 pDB posDB).2 0 1 (by norm_num [pDB, Fin.sum_univ_four])
  have bDB1 := quota_between (hQ 5 pDB posDB).2 1 0 (by norm_num [pDB, Fin.sum_univ_four]) (by norm_num [pDB, Fin.sum_univ_four])
  have bDB2 := quota_exact (hQ 5 pDB posDB).2 2 3 (by norm_num [pDB, Fin.sum_univ_four])
  have bDB3 := quota_between (hQ 5 pDB posDB).2 3 0 (by norm_num [pDB, Fin.sum_univ_four]) (by norm_num [pDB, Fin.sum_univ_four])
  have sDC := (hQ 5 pDC posDC).1
  rw [Fin.sum_univ_four] at sDC
  have bDC0 := quota_exact (hQ 5 pDC posDC).2 0 1 (by norm_num [pDC, Fin.sum_univ_four])
  have bDC1 := quota_exact (hQ 5 pDC posDC).2 1 3 (by norm_num [pDC, Fin.sum_univ_four])
  have bDC2 := quota_between (hQ 5 pDC posDC).2 2 0 (by norm_num [pDC, Fin.sum_univ_four]) (by norm_num [pDC, Fin.sum_univ_four])
  have bDC3 := quota_between (hQ 5 pDC posDC).2 3 0 (by norm_num [pDC, Fin.sum_univ_four]) (by norm_num [pDC, Fin.sum_univ_four])
  have sRAB := (hQ 10 pRAB posRAB).1
  rw [Fin.sum_univ_four] at sRAB
  have bRAB0 := quota_between (hQ 10 pRAB posRAB).2 0 1 (by norm_num [pRAB, Fin.sum_univ_four]) (by norm_num [pRAB, Fin.sum_univ_four])
  have bRAB1 := quota_between (hQ 10 pRAB posRAB).2 1 0 (by norm_num [pRAB, Fin.sum_univ_four]) (by norm_num [pRAB, Fin.sum_univ_four])
  have bRAB2 := quota_between (hQ 10 pRAB posRAB).2 2 3 (by norm_num [pRAB, Fin.sum_univ_four]) (by norm_num [pRAB, Fin.sum_univ_four])
  have bRAB3 := quota_exact (hQ 10 pRAB posRAB).2 3 5 (by norm_num [pRAB, Fin.sum_univ_four])
  have sRBA := (hQ 10 pRBA posRBA).1
  rw [Fin.sum_univ_four] at sRBA
  have bRBA0 := quota_between (hQ 10 pRBA posRBA).2 0 1 (by norm_num [pRBA, Fin.sum_univ_four]) (by norm_num [pRBA, Fin.sum_univ_four])
  have bRBA1 := quota_between (hQ 10 pRBA posRBA).2 1 0 (by norm_num [pRBA, Fin.sum_univ_four]) (by norm_num [pRBA, Fin.sum_univ_four])
  have bRBA2 := quota_exact (hQ 10 pRBA posRBA).2 2 5 (by norm_num [pRBA, Fin.sum_univ_four])
  have bRBA3 := quota_between (hQ 10 pRBA posRBA).2 3 3 (by norm_num [pRBA, Fin.sum_univ_four]) (by norm_num [pRBA, Fin.sum_univ_four])
  have sRAC := (hQ 10 pRAC posRAC).1
  rw [Fin.sum_univ_four] at sRAC
  have bRAC0 := quota_between (hQ 10 pRAC posRAC).2 0 1 (by norm_num [pRAC, Fin.sum_univ_four]) (by norm_num [pRAC, Fin.sum_univ_four])
  have bRAC1 := quota_between (hQ 10 pRAC posRAC).2 1 3 (by norm_num [pRAC, Fin.sum_univ_four]) (by norm_num [pRAC, Fin.sum_univ_four])
  have bRAC2 := quota_between (hQ 10 pRAC posRAC).2 2 0 (by norm_num [pRAC, Fin.sum_univ_four]) (by norm_num [pRAC, Fin.sum_univ_four])
  have bRAC3 := quota_exact (hQ 10 pRAC posRAC).2 3 5 (by norm_num [pRAC, Fin.sum_univ_four])
  have sRCA := (hQ 10 pRCA posRCA).1
  rw [Fin.sum_univ_four] at sRCA
  have bRCA0 := quota_between (hQ 10 pRCA posRCA).2 0 1 (by norm_num [pRCA, Fin.sum_univ_four]) (by norm_num [pRCA, Fin.sum_univ_four])
  have bRCA1 := quota_exact (hQ 10 pRCA posRCA).2 1 5 (by norm_num [pRCA, Fin.sum_univ_four])
  have bRCA2 := quota_between (hQ 10 pRCA posRCA).2 2 0 (by norm_num [pRCA, Fin.sum_univ_four]) (by norm_num [pRCA, Fin.sum_univ_four])
  have bRCA3 := quota_between (hQ 10 pRCA posRCA).2 3 3 (by norm_num [pRCA, Fin.sum_univ_four]) (by norm_num [pRCA, Fin.sum_univ_four])
  have sRBC := (hQ 10 pRBC posRBC).1
  rw [Fin.sum_univ_four] at sRBC
  have bRBC0 := quota_between (hQ 10 pRBC posRBC).2 0 1 (by norm_num [pRBC, Fin.sum_univ_four]) (by norm_num [pRBC, Fin.sum_univ_four])
  have bRBC1 := quota_between (hQ 10 pRBC posRBC).2 1 3 (by norm_num [pRBC, Fin.sum_univ_four]) (by norm_num [pRBC, Fin.sum_univ_four])
  have bRBC2 := quota_exact (hQ 10 pRBC posRBC).2 2 5 (by norm_num [pRBC, Fin.sum_univ_four])
  have bRBC3 := quota_between (hQ 10 pRBC posRBC).2 3 0 (by norm_num [pRBC, Fin.sum_univ_four]) (by norm_num [pRBC, Fin.sum_univ_four])
  have sRCB := (hQ 10 pRCB posRCB).1
  rw [Fin.sum_univ_four] at sRCB
  have bRCB0 := quota_between (hQ 10 pRCB posRCB).2 0 1 (by norm_num [pRCB, Fin.sum_univ_four]) (by norm_num [pRCB, Fin.sum_univ_four])
  have bRCB1 := quota_exact (hQ 10 pRCB posRCB).2 1 5 (by norm_num [pRCB, Fin.sum_univ_four])
  have bRCB2 := quota_between (hQ 10 pRCB posRCB).2 2 3 (by norm_num [pRCB, Fin.sum_univ_four]) (by norm_num [pRCB, Fin.sum_univ_four])
  have bRCB3 := quota_between (hQ 10 pRCB posRCB).2 3 0 (by norm_num [pRCB, Fin.sum_univ_four]) (by norm_num [pRCB, Fin.sum_univ_four])
  have hA0 : f 8 pA 0 = 1 := by
    have := hn 8 3 pA pX 2 0 (by decide) (by norm_num [pA, pX]) (by norm_num [pA, pX])
    omega
  have hB0 : f 8 pB 0 = 1 := by
    have := hn 8 3 pB pX 1 0 (by decide) (by norm_num [pB, pX]) (by norm_num [pB, pX])
    omega
  have hC0 : f 8 pC 0 = 1 := by
    have := hn 8 3 pC pX 2 0 (by decide) (by norm_num [pC, pX]) (by norm_num [pC, pX])
    omega
  have hDC : f 5 pDC 2 = f 8 pC 2 := by
    have := hn 5 8 pDC pC 2 3 (by decide) (by norm_num [pDC, pC]) (by norm_num [pDC, pC])
    have := hn 5 8 pDC pC 3 2 (by decide) (by norm_num [pDC, pC]) (by norm_num [pDC, pC])
    omega
  have i1 : f 8 pA 1 = 0 → f 5 pDB 1 = 0 := by
    intro h0
    have := hn 10 8 pRAB pA 1 3 (by decide) (by norm_num [pRAB, pA]) (by norm_num [pRAB, pA])
    have := hn 10 5 pRAB pDB 0 1 (by decide) (by norm_num [pRAB, pDB]) (by norm_num [pRAB, pDB])
    have := hn 10 5 pRAB pDB 2 1 (by decide) (by norm_num [pRAB, pDB]) (by norm_num [pRAB, pDB])
    omega
  have i2 : f 8 pB 1 = 0 → f 5 pDA 1 = 0 := by
    intro h0
    have := hn 10 8 pRBA pB 1 2 (by decide) (by norm_num [pRBA, pB]) (by norm_num [pRBA, pB])
    have := hn 10 5 pRBA pDA 0 1 (by decide) (by norm_num [pRBA, pDA]) (by norm_num [pRBA, pDA])
    have := hn 10 5 pRBA pDA 3 1 (by decide) (by norm_num [pRBA, pDA]) (by norm_num [pRBA, pDA])
    omega
  have i3 : f 8 pA 2 = 0 → f 5 pDC 2 = 0 := by
    intro h0
    have := hn 10 8 pRAC pA 2 3 (by decide) (by norm_num [pRAC, pA]) (by norm_num [pRAC, pA])
    have := hn 10 5 pRAC pDC 0 2 (by decide) (by norm_num [pRAC, pDC]) (by norm_num [pRAC, pDC])
    have := hn 10 5 pRAC pDC 1 2 (by decide) (by norm_num [pRAC, pDC]) (by norm_num [pRAC, pDC])
    omega
  have i4 : f 8 pC 2 = 0 → f 5 pDA 2 = 0 := by
    intro h0
    have := hn 10 8 pRCA pC 2 1 (by decide) (by norm_num [pRCA, pC]) (by norm_num [pRCA, pC])
    have := hn 10 5 pRCA pDA 0 2 (by decide) (by norm_num [pRCA, pDA]) (by norm_num [pRCA, pDA])
    have := hn 10 5 pRCA pDA 3 2 (by decide) (by norm_num [pRCA, pDA]) (by norm_num [pRCA, pDA])
    omega
  have i5 : f 8 pB 3 = 0 → f 5 pDC 3 = 0 := by
    intro h0
    have := hn 10 8 pRBC pB 3 2 (by decide) (by norm_num [pRBC, pB]) (by norm_num [pRBC, pB])
    have := hn 10 5 pRBC pDC 0 3 (by decide) (by norm_num [pRBC, pDC]) (by norm_num [pRBC, pDC])
    have := hn 10 5 pRBC pDC 1 3 (by decide) (by norm_num [pRBC, pDC]) (by norm_num [pRBC, pDC])
    omega
  have i6 : f 8 pC 3 = 0 → f 5 pDB 3 = 0 := by
    intro h0
    have := hn 10 8 pRCB pC 3 1 (by decide) (by norm_num [pRCB, pC]) (by norm_num [pRCB, pC])
    have := hn 10 5 pRCB pDB 0 3 (by decide) (by norm_num [pRCB, pDB]) (by norm_num [pRCB, pDB])
    have := hn 10 5 pRCB pDB 2 3 (by decide) (by norm_num [pRCB, pDB]) (by norm_num [pRCB, pDB])
    omega
  omega
/-- Relabel the regions of a method by a permutation `σ`. -/
def relabel (f : Method (Fin 4)) (σ : Equiv.Perm (Fin 4)) : Method (Fin 4) :=
  fun h p i => f h (fun k => p (σ k)) (σ.symm i)

theorem relabel_quota {f : Method (Fin 4)} (hQ : SatisfiesQuota f) (σ : Equiv.Perm (Fin 4)) :
    SatisfiesQuota (relabel f σ) := by
  intro h p hp
  have hp' : ∀ k, 0 < p (σ k) := fun k => hp _
  obtain ⟨hs, hq⟩ := hQ h (fun k => p (σ k)) hp'
  have hsum : ∑ j, p (σ j) = ∑ j, p j := Equiv.sum_comp σ p
  refine ⟨?_, fun i => ?_⟩
  · show ∑ i, f h (fun k => p (σ k)) (σ.symm i) = h
    rw [Equiv.sum_comp σ.symm (fun i => f h (fun k => p (σ k)) i)]
    exact hs
  · have := hq (σ.symm i)
    simp only [Equiv.apply_symm_apply] at this
    rw [hsum] at this
    exact this

theorem relabel_unchanged {f : Method (Fin 4)} (hn : NoUnchangedTransfer f) (σ : Equiv.Perm (Fin 4)) :
    NoUnchangedTransfer (relabel f σ) := by
  intro h h' p p' i j hij hi hj
  exact hn h h' (fun k => p (σ k)) (fun k => p' (σ k)) (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    (by simp [hi]) (by simp [hj])

/-- **The Balinski–Young impossibility, in general** (Article 31b). No apportionment method for four regions satisfies
quota at every house size and never moves a seat between two regions whose populations are both unchanged. Nothing
else is assumed: no order preservation, anonymity, neutrality or homogeneity. -/
theorem no_quota_and_monotone (f : Method (Fin 4)) (hQ : SatisfiesQuota f) (hn : NoUnchangedTransfer f) : False := by
  have sX := (hQ 3 pX posX).1
  rw [Fin.sum_univ_four] at sX
  have b0 := quota_between (hQ 3 pX posX).2 0 0 (by norm_num [pX, Fin.sum_univ_four])
    (by norm_num [pX, Fin.sum_univ_four])
  have b1 := quota_between (hQ 3 pX posX).2 1 0 (by norm_num [pX, Fin.sum_univ_four])
    (by norm_num [pX, Fin.sum_univ_four])
  have b2 := quota_between (hQ 3 pX posX).2 2 0 (by norm_num [pX, Fin.sum_univ_four])
    (by norm_num [pX, Fin.sum_univ_four])
  have b3 := quota_exact (hQ 3 pX posX).2 3 2 (by norm_num [pX, Fin.sum_univ_four])
  rcases (by omega : f 3 pX 0 = 1 ∨ f 3 pX 1 = 1 ∨ f 3 pX 2 = 1) with h | h | h
  · exact gadget_branch f hQ hn h
  · have e : (fun k => pX (Equiv.swap (0 : Fin 4) 1 k)) = pX := by
      funext k; fin_cases k <;> simp [pX, Equiv.swap_apply_def]
    refine gadget_branch (relabel f (Equiv.swap 0 1)) (relabel_quota hQ _) (relabel_unchanged hn _) ?_
    show f 3 (fun k => pX (Equiv.swap (0 : Fin 4) 1 k)) ((Equiv.swap (0 : Fin 4) 1).symm 0) = 1
    rw [e]
    simpa using h
  · have e : (fun k => pX (Equiv.swap (0 : Fin 4) 2 k)) = pX := by
      funext k; fin_cases k <;> simp [pX, Equiv.swap_apply_def]
    refine gadget_branch (relabel f (Equiv.swap 0 2)) (relabel_quota hQ _) (relabel_unchanged hn _) ?_
    show f 3 (fun k => pX (Equiv.swap (0 : Fin 4) 2 k)) ((Equiv.swap (0 : Fin 4) 2).symm 0) = 1
    rw [e]
    simpa using h

/-- **No method satisfies quota and population monotonicity** (absolute form, across house sizes; four regions). -/
theorem no_quota_and_popMonotone (f : Method (Fin 4)) (hQ : SatisfiesQuota f) : ¬ PopMonotone f :=
  fun hm => no_quota_and_monotone f hQ hm.unchanged

/-- **No method satisfies quota and relative population monotonicity** (across house sizes; four regions). -/
theorem no_quota_and_relMonotone (f : Method (Fin 4)) (hQ : SatisfiesQuota f) : ¬ RelMonotone f :=
  fun hm => no_quota_and_monotone f hQ hm.unchanged

end Apportionment


/-! ## 2. The median rule is strategy-proof on single-peaked preferences (Article 19) -/

section Median

variable {ι : Type*} {α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- Head counts, the key step: if the median `m` lies left of voter `i`'s true peak, no report by `i` moves the median
of the reports to the right of `m`. -/
theorem median_not_right (pk : ι → α) (i : ι) (t : α) {m m' : α} (hm : Arrow.IsMedian pk m)
    (hm' : Arrow.IsMedian (Function.update pk i t) m') (hlt : m < pk i) : m' ≤ m := by
  by_contra hc
  push Not at hc
  set S1 := univ.filter fun j => Function.update pk i t j ≤ m
  set S2 := univ.filter fun j => m' ≤ Function.update pk i t j
  have hsub : (univ.filter fun j => pk j ≤ m) ⊆ S1 := by
    intro j hj
    simp only [S1, mem_filter, mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      exact absurd hj (not_le.2 hlt)
    · rw [Function.update_of_ne hji]
      exact hj
  have hdisj : Disjoint S1 S2 :=
    disjoint_filter.2 fun j _ h1 h2 => absurd (lt_of_le_of_lt h1 hc) (not_lt.2 h2)
  have hu := card_union_of_disjoint hdisj
  have hle := card_le_univ (S1 ∪ S2)
  have hs := card_le_card hsub
  have h1 := hm.1
  have h2 : Fintype.card ι < 2 * S2.card := hm'.2
  omega

/-- Head counts, the mirror step. -/
theorem median_not_left (pk : ι → α) (i : ι) (t : α) {m m' : α} (hm : Arrow.IsMedian pk m)
    (hm' : Arrow.IsMedian (Function.update pk i t) m') (hlt : pk i < m) : m ≤ m' := by
  by_contra hc
  push Not at hc
  set S1 := univ.filter fun j => m ≤ Function.update pk i t j
  set S2 := univ.filter fun j => Function.update pk i t j ≤ m'
  have hsub : (univ.filter fun j => m ≤ pk j) ⊆ S1 := by
    intro j hj
    simp only [S1, mem_filter, mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      exact absurd hj (not_le.2 hlt)
    · rw [Function.update_of_ne hji]
      exact hj
  have hdisj : Disjoint S1 S2 :=
    disjoint_filter.2 fun j _ h1 h2 => absurd (lt_of_le_of_lt h2 hc) (not_lt.2 h1)
  have hu := card_union_of_disjoint hdisj
  have hle := card_le_univ (S1 ∪ S2)
  have hs := card_le_card hsub
  have h1 := hm.2
  have h2 : Fintype.card ι < 2 * S2.card := hm'.1
  omega

/-- **The median rule is strategy-proof** (Article 19; head counts, Moulin's theorem for the median). Let `m` be the
median of the reported peaks `pk` (an odd electorate has exactly one, `Arrow.exists_median`, `Arrow.winner_unique`)
and let voter `i`'s true preference be single-peaked with peak `pk i`. Whatever peak `t` the voter reports instead,
the median `m'` of the new reports is not strictly preferred by the voter to `m`. Assumed: single-peaked preferences
on a line; nothing about the other voters. -/
theorem median_strategyProof (pk : ι → α) (i : ι) (t : α) {p : Arrow.Pref α}
    (hsp : Arrow.SinglePeaked p (pk i)) {m m' : α} (hm : Arrow.IsMedian pk m)
    (hm' : Arrow.IsMedian (Function.update pk i t) m') : ¬ p.rel m' m := by
  intro hrel
  rcases lt_trichotomy m (pk i) with hlt | heq | hgt
  · rcases (median_not_right pk i t hm hm' hlt).lt_or_eq with h | h
    · exact p.asymm hrel (hsp.1 m m' h hlt.le)
    · rw [h] at hrel
      exact p.irrefl _ hrel
  · by_cases h : m' = m
    · rw [h] at hrel
      exact p.irrefl _ hrel
    · rw [heq] at hrel h
      exact p.asymm hrel (hsp.top h)
  · rcases (median_not_left pk i t hm hm' hgt).lt_or_eq with h | h
    · exact p.asymm hrel (hsp.2 m m' h hgt.le)
    · rw [← h] at hrel
      exact p.irrefl _ hrel

open WeightedVoting (standing total standing_mono standing_univ IsWMedian IsStrictWMedian Generic)

/-- Two disjoint groups of voters carry no more than the whole standing. -/
theorem standing_disjoint_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {S T : Finset ι} (h : Disjoint S T) :
    standing w S + standing w T ≤ total w := by
  have e : standing w (S ∪ T) = standing w S + standing w T := by
    unfold standing
    exact sum_union h
  rw [← e, ← standing_univ]
  exact standing_mono hw (subset_univ _)

/-- Weighted, the key step: if the strict weighted median `m` lies left of voter `i`'s true peak, no report by `i`
makes a weighted median of the reports lie right of `m`. -/
theorem wmedian_not_right {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pk : ι → α) (i : ι) (t : α) {m m' : α}
    (hm : IsStrictWMedian w pk m) (hm' : IsWMedian w (Function.update pk i t) m') (hlt : m < pk i) : m' ≤ m := by
  by_contra hc
  push Not at hc
  have hsub : (univ.filter fun j => pk j ≤ m) ⊆ univ.filter fun j => Function.update pk i t j ≤ m := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      exact absurd hj (not_le.2 hlt)
    · rw [Function.update_of_ne hji]
      exact hj
  have hdisj : Disjoint (univ.filter fun j => Function.update pk i t j ≤ m)
      (univ.filter fun j => m' ≤ Function.update pk i t j) :=
    disjoint_filter.2 fun j _ h1 h2 => absurd (lt_of_le_of_lt h1 hc) (not_lt.2 h2)
  have := standing_disjoint_le hw hdisj
  have := standing_mono hw hsub
  have := hm.1
  have := hm'.2
  linarith

/-- Weighted, the mirror step. -/
theorem wmedian_not_left {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pk : ι → α) (i : ι) (t : α) {m m' : α}
    (hm : IsStrictWMedian w pk m) (hm' : IsWMedian w (Function.update pk i t) m') (hlt : pk i < m) : m ≤ m' := by
  by_contra hc
  push Not at hc
  have hsub : (univ.filter fun j => m ≤ pk j) ⊆ univ.filter fun j => m ≤ Function.update pk i t j := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      exact absurd hj (not_le.2 hlt)
    · rw [Function.update_of_ne hji]
      exact hj
  have hdisj : Disjoint (univ.filter fun j => m ≤ Function.update pk i t j)
      (univ.filter fun j => Function.update pk i t j ≤ m') :=
    disjoint_filter.2 fun j _ h1 h2 => absurd (lt_of_le_of_lt h2 hc) (not_lt.2 h1)
  have := standing_disjoint_le hw hdisj
  have := standing_mono hw hsub
  have := hm.2
  have := hm'.1
  linarith

/-- **The weighted median rule is strategy-proof** (Article 19(2); votes weighted by standing). If `m` is a strict
weighted median of the reported peaks and voter `i`'s true preference is single-peaked with peak `pk i`, then for
every other report `t`, no weighted median `m'` of the new reports is strictly preferred by the voter to `m`. Assumed:
nonnegative weights; single-peaked preferences on a line. -/
theorem wmedian_strategyProof {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pk : ι → α) (i : ι) (t : α)
    {p : WeightedVoting.Pref α} (hsp : WeightedVoting.SinglePeaked p (pk i)) {m m' : α}
    (hm : IsStrictWMedian w pk m) (hm' : IsWMedian w (Function.update pk i t) m') : ¬ p.rel m' m := by
  intro hrel
  rcases lt_trichotomy m (pk i) with hlt | heq | hgt
  · rcases (wmedian_not_right hw pk i t hm hm' hlt).lt_or_eq with h | h
    · exact p.asymm hrel (hsp.1 m m' h hlt.le)
    · rw [h] at hrel
      exact p.irrefl _ hrel
  · by_cases h : m' = m
    · rw [h] at hrel
      exact p.irrefl _ hrel
    · rw [heq] at hrel h
      exact p.asymm hrel (hsp.top h)
  · rcases (wmedian_not_left hw pk i t hm hm' hgt).lt_or_eq with h | h
    · exact p.asymm hrel (hsp.2 m m' h hgt.le)
    · rw [← h] at hrel
      exact p.irrefl _ hrel

/-- **With generic weights the weighted median rule is strategy-proof outright** (Article 19(2)): no coalition carries
exactly half the standing, so every weighted median is strict (`WeightedVoting.IsWMedian.strict_of_generic`) and no
report by a single-peaked voter yields a weighted median it strictly prefers. -/
theorem wmedian_strategyProof_generic {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hg : Generic w) (pk : ι → α) (i : ι)
    (t : α) {p : WeightedVoting.Pref α} (hsp : WeightedVoting.SinglePeaked p (pk i)) {m m' : α}
    (hm : IsWMedian w pk m) (hm' : IsWMedian w (Function.update pk i t) m') : ¬ p.rel m' m :=
  wmedian_strategyProof hw pk i t hsp (hm.strict_of_generic hg) hm'

end Median

/-! ## 3. Schulze and ranked pairs (Article 18) -/

section Schulze

variable {α : Type*} (d : α → α → ℝ)

/-- A **beatpath of strength at least `k`** from `a` to `b`: a chain of options, each beating the next by a margin of
at least `k` (`d x y` is the margin of `x` over `y`). -/
def PathAtLeast (k : ℝ) (a b : α) : Prop := Relation.TransGen (fun x y => k ≤ d x y) a b

/-- **The Schulze relation**: `a` beats `b` when, at some strength `k`, a beatpath of strength `k` leads from `a` to
`b` and none from `b` to `a` (equivalently, the strongest path from `a` to `b` is stronger than the strongest path back,
with no strengths to compute). -/
def Schulze (a b : α) : Prop := ∃ k, PathAtLeast d k a b ∧ ¬ PathAtLeast d k b a

variable {d}

/-- A path strong at `k'` is strong at every `k ≤ k'`. -/
theorem PathAtLeast.mono {k k' : ℝ} (hk : k ≤ k') {a b : α} (h : PathAtLeast d k' a b) :
    PathAtLeast d k a b := by
  unfold PathAtLeast at h ⊢
  induction h with
  | single hab => exact Relation.TransGen.single (le_trans hk hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (le_trans hk hbc)

/-- No option beats itself under Schulze. -/
theorem schulze_irrefl (a : α) : ¬ Schulze d a a := fun ⟨_, h1, h2⟩ => h2 h1

/-- **The Schulze relation is transitive** (every margin function). -/
theorem schulze_trans {a b c : α} (hab : Schulze d a b) (hbc : Schulze d b c) : Schulze d a c := by
  obtain ⟨k1, p1, n1⟩ := hab
  obtain ⟨k2, p2, n2⟩ := hbc
  rcases le_total k1 k2 with h | h
  · refine ⟨k1, Relation.TransGen.trans p1 (p2.mono h), fun hca => n1 ?_⟩
    exact Relation.TransGen.trans (p2.mono h) hca
  · refine ⟨k2, Relation.TransGen.trans (p1.mono h) p2, fun hca => n2 ?_⟩
    exact Relation.TransGen.trans hca (p1.mono h)

/-- The Schulze relation is asymmetric. -/
theorem schulze_asymm {a b : α} (hab : Schulze d a b) : ¬ Schulze d b a :=
  fun hba => schulze_irrefl a (schulze_trans hab hba)

/-- **Some option is unbeaten under Schulze** (finitely many options): a transitive, irreflexive relation on a finite
set has a maximal element, so the Schulze winner exists for every margin function. -/
theorem schulze_unbeaten_exists [Finite α] [Nonempty α] : ∃ c, ∀ x, ¬ Schulze d x c := by
  have : IsTrans α (Schulze d) := ⟨fun _ _ _ => schulze_trans⟩
  have : Std.Irrefl (Schulze d) := ⟨schulze_irrefl⟩
  have wf : WellFounded (Schulze d) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨c, -, hc⟩ := wf.has_min Set.univ Set.univ_nonempty
  exact ⟨c, fun x => hc x (Set.mem_univ x)⟩

/-- With antisymmetric margins, every beatpath into a Condorcet winner has strength at most zero. -/
theorem path_into_winner_le {c : α} (hanti : ∀ x y, d y x = - d x y) (hc : ∀ x, x ≠ c → 0 < d c x) {k : ℝ}
    {y : α} (h : PathAtLeast d k y c) : k ≤ 0 := by
  obtain ⟨z, -, h1⟩ := Relation.TransGen.tail'_iff.1 h
  by_cases hz : z = c
  · subst hz
    have := hanti z z
    linarith
  · have := hc z hz
    have := hanti c z
    linarith

/-- **Schulze elects a Condorcet winner** (Article 18(1); margins antisymmetric, `d y x = - d x y`). If `c` beats
every other option by a positive margin, then `c` beats every other option under Schulze and nothing beats `c`. -/
theorem schulze_condorcet {c : α} (hanti : ∀ x y, d y x = - d x y) (hc : ∀ x, x ≠ c → 0 < d c x) :
    (∀ x, x ≠ c → Schulze d c x) ∧ ∀ x, ¬ Schulze d x c := by
  refine ⟨fun x hx => ⟨d c x, Relation.TransGen.single le_rfl, fun h => ?_⟩, fun x ⟨k, h1, h2⟩ => ?_⟩
  · have := path_into_winner_le hanti hc h
    have := hc x hx
    linarith
  · have hk := path_into_winner_le hanti hc h1
    by_cases hx : x = c
    · subst hx
      exact h2 h1
    · exact h2 (Relation.TransGen.single (by have := hc x hx; linarith))

open WeightedVoting (wfor WMaj)

/-- The **weighted margin** of `x` over `y`: the standing preferring `x` minus the standing preferring `y`. -/
noncomputable def wmargin {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : WeightedVoting.Profile ι α) (x y : α) : ℝ :=
  wfor w P x y - wfor w P y x

/-- **Schulze on margins weighted by standing elects the weighted Condorcet winner** (Articles 16 and 18(1)): if a
weighted majority prefers `c` to each other option, `c` beats every other option under Schulze and nothing beats
it. -/
theorem schulze_condorcet_weighted {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : WeightedVoting.Profile ι α) {c : α}
    (hc : ∀ x, x ≠ c → WMaj w P c x) :
    (∀ x, x ≠ c → Schulze (wmargin w P) c x) ∧ ∀ x, ¬ Schulze (wmargin w P) x c :=
  schulze_condorcet (fun x y => by unfold wmargin; ring) fun x hx => by
    have := hc x hx
    unfold WMaj at this
    unfold wmargin
    linarith

/-- **The ranked-pairs property of a locked set** `L` (margins `d`): only pairs with a positive margin are locked; the
locked pairs form no cycle; and a pair with a positive margin is left unlocked only if, when its turn came, the pairs
locked with a margin at least as large already led back from its loser to its winner. This is what the ranked-pairs
procedure (lock the pairs in decreasing order of margin, skipping any pair that would close a cycle) produces; the
procedure itself is not formalized here. -/
structure RankedPairsLock (d : α → α → ℝ) (L : α → α → Prop) : Prop where
  pos : ∀ a b, L a b → 0 < d a b
  acyclic : ∀ a, ¬ Relation.TransGen L a a
  greedy : ∀ a b, 0 < d a b → ¬ L a b → Relation.TransGen (fun x y => L x y ∧ d a b ≤ d x y) b a

/-- **Ranked pairs elects a Condorcet winner** (Article 18(1); margins antisymmetric). For every locked set with the
ranked-pairs property, a Condorcet winner `c` is locked over every other option and no option is locked over `c`, so
`c` heads the locked ranking. -/
theorem rankedPairs_condorcet {L : α → α → Prop} (hL : RankedPairsLock d L) {c : α}
    (hanti : ∀ x y, d y x = - d x y) (hc : ∀ x, x ≠ c → 0 < d c x) :
    (∀ x, x ≠ c → L c x) ∧ ∀ x, ¬ L x c := by
  have hin : ∀ x, ¬ L x c := fun x hx => by
    have := hL.pos x c hx
    by_cases h : x = c
    · subst h
      have := hanti x x
      linarith
    · have := hc x h
      have := hanti c x
      linarith
  refine ⟨fun x hx => by_contra fun hn => ?_, hin⟩
  obtain ⟨z, -, h⟩ := Relation.TransGen.tail'_iff.1 (hL.greedy c x (hc x hx) hn)
  exact hin z h.1

end Schulze

namespace Models

/-- Margins on three options in a Condorcet cycle: `0` over `1` by 3, `1` over `2` by 2, `2` over `0` by 1. -/
def dCyc : Fin 3 → Fin 3 → ℝ := ![![0, 3, -1], ![-3, 0, 2], ![1, -2, 0]]

/-- Ranked pairs locks `0 > 1` and `1 > 2` and skips `2 > 0`. -/
def lCyc (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- **The ranked-pairs property is satisfiable** (model, a Condorcet cycle): the lock `0 > 1 > 2` has it. -/
theorem rp_lock : RankedPairsLock dCyc lCyc := by
  refine ⟨fun a b h => ?_, fun a h => ?_, fun a b hd hn => ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [dCyc]
  · have key : ∀ x y, Relation.TransGen lCyc x y → x < y := fun x y hxy => by
      induction hxy with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl a (key a a h)
  · have key : a = 2 ∧ b = 0 := by
      fin_cases a <;> fin_cases b <;> simp [dCyc, lCyc] at hd hn ⊢ <;> norm_num at hd
    obtain ⟨rfl, rfl⟩ := key
    refine Relation.TransGen.tail (b := (1 : Fin 3)) (Relation.TransGen.single ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩)
      ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩ <;> norm_num [dCyc]

end Models

/-! ## 4. One vote per polity depends on borders (Article I1(5)) -/

section Polities

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Members of polity `k` (under the borders `π`) voting `b`. -/
def votesIn (π : ι → κ) (v : ι → Bool) (b : Bool) (k : κ) : ℕ := (univ.filter fun i => π i = k ∧ v i = b).card

/-- Polities whose members vote yes by a strict majority. -/
def politiesFor (π : ι → κ) (v : ι → Bool) : ℕ :=
  (univ.filter fun k => votesIn π v false k < votesIn π v true k).card

/-- Polities whose members vote no by a strict majority. -/
def politiesAgainst (π : ι → κ) (v : ι → Bool) : ℕ :=
  (univ.filter fun k => votesIn π v true k < votesIn π v false k).card

/-- **One vote per polity**: the measure passes when more polities vote yes than no. -/
def PolityPasses (π : ι → κ) (v : ι → Bool) : Prop := politiesAgainst π v < politiesFor π v

/-- The beings' head count: more beings vote yes than no. It does not mention borders. -/
def BeingsPass (v : ι → Bool) : Prop :=
  (univ.filter fun i => v i = false).card < (univ.filter fun i => v i = true).card

/-- Borders `π₂` split those of `π₁`: beings in one polity under `π₂` share a polity under `π₁`. -/
def Splits (π₂ : ι → κ) (π₁ : ι → κ) : Prop := ∀ i j, π₂ i = π₂ j → π₁ i = π₁ j

/-- The borders that put every yes-voter in one polity and every no-voter in a polity of its own. -/
def yesBloc (v : ι → Bool) (i : ι) : Option ι := if v i = true then none else some i

/-- The borders that give every being its own polity. -/
def singletons (i : ι) : Option ι := some i

theorem card_filter_eq_and {p : ι → Prop} [DecidablePred p] (i : ι) :
    (univ.filter fun j => j = i ∧ p j).card = if p i then 1 else 0 := by
  have e : (univ.filter fun j => j = i ∧ p j) = if p i then {i} else ∅ := by
    ext j
    by_cases h : p i <;> by_cases hj : j = i
    · subst hj; simp [h]
    · simp [h, hj]
    · subst hj; simp [h]
    · simp [h, hj]
  rw [e]
  split_ifs <;> simp

theorem votesIn_singletons (v : ι → Bool) (b : Bool) (i : ι) :
    votesIn singletons v b (some i) = if v i = b then 1 else 0 := by
  unfold votesIn singletons
  simp only [Option.some.injEq]
  exact card_filter_eq_and i

theorem votesIn_singletons_none (v : ι → Bool) (b : Bool) : votesIn (singletons (ι := ι)) v b none = 0 := by
  unfold votesIn singletons
  simp

theorem votesIn_yesBloc_some (v : ι → Bool) (b : Bool) (i : ι) :
    votesIn (yesBloc v) v b (some i) = if v i = false ∧ b = false then 1 else 0 := by
  unfold votesIn
  have e : (univ.filter fun j => yesBloc v j = some i ∧ v j = b) =
      univ.filter fun j => j = i ∧ (v j = false ∧ b = false) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, yesBloc]
    cases hj : v j <;> cases b <;> simp [hj]
  rw [e]
  exact card_filter_eq_and i

theorem votesIn_yesBloc_none (v : ι → Bool) (b : Bool) :
    votesIn (yesBloc v) v b none = if b = true then (univ.filter fun i => v i = true).card else 0 := by
  unfold votesIn
  cases b
  · simp only [Bool.false_eq_true, ite_false, card_eq_zero]
    ext j
    simp only [yesBloc, Finset.notMem_empty, iff_false]
    cases hj : v j <;> simp
  · simp only [ite_true]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, yesBloc]
    cases hj : v j <;> simp [hj]

omit [DecidableEq ι] in
/-- Counting over the polity labels `Option ι`: the empty label and one label per being. -/
theorem card_filter_option (P : Option ι → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P none then 1 else 0) + (univ.filter fun i => P (some i)).card := by
  rw [card_filter, card_filter, Fintype.sum_option]

/-- **Splitting one polity flips one vote per polity** (Article I1(5)). If more beings vote yes than no and at least
two vote no, then under the borders `yesBloc v` (the yes-voters form one polity, each no-voter its own) one vote per
polity rejects the measure, by `#no` polities against one; splitting the yes-voters' polity into its members
(`singletons`, which split `yesBloc v`) makes it pass, by `#yes` polities against `#no`. The beings' own head count
(`BeingsPass`) passes throughout: it does not mention borders. So a rule giving each polity one vote makes the verdict
depend on where the borders run, which the one contract does not (`International.value_by_polity`). -/
theorem polity_split_flips (v : ι → Bool) (hN : 2 ≤ (univ.filter fun i => v i = false).card)
    (hY : BeingsPass v) :
    politiesFor (yesBloc v) v < politiesAgainst (yesBloc v) v ∧ PolityPasses singletons v ∧
      Splits singletons (yesBloc v) ∧ BeingsPass v := by
  have hYpos : 0 < (univ.filter fun i => v i = true).card := lt_of_le_of_lt (Nat.zero_le _) hY
  refine ⟨?_, ?_, fun i j h => by simp only [singletons, Option.some.injEq] at h; rw [h], hY⟩
  · have hfor : politiesFor (yesBloc v) v = 1 := by
      unfold politiesFor
      rw [card_filter_option]
      have e : (univ.filter fun i => votesIn (yesBloc v) v false (some i) <
          votesIn (yesBloc v) v true (some i)) = ∅ := by
        ext i
        simp [votesIn_yesBloc_some]
      rw [e, votesIn_yesBloc_none, votesIn_yesBloc_none]
      simp [hYpos]
    have hag : politiesAgainst (yesBloc v) v = (univ.filter fun i => v i = false).card := by
      unfold politiesAgainst
      rw [card_filter_option]
      have e : (univ.filter fun i => votesIn (yesBloc v) v true (some i) <
          votesIn (yesBloc v) v false (some i)) = univ.filter fun i => v i = false := by
        ext i
        cases h : v i <;> simp [votesIn_yesBloc_some, h]
      rw [e, votesIn_yesBloc_none, votesIn_yesBloc_none]
      simp
    omega
  · unfold PolityPasses politiesFor politiesAgainst
    rw [card_filter_option, card_filter_option]
    simp only [votesIn_singletons_none, votesIn_singletons, lt_irrefl, ite_false]
    have e1 : (univ.filter fun i : ι => (if v i = false then 1 else 0) < (if v i = true then 1 else 0)).card =
        (univ.filter fun i => v i = true).card := by
      congr 1; ext i; cases h : v i <;> simp [h]
    have e2 : (univ.filter fun i : ι => (if v i = true then 1 else 0) < (if v i = false then 1 else 0)).card =
        (univ.filter fun i => v i = false).card := by
      congr 1; ext i; cases h : v i <;> simp [h]
    rw [e1, e2]
    simpa [BeingsPass] using hY

end Polities


end Lex.VotingMath
