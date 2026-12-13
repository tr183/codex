/-
Lex.CorrelatedBenches: the size of a bench whose judges' errors are dependent (Article K11(5) of Chapter 2, with
Articles K11(2), K15 and K16 where they use the fall in wrong decisions that more judges bring). Imports only core
modules: `Lex.Adjudication` (the correlated bench `Adjudication.corrRight`, Ladha's model) and `Lex.ThreeActors`
(the court world with three individuals, for the model).

The model of dependence. With chance `ρ` the `2m + 1` judges of a bench decide as one (they share one error draw:
mistaken evidence, method, precedent, training or blind spot), each right with chance `q`; otherwise they decide
independently, and the majority is right with Condorcet's chance `Majority.jury q m`. The bench is right with chance
`corrRight ρ q m = ρ q + (1 − ρ) jury(q, m)` (`Adjudication.corrRight`) and errs with chance `corrErr ρ q m`.

What is proved.
1. Rates (clean). The gain from any larger bench over any smaller is exactly `(1 − ρ)` times the gain under
   independence (`corrRight_diff`); so is the gain from each further pair of judges (`drop_corrErr`,
   `drop_corrErr_indep`), whose closed form is `(1 − ρ) C(2m+1, m) q^(m+1) (1−q)^(m+1) (2q − 1)`
   (`drop_corrErr_eq`). For competent judges (`1/2 < q < 1`) and `ρ < 1` larger benches err strictly less
   (`corrErr_strictAnti`) and each pair is worth no more than the pair before (`corrErr_drop_antitone`).
2. The number of pairs worth their cost. `floorPairs V B ρ q` is the first `k` at which the `(k+1)`-th pair's fall in
   wrong decisions times the stake `V` is less than a pair's cost `B`: a bench of `2k + 1` is the largest whose every
   pair of judges is worth its cost (`floorPairs_spec`, `floorPairs_eq`). It always exists when judges cost something
   (`exists_not_worth`), it never rises as `ρ` rises (`floorPairs_anti`), it is `0` at `ρ = 1` (`floorPairs_one`),
   and a bench of three or more is worth its cost exactly when `B ≤ V (1 − ρ) q (1 − q) (2q − 1)`
   (`one_le_floorPairs_iff`).
3. The veil, every chooser (`Courts.Ladder`). Under progressive funding, with something at stake and judges costing
   something, for every `ρ < 1` a bench of `2n + 1` is justified exactly when `n ≥ min (floorPairs …) K`
   (`bench_size_corr`); the utilitarian's best is the floor (`util_best_corr`); a larger bench whose discounted gain is
   below its cost is never superior (`not_superior_corr`). At `ρ = 1` a bench never beats one judge
   (`no_bench_beats_one`): one judge is superior to every larger bench (`one_judge_superior`, from the general
   `fewer_superior_of_eq`), and the single judge is the only justified bench (`bench_size_copies`).
4. Model (three individuals, G3 holding: `model_badMinority`). Judges right with chance `3/4`, a pair of judges
   costing `1/50` of a wrong decision. The rates: one judge errs `1/4`, three `1/4 − (1 − ρ) 3/32` (`mass_corr`). The
   bench of three is justified and the single judge is not when `ρ = 0` (`model_rho_zero`); when `ρ = 9/10` the bench
   of three is not superior to one judge, the utilitarian strictly prefers one judge, and the single judge is
   justified (`model_rho_nine_tenths`). In rates: with independent judges the floor is four pairs, a bench of nine
   (`floor_indep_model`); at `ρ = 9/10` it is a single judge (`floor_corr_model`); three judges are worth their cost
   exactly when `ρ ≤ 59/75` (`model_three_iff`).

What is not mathematics: the value of `ρ` for a class of case (an empirical premise; Article K11(5) has the
legislature bound it on evidence), and the mixture form of the dependence (one common draw with chance `ρ`); other
forms of dependence change the closed form, not the shape of the rule in `Courts.Ladder.justified_iff`.
-/
import Lex.Adjudication
import Lex.ThreeActors

open Finset

namespace Lex.CorrelatedBenches

open Courts (drop)
open Adjudication (corrRight)

/-! ## 1. Rates under dependent errors (clean) -/

/-- The chance that a bench of `2m + 1` judges decides wrongly when with chance `ρ` its judges decide as one (each
right with chance `q`) and otherwise independently. -/
noncomputable def corrErr (ρ q : ℝ) (m : ℕ) : ℝ := 1 - corrRight ρ q m

/-- **The gain of a larger bench is discounted by `1 − ρ`** (clean; Article K11(5)): for any two bench sizes, the
difference in the chance of a right decision is `(1 − ρ)` times the difference for independent judges. -/
theorem corrRight_diff (ρ q : ℝ) (m n : ℕ) :
    corrRight ρ q n - corrRight ρ q m = (1 - ρ) * (Majority.jury q n - Majority.jury q m) := by
  unfold corrRight
  ring

/-- **The worth of each further pair of judges** (clean): the fall in wrong decisions from `2m + 1` to `2m + 3`
judges is `(1 − ρ)` times Condorcet's increment. -/
theorem drop_corrErr (ρ q : ℝ) (m : ℕ) :
    drop (corrErr ρ q) m = (1 - ρ) * (Majority.jury q (m + 1) - Majority.jury q m) := by
  unfold drop corrErr corrRight
  ring

/-- **Residual gain, against the independent bench** (clean; Article K11(5)): each pair's fall in wrong decisions is
`(1 − ρ)` times what it is for independent judges. -/
theorem drop_corrErr_indep (ρ q : ℝ) (m : ℕ) : drop (corrErr ρ q) m = (1 - ρ) * drop (corrErr 0 q) m := by
  rw [drop_corrErr, drop_corrErr]
  ring

/-- **The closed form** (clean): the `(m+1)`-th pair lowers the chance of a wrong decision by
`(1 − ρ) C(2m+1, m) q^(m+1) (1 − q)^(m+1) (2q − 1)`. -/
theorem drop_corrErr_eq (ρ q : ℝ) (m : ℕ) :
    drop (corrErr ρ q) m =
      (1 - ρ) * (((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (2 * q - 1)) := by
  rw [drop_corrErr, Majority.jury_succ_sub]
  ring

/-- With `ρ = 1` the judges always decide as one: every bench errs as one judge does (clean). -/
theorem corrErr_one (q : ℝ) (m : ℕ) : corrErr 1 q m = 1 - q := by
  simp [corrErr, corrRight]

/-- **Larger benches err strictly less while `ρ < 1`** (clean), for competent judges (`1/2 < q < 1`). -/
theorem corrErr_strictAnti {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ < 1) : StrictAnti (corrErr ρ q) :=
  strictAnti_nat_of_succ_lt fun m => by
    have h := Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 m
    have h2 := drop_corrErr ρ q m
    unfold drop at h2
    have : 0 < (1 - ρ) * (Majority.jury q (m + 1) - Majority.jury q m) := mul_pos (by linarith) h
    linarith

/-- **Each pair is worth no more than the pair before** (clean), for competent judges and `ρ ≤ 1`. -/
theorem corrErr_drop_antitone {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) :
    Antitone (drop (corrErr ρ q)) :=
  antitone_nat_of_succ_le fun m => by
    rw [drop_corrErr, drop_corrErr]
    exact mul_le_mul_of_nonneg_left (Courts.jury_inc_lt (Courts.juryLaw_jury q) hq hq1 m).le (by linarith)

/-- Each pair's fall in wrong decisions is never negative, for competent judges and `ρ ≤ 1`. -/
theorem drop_corrErr_nonneg {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) (m : ℕ) :
    0 ≤ drop (corrErr ρ q) m := by
  rw [drop_corrErr]
  exact mul_nonneg (by linarith) (Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 m).le

/-! ## 2. The number of pairs of judges worth their cost -/

/-- `floorPairs V B ρ q`: the first `k` at which the `(k+1)`-th pair of judges lowers the expected loss from wrong
decisions (stake `V` times the fall in their chance) by less than a pair's cost `B`. A bench of `2k + 1` judges is
the largest whose every pair is worth its cost (Article K11(2), with the fall of Article K11(5)). -/
noncomputable def floorPairs (V B ρ q : ℝ) : ℕ := sInf {k | V * drop (corrErr ρ q) k < B}

/-- **Some pair is not worth its cost** when judges cost something, for every stake and every `ρ`, for competent
judges. -/
theorem exists_not_worth {q B : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) (V ρ : ℝ) :
    ∃ k, V * drop (corrErr ρ q) k < B := by
  obtain ⟨k, -, hk⟩ := Courts.exists_bench_not_worth (Courts.juryLaw_jury q) hq hq1 (V := V * (1 - ρ)) hB
  refine ⟨k, ?_⟩
  rw [Courts.drop_benchErr (R := Majority.jury q)] at hk
  rw [drop_corrErr]
  convert hk using 1
  ring

/-- **What the floor is**: every pair before it is worth its cost, the pair after it is not. -/
theorem floorPairs_spec {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    (∀ j < floorPairs V B ρ q, B ≤ V * drop (corrErr ρ q) j) ∧
      V * drop (corrErr ρ q) (floorPairs V B ρ q) < B := by
  have hne : ({k | V * drop (corrErr ρ q) k < B} : Set ℕ).Nonempty := exists_not_worth hq hq1 hB V ρ
  exact ⟨fun j hj => not_lt.1 (Nat.notMem_of_lt_sInf hj), Nat.sInf_mem hne⟩

/-- **The floor is the only such number**: any `k` with every pair before it worth its cost and the next not is the
floor. -/
theorem floorPairs_eq {V B ρ q : ℝ} {k : ℕ} (hk1 : ∀ j < k, B ≤ V * drop (corrErr ρ q) j)
    (hk2 : V * drop (corrErr ρ q) k < B) : floorPairs V B ρ q = k := by
  have hne : ({k | V * drop (corrErr ρ q) k < B} : Set ℕ).Nonempty := ⟨k, hk2⟩
  refine le_antisymm (Nat.sInf_le hk2) (not_lt.1 fun hlt => ?_)
  have h1 := hk1 _ hlt
  have h2 : V * drop (corrErr ρ q) (floorPairs V B ρ q) < B := Nat.sInf_mem hne
  linarith

/-- **More dependence, fewer judges** (Article K11(5)): the number of pairs worth their cost never rises as `ρ`
rises, for competent judges, a stake `V ≥ 0` and a cost `B > 0`. -/
theorem floorPairs_anti {V B q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hV : 0 ≤ V) (hB : 0 < B) {ρ ρ' : ℝ}
    (hρρ' : ρ ≤ ρ') : floorPairs V B ρ' q ≤ floorPairs V B ρ q := by
  have h := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).2
  refine Nat.sInf_le ?_
  show V * drop (corrErr ρ' q) _ < B
  rw [drop_corrErr] at h ⊢
  have hinc := (Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 (floorPairs V B ρ q)).le
  have : V * ((1 - ρ') * (Majority.jury q (floorPairs V B ρ q + 1) - Majority.jury q (floorPairs V B ρ q))) ≤
      V * ((1 - ρ) * (Majority.jury q (floorPairs V B ρ q + 1) - Majority.jury q (floorPairs V B ρ q))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hinc) hV
  linarith

/-- **Judges who always decide as one: no pair is worth its cost** (`ρ = 1`, any cost `B > 0`). -/
theorem floorPairs_one {V B q : ℝ} (hB : 0 < B) : floorPairs V B 1 q = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
  show V * drop (corrErr 1 q) 0 < B
  rw [drop_corrErr]
  simpa using hB

/-- **With independent judges the floor is Condorcet's** (`ρ = 0`). -/
theorem floorPairs_zero_eq {V B q : ℝ} {k : ℕ}
    (hk1 : ∀ j < k, B ≤ V * (Majority.jury q (j + 1) - Majority.jury q j))
    (hk2 : V * (Majority.jury q (k + 1) - Majority.jury q k) < B) : floorPairs V B 0 q = k :=
  floorPairs_eq (fun j hj => by rw [drop_corrErr, sub_zero, one_mul]; exact hk1 j hj)
    (by rw [drop_corrErr, sub_zero, one_mul]; exact hk2)

/-- **When three judges are worth their cost** (Article K11(5)): the bench of three or more is worth its cost exactly
when the cost of a pair is at most the stake times `(1 − ρ) q (1 − q) (2q − 1)`, the discounted gain of three judges
over one. -/
theorem one_le_floorPairs_iff {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    1 ≤ floorPairs V B ρ q ↔ B ≤ V * ((1 - ρ) * (q * (1 - q) * (2 * q - 1))) := by
  have h0 : drop (corrErr ρ q) 0 = (1 - ρ) * (q * (1 - q) * (2 * q - 1)) := by
    rw [drop_corrErr_eq]
    simp
  constructor
  · intro h
    have := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).1 0 h
    rwa [h0] at this
  · intro h
    by_contra hlt
    have hz : floorPairs V B ρ q = 0 := by omega
    have := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).2
    rw [hz, h0] at this
    linarith

/-! ## 3. The veil: the bench size under dependent errors, every chooser -/

variable {W : World} {C : Contract W}

/-- **The veil's bench size under dependent errors, for every chooser** (Article K11(2) with K11(5)). In a ladder whose
rungs are pairs of judges (`lay n`: a bench of `2n + 1`), whose rate of wrong decisions is `corrErr ρ q` (judges right
with chance `1/2 < q < 1`, deciding as one with chance `ρ < 1`), under progressive funding, with something at stake
and judges costing something: a bench of `2n + 1` (`n ≤ K`) is justified exactly when `n` is at least the number of
pairs worth their cost under the discounted gain, `floorPairs stake perRung ρ q`, or the largest feasible bench. -/
theorem bench_size_corr (Lad : Courts.Ladder C) {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ < 1)
    (hE : Lad.E = corrErr ρ q) (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) {n : ℕ}
    (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ min (floorPairs Lad.stake Lad.perRung ρ q) Lad.K ≤ n := by
  obtain ⟨h1, h2⟩ := floorPairs_spec (V := Lad.stake) (ρ := ρ) hq hq1 hB
  rw [← hE] at h1 h2
  have hS : StrictAnti Lad.E := by rw [hE]; exact corrErr_strictAnti hq hq1 hρ
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact corrErr_drop_antitone hq hq1 hρ.le
  exact Courts.Ladder.justified_iff hp hS hA hV h1 h2 hn

/-- **The utilitarian's bench under dependent errors** (Article K11(3)): the expected loss from wrong decisions plus
the cost of the judges is least at the floor, for every `ρ ≤ 1`. -/
theorem util_best_corr {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) (hV : 0 ≤ V) (hB : 0 < B)
    (n : ℕ) :
    V * corrErr ρ q (floorPairs V B ρ q) + B * (floorPairs V B ρ q) ≤ V * corrErr ρ q n + B * n := by
  obtain ⟨h1, h2⟩ := floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB
  exact Courts.util_best hV (corrErr_drop_antitone hq hq1 hρ) h1 h2 n

/-- **A larger bench whose discounted gain is below its cost is never superior**, whoever pays (Article K11(5)): if
the stake times `(1 − ρ)` times the independent bench's gain is less than the cost of the added judges, the larger
bench is not superior to the smaller. -/
theorem not_superior_corr (Lad : Courts.Ladder C) {ρ q : ℝ} (hE : Lad.E = corrErr ρ q) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ Lad.K)
    (hlt : Lad.stake * ((1 - ρ) * (Majority.jury q n - Majority.jury q m)) < ((n : ℝ) - m) * Lad.perRung) :
    ¬ C.Superior (Lad.lay n) (Lad.lay m) := by
  refine (Lad.reform m n hmn hn).not_superior ?_
  rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden, hE]
  have : corrErr ρ q m - corrErr ρ q n = (1 - ρ) * (Majority.jury q n - Majority.jury q m) := by
    unfold corrErr
    rw [← corrRight_diff]
    ring
  rw [this]
  linarith

open Classical in
/-- What a being can expect under a law that leaves it at `w`, less `L` in the states `E`, valued by any `φ`. -/
theorem expect_ite_phi {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (φ : ℝ → ℝ)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect φ l b = (∑ s ∈ C.states, C.prob s) * φ w - (φ w - φ (w - L)) * Courts.mass C E b := by
  classical
  unfold Contract.expect Courts.mass
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  by_cases hs : E s b
  · simp only [hs, ite_true]
    ring
  · simp only [hs, ite_false, sub_zero]
    ring

/-- **Fewer judges are superior where more add nothing** (every chooser). In a ladder, if a bench of `2n + 1` errs
exactly as often as the smaller bench of `2m + 1` (`m < n`) and judges cost something, the smaller bench is superior:
every chooser weakly prefers it (the parties' risk is the same, the payers pay less), the utilitarian strictly. -/
theorem fewer_superior_of_eq (Lad : Courts.Ladder C) (hB : 0 < Lad.perRung) {m n : ℕ} (hmn : m < n)
    (hn : n ≤ Lad.K) (hE : Lad.E n = Lad.E m) : C.Superior (Lad.lay m) (Lad.lay n) := by
  have hm : m ≤ Lad.K := hmn.le.trans hn
  have hle : ∀ φ : ℝ → ℝ, Chooser φ → ∀ b, C.expect φ (Lad.lay n) b ≤ C.expect φ (Lad.lay m) b := by
    intro φ hφ b
    by_cases hb : b ∈ Lad.parties
    · rw [expect_ite_phi φ (Lad.party n hn · b hb), expect_ite_phi φ (Lad.party m hm · b hb),
        Lad.wrong_mass n hn b hb, Lad.wrong_mass m hm b hb, hE]
    · by_cases hj : b ∈ Lad.payers
      · unfold Contract.expect
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
        rw [Lad.payer n hn s b hj, Lad.payer m hm s b hj]
        have : (m : ℝ) * Lad.tax s b ≤ n * Lad.tax s b :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn.le) (Lad.tax_nonneg s b)
        linarith
      · unfold Contract.expect
        refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
        rw [Lad.other n hn s b hb hj, Lad.other m hm s b hb hj]
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id, ?_⟩
  · rw [Contract.value_eq, Contract.value_eq]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle φ hφ b) (C.chance_pos b).le
  · refine (Lad.reform m n hmn.le hn).eventually_value_id_sub.mono fun T hT => ?_
    rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden, hE, sub_self, zero_mul] at hT
    have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.2 (Nat.cast_lt.2 hmn)
    have := mul_pos hd hB
    linarith

/-- **With `ρ = 1`, one judge is superior to every larger bench** (every chooser; Article K11(4) and (5)): judges
who always decide as one err as one judge does, and the others cost something. -/
theorem one_judge_superior (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn0 : 0 < n) (hn : n ≤ Lad.K) : C.Superior (Lad.lay 0) (Lad.lay n) :=
  fewer_superior_of_eq Lad hB hn0 hn (by rw [hE, corrErr_one, corrErr_one])

/-- **With `ρ = 1` a bench never beats one judge** (every chooser): no bench of `2n + 1` is superior to the single
judge. -/
theorem no_bench_beats_one (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : ¬ C.Superior (Lad.lay n) (Lad.lay 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Contract.superior_irrefl _
  · refine not_superior_corr Lad hE (Nat.zero_le n) hn ?_
    have hd : (0 : ℝ) < (n : ℝ) - (0 : ℕ) := by simp [hn0]
    have := mul_pos hd hB
    simp only [sub_self, zero_mul, mul_zero]
    linarith

/-- **With `ρ = 1` the single judge is the only justified bench** (every chooser; Article K11(5)): a bench of
`2n + 1` (`n ≤ K`) is justified exactly when `n = 0`. Unlike the independent case, the contract leaves no range: a
larger bench is beaten by the single judge, whom every chooser weakly prefers. -/
theorem bench_size_copies (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 := by
  constructor
  · intro hj
    by_contra h0
    exact hj.2 _ (Lad.feasible_lay 0 (Nat.zero_le _))
      (one_judge_superior Lad hE hB (Nat.pos_of_ne_zero h0) hn)
  · rintro rfl
    refine ⟨Lad.feasible_lay 0 (Nat.zero_le _), fun l' hl' => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    exact no_bench_beats_one Lad hE hB hm

/-! ## 4. The model: three individuals, judges right with chance 3/4, a pair costing 1/50 of a wrong decision -/

section Model

open ThreeActors.Courts3 (court σB σB_nonneg disj01 eq_two court_badMinority)

/-- The luck of a case in the model with dependence `ρ`: chances `1/4 − (1 − ρ) 3/32`, `(1 − ρ) 3/32`, `3/4`. -/
noncomputable def luckC (ρ : ℝ) : Fin 3 → ℝ := ![1 / 4 - (1 - ρ) * (3 / 32), (1 - ρ) * (3 / 32), 3 / 4]

theorem luckC_pos {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) (z : Fin 3) : 0 < luckC ρ z := by
  obtain ⟨h0, h1⟩ := hρ
  fin_cases z <;> simp [luckC] <;> nlinarith

/-- **The bench model with dependent errors** (three individuals: a litigant, a taxpayer, a third untouched; one bad
actor per state). A single judge or a bench of three is feasible; the taxpayer pays `τ` for the pair. -/
noncomputable abbrev CC (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ < 1) (τ : ℝ) (hτ : 0 ≤ τ) : Contract (Worlds.humans 3) :=
  court 2 (luckC ρ) (luckC_pos hρ) ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

/-- **G3 holds in the model**: bad actors are a minority. -/
theorem model_badMinority {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) {τ : ℝ} (hτ : 0 ≤ τ) : BadMinority (CC ρ hρ τ hτ) :=
  court_badMinority _ _ _ _ _ _ _

/-- In the model a bench of `2m + 1` (`m ≤ 1`) errs with chance `corrErr ρ (3/4) m`: one judge `1/4`, three judges
`1/4 − (1 − ρ) 3/32`. -/
theorem mass_corr {ρ : ℝ} {hρ : 0 ≤ ρ ∧ ρ < 1} {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    Courts.mass (CC ρ hρ τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = corrErr ρ (3 / 4) m := by
  interval_cases m <;>
    simp [Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckC, corrErr, corrRight,
      Majority.jury_zero, Majority.jury_one] <;> ring

/-- The ladder of the model. -/
noncomputable def LC (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ < 1) (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CC ρ hρ τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := corrErr ρ (3 / 4)
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := (mass_corr hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σB τ m s 2 = -σB τ 0 s 2
    simp [σB]

theorem LC_progressive {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σB (1 / 50) 1 s 1
  simp only [σB]
  norm_num

theorem LC_stake {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).stake = 1 := by
  simp [Courts.Ladder.stake, LC]

theorem LC_perRung {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).perRung = 1 / 50 := by
  unfold Courts.Ladder.perRung
  rw [show (LC ρ hρ (1 / 50) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * ∑ s : Fin 3 × Fin 3, luckC ρ s.2 / 3 * (1 / 50) = 1 / 50
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckC]
  ring

/-- **The model's bench, every chooser, for every `0 ≤ ρ < 1`**: a single judge or a bench of three is justified
according to the floor under the discounted gain. -/
theorem model_corr_bench {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) (n : ℕ) (hn : n ≤ 1) :
    (CC ρ hρ (1 / 50) (by norm_num)).Justified n ↔ min (floorPairs 1 (1 / 50) ρ (3 / 4)) 1 ≤ n := by
  have h := bench_size_corr (LC ρ hρ (1 / 50) (by norm_num)) (ρ := ρ) (q := 3 / 4) (by norm_num) (by norm_num)
    hρ.2 rfl (LC_progressive hρ) (by rw [LC_stake]; norm_num) (by rw [LC_perRung]; norm_num) (n := n) hn
  rw [LC_stake, LC_perRung] at h
  exact h

/-- **Three judges are worth their cost in the model exactly when `ρ ≤ 59/75`** (clean). -/
theorem model_three_iff (ρ : ℝ) : 1 ≤ floorPairs 1 (1 / 50) ρ (3 / 4) ↔ ρ ≤ 59 / 75 := by
  rw [one_le_floorPairs_iff (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **Independent judges: three are justified, one is not** (every chooser; `ρ = 0`). -/
theorem model_rho_zero (n : ℕ) (hn : n ≤ 1) :
    (CC 0 ⟨le_rfl, one_pos⟩ (1 / 50) (by norm_num)).Justified n ↔ 1 ≤ n := by
  rw [model_corr_bench _ n hn]
  have h1 : 1 ≤ floorPairs 1 (1 / 50) 0 (3 / 4) := (model_three_iff 0).2 (by norm_num)
  rw [min_eq_right h1]

/-- **Judges deciding as one nine times in ten: a bench of three is not worth it** (every chooser; `ρ = 9/10`). The
bench of three is not superior to one judge, the utilitarian strictly prefers one judge, and both are justified (the
contract leaves the larger bench to the legislature, as Article K11(3) does, but the default is one judge). -/
theorem model_rho_nine_tenths :
    ¬ (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).Superior 1 0 ∧
    (∀ᶠ T in Filter.atTop, (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).value T id 1 <
      (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).value T id 0) ∧
    ∀ n ≤ 1, (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).Justified n := by
  have hρ : (0 : ℝ) ≤ 9 / 10 ∧ (9 : ℝ) / 10 < 1 := ⟨by norm_num, by norm_num⟩
  have hgain : (LC (9 / 10) hρ (1 / 50) (by norm_num)).stake *
      ((1 - 9 / 10) * (Majority.jury (3 / 4) 1 - Majority.jury (3 / 4) 0)) <
      ((1 : ℕ) - (0 : ℕ) : ℝ) * (LC (9 / 10) hρ (1 / 50) (by norm_num)).perRung := by
    rw [LC_stake, LC_perRung, Majority.jury_one, Majority.jury_zero]
    norm_num
  refine ⟨not_superior_corr (LC (9 / 10) hρ (1 / 50) (by norm_num)) rfl (Nat.zero_le 1) le_rfl hgain, ?_,
    fun n hn => ?_⟩
  · have hg := Courts.Ladder.reform_gain (Lad := LC (9 / 10) hρ (1 / 50) (by norm_num)) (Nat.zero_le 1) le_rfl
    have hb := Courts.Ladder.reform_burden (Lad := LC (9 / 10) hρ (1 / 50) (by norm_num)) (Nat.zero_le 1) le_rfl
    have h0 : corrErr (9 / 10) (3 / 4) 0 - corrErr (9 / 10) (3 / 4) 1 = 3 / 320 := by
      simp only [corrErr, corrRight, Majority.jury_one, Majority.jury_zero]
      norm_num
    have h0' : (LC (9 / 10) hρ (1 / 50) (by norm_num)).E 0 - (LC (9 / 10) hρ (1 / 50) (by norm_num)).E 1 =
        3 / 320 := h0
    rw [LC_stake, h0'] at hg
    rw [LC_perRung] at hb
    refine ((LC (9 / 10) hρ (1 / 50) (by norm_num)).reform 0 1 (Nat.zero_le 1) le_rfl).eventually_value_id_sub.mono
      fun T hT => ?_
    rw [hg, hb] at hT
    norm_num at hT
    show (CC (9 / 10) hρ (1 / 50) (by norm_num)).value T id ((LC (9 / 10) hρ (1 / 50) (by norm_num)).lay 1) <
      (CC (9 / 10) hρ (1 / 50) (by norm_num)).value T id ((LC (9 / 10) hρ (1 / 50) (by norm_num)).lay 0)
    linarith
  · rw [model_corr_bench hρ n hn]
    have h1 : floorPairs 1 (1 / 50) (9 / 10) (3 / 4) = 0 := by
      have := (model_three_iff (9 / 10)).not.2 (by norm_num)
      omega
    rw [h1]
    exact Nat.zero_le _

/-- **The floor with independent judges** (clean; `ρ = 0`, stake `1`, a pair costing `1/50`, judges right with chance
`3/4`): four pairs are worth their cost, a bench of nine. -/
theorem floor_indep_model : floorPairs 1 (1 / 50) 0 (3 / 4) = 4 := by
  refine floorPairs_eq (fun j hj => ?_) ?_
  · interval_cases j <;> rw [drop_corrErr_eq] <;> norm_num [Nat.choose]
  · rw [drop_corrErr_eq]
    norm_num [Nat.choose]

/-- **The floor at `ρ = 9/10`** (clean): no pair is worth its cost; the bench is one judge. -/
theorem floor_corr_model : floorPairs 1 (1 / 50) (9 / 10) (3 / 4) = 0 := by
  have := (model_three_iff (9 / 10)).not.2 (by norm_num)
  omega

end Model


end Lex.CorrelatedBenches
