/-
Lex.Review6: defects found by an outside review of 13 December 2026, and the corrected results.

1. **Liability rules against property rules with a court that can err both ways** (Civil Article V4(5)). The cited
   `CivilGapsII.liability_le_of_err_le` lets the court only overvalue. With an award `D` that may lie on either side of
   the holder's value `vA`:
   - `lossAward`: the loss under the liability rule (a taker valuing the right between the award and `vA` takes when
     the award is below `vA`, and abstains when the award is above `vA` although it values the right more);
     `lossAward_over` checks that for `D = vA + ε`, `ε ≥ 0`, it is the loss of `CivilGapsII.lossLiability`;
   - `liability_le_all_iff`: the liability rule loses no more than the property rule for every taker exactly when the
     court never undervalues and overvalues by no more than the cost of bargaining (`vA ≤ D ≤ vA + t`);
   - `undervaluation_loses`: any undervaluation loses strictly more for some taker, whatever the cost of bargaining;
     `undervaluation_example`: the reviewer's instance `vA = 100`, `vB = 92`, `D = 90`, `t = 15` (8 against 0).

2. **The royalty band of a compulsory licence** (Civil Article V70(2)).
   - `band_nonneg_iff`: a royalty that is not negative and keeps both inventions made exists exactly when the pair is
     worth its combined cost and the improvement its own (`c₁ + c₂ ≤ v₁ + v₂`, `c₂ ≤ v₂`);
   - `band_empty_example`: the reviewer's instance `c₁ = 100`, `v₁ = 30`, `c₂ = 50`, `v₂ = 90`: no royalty does.

3. **Fraud on a victim of lower standing at the boundary** (Civil Article V40(2)(b), and the consent defects that
   refer to it). `CopiesPair.enforcement_superior` needs the strict inequality; the text says "no more than".
   - `enforcement_superior_le`: for any event (not only the states where the perpetrator is bad), with the victim of
     strictly lower standing, a positive gain, the victim under enforcement no worse off than the perpetrator without
     it, and the weighted loss at most the weighted gain, enforcement is superior: at equality the excess is positive,
     and a strictly concave chooser decides; `enforcement_superior_le_copies`, the same in copy counts, with
     voidability not justified where enforcement is feasible;
   - `boundary_util_tie`: at equality the utilitarian (weights `ch y`, `ch x`) is indifferent, so "the utilitarian
     strictly" holds only where the inequality is strict.

4. **A cap on a user's loss and its care** (Civil Article V171(2)). `cap_keeps_care_iff`: a user whose care lowers the
   chance of a loss `L` by `Δ ≥ 0` at a cost `c` takes it under a cap `K` exactly when `c ≤ Δ L` and `c ≤ Δ K`;
   `cap_removes_care`: a cap below `c/Δ` removes care worth taking.

5. **A fairly priced cut under a shock common to all** (Civil Articles V132, V150, V171(2)). `Contract.Cut` holds every
   non-beneficiary's welfare fixed state by state. `correlated_cut_example`: two equally likely states; the debtor at
   16 and 9 without the cut, 14 and 11 with it (floor 11); the creditor at 10 and 10 without, 12 and 8 with. Every
   field of a cut holds for the debtor, both means are unchanged, the total is unchanged in each state, but the
   creditor bears the cut in the bad state, and the cautious chooser `min(·, 9)` strictly prefers no cut (18 against
   35/2).

6. **Excluding a tort debt from discharge where it deters nothing** (Civil Article V151(1)).
   `nonDeterring_discharge_superior`: where discharge changes no care, the two laws differ only by the part `u ≥ 0` of
   the harm the injurer's reach leaves uncovered, which discharge moves from the injurer to the victim; where the
   injurer, having paid in full, would end no higher than the victim bearing the shortfall, discharge is superior
   (every chooser weakly, a cautious chooser strictly; `Contract.transfer_superior`). `nonDeterring_exclusion_superior`:
   where the injurer, having paid, stays no lower than the victim, the exclusion is superior.

Imports `Lex.CopiesPair` and `Lex.IPII` only.
-/
import Lex.CopiesPair
import Lex.IPII

open Finset Filter

namespace Review6

open Lex

/-! ## 1. Liability and property rules with two-sided error (Article V4(5)) -/

section LiabilityProperty

/-- The loss under a property rule (as `CivilGapsII.lossProperty`): the holder values the right at `vA`, the taker at
`vB`, and bargaining costs `t ≥ 0`. -/
noncomputable def lossProp (vA vB t : ℝ) : ℝ := min (max (vB - vA) 0) t

/-- The loss under a liability rule with the court's award `D`, on either side of the holder's value `vA`: a taker
that values the right at `vB` takes it exactly when `D < vB`. Where `D < vB < vA` it takes a right worth more to the
holder (loss `vA − vB`); where `vA < vB < D` it abstains from a right worth more to it (loss `vB − vA`). -/
noncomputable def lossAward (vA vB D : ℝ) : ℝ :=
  if vB < vA ∧ D < vB then vA - vB else if vA < vB ∧ vB < D then vB - vA else 0

/-- **With an overvaluation `ε ≥ 0` the loss is that of `CivilGapsII.lossLiability`.** -/
theorem lossAward_over {vA vB ε : ℝ} (hε : 0 ≤ ε) :
    lossAward vA vB (vA + ε) = if vA < vB ∧ vB < vA + ε then vB - vA else 0 := by
  unfold lossAward
  rw [ite_eq_right (show ¬ (vB < vA ∧ vA + ε < vB) from fun h => by linarith [h.1, h.2])]

/-- The liability rule never loses a negative amount. -/
theorem lossAward_nonneg (vA vB D : ℝ) : 0 ≤ lossAward vA vB D := by
  unfold lossAward
  split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h2.1]
  · exact le_rfl

/-- **Exactly when the liability rule loses no more for every taker** (Article V4(5), corrected). With bargaining
cost `t ≥ 0`, `lossAward vA vB D ≤ lossProp vA vB t` for every taker's value `vB` exactly when the court never
undervalues and overvalues by at most the cost of bargaining: `vA ≤ D ≤ vA + t`. -/
theorem liability_le_all_iff {vA D t : ℝ} (ht : 0 ≤ t) :
    (∀ vB, lossAward vA vB D ≤ lossProp vA vB t) ↔ vA ≤ D ∧ D ≤ vA + t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hD'
      have hD : D < vA := not_le.mp hD'
      have k := h ((D + vA) / 2)
      unfold lossAward lossProp at k
      rw [ite_eq_left (show (D + vA) / 2 < vA ∧ D < (D + vA) / 2 from ⟨by linarith, by linarith⟩),
        max_eq_right (show (D + vA) / 2 - vA ≤ 0 by linarith), min_eq_left ht] at k
      linarith
    · by_contra hD'
      have hD : vA + t < D := not_le.mp hD'
      have k := h ((vA + t + D) / 2)
      unfold lossAward lossProp at k
      rw [ite_eq_right (show ¬ ((vA + t + D) / 2 < vA ∧ D < (vA + t + D) / 2) from fun hh => by linarith [hh.1]),
        ite_eq_left (show vA < (vA + t + D) / 2 ∧ (vA + t + D) / 2 < D from ⟨by linarith, by linarith⟩),
        max_eq_left (show (0 : ℝ) ≤ (vA + t + D) / 2 - vA by linarith),
        min_eq_right (show t ≤ (vA + t + D) / 2 - vA by linarith)] at k
      linarith
  · rintro ⟨h1, h2⟩ vB
    unfold lossAward lossProp
    split_ifs with hA hB
    · linarith [hA.1, hA.2]
    · rw [max_eq_left (by linarith [hB.1])]
      exact le_min le_rfl (by linarith [hB.2])
    · exact le_min (le_max_right _ _) ht

/-- **Any undervaluation loses strictly more for some taker**, whatever the cost of bargaining: a taker valuing the
right between the award and the holder's value takes it, which the property rule never lets happen. -/
theorem undervaluation_loses {vA D t : ℝ} (hD : D < vA) :
    ∃ vB, lossProp vA vB t < lossAward vA vB D := by
  refine ⟨(D + vA) / 2, ?_⟩
  unfold lossAward lossProp
  rw [ite_eq_left (show (D + vA) / 2 < vA ∧ D < (D + vA) / 2 from ⟨by linarith, by linarith⟩),
    max_eq_right (show (D + vA) / 2 - vA ≤ 0 by linarith)]
  have : min (0 : ℝ) t ≤ 0 := min_le_left _ _
  linarith

/-- **The reviewer's instance.** Holder 100, taker 92, award 90 (an undervaluation of 10), bargaining cost 15: the
error is below the cost of bargaining, yet the liability rule loses 8 and the property rule nothing. -/
theorem undervaluation_example : lossAward 100 92 90 = 8 ∧ lossProp 100 92 15 = 0 := by
  unfold lossAward lossProp
  norm_num [min_def, max_def]

end LiabilityProperty

/-! ## 2. The royalty band (Article V70(2)) -/

section Band

/-- **A royalty that is not negative and keeps both inventions made exists exactly when the pair is worth its combined
cost and the improvement its own** (Article V70(2), corrected; `IPII.royalty_band_iff`). -/
theorem band_nonneg_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ ρ, 0 ≤ ρ ∧ IPII.BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ)) ↔ c₁ + c₂ ≤ v₁ + v₂ ∧ c₂ ≤ v₂ := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    have := IPII.royalty_band_iff.1 h
    exact ⟨by linarith [this.1, this.2], by linarith [this.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v₂ - c₂, by linarith, IPII.royalty_band_iff.2 ⟨by linarith, le_rfl⟩⟩

/-- **The reviewer's instance: the band is empty.** The pioneer costs 100 and earns 30 alone; the improvement costs
50 and earns 90. No royalty keeps both made (it would have to be at least 70 and at most 40). -/
theorem band_empty_example : ¬ ∃ ρ, IPII.BothMade 100 50 (30 + ρ) (90 - ρ) := by
  rw [IPII.royalty_band_nonempty_iff]
  norm_num

end Band

/-! ## 3. Fraud on a victim of lower standing, at the boundary (Article V40(2)(b)) -/

section Fraud

open Lex.CopiesPair

variable {W : World} {C : Contract W}
variable {lE lV : C.Law} {E : C.State → Prop} {x y : W.Being} {vE pE lose take : ℝ}

/-- **Enforcement superior at the boundary too** (any event `E`). For a pair moved on `E` (voidability `lV` restores
to the victim `y` what enforcement `lE` moves to the perpetrator `x`), with the victim of strictly lower standing
(`ch y < ch x`), a positive gain `take ≤ lose`, the victim under enforcement no worse off than the perpetrator without
it (`pE − take ≤ vE`), and the weighted loss at most the weighted gain (`ch y · lose ≤ ch x · take`): enforcement is
superior. At equality the victim's loss exceeds the gain, so the victim without the agreement ends above the
perpetrator under it (the excess is positive), and a strictly concave chooser strictly prefers enforcement. -/
theorem enforcement_superior_le (h : PairOn C lV lE E y x vE pE lose take) (hch : C.chance y < C.chance x)
    (htake : 0 < take) (hng : take ≤ lose) (hpoor : pE - take ≤ vE)
    (hle : C.chance y * lose ≤ C.chance x * take) : C.Superior lE lV := by
  have hy := C.chance_pos y
  have hx := C.chance_pos x
  have hstrict : C.chance y * (lose - max (vE + lose - pE) 0) < C.chance x * take := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · have : C.chance y * (lose - max (vE + lose - pE) 0) ≤ C.chance y * lose :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_right (vE + lose - pE) 0]) hy.le
      linarith
    · have hgt : take < lose := by
        by_contra hc'
        have hc : lose ≤ take := not_lt.mp hc'
        have : C.chance y * lose < C.chance x * take := by
          calc C.chance y * lose ≤ C.chance y * take := mul_le_mul_of_nonneg_left hc hy.le
            _ < C.chance x * take := mul_lt_mul_of_pos_right hch htake
        linarith
      have hm : 0 < max (vE + lose - pE) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have : C.chance y * (lose - max (vE + lose - pE) 0) < C.chance y * lose :=
        mul_lt_mul_of_pos_left (by linarith) hy
      linarith
  refine h.exact.2.2.2.2 ⟨Or.inr ⟨by linarith, ?_⟩, ?_⟩
  · rw [max_eq_right (show pE - (vE + lose) ≤ 0 by linarith), sub_zero]
    exact hle
  · rintro (h0 | ⟨-, hle'⟩)
    · have : 0 < C.chance x * take := mul_pos hx htake
      linarith
    · linarith

/-- **The same in copy counts** (Article V40(2)(b) as corrected): a victim whose lineage has more copies than the
perpetrator's, a positive gain no larger than the loss, the victim under enforcement no worse off than the
perpetrator without it, and `copies x · lose ≤ copies y · take`: enforcement is superior, and voidability is not
justified where enforcement is feasible. -/
theorem enforcement_superior_le_copies (h : PairOn C lV lE E y x vE pE lose take)
    (hxk : W.kind x ≠ .animal) (hyk : W.kind y ≠ .animal) (hk : copies x < copies y)
    (htake : 0 < take) (hng : take ≤ lose) (hpoor : pE - take ≤ vE)
    (hle : (copies x : ℝ) * lose ≤ (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    C.Superior lE lV ∧ ¬ C.Justified lV := by
  have hch : C.chance y < C.chance x := (chance_lt_iff_copies_gt hyk hxk).2 hk
  have hle' : C.chance y * lose ≤ C.chance x * take := (chance_le_iff_copies hyk hxk).2 hle
  have hs := enforcement_superior_le h hch htake hng hpoor hle'
  exact ⟨hs, Contract.not_justified_of_superior hlE hs⟩

/-- **At equality the utilitarian is indifferent.** On the event, the chance-weighted sum changes by
`ch y · lose − ch x · take`, which is zero when the weighted loss equals the weighted gain: "the utilitarian strictly"
holds only where the inequality is strict. -/
theorem boundary_util_tie (hEq : C.chance y * lose = C.chance x * take) :
    C.chance y * ((vE + lose) - vE) + C.chance x * ((pE - take) - pE) = 0 := by
  linear_combination hEq

end Fraud

/-! ## 4. A cap on a user's loss and its care (Article V171(2)) -/

section Cap

/-- **Care under a cap.** A user whose care costs `c` and lowers the chance of a loss `L` by `Δ ≥ 0` bears, under a cap
`K`, at most `K` of it; it takes the care exactly when `c ≤ Δ · min L K`, that is when the care is worth taking
uncapped (`c ≤ Δ L`) and the cap is no lower than `c/Δ` (`c ≤ Δ K`). -/
theorem cap_keeps_care_iff {Δ L K c : ℝ} (hΔ : 0 ≤ Δ) :
    c ≤ Δ * min L K ↔ c ≤ Δ * L ∧ c ≤ Δ * K := by
  rcases le_total L K with h | h
  · rw [min_eq_left h]
    exact ⟨fun hc => ⟨hc, hc.trans (mul_le_mul_of_nonneg_left h hΔ)⟩, fun hc => hc.1⟩
  · rw [min_eq_right h]
    exact ⟨fun hc => ⟨hc.trans (mul_le_mul_of_nonneg_left h hΔ), hc⟩, fun hc => hc.2⟩

/-- **A cap below `c/Δ` removes care worth taking**: where `Δ K < c ≤ Δ L`, the care pays uncapped and is not taken
under the cap. -/
theorem cap_removes_care {Δ L K c : ℝ} (hΔ : 0 ≤ Δ) (hK : Δ * K < c) (hL : c ≤ Δ * L) :
    c ≤ Δ * L ∧ ¬ c ≤ Δ * min L K := by
  refine ⟨hL, fun hc => ?_⟩
  have := ((cap_keeps_care_iff hΔ).1 hc).2
  linarith

end Cap

/-! ## 5. A fairly priced cut under a common shock (Articles V132, V150, V171(2)) -/

section Correlated

/-- **A cut whose cost the creditor bears in the bad state can lose for a cautious chooser.** Two equally likely
states (boom, bust). Without the cut the debtor is at 16 and 9 and the creditor at 10 and 10; with it the debtor is
at 14 and 11 (floor 11) and the creditor at 12 and 8. The debtor is at or above its floor in each state with the cut,
gains only in the state where the cut leaves it at the floor, and keeps its mean; the creditor keeps its mean; the
total is the same in each state. Only `Contract.Cut.others` fails: the creditor's welfare moves state by state. The
cautious chooser `min(·, 9)` values no cut at 18 and the cut at 35/2. -/
theorem correlated_cut_example :
    (11 ≤ (14 : ℝ) ∧ 11 ≤ (11 : ℝ)) ∧ ((16 : ℝ) ≥ 14 ∧ (9 : ℝ) < 11) ∧
    ((16 : ℝ) + 9) / 2 = (14 + 11) / 2 ∧ ((10 : ℝ) + 10) / 2 = (12 + 8) / 2 ∧
    (16 : ℝ) + 10 = 14 + 12 ∧ (9 : ℝ) + 10 = 11 + 8 ∧
    ((min (16 : ℝ) 9 + min 10 9) + (min (9 : ℝ) 9 + min 10 9)) / 2 = 18 ∧
    ((min (14 : ℝ) 9 + min 12 9) + (min (11 : ℝ) 9 + min 8 9)) / 2 = 35 / 2 ∧
    (35 / 2 : ℝ) < 18 := by
  norm_num [min_def]

end Correlated

/-! ## 6. Discharge of a tort debt that deters nothing (Article V151(1)) -/

section Discharge

variable {W : World} {C : Contract W}

/-- **Discharge superior where it deters nothing and the injurer is the worse off** (every chooser weakly, a cautious
chooser strictly; `Contract.transfer_superior`). Under the exclusion `lX` the injurer `i` pays the whole harm; under
discharge `lD` care is the same and the part `u s ≥ 0` its reach leaves uncovered stays with the victim `v`. Where the
victim, bearing it, stays no lower than the injurer that paid it (`hmeans`), with equal chances, and some state
carries a positive `u` that leaves the victim at least at the injurer's new level, discharge is superior. -/
theorem nonDeterring_discharge_superior {lX lD : C.Law} {v i : W.Being} {u : C.State → ℝ} (hvi : v ≠ i)
    (hch : C.chance v = C.chance i)
    (hv : ∀ s, C.welfare lD s v = C.welfare lX s v - u s) (hi : ∀ s, C.welfare lD s i = C.welfare lX s i + u s)
    (hu : ∀ s, 0 ≤ u s) (hmeans : ∀ s, C.welfare lX s i ≤ C.welfare lX s v - u s)
    (hrest : ∀ s b, b ≠ v → b ≠ i → C.welfare lX s b ≤ C.welfare lD s b)
    (hpos : ∃ s, 0 < u s ∧ C.welfare lX s i + u s ≤ C.welfare lX s v - u s) : C.Superior lD lX :=
  Contract.transfer_superior hvi hch hv hi hu hmeans hrest hpos

/-- **The exclusion superior where it deters nothing and the injurer stays the better off**: the same with the roles
reversed (under the exclusion the injurer pays the victim the uncovered part `u s`). -/
theorem nonDeterring_exclusion_superior {lX lD : C.Law} {v i : W.Being} {u : C.State → ℝ} (hvi : i ≠ v)
    (hch : C.chance i = C.chance v)
    (hi : ∀ s, C.welfare lX s i = C.welfare lD s i - u s) (hv : ∀ s, C.welfare lX s v = C.welfare lD s v + u s)
    (hu : ∀ s, 0 ≤ u s) (hmeans : ∀ s, C.welfare lD s v ≤ C.welfare lD s i - u s)
    (hrest : ∀ s b, b ≠ i → b ≠ v → C.welfare lD s b ≤ C.welfare lX s b)
    (hpos : ∃ s, 0 < u s ∧ C.welfare lD s v + u s ≤ C.welfare lD s i - u s) : C.Superior lX lD :=
  Contract.transfer_superior hvi hch hi hv hu hmeans hrest hpos

end Discharge

end Review6
