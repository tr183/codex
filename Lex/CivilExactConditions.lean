import Lex.CopiesPair
import Lex.IPII

open Finset Filter

namespace CivilExactConditions

open Lex

section LiabilityProperty

noncomputable def lossProp (vA vB t : ℝ) : ℝ := min (max (vB - vA) 0) t

noncomputable def lossAward (vA vB D : ℝ) : ℝ :=
  if vB < vA ∧ D < vB then vA - vB else if vA < vB ∧ vB < D then vB - vA else 0

theorem lossAward_over {vA vB ε : ℝ} (hε : 0 ≤ ε) :
    lossAward vA vB (vA + ε) = if vA < vB ∧ vB < vA + ε then vB - vA else 0 := by
  unfold lossAward
  rw [ite_eq_right (show ¬ (vB < vA ∧ vA + ε < vB) from fun h => by linarith [h.1, h.2])]

theorem lossAward_nonneg (vA vB D : ℝ) : 0 ≤ lossAward vA vB D := by
  unfold lossAward
  split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h2.1]
  · exact le_rfl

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

theorem undervaluation_loses {vA D t : ℝ} (hD : D < vA) :
    ∃ vB, lossProp vA vB t < lossAward vA vB D := by
  refine ⟨(D + vA) / 2, ?_⟩
  unfold lossAward lossProp
  rw [ite_eq_left (show (D + vA) / 2 < vA ∧ D < (D + vA) / 2 from ⟨by linarith, by linarith⟩),
    max_eq_right (show (D + vA) / 2 - vA ≤ 0 by linarith)]
  have : min (0 : ℝ) t ≤ 0 := min_le_left _ _
  linarith

theorem undervaluation_example : lossAward 100 92 90 = 8 ∧ lossProp 100 92 15 = 0 := by
  unfold lossAward lossProp
  norm_num [min_def, max_def]

end LiabilityProperty

section Band

theorem band_nonneg_iff {v₁ v₂ c₁ c₂ : ℝ} :
    (∃ ρ, 0 ≤ ρ ∧ IPII.BothMade c₁ c₂ (v₁ + ρ) (v₂ - ρ)) ↔ c₁ + c₂ ≤ v₁ + v₂ ∧ c₂ ≤ v₂ := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    have := IPII.royalty_band_iff.1 h
    exact ⟨by linarith [this.1, this.2], by linarith [this.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v₂ - c₂, by linarith, IPII.royalty_band_iff.2 ⟨by linarith, le_rfl⟩⟩

theorem band_empty_example : ¬ ∃ ρ, IPII.BothMade 100 50 (30 + ρ) (90 - ρ) := by
  rw [IPII.royalty_band_nonempty_iff]
  norm_num

end Band

section Fraud

open Lex.CopiesPair

variable {W : World} {C : Contract W}
variable {lE lV : C.Law} {E : C.State → Prop} {x y : W.Being} {vE pE lose take : ℝ}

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

theorem enforcement_superior_le_copies (h : PairOn C lV lE E y x vE pE lose take)
    (hxk : W.kind x ≠ .animal) (hyk : W.kind y ≠ .animal) (hk : copies x < copies y)
    (htake : 0 < take) (hng : take ≤ lose) (hpoor : pE - take ≤ vE)
    (hle : (copies x : ℝ) * lose ≤ (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    C.Superior lE lV ∧ ¬ C.Justified lV := by
  have hch : C.chance y < C.chance x := (chance_lt_iff_copies_gt hyk hxk).2 hk
  have hle' : C.chance y * lose ≤ C.chance x * take := (chance_le_iff_copies hyk hxk).2 hle
  have hs := enforcement_superior_le h hch htake hng hpoor hle'
  exact ⟨hs, Contract.not_justified_of_superior hlE hs⟩

theorem boundary_util_tie (hEq : C.chance y * lose = C.chance x * take) :
    C.chance y * ((vE + lose) - vE) + C.chance x * ((pE - take) - pE) = 0 := by
  linear_combination hEq

end Fraud

section Cap

theorem cap_keeps_care_iff {Δ L K c : ℝ} (hΔ : 0 ≤ Δ) :
    c ≤ Δ * min L K ↔ c ≤ Δ * L ∧ c ≤ Δ * K := by
  rcases le_total L K with h | h
  · rw [min_eq_left h]
    exact ⟨fun hc => ⟨hc, hc.trans (mul_le_mul_of_nonneg_left h hΔ)⟩, fun hc => hc.1⟩
  · rw [min_eq_right h]
    exact ⟨fun hc => ⟨hc.trans (mul_le_mul_of_nonneg_left h hΔ), hc⟩, fun hc => hc.2⟩

theorem cap_removes_care {Δ L K c : ℝ} (hΔ : 0 ≤ Δ) (hK : Δ * K < c) (hL : c ≤ Δ * L) :
    c ≤ Δ * L ∧ ¬ c ≤ Δ * min L K := by
  refine ⟨hL, fun hc => ?_⟩
  have := ((cap_keeps_care_iff hΔ).1 hc).2
  linarith

end Cap

section Correlated

theorem correlated_cut_example :
    (11 ≤ (14 : ℝ) ∧ 11 ≤ (11 : ℝ)) ∧ ((16 : ℝ) ≥ 14 ∧ (9 : ℝ) < 11) ∧
    ((16 : ℝ) + 9) / 2 = (14 + 11) / 2 ∧ ((10 : ℝ) + 10) / 2 = (12 + 8) / 2 ∧
    (16 : ℝ) + 10 = 14 + 12 ∧ (9 : ℝ) + 10 = 11 + 8 ∧
    ((min (16 : ℝ) 9 + min 10 9) + (min (9 : ℝ) 9 + min 10 9)) / 2 = 18 ∧
    ((min (14 : ℝ) 9 + min 12 9) + (min (11 : ℝ) 9 + min 8 9)) / 2 = 35 / 2 ∧
    (35 / 2 : ℝ) < 18 := by
  norm_num [min_def]

end Correlated

section Discharge

variable {W : World} {C : Contract W}

theorem nonDeterring_discharge_superior {lX lD : C.Law} {v i : W.Being} {u : C.State → ℝ} (hvi : v ≠ i)
    (hch : C.chance v = C.chance i)
    (hv : ∀ s, C.welfare lD s v = C.welfare lX s v - u s) (hi : ∀ s, C.welfare lD s i = C.welfare lX s i + u s)
    (hu : ∀ s, 0 ≤ u s) (hmeans : ∀ s, C.welfare lX s i ≤ C.welfare lX s v - u s)
    (hrest : ∀ s b, b ≠ v → b ≠ i → C.welfare lX s b ≤ C.welfare lD s b)
    (hpos : ∃ s, 0 < u s ∧ C.welfare lX s i + u s ≤ C.welfare lX s v - u s) : C.Superior lD lX :=
  Contract.transfer_superior hvi hch hv hi hu hmeans hrest hpos

theorem nonDeterring_exclusion_superior {lX lD : C.Law} {v i : W.Being} {u : C.State → ℝ} (hvi : i ≠ v)
    (hch : C.chance i = C.chance v)
    (hi : ∀ s, C.welfare lX s i = C.welfare lD s i - u s) (hv : ∀ s, C.welfare lX s v = C.welfare lD s v + u s)
    (hu : ∀ s, 0 ≤ u s) (hmeans : ∀ s, C.welfare lD s v ≤ C.welfare lD s i - u s)
    (hrest : ∀ s b, b ≠ i → b ≠ v → C.welfare lD s b ≤ C.welfare lX s b)
    (hpos : ∃ s, 0 < u s ∧ C.welfare lD s v + u s ≤ C.welfare lD s i - u s) : C.Superior lX lD :=
  Contract.transfer_superior hvi hch hi hv hu hmeans hrest hpos

end Discharge

end CivilExactConditions
