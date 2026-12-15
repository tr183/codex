import Lex.CostBenefit
import Lex.Worlds
import Lex.General.Cascade

open Finset

namespace Lex.CounterMarket

open Contract
open Worlds.Gen3 (world B3 econS econS_value econS_badMinority)

theorem both_of_split {w : Bool → Fin 3 → B3 → ℝ} {φ ψ : ℝ → ℝ} (hφ : Chooser φ) (hψ : Chooser ψ)
    (h1 : ∑ s : Fin 3, ∑ b : B3, φ (w true s b) < ∑ s : Fin 3, ∑ b : B3, φ (w false s b))
    (h2 : ∑ s : Fin 3, ∑ b : B3, ψ (w false s b) < ∑ s : Fin 3, ∑ b : B3, ψ (w true s b)) :
    (econS Bool Set.univ w).Justified false ∧ (econS Bool Set.univ w).Justified true := by
  refine General.Cascade.both_justified_of_pair (Set.mem_univ _) (Set.mem_univ _)
    (fun k _ => General.Cascade.bool_cover false k) ?_ ?_
  · refine not_superior_of_lt hφ (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [econS_value hT, econS_value hT]
    exact h1
  · refine not_superior_of_lt hψ (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [econS_value hT, econS_value hT]
    exact h2

theorem econS_welfare {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ} (l : L) (s : Fin 3) (b : B3) :
    (econS L F w).welfare l s b = w l s b := rfl

section Ban

theorem actor_best (t q : ℝ) : 2 * q - q ^ 2 / 2 - t * q ≤ 2 * (2 - t) - (2 - t) ^ 2 / 2 - t * (2 - t) := by
  nlinarith [sq_nonneg (q - (2 - t))]

theorem charge_entries :
    (2 * (1 : ℝ) - 1 ^ 2 / 2 - 1 * 1 = 1 / 2) ∧ ((1 : ℝ) * 1 - 0 * 1 = 1) ∧ ((1 : ℝ) * 1 - 3 * 1 = -2) ∧
      ((0 + 0 + 3) / 3 : ℝ) = 1 := by
  norm_num

noncomputable def wBan (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if l then (if b = 0 then 1 / 2 else if b = 1 then (if s = 2 then -2 else 1) else 0) else 0

noncomputable abbrev banC : Contract world := econS Bool Set.univ wBan

theorem banC_TU : TU banC Finset.univ := by
  intro l _ l' _ hle
  cases l <;> cases l'
  · exact ⟨false, Set.mem_univ _, fun s b => by simp⟩
  · exfalso
    have h := hle 2
    simp only [Contract.total] at h
    norm_num [Fin.sum_univ_three, wBan] at h
  · exfalso
    have h := hle 0
    simp only [Contract.total] at h
    norm_num [Fin.sum_univ_three, wBan] at h
  · exact ⟨true, Set.mem_univ _, fun s b => by simp⟩

theorem charge_has_value : total banC Finset.univ false 0 < total banC Finset.univ true 0 := by
  simp only [Contract.total]
  norm_num [Fin.sum_univ_three, wBan]

theorem ban_justified :
    banC.Justified false ∧ banC.Justified true ∧ TU banC Finset.univ ∧ BadMinority banC := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wBan) (chooser_min 0) chooser_id
    (by simp only [Fin.sum_univ_three, wBan]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wBan, id]; norm_num [min_def])
  exact ⟨h1, h2, banC_TU, econS_badMinority⟩

end Ban

section Buchanan

theorem monopolist_best (t q : ℝ) : (10 - q - t) * q ≤ (10 - (10 - t) / 2 - t) * ((10 - t) / 2) := by
  nlinarith [sq_nonneg (q - (10 - t) / 2)]

noncomputable def surplusB (q : ℝ) : ℝ := 10 * q - q ^ 2 / 2 - 2 * q

theorem buchanan_surplus :
    surplusB ((10 - 2) / 2) = 24 ∧ surplusB ((10 - 0) / 2) = 55 / 2 ∧ surplusB ((10 - (-6)) / 2) = 32 ∧
      ∀ q, surplusB q ≤ 32 := by
  refine ⟨by norm_num [surplusB], by norm_num [surplusB], by norm_num [surplusB], fun q => ?_⟩
  unfold surplusB
  nlinarith [sq_nonneg (q - 8)]

theorem buchanan_entries :
    ((10 - 4 - 2) * 4 : ℝ) = 16 ∧ ((4 : ℝ) ^ 2 / 2 - 2 * 4 + 2 * 4) = 8 ∧ ((10 - 5 - 0) * 5 - 8 : ℝ) = 17 ∧
      ((5 : ℝ) ^ 2 / 2 - 2 * 5 + 8) = 21 / 2 := by
  norm_num

noncomputable def wBuch (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![17, 21 / 2, 0] b else ![16, 8, 0] b

theorem pigou_not_justified :
    ¬ (econS Bool Set.univ wBuch).Justified false ∧ BadMinority (econS Bool Set.univ wBuch) := by
  refine ⟨not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, econS_badMinority⟩
  · rw [econS_welfare, econS_welfare]
    fin_cases b <;> norm_num [wBuch]
  · rw [econS_welfare, econS_welfare]
    norm_num [wBuch]

end Buchanan

section Separated

noncomputable def wSep (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![1 / 2, 9, 5] b else ![0, 10, 5] b

theorem sep_separated (b : B3) : Courts.Separated (econS Bool Set.univ wSep) 5 false true b := by
  unfold Courts.Separated
  simp only
  fin_cases b
  · exact Or.inr (Or.inl fun s => by norm_num [wSep])
  · exact Or.inr (Or.inr (Or.inl fun s => by norm_num [wSep]))
  · exact Or.inl fun s => by norm_num [wSep]

theorem separated_negative_both :
    (∀ b, Courts.Separated (econS Bool Set.univ wSep) 5 false true b) ∧
      (∑ b : B3, wSep true 0 b < ∑ b : B3, wSep false 0 b) ∧
      (econS Bool Set.univ wSep).Justified false ∧ (econS Bool Set.univ wSep).Justified true ∧
      BadMinority (econS Bool Set.univ wSep) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wSep) chooser_id (chooser_min 1)
    (by simp only [Fin.sum_univ_three, wSep, id]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wSep]; norm_num [min_def])
  exact ⟨sep_separated, by simp only [Fin.sum_univ_three, wSep]; norm_num, h1, h2, econS_badMinority⟩

end Separated

section Spread

noncomputable def wSpread (l : Bool) (s : Fin 3) (b : B3) : ℝ :=
  if s = 0 then (if l then 1 / 2 else ![-3, 3, 3] b) else 3

theorem costly_spread_both :
    (econS Bool Set.univ wSpread).Justified false ∧ (econS Bool Set.univ wSpread).Justified true ∧
      BadMinority (econS Bool Set.univ wSpread) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wSpread) chooser_id (chooser_min 0)
    (by simp only [Fin.sum_univ_three, wSpread, id]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wSpread]; norm_num [min_def])
  exact ⟨h1, h2, econS_badMinority⟩

end Spread

section Package

theorem complements : (0 : ℝ) - 1 * 1 < 0 ∧ (0 < (10 : ℝ) - 1 * (1 + 1)) := by norm_num

theorem substitutes : 0 ≤ (10 : ℝ) - 1 * 1 ∧ (10 : ℝ) - 1 * (1 + 1) < 10 - 1 * 1 := by norm_num

noncomputable def wPack (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l ∧ b = 0 then 8 else 0

theorem threshold_package_not_justified :
    ¬ (econS Bool Set.univ wPack).Justified false ∧ BadMinority (econS Bool Set.univ wPack) := by
  refine ⟨not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, econS_badMinority⟩
  · rw [econS_welfare, econS_welfare]
    fin_cases b <;> norm_num [wPack]
  · rw [econS_welfare, econS_welfare]
    norm_num [wPack]

end Package

section Cap

noncomputable def wCap (l : Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if l then ![0, 7, 0] b else ![2, 4, 0] b

theorem cap_without_transfers :
    (∑ b : B3, wCap false 0 b < ∑ b : B3, wCap true 0 b) ∧
      (econS Bool Set.univ wCap).Justified false ∧ (econS Bool Set.univ wCap).Justified true ∧
      BadMinority (econS Bool Set.univ wCap) := by
  obtain ⟨h1, h2⟩ := both_of_split (w := wCap) (chooser_min 1) chooser_id
    (by simp only [Fin.sum_univ_three, wCap]; norm_num [min_def])
    (by simp only [Fin.sum_univ_three, wCap, id]; norm_num [min_def])
  exact ⟨by simp only [Fin.sum_univ_three, wCap]; norm_num, h1, h2, econS_badMinority⟩

end Cap

end Lex.CounterMarket
