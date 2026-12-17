import Lex.OrdinalSufferingWitness

namespace Lex.LineAloneFloor

open Lex.OrdinalSuffering

theorem welfare_values :
    (2 - σflat 2 = 1 ∧ 4 - σflat 4 = 4 ∧ 1 - σflat 1 = 0 ∧ 8 - σflat 8 = 8) ∧
      (2 - σlin 2 = 1 ∧ 4 - σlin 4 = 4 ∧ 1 - σlin 1 = -1 ∧ 8 - σlin 8 = 8) := by
  unfold σflat σlin
  norm_num

theorem floor_separates (σ : ℝ → ℝ) (hσ : σ = σflat ∨ σ = σlin) :
    min (2 - σ 2) (4 - σ 4) = 1 ∧ min (1 - σ 1) (8 - σ 8) < 1 ∧
      max (min (2 - σ 2) (4 - σ 4)) (min (1 - σ 1) (8 - σ 8)) = 1 := by
  rcases hσ with rfl | rfl
  · unfold σflat; norm_num
  · unfold σlin; norm_num

open Lex.OrdinalSufferingWitness Contract

abbrev A : Bool := false
abbrev B : Bool := true

def goodsL (l : Bool) (i : Fin 2) : ℝ := if l = A then (if i = 0 then 2 else 4) else (if i = 0 then 1 else 8)

theorem goodsL_nonneg (l : Bool) (i : Fin 2) : 0 ≤ goodsL l i := by unfold goodsL; split_ifs <;> norm_num

theorem goodsL_sum (l : Bool) : ∑ i, goodsL l i ≤ 9 := by
  simp only [Fin.sum_univ_two, goodsL]; cases l <;> norm_num

noncomputable abbrev lineData (σ : ℝ → ℝ) (hσ : ∀ x, 0 ≤ σ x) : Data (Fin 2) where
  L := Bool
  F := Set.univ
  g := goodsL
  d := fun l i => σ (goodsL l i)
  free := fun _ _ => True
  cap := 9
  hg := goodsL_nonneg
  hd := fun _ _ => hσ _
  hcap := goodsL_sum
  hcap0 := by norm_num

noncomputable abbrev lineC (σ : ℝ → ℝ) (hσ : ∀ x, 0 ≤ σ x) : Contract (world (Fin 2)) := closed (lineData σ hσ)

theorem sched_nonneg {σ : ℝ → ℝ} (hσ : σ = σflat ∨ σ = σlin) : ∀ x, 0 ≤ σ x := by
  rcases hσ with rfl | rfl
  · exact schedule_flat.nonneg
  · exact schedule_lin.nonneg

theorem floorL_iff {σ : ℝ → ℝ} {hσ : ∀ x, 0 ≤ σ x} (t : ℝ) (l : Bool) :
    Floor (lineC σ hσ) t l ↔ t ≤ goodsL l 0 - σ (goodsL l 0) ∧ t ≤ goodsL l 1 - σ (goodsL l 1) := by
  rw [floor_iff]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · exact h0
    · exact h1

theorem sustainable_one (σ : ℝ → ℝ) (hσ : σ = σflat ∨ σ = σlin) :
    Sustainable.SustainableLevel (lineC σ (sched_nonneg hσ)) 1 := by
  have hm := floor_separates σ hσ
  refine ⟨⟨A, Set.mem_univ _, (floorL_iff _ _).2 ?_⟩, fun l _ t' hf => ?_⟩
  · simp only [goodsL]; norm_num
    constructor <;> linarith [min_le_left (2 - σ 2) (4 - σ 4), min_le_right (2 - σ 2) (4 - σ 4), hm.1,
      le_min_iff.1 hm.1.ge]
  · obtain ⟨h0, h1⟩ := (floorL_iff _ _).1 hf
    cases l
    · simp only [goodsL] at h0 h1; norm_num at h0 h1
      linarith [le_min h0 h1, hm.1]
    · simp only [goodsL] at h0 h1; norm_num at h0 h1
      linarith [le_min h0 h1, hm.2.1]

theorem od_keeps_A (σ : ℝ → ℝ) (hσ : σ = σflat ∨ σ = σlin) {compt : Fin 2 → Fin 2 → Prop}
    {lift : Bool → Fin 2 → Unit → Bool} :
    OrderOfDecision (lineC σ (sched_nonneg hσ)) id {A, B} compt lift 1 = {A} := by
  have hm := floor_separates σ hσ
  have fA : Floor (lineC σ (sched_nonneg hσ)) 1 A := by
    refine (floorL_iff _ _).2 ?_
    simp only [goodsL]; norm_num
    exact le_min_iff.1 hm.1.ge
  have nB : ¬ Floor (lineC σ (sched_nonneg hσ)) 1 B := by
    intro hf
    obtain ⟨h0, h1⟩ := (floorL_iff _ _).1 hf
    simp only [goodsL] at h0 h1; norm_num at h0 h1
    have := hm.2.1
    rw [min_lt_iff] at this
    rcases this with h | h <;> linarith
  have hfree : ∀ (l : Bool) x y, (lineC σ (sched_nonneg hσ)).free l x y := fun _ _ _ => trivial
  have hR := PairModels.rights_iff_of_all (C := lineC σ (sched_nonneg hσ)) (a := A) (b := B)
    (fun _ _ => trivial) (fun _ _ => trivial)
  rcases hσ with rfl | rfl
  · refine (PairModels.plain_eq (hfree A) (hfree B) hR ?_).2 fA nB
    funext s i
    show -σflat (goodsL A i) = -σflat (goodsL B i)
    fin_cases i <;> norm_num [goodsL, σflat]
  · refine (PairModels.plain_less (hfree A) hR (fun s i => ?_) ⟨0, 0, ?_⟩ ?_).1 (Or.inl fA)
    · show σlin (goodsL A i) ≤ σlin (goodsL B i)
      fin_cases i <;> norm_num [goodsL, σlin]
    · show σlin (goodsL A 0) < σlin (goodsL B 0)
      norm_num [goodsL, σlin]
    · intro hp
      obtain ⟨T, hT⟩ := hp.exists
      have h := hT _ (chooser_min 1)
      rw [← PairModels.value_eq_valueP, ← PairModels.value_eq_valueP, OrdinalSufferingWitness.value_eq,
        OrdinalSufferingWitness.value_eq] at h
      simp only [Fin.sum_univ_two, goodsL, σlin] at h
      norm_num at h

end Lex.LineAloneFloor
