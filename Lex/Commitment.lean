import Mathlib

namespace Lex.Commitment

open Finset

section General

variable {α : Type*} [DecidableEq α]

def Suffices (L : Finset α) (bad : Finset α → Prop) (D : Finset α) : Prop :=
  ∀ E, E ⊆ L → D ⊆ E → ¬ bad E

def MaxBad (L : Finset α) (bad : Finset α → Prop) (E : Finset α) : Prop :=
  E ⊆ L ∧ bad E ∧ ∀ E', E ⊆ E' → E' ⊆ L → bad E' → E' = E

theorem exists_maxBad {L : Finset α} {bad : Finset α → Prop} {E : Finset α} (hE : E ⊆ L) (hb : bad E) :
    ∃ M, E ⊆ M ∧ MaxBad L bad M := by
  classical
  let S := L.powerset.filter (fun M => E ⊆ M ∧ bad M)
  have hS : S.Nonempty := ⟨E, by simp [S, hE, hb]⟩
  obtain ⟨M, hM, hmax⟩ := S.exists_max_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hM
  refine ⟨M, hM.2.1, hM.1, hM.2.2, ?_⟩
  intro E' hME' hE'L hb'
  have hmem : E' ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hE'L, hM.2.1.trans hME', hb'⟩
  exact (Finset.eq_of_subset_of_card_le hME' (hmax E' hmem)).symm

theorem suffices_iff {L : Finset α} {bad : Finset α → Prop} {D : Finset α} (hD : D ⊆ L) :
    Suffices L bad D ↔ ∀ E, MaxBad L bad E → (D ∩ (L \ E)).Nonempty := by
  constructor
  · intro h E hE
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hDE : D ⊆ E := by
      intro x hx
      by_contra hxE
      have hx' : x ∈ D ∩ (L \ E) := by simp [hx, hD hx, hxE]
      rw [hne] at hx'
      simp at hx'
    exact h E hE.1 hDE hE.2.1
  · intro h E hEL hDE hb
    obtain ⟨M, hEM, hM⟩ := exists_maxBad hEL hb
    obtain ⟨x, hx⟩ := h M hM
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
    exact hx.2.2 (hEM (hDE hx.1))

omit [DecidableEq α] in

theorem suffices_mono {L : Finset α} {bad : Finset α → Prop} {D D' : Finset α} (h : Suffices L bad D)
    (hDD : D ⊆ D') : Suffices L bad D' :=
  fun E hE hD'E => h E hE (hDD.trans hD'E)

omit [DecidableEq α] in

theorem exists_suffices_iff {L : Finset α} {bad : Finset α → Prop} :
    (∃ D ⊆ L, Suffices L bad D) ↔ ¬ bad L := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact h L (Finset.Subset.refl _) hD
  · intro h
    refine ⟨L, Finset.Subset.refl _, ?_⟩
    intro E hE hLE
    rw [Finset.Subset.antisymm hE hLE]
    exact h

omit [DecidableEq α] in

theorem exists_within_iff {L A : Finset α} {bad : Finset α → Prop} :
    (∃ D ⊆ A, Suffices L bad D) ↔ Suffices L bad A := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact suffices_mono h hD
  · intro h
    exact ⟨A, Finset.Subset.refl _, h⟩

theorem exists_within_iff_maxBad {L A : Finset α} {bad : Finset α → Prop} (hA : A ⊆ L) :
    (∃ D ⊆ A, Suffices L bad D) ↔ ∀ E, MaxBad L bad E → (A ∩ (L \ E)).Nonempty := by
  rw [exists_within_iff, suffices_iff hA]

theorem not_suffices_of_gap {L A E : Finset α} {bad : Finset α → Prop} (hA : A ⊆ L) (hE : MaxBad L bad E)
    (hgap : A ∩ (L \ E) = ∅) {D : Finset α} (hD : D ⊆ A) : ¬ Suffices L bad D := by
  intro h
  rw [suffices_iff (hD.trans hA)] at h
  obtain ⟨x, hx⟩ := h E hE
  have hx' : x ∈ A ∩ (L \ E) := by
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
    exact ⟨hD hx.1, hx.2⟩
  rw [hgap] at hx'
  simp at hx'

end General

section Three

def price3 : Fin 3 → ℕ := ![2, 3, 8]

def cost3 (D : Finset (Fin 3)) : ℕ := ∑ i ∈ D, price3 i

theorem three_suffices (bad : Finset (Fin 3) → Prop) (hmax : ∀ E, MaxBad univ bad E ↔ E.card = 1)
    (D : Finset (Fin 3)) : Suffices univ bad D ↔ 2 ≤ D.card := by
  rw [suffices_iff (subset_univ D)]
  simp only [hmax]
  revert D
  decide

theorem three_cheapest (bad : Finset (Fin 3) → Prop) (hmax : ∀ E, MaxBad univ bad E ↔ E.card = 1) :
    Suffices univ bad {0, 1} ∧ cost3 {0, 1} = 5 ∧
      ∀ D, Suffices univ bad D → 5 ≤ cost3 D ∧ (cost3 D = 5 → D = {0, 1}) := by
  simp only [three_suffices bad hmax]
  decide

theorem three_realized (E : Finset (Fin 3)) : MaxBad univ (fun E => E.card ≤ 1) E ↔ E.card = 1 := by
  unfold MaxBad
  revert E
  decide

end Three

section SixUnit

def lo6 : Fin 6 → ℕ := ![0, 2, 4, 2, 2, 4]

def tot6 : Fin 6 → ℕ := ![12, 10, 8, 11, 11, 8]

def loss6 : Fin 6 → ℕ := ![0, 0, 2, 1, 0, 0]

def inMenu (E : Finset (Fin 4)) (i : Fin 6) : Bool := decide (i.val < 2 ∨ ∃ j ∈ E, j.val + 2 = i.val)

def dom6 (k i : Fin 6) : Bool :=
  decide (lo6 i ≤ lo6 k ∧ tot6 i ≤ tot6 k ∧ (lo6 i < lo6 k ∨ tot6 i < tot6 k))

def J6 (E : Finset (Fin 4)) (i : Fin 6) : Bool :=
  decide (inMenu E i = true ∧ ∀ k, inMenu E k = true → dom6 k i = false)

def S6 (E : Finset (Fin 4)) (i : Fin 6) : Bool :=
  decide (∀ k, J6 E k = true → ¬ (loss6 k < loss6 i ∧ ¬ (lo6 k = lo6 i ∧ tot6 k = tot6 i)))

def Fl6 (E : Finset (Fin 4)) (i : Fin 6) : Bool := decide (∀ k, inMenu E k = true → lo6 k ≤ lo6 i)

def X6 (x : Bool) (i : Fin 6) : Bool := !x || decide (2 ≤ lo6 i)

def beats6 (x : Bool) (E : Finset (Fin 4)) (k i : Fin 6) : Bool :=
  J6 E k && (!S6 E i || S6 E k) && (!Fl6 E i || Fl6 E k) && (!X6 x i || X6 x k) &&
    ((S6 E k && !S6 E i) || (Fl6 E k && !Fl6 E i) || (X6 x k && !X6 x i))

def P6 (x : Bool) (E : Finset (Fin 4)) (i : Fin 6) : Bool := J6 E i && decide (∀ k, beats6 x E k i = false)

def bad6 (x : Bool) (E : Finset (Fin 4)) : Prop := ∃ i, P6 x E i = true ∧ lo6 i < 2

instance (x : Bool) : DecidablePred (bad6 x) := fun E => by unfold bad6; infer_instance

theorem bad6_iff (E : Finset (Fin 4)) :
    bad6 false E ↔ E = {0} ∨ E = {1} ∨ E = {0, 1} ∨ E = {0, 2} ∨ E = {0, 1, 2} := by
  revert E
  decide +kernel

theorem bad6x_iff (E : Finset (Fin 4)) : bad6 true E ↔ E = {1} ∨ E = {0, 1} := by
  revert E
  decide +kernel

theorem minimal6 (E : Finset (Fin 4)) :
    (bad6 false E ∧ ∀ E' ⊂ E, ¬ bad6 false E') ↔ E = {0} ∨ E = {1} := by
  simp only [bad6_iff]
  revert E
  decide

theorem maxBad6 (E : Finset (Fin 4)) : MaxBad univ (bad6 false) E ↔ E = {0, 1, 2} := by
  unfold MaxBad
  simp only [bad6_iff]
  revert E
  decide

theorem maxBad6x (E : Finset (Fin 4)) : MaxBad univ (bad6 true) E ↔ E = {0, 1} := by
  unfold MaxBad
  simp only [bad6x_iff]
  revert E
  decide

theorem suffices6_iff (D : Finset (Fin 4)) : Suffices univ (bad6 false) D ↔ 3 ∈ D := by
  rw [suffices_iff (subset_univ D)]
  simp only [maxBad6]
  revert D
  decide

theorem suffices6x_iff (D : Finset (Fin 4)) : Suffices univ (bad6 true) D ↔ 2 ∈ D ∨ 3 ∈ D := by
  rw [suffices_iff (subset_univ D)]
  simp only [maxBad6x]
  revert D
  decide

theorem R_not_enough :
    ({2} : Finset (Fin 4)) ∩ (univ \ {0}) ≠ ∅ ∧ ({2} : Finset (Fin 4)) ∩ (univ \ {1}) ≠ ∅ ∧
      ¬ Suffices univ (bad6 false) {2} := by
  rw [suffices6_iff]
  decide

theorem cheapest6 :
    (∀ D ⊆ ({2, 3} : Finset (Fin 4)), Suffices univ (bad6 false) D ↔ 3 ∈ D) ∧
      Suffices univ (bad6 true) {2} ∧ ¬ Suffices univ (bad6 true) ∅ := by
  refine ⟨fun D _ => suffices6_iff D, ?_, ?_⟩
  · rw [suffices6x_iff]; decide
  · rw [suffices6x_iff]; decide

end SixUnit

section Draws

theorem not_strictDom_of_support {ι : Type*} [Fintype ι] {d : ℕ} (p : ι → Fin d → ℚ) (lam : Fin d → ℚ)
    (hlam : ∀ i, 0 < lam i) (q : Fin d → ℚ) (hq : ∀ a, ∑ i, lam i * p a i ≤ ∑ i, lam i * q i)
    (w : ι → ℚ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    ¬ ((∀ i, q i ≤ ∑ a, w a * p a i) ∧ ∃ i, q i < ∑ a, w a * p a i) := by
  rintro ⟨hge, i0, hlt⟩
  have h1 : ∑ i, lam i * q i < ∑ i, lam i * ∑ a, w a * p a i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hge i) (hlam i).le
    · exact ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (hlam i0)⟩
  have h2 : ∑ i, lam i * ∑ a, w a * p a i = ∑ a, w a * ∑ i, lam i * p a i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ a, w a * ∑ i, lam i * p a i ≤ ∑ a, w a * ∑ i, lam i * q i :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hq a) (hw0 a)
  have h4 : ∑ a, w a * ∑ i, lam i * q i = ∑ i, lam i * q i := by
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

def cum11 : Fin 5 → Fin 3 → ℚ := ![![0, 1, 18], ![1, 4, 15], ![1, 3, 17], ![1, 6, 13], ![1, 5, 15]]

theorem half_XY_dominates_U :
    (fun i => (1 / 2 : ℚ) * cum11 2 i + (1 / 2) * cum11 3 i) = ![1, 9 / 2, 15] ∧
      (∀ i, cum11 1 i ≤ (1 / 2 : ℚ) * cum11 2 i + (1 / 2) * cum11 3 i) ∧
      cum11 1 1 < (1 / 2 : ℚ) * cum11 2 1 + (1 / 2) * cum11 3 1 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [cum11] <;> norm_num
  · intro i; fin_cases i <;> simp [cum11] <;> norm_num
  · simp [cum11]; norm_num

theorem score11 : (fun a => ∑ i, ![(1 : ℚ), 2, 1] i * cum11 a i) = ![20, 24, 24, 26, 26] := by
  funext a; fin_cases a <;> simp [cum11, Fin.sum_univ_three] <;> norm_num

theorem YZ_justified (t : ℚ) (w : Fin 5 → ℚ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) :
    ¬ ((∀ i, t * cum11 3 i + (1 - t) * cum11 4 i ≤ ∑ a, w a * cum11 a i) ∧
        ∃ i, t * cum11 3 i + (1 - t) * cum11 4 i < ∑ a, w a * cum11 a i) := by
  apply not_strictDom_of_support cum11 ![(1 : ℚ), 2, 1] (by intro i; fin_cases i <;> norm_num) _ _ w hw0 hw1
  intro a
  fin_cases a <;> simp [cum11, Fin.sum_univ_three] <;> nlinarith

end Draws

end Lex.Commitment
