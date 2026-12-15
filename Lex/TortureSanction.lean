import Lex.ResidueRules
import Lex.PremisesDerived

open Finset Filter

namespace Lex.TortureSanction

open Contract

variable {W : World} {C : Contract W}

structure Regime (C : Contract W) (lT lR : C.Law) where
  err : C.State → W.Being → ℝ
  abu : C.State → W.Being → ℝ
  dread : C.State → W.Being → ℝ
  extra : C.State → W.Being → ℝ
  heavier : C.State → W.Being → ℝ
  err_nonneg : ∀ s b, 0 ≤ err s b
  abu_nonneg : ∀ s b, 0 ≤ abu s b
  dread_nonneg : ∀ s b, 0 ≤ dread s b
  extra_nonneg : ∀ s b, 0 ≤ extra s b
  heavier_nonneg : ∀ s b, 0 ≤ heavier s b
  welfare_eq : ∀ s b, C.welfare lR s b =
    C.welfare lT s b + err s b + abu s b + dread s b - extra s b - heavier s b

namespace Regime

variable {lT lR : C.Law} (R : Regime C lT lR)

def gain (s : C.State) (b : W.Being) : ℝ := R.err s b + R.abu s b + R.dread s b

def cost (s : C.State) (b : W.Being) : ℝ := R.extra s b + R.heavier s b

theorem gain_nonneg (s : C.State) (b : W.Being) : 0 ≤ R.gain s b := by
  unfold gain; linarith [R.err_nonneg s b, R.abu_nonneg s b, R.dread_nonneg s b]

theorem superior_of_ds (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) (hpos : ∃ s b, 0 < R.gain s b) :
    C.Superior lR lT := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
  · rw [R.welfare_eq, (h0 s b).1, (h0 s b).2]
    linarith [R.gain_nonneg s b, show R.gain s b = R.err s b + R.abu s b + R.dread s b from rfl]
  · obtain ⟨s, b, hb⟩ := hpos
    refine ⟨s, b, ?_⟩
    rw [R.welfare_eq, (h0 s b).1, (h0 s b).2]
    have : R.gain s b = R.err s b + R.abu s b + R.dread s b := rfl
    linarith

theorem not_justified_of_ds (hR : lR ∈ C.feasible) (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0)
    (hpos : ∃ s b, 0 < R.gain s b) : ¬ C.Justified lT :=
  not_justified_of_superior hR (R.superior_of_ds h0 hpos)

theorem superior_of_abuse (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) (ha : ∃ s b, 0 < R.abu s b) :
    C.Superior lR lT :=
  R.superior_of_ds h0 (let ⟨s, b, hb⟩ := ha
    ⟨s, b, by unfold gain; linarith [R.err_nonneg s b, R.dread_nonneg s b]⟩)

theorem superior_of_error (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) (he : ∃ s b, 0 < R.err s b) :
    C.Superior lR lT :=
  R.superior_of_ds h0 (let ⟨s, b, hb⟩ := he
    ⟨s, b, by unfold gain; linarith [R.abu_nonneg s b, R.dread_nonneg s b]⟩)

theorem superior_of_dread (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0) (hd : ∃ s b, 0 < R.dread s b) :
    C.Superior lR lT :=
  R.superior_of_ds h0 (let ⟨s, b, hb⟩ := hd
    ⟨s, b, by unfold gain; linarith [R.err_nonneg s b, R.abu_nonneg s b]⟩)

theorem value_id_eq (T : ℕ) :
    C.value T id lR = C.value T id lT +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (R.gain s b - R.cost s b) := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id, R.welfare_eq, gain, cost]
  ring

theorem util_prefers_iff (T : ℕ) :
    C.value T id lT < C.value T id lR ↔
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b <
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.gain s b := by
  rw [R.value_id_eq T]
  have e : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (R.gain s b - R.cost s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.gain s b -
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  constructor <;> intro h <;> linarith

end Regime

theorem offenders_subset {ι : Type*} (gain : ι → ℝ) {pT wT pR wR : ℝ} (h : pT * wT ≤ pR * wR) :
    {i | pR * wR < gain i} ⊆ {i | pT * wT < gain i} :=
  fun _ hi => lt_of_le_of_lt h hi

theorem extra_zero_of_subset {ι : Type*} [DecidableEq ι] {OR OT : Finset ι} (h : OR ⊆ OT) (harm : ι → ℝ) :
    ∑ i ∈ OR \ OT, harm i = 0 := by
  rw [Finset.sdiff_eq_empty_iff_subset.2 h, Finset.sum_empty]

theorem certainty_over_severity {φ : ℝ → ℝ} (hφ : Chooser φ) {pT pR wT wR y : ℝ} (hpR : 0 ≤ pR)
    (hwT : 0 < wT) (hwR : 0 ≤ wR) (hle : wR ≤ wT) (heq : pR * wR = pT * wT) :
    pT * φ (y - wT) + (1 - pT) * φ y ≤ pR * φ (y - wR) + (1 - pR) * φ y := by
  have hpT : 0 ≤ pT := le_of_mul_le_mul_right (by nlinarith [mul_nonneg hpR hwR] : 0 * wT ≤ pT * wT) hwT
  linarith [(Chooser.drops_iff (w := y) hpR hpT hwR hwT.le).2 (Or.inr (Or.inr ⟨hle, heq.le⟩)) φ hφ]

theorem residue_split :
    (1 / 2 : ℝ) * 0 + 1 / 2 * (-3) > 1 / 2 * (-2) + 1 / 2 * (-3 / 2) ∧
      (1 / 2 : ℝ) * min 0 (-2) + 1 / 2 * min (-3) (-2) < 1 / 2 * min (-2) (-2) + 1 / 2 * min (-3 / 2) (-2) := by
  norm_num

section Consented

variable {lP lB : C.Law}

theorem perm_excused (hc : ConsentExcused C lP lB) : VSuperior C lB lP → ConsentExcused C lP lB :=
  fun _ => hc

theorem ban_not_vbeaten (hle : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b) : ¬ VSuperior C lP lB :=
  not_vSuperior_of_le hle

theorem two_law_step1_idle (hfeas : C.feasible = {lP, lB}) (hle : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b)
    (hc : ConsentExcused C lP lB) :
    VeiledProtects C lP ∧ VeiledProtects C lB ∧ ∀ S ⊆ ({lP, lB} : Set C.Law), stepSuffering C S = S := by
  have hP : VeiledProtects C lP := by
    intro l' hl' hs
    rw [hfeas, Set.mem_insert_iff, Set.mem_singleton_iff] at hl'
    rcases hl' with h | h
    · rw [h] at hs; exact (vSuperior_irrefl _ hs).elim
    · rw [h]; exact hc
  have hB : VeiledProtects C lB := by
    intro l' hl' hs
    rw [hfeas, Set.mem_insert_iff, Set.mem_singleton_iff] at hl'
    rcases hl' with h | h
    · rw [h] at hs; exact (ban_not_vbeaten hle hs).elim
    · rw [h] at hs; exact (vSuperior_irrefl _ hs).elim
  refine ⟨hP, hB, fun S hS => ?_⟩
  refine StepOrder.filterOr_idle fun l hl => ?_
  have hl' := hS hl
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hl'
  rcases hl' with h | h
  · rw [h]; exact hP
  · rw [h]; exact hB

theorem perm_fails_pure (hB : lB ∈ C.feasible) (hle : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering lB s₀ x < C.suffering lP s₀ x) :
    ¬ ∀ l' ∈ C.feasible, ¬ VSuperior C l' lP :=
  fun h => h lB hB (vSuperior_of_lt hle hx)

theorem perm_fails_third_party (hB : lB ∈ C.feasible) (hle : ∀ s b, C.suffering lB s b ≤ C.suffering lP s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering lB s₀ x < C.suffering lP s₀ x) (hnc : ¬ C.consents lP s₀ x) :
    ¬ VeiledProtects C lP :=
  not_veiledProtects_of_lt hB hle hx hnc

end Consented

end Lex.TortureSanction
