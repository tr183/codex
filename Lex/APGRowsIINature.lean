import Lex.APGRowsII
import Lex.Insolvency
import Lex.Insurance
import Lex.Corporations
import Lex.CoreInstances
import Lex.Torts
import Lex.JointAllIIMore

open Finset Filter

namespace Lex
namespace APGRowsIINature

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows APGRowsII

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

def NatureRisk (C : Contract W) (l : C.Law) (b : W.Being) : Prop :=
  ∀ s, cmean C (kG C) (C.welfare l) s b = ex C (C.welfare l) b

theorem natureRisk_of_sure (hP : ∑ s ∈ C.states, C.prob s = 1) {l : C.Law} {b : W.Being}
    (h : ∀ s s', C.welfare l s b = C.welfare l s' b) : NatureRisk C l b :=
  fun s => indep_of_sure hP h s

theorem posG_nature (hP : ∑ s ∈ C.states, C.prob s = 1) {φ : ℝ → ℝ} {l : C.Law} {b : W.Being} (hb : cap b)
    (h : NatureRisk C l b) : posF C cap (kG C) φ (C.welfare l) b = φ (ex C (C.welfare l) b) := by
  rw [posF_of_indep hP hb h]
  simp only [pos, hb, ite_true]

theorem posG_not_cap {φ : ℝ → ℝ} {l : C.Law} {b : W.Being} (hb : ¬ cap b) :
    posF C cap (kG C) φ (C.welfare l) b = C.expect φ l b := by
  simp only [posF, hb, ite_false]
  rfl

theorem posG_col {φ : ℝ → ℝ} {l l' : C.Law} {b : W.Being} (h : ∀ s, C.welfare l' s b = C.welfare l s b) :
    posF C cap (kG C) φ (C.welfare l') b = posF C cap (kG C) φ (C.welfare l) b := by
  simp only [posF, cmean_col (κ := kG C) h, h]

theorem posG_eq_expect_of_sure {φ : ℝ → ℝ} {l : C.Law} {b : W.Being}
    (hs : ∀ s s', C.welfare l s b = C.welfare l s' b) :
    posF C cap (kG C) φ (C.welfare l) b = C.expect φ l b := by
  unfold posF
  split_ifs
  · simp only [cmean_of_onFactor (onFactor_of_sure (κ := kG C) hs)]
    rfl
  · rfl

theorem prefersFL_of_posG {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ b, posF C cap (kG C) φ (C.welfare l') b ≤ posF C cap (kG C) φ (C.welfare l) b) :
    PrefersFL C cap (kG C) l l' :=
  Filter.Eventually.of_forall fun _ φ hφ =>
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h φ hφ b) (C.chance_pos b).le

theorem not_superiorFL_of_posG {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ b, posF C cap (kG C) φ (C.welfare l) b ≤ posF C cap (kG C) φ (C.welfare l') b) :
    ¬ SuperiorFL C cap (kG C) l l' := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  have : valueF C cap (kG C) T φ (C.welfare l) ≤ valueF C cap (kG C) T φ (C.welfare l') :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h φ hφ b) (C.chance_pos b).le
  linarith

theorem superiorFL_of_posG {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ b, posF C cap (kG C) φ (C.welfare l') b ≤ posF C cap (kG C) φ (C.welfare l) b)
    {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀) {b₀ : W.Being}
    (h₀ : posF C cap (kG C) φ₀ (C.welfare l') b₀ < posF C cap (kG C) φ₀ (C.welfare l) b₀) :
    SuperiorFL C cap (kG C) l l' :=
  ⟨prefersFL_of_posG h, φ₀, hφ₀, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => by
    unfold valueF
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h φ₀ hφ₀ b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left h₀ (C.chance_pos b₀)⟩⟩

theorem superiorFL_of_posG_ex {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ b, posF C cap (kG C) φ (C.welfare l') b ≤ posF C cap (kG C) φ (C.welfare l) b)
    {b₀ : W.Being} (h₀ : ex C (C.welfare l') b₀ < ex C (C.welfare l) b₀) : SuperiorFL C cap (kG C) l l' :=
  superiorFL_of_posG h chooser_id (b₀ := b₀) (by rw [posF_id, posF_id]; exact h₀)

section Pair

variable {l l' : C.Law} {D : W.Being → Prop}

theorem pair_posG_le (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hcore : ∀ φ, Chooser φ → ∀ b, D b → ¬ cap b → C.expect φ l b ≤ C.expect φ l' b)
    (hn : ∀ b, D b → cap b → NatureRisk C l b) (hn' : ∀ b, D b → cap b → NatureRisk C l' b)
    (hm : ∀ b, D b → cap b → ex C (C.welfare l) b ≤ ex C (C.welfare l') b)
    (hout : ∀ s b, ¬ D b → C.welfare l' s b = C.welfare l s b) :
    ∀ φ, Chooser φ → ∀ b, posF C cap (kG C) φ (C.welfare l) b ≤ posF C cap (kG C) φ (C.welfare l') b := by
  intro φ hφ b
  by_cases hD : D b
  · by_cases hb : cap b
    · rw [posG_nature hP hb (hn b hD hb), posG_nature hP hb (hn' b hD hb)]
      exact hφ.1 (hm b hD hb)
    · rw [posG_not_cap hb, posG_not_cap hb]
      exact hcore φ hφ b hD hb
  · exact (posG_col fun s => hout s b hD).ge

theorem pair_posG_eq (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b, D b → cap b → NatureRisk C l b) (hn' : ∀ b, D b → cap b → NatureRisk C l' b)
    (hm : ∀ b, D b → cap b → ex C (C.welfare l) b = ex C (C.welfare l') b)
    (hnc : ∀ b, D b → ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hout : ∀ s b, ¬ D b → C.welfare l' s b = C.welfare l s b) (φ : ℝ → ℝ) (b : W.Being) :
    posF C cap (kG C) φ (C.welfare l) b = posF C cap (kG C) φ (C.welfare l') b := by
  by_cases hD : D b
  · by_cases hb : cap b
    · rw [posG_nature hP hb (hn b hD hb), posG_nature hP hb (hn' b hD hb), hm b hD hb]
    · exact (posG_col (hnc b hD hb)).symm
  · exact (posG_col fun s => hout s b hD).symm

theorem pairG_tie (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b, D b → cap b → NatureRisk C l b) (hn' : ∀ b, D b → cap b → NatureRisk C l' b)
    (hm : ∀ b, D b → cap b → ex C (C.welfare l) b = ex C (C.welfare l') b)
    (hnc : ∀ b, D b → ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hout : ∀ s b, ¬ D b → C.welfare l' s b = C.welfare l s b) :
    ¬ SuperiorFL C cap (kG C) l' l ∧ ¬ SuperiorFL C cap (kG C) l l' :=
  ⟨not_superiorFL_of_posG fun φ _ b => (pair_posG_eq hP hn hn' hm hnc hout φ b).ge,
    not_superiorFL_of_posG fun φ _ b => (pair_posG_eq hP hn hn' hm hnc hout φ b).le⟩

theorem pairG_iff (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b, D b → cap b → NatureRisk C l b) (hn' : ∀ b, D b → cap b → NatureRisk C l' b)
    (hm : ∀ b, D b → cap b → ex C (C.welfare l) b ≤ ex C (C.welfare l') b)
    (hnc : ∀ b, D b → ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b)
    (hout : ∀ s b, ¬ D b → C.welfare l' s b = C.welfare l s b) :
    (SuperiorFL C cap (kG C) l' l ↔ ∃ b, D b ∧ ex C (C.welfare l) b < ex C (C.welfare l') b) ∧
      ¬ SuperiorFL C cap (kG C) l l' := by
  have hcore : ∀ φ, Chooser φ → ∀ b, D b → ¬ cap b → C.expect φ l b ≤ C.expect φ l' b := fun φ _ b hD hb => by
    unfold Contract.expect
    exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hnc b hD hb s])
  have hle := pair_posG_le hP hcore hn hn' hm hout
  refine ⟨⟨fun hs => ?_, fun ⟨b, _, hlt⟩ => superiorFL_of_posG_ex hle hlt⟩, not_superiorFL_of_posG hle⟩
  by_contra hno
  push Not at hno
  exact (pairG_tie hP hn hn' (fun b hD hb => le_antisymm (hm b hD hb) (hno b hD)) hnc hout).1 hs

end Pair

theorem fullInsurance_natureG (hP : ∑ s ∈ C.states, C.prob s = 1) {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / Contract.mass C)
    (hn : ∀ b, cap b → NatureRisk C l b) (hrisk : ∀ b, ∃ s, C.welfare l s b < C.welfare l' s b) :
    (SuperiorFL C cap (kG C) l' l ↔ ∃ b, ¬ cap b) ∧ ¬ SuperiorFL C cap (kG C) l l' := by
  have hm1 : Contract.mass C = 1 := hP
  have hsure : ∀ b s, C.welfare l' s b = ex C (C.welfare l) b := fun b s => by
    rw [h s b, hm1, div_one]; rfl
  have hex : ∀ b, ex C (C.welfare l') b = ex C (C.welfare l) b := fun b => by
    unfold ex; simp only [hsure b]; rw [← Finset.sum_mul, hP, one_mul]; rfl
  have hn' : ∀ b, cap b → NatureRisk C l' b := fun b _ =>
    natureRisk_of_sure hP fun s s' => by rw [hsure b s, hsure b s']
  have hle := pair_posG_le (D := fun _ => True) hP
    (fun φ hφ b _ _ => Contract.expect_le_of_mean_floor hφ fun s => (h s b).ge) (fun b _ => hn b)
    (fun b _ => hn' b) (fun b _ _ => (hex b).ge) (fun _ _ hD => absurd trivial hD)
  refine ⟨⟨fun hs => ?_, fun ⟨b, hb⟩ => ?_⟩, not_superiorFL_of_posG hle⟩
  · by_contra hno
    push Not at hno
    exact (pairG_tie (D := fun _ => True) hP (fun b _ => hn b) (fun b _ => hn' b) (fun b _ _ => (hex b).symm)
      (fun b _ hb => absurd (hno b) hb) (fun _ _ hD => absurd trivial hD)).1 hs
  · obtain ⟨s0, h0⟩ := hrisk b
    refine superiorFL_of_posG hle (chooser_min (C.welfare l' s0 b)) (b₀ := b) ?_
    rw [posG_not_cap hb, posG_not_cap hb]
    have hconst : ∀ s, C.welfare l' s b = C.welfare l' s0 b := fun s => by rw [h s b, h s0 b]
    unfold Contract.expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
    · rw [hconst s]
      dsimp only
      rw [min_self]
      exact min_le_right _ _
    · dsimp only
      rw [min_self, min_eq_left h0.le]
      exact h0

theorem valueG_sub_of_sure_or_eq {l l' : C.Law}
    (h : ∀ b, cap b → ((∀ s s', C.welfare l s b = C.welfare l s' b) ∧ ∀ s s', C.welfare l' s b = C.welfare l' s' b)
      ∨ ∀ s, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C cap (kG C) T φ (C.welfare l) - valueF C cap (kG C) T φ (C.welfare l') =
      C.value T φ l - C.value T φ l' := by
  rw [Contract.value_eq, Contract.value_eq]
  unfold valueF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub, ← mul_sub]
  congr 1
  by_cases hb : cap b
  · rcases h b hb with ⟨h1, h2⟩ | h3
    · rw [posG_eq_expect_of_sure h1, posG_eq_expect_of_sure h2]
    · rw [posG_col h3, sub_self]
      unfold Contract.expect
      simp only [h3, sub_self]
  · rw [posG_not_cap hb, posG_not_cap hb]

theorem superiorFL_of_superior_sure_or_eq {l l' : C.Law}
    (h : ∀ b, cap b → ((∀ s s', C.welfare l s b = C.welfare l s' b) ∧ ∀ s s', C.welfare l' s b = C.welfare l' s' b)
      ∨ ∀ s, C.welfare l' s b = C.welfare l s b) (hs : C.Superior l l') : SuperiorFL C cap (kG C) l l' := by
  obtain ⟨hp, φ, hφ, hlt⟩ := hs
  refine ⟨hp.mono fun T hT φ' hφ' => ?_, φ, hφ, hlt.mono fun T hT => ?_⟩
  · have e := valueG_sub_of_sure_or_eq h T φ'
    have := hT φ' hφ'
    linarith
  · have e := valueG_sub_of_sure_or_eq h T φ
    linarith

section CutNature

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ}

theorem _root_.Lex.Contract.Cut.superior_nature (h : Contract.Cut C D lN lF t) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    (SuperiorFL C cap (kG C) lF lN ↔ ∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) ∧
      ¬ SuperiorFL C cap (kG C) lN lF :=
  pairG_iff (D := (· ∈ D)) hP hn hn' (fun b hb _ => h.mean b hb) hnc (fun s b hb => h.others s b hb)

theorem _root_.Lex.Contract.Cut.not_justified_nature (h : Contract.Cut C D lN lF t) (hf : lF ∈ C.feasible)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    ((∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) → ¬ JustifiedF C cap (kG C) lN) ∧
      ((∀ b ∈ D, ex C (C.welfare lN) b = ex C (C.welfare lF) b) → lN ∈ C.feasible →
        (∀ m ∈ C.feasible, m = lN ∨ m = lF) → JustifiedF C cap (kG C) lN) := by
  obtain ⟨h1, -⟩ := h.superior_nature hP hn hn' hnc
  refine ⟨fun hg hj => hj.2 lF hf (h1.2 hg), fun heq hl hall => justifiedF_of_two hl hall fun hs => ?_⟩
  obtain ⟨b, hb, hlt⟩ := h1.1 hs
  rw [heq b hb] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Lex.Insolvency.discharge_superior_nature (h : Contract.Cut C D lN lF t)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    (SuperiorFL C cap (kG C) lF lN ↔ ∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) ∧
      ¬ SuperiorFL C cap (kG C) lN lF :=
  h.superior_nature hP hn hn' hnc

theorem _root_.Lex.Insolvency.exemption_superior_nature (h : Contract.Cut C D lN lF t)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    (SuperiorFL C cap (kG C) lF lN ↔ ∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) ∧
      ¬ SuperiorFL C cap (kG C) lN lF :=
  h.superior_nature hP hn hn' hnc

theorem _root_.Lex.Insolvency.seizure_below_floor_not_justified_nature (h : Contract.Cut C D lN lF t)
    (hf : lF ∈ C.feasible) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    ((∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) → ¬ JustifiedF C cap (kG C) lN) ∧
      ((∀ b ∈ D, ex C (C.welfare lN) b = ex C (C.welfare lF) b) → lN ∈ C.feasible →
        (∀ m ∈ C.feasible, m = lN ∨ m = lF) → JustifiedF C cap (kG C) lN) :=
  h.not_justified_nature hf hP hn hn' hnc

theorem _root_.Lex.Insurance.fund_superior_nature (h : Contract.Cut C D lN lF t)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ D, cap b → NatureRisk C lN b) (hn' : ∀ b ∈ D, cap b → NatureRisk C lF b)
    (hnc : ∀ b ∈ D, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lN s b) :
    (SuperiorFL C cap (kG C) lF lN ↔ ∃ b ∈ D, ex C (C.welfare lN) b < ex C (C.welfare lF) b) ∧
      ¬ SuperiorFL C cap (kG C) lN lF :=
  h.superior_nature hP hn hn' hnc

end CutNature

section FairNature

variable {G : Finset W.Being} {lU lF : C.Law} {v : W.Being → ℝ}

theorem fair_nature (h : Contract.Fair C G lU lF v) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ G, cap b → NatureRisk C lU b) (hnc : ∀ b ∈ G, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lU s b) :
    (SuperiorFL C cap (kG C) lF lU ↔ ∃ b ∈ G, ex C (C.welfare lU) b < v b) ∧ ¬ SuperiorFL C cap (kG C) lU lF ∧
      ((∀ b ∈ G, ex C (C.welfare lU) b = v b) → lU ∈ C.feasible → (∀ m ∈ C.feasible, m = lU ∨ m = lF) →
        JustifiedF C cap (kG C) lU) := by
  have hv : ∀ b ∈ G, ex C (C.welfare lF) b = v b := fun b hb => ex_const hP (v b) fun s => h.sure s b hb
  obtain ⟨h1, h2⟩ := h.toCut.superior_nature hP hn
    (fun b hb _ => natureRisk_of_sure hP fun s s' => by rw [h.sure s b hb, h.sure s' b hb]) hnc
  have h1' : SuperiorFL C cap (kG C) lF lU ↔ ∃ b ∈ G, ex C (C.welfare lU) b < v b := by
    rw [h1]
    constructor
    · rintro ⟨b, hb, hlt⟩; exact ⟨b, hb, by rw [← hv b hb]; exact hlt⟩
    · rintro ⟨b, hb, hlt⟩; exact ⟨b, hb, by rw [hv b hb]; exact hlt⟩
  refine ⟨h1', h2, fun heq hl hall => justifiedF_of_two hl hall fun hs => ?_⟩
  obtain ⟨b, hb, hlt⟩ := h1'.1 hs
  rw [heq b hb] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Lex.Insurance.rated_beats_unravelled_nature (h : Contract.Fair C G lU lF v)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ G, cap b → NatureRisk C lU b) (hnc : ∀ b ∈ G, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lU s b) :
    (SuperiorFL C cap (kG C) lF lU ↔ ∃ b ∈ G, ex C (C.welfare lU) b < v b) ∧ ¬ SuperiorFL C cap (kG C) lU lF ∧
      ((∀ b ∈ G, ex C (C.welfare lU) b = v b) → lU ∈ C.feasible → (∀ m ∈ C.feasible, m = lU ∨ m = lF) →
        JustifiedF C cap (kG C) lU) :=
  fair_nature h hP hn hnc

theorem _root_.Lex.Insurance.deductible_not_justified_of_observable_nature (h : Contract.Fair C G lU lF v)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ G, cap b → NatureRisk C lU b) (hnc : ∀ b ∈ G, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lU s b) :
    (SuperiorFL C cap (kG C) lF lU ↔ ∃ b ∈ G, ex C (C.welfare lU) b < v b) ∧ ¬ SuperiorFL C cap (kG C) lU lF ∧
      ((∀ b ∈ G, ex C (C.welfare lU) b = v b) → lU ∈ C.feasible → (∀ m ∈ C.feasible, m = lU ∨ m = lF) →
        JustifiedF C cap (kG C) lU) :=
  fair_nature h hP hn hnc

theorem _root_.Lex.Insurance.disclosure_beats_separation_nature (h : Contract.Fair C G lU lF v)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ G, cap b → NatureRisk C lU b) (hnc : ∀ b ∈ G, ¬ cap b → ∀ s, C.welfare lF s b = C.welfare lU s b) :
    (SuperiorFL C cap (kG C) lF lU ↔ ∃ b ∈ G, ex C (C.welfare lU) b < v b) ∧ ¬ SuperiorFL C cap (kG C) lU lF ∧
      ((∀ b ∈ G, ex C (C.welfare lU) b = v b) → lU ∈ C.feasible → (∀ m ∈ C.feasible, m = lU ∨ m = lF) →
        JustifiedF C cap (kG C) lU) :=
  fair_nature h hP hn hnc

end FairNature

section PricedNature

variable {I : Finset W.Being} {lU lL : C.Law} {w c k : ℝ} {r : C.State → ℝ}

theorem priced_ex_eq (hV : Corporations.Priced C I lU lL w c k r) {b : W.Being} (hb : b ∈ I) :
    ex C (C.welfare lU) b = ex C (C.welfare lL) b := by
  have e1 : ex C (C.welfare lL) b = ∑ s ∈ C.states,
      (C.prob s * (w + r s) + C.prob s * Corporations.shortfall c (r s) - k * C.prob s) := by
    unfold ex
    exact Finset.sum_congr rfl fun s _ => by
      rw [hV.limited s b hb, Corporations.max_eq_add_shortfall]; ring
  have e2 : ex C (C.welfare lU) b = ∑ s ∈ C.states, C.prob s * (w + r s) := by
    unfold ex
    exact Finset.sum_congr rfl fun s _ => by rw [hV.unlimited s b hb]
  rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hV.fair]
  ring

theorem _root_.Lex.Corporations.Priced.superior_nature (hV : Corporations.Priced C I lU lL w c k r)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ I, cap b → NatureRisk C lU b) (hn' : ∀ b ∈ I, cap b → NatureRisk C lL b)
    (hnc : ∀ b ∈ I, ¬ cap b → ∀ s, C.welfare lL s b = C.welfare lU s b) :
    ¬ SuperiorFL C cap (kG C) lL lU ∧ ¬ SuperiorFL C cap (kG C) lU lL :=
  pairG_tie (D := (· ∈ I)) hP hn hn' (fun _ hb _ => priced_ex_eq hV hb) hnc fun s b hb => hV.others s b hb

theorem _root_.Lex.Corporations.Priced.not_justified_nature (hV : Corporations.Priced C I lU lL w c k r)
    (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ I, cap b → NatureRisk C lU b) (hn' : ∀ b ∈ I, cap b → NatureRisk C lL b)
    (hnc : ∀ b ∈ I, ¬ cap b → ∀ s, C.welfare lL s b = C.welfare lU s b) :
    ¬ SuperiorFL C cap (kG C) lL lU ∧
      (lU ∈ C.feasible → (∀ m ∈ C.feasible, m = lU ∨ m = lL) → JustifiedF C cap (kG C) lU) :=
  let h := (hV.superior_nature hP hn hn' hnc).1
  ⟨h, fun hl hall => justifiedF_of_two hl hall h⟩

theorem _root_.Lex.Corporations.limited_liability_rule_nature {G : Finset W.Being} {lR : C.Law}
    (hV : Corporations.Priced C I lU lR w c k r) {X : Type*} {cc q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : Corporations.EfficientCare cc q h xs) (hne : ¬ Corporations.EfficientCare cc q h xA)
    {base : W.Being → ℝ}
    (hR : Corporations.Reciprocal C G lL base (Corporations.socialCost cc q h xA))
    (hI : Corporations.Insured C G lR base (Corporations.socialCost cc q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lL s b) {g0 : W.Being} (hg0 : g0 ∈ G)
    (hf : lR ∈ C.feasible) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ I, cap b → NatureRisk C lU b) (hn' : ∀ b ∈ I, cap b → NatureRisk C lR b)
    (hnc : ∀ b ∈ I, ¬ cap b → ∀ s, C.welfare lR s b = C.welfare lU s b)
    (hnG : ∀ b ∈ G, cap b → NatureRisk C lL b) :
    ¬ SuperiorFL C cap (kG C) lR lU ∧ ¬ SuperiorFL C cap (kG C) lU lR ∧ SuperiorFL C cap (kG C) lR lL ∧
      ¬ JustifiedF C cap (kG C) lL := by
  obtain ⟨t1, t2⟩ := hV.superior_nature hP hn hn' hnc
  have hlt : Corporations.socialCost cc q h xs < Corporations.socialCost cc q h xA := by
    obtain ⟨y, hy⟩ := not_forall.1 hne
    exact lt_of_le_of_lt (hs y) (not_le.1 hy)
  have exL : ∀ b ∈ G, ex C (C.welfare lL) b = base b - Corporations.socialCost cc q h xA := fun b hb => by
    have e : ex C (C.welfare lL) b = ∑ s ∈ C.states, C.prob s * (base b - Corporations.socialCost cc q h xA) :=
      hR.mean b hb
    rw [e, ← Finset.sum_mul, hP, one_mul]
  have exR : ∀ b ∈ G, ex C (C.welfare lR) b = base b - Corporations.socialCost cc q h xs := fun b hb =>
    ex_const hP _ fun s => hI.sure s b hb
  have hle := pair_posG_le (D := (· ∈ G)) (l := lL) (l' := lR) hP
    (fun φ hφ b _ _ => Corporations.insured_expect_le hR hI hlt.le hout hφ b) hnG
    (fun b hb _ => natureRisk_of_sure hP fun s s' => by rw [hI.sure s b hb, hI.sure s' b hb])
    (fun b hb _ => by rw [exL b hb, exR b hb]; linarith) fun s b hb => hout s b hb
  have hsup : SuperiorFL C cap (kG C) lR lL :=
    superiorFL_of_posG_ex hle (b₀ := g0) (by rw [exL g0 hg0, exR g0 hg0]; linarith)
  exact ⟨t1, t2, hsup, fun hj => hj.2 lR hf hsup⟩

end PricedNature

theorem _root_.Lex.Torts.reciprocal_superior_of_risk_nature {G : Finset W.Being} {l l' : C.Law}
    {base : W.Being → ℝ} {k' : ℝ} (hR : Torts.Reciprocal C G l base fun _ => k') (hI : Torts.Insured C G l' base k')
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b ∈ G, cap b → NatureRisk C l b) (hnc : ∀ b ∈ G, ¬ cap b → ∀ s, C.welfare l' s b = C.welfare l s b) :
    ¬ SuperiorFL C cap (kG C) l' l ∧ ¬ SuperiorFL C cap (kG C) l l' := by
  have hm : ∀ b, b ∈ G → cap b → ex C (C.welfare l) b = ex C (C.welfare l') b := fun b hb _ => by
    have e1 : ex C (C.welfare l) b = ∑ s ∈ C.states, C.prob s * (base b - k') := hR.mean b hb
    rw [e1, ex_const hP (base b - k') fun s => hI.sure s b hb, ← Finset.sum_mul, hP, one_mul]
  exact pairG_tie (D := (· ∈ G)) hP hn
    (fun b hb _ => natureRisk_of_sure hP fun s s' => by rw [hI.sure s b hb, hI.sure s' b hb]) hm hnc
    fun s b hb => hout s b hb

section ExposureNature

theorem exposure_risk (E : Concentration.Exposure C) {l l' : C.Law} {g w : ℝ} (hl : E.Gives l g w)
    (hl' : ∀ s b, C.welfare l' s b = (1 - E.p) * g + E.p * w) (hp0 : 0 < E.p) (hp1 : E.p < 1) (hwg : w < g)
    (b : W.Being) : ∃ s, C.welfare l s b < C.welfare l' s b := by
  have hex : ∃ s, E.exposed s b := by
    by_contra hno
    push Not at hno
    have h0 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = 0 := by
      rw [Finset.filter_false_of_mem fun s _ => hno s, Finset.sum_empty]
    have := E.uniform b
    have hM := E.mass_pos
    have hm : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
    rw [← hm, h0] at this
    nlinarith
  obtain ⟨s1, hs1⟩ := hex
  exact ⟨s1, by rw [hl s1 b, ite_eq_left hs1, hl' s1 b]; nlinarith⟩

theorem _root_.Lex.CoreInstances.Exposure.sure_superior_nature (E : Concentration.Exposure C) {l l' : C.Law}
    {g w : ℝ} (hl : E.Gives l g w) (hl' : ∀ s b, C.welfare l' s b = (1 - E.p) * g + E.p * w) (hp0 : 0 < E.p)
    (hp1 : E.p < 1) (hwg : w < g) (hP : ∑ s ∈ C.states, C.prob s = 1) (hn : ∀ b, cap b → NatureRisk C l b) :
    (SuperiorFL C cap (kG C) l' l ↔ ∃ b, ¬ cap b) ∧ ¬ SuperiorFL C cap (kG C) l l' :=
  fullInsurance_natureG hP (fun s b => by rw [hl' s b, CoreInstances.Exposure.mean_eq E hl b]) hn
    (exposure_risk E hl hl' hp0 hp1 hwg)

theorem _root_.Lex.CoreInstances.control_superior_at_tie_nature (E : Concentration.Exposure C) {lL lX : C.Law}
    {v H c : ℝ} (hL : E.Gives lL v (v - H)) (hX : ∀ s b, C.welfare lX s b = v - c) (htie : c = E.p * H)
    (hH : 0 < H) (hp0 : 0 < E.p) (hp1 : E.p < 1) (hXf : lX ∈ C.feasible) (hP : ∑ s ∈ C.states, C.prob s = 1)
    (hn : ∀ b, cap b → NatureRisk C lL b) :
    (SuperiorFL C cap (kG C) lX lL ↔ ∃ b, ¬ cap b) ∧ ¬ SuperiorFL C cap (kG C) lL lX ∧
      ((∃ b, ¬ cap b) → ¬ JustifiedF C cap (kG C) lL) ∧
      ((∀ b, cap b) → lL ∈ C.feasible → (∀ m ∈ C.feasible, m = lL ∨ m = lX) → JustifiedF C cap (kG C) lL) := by
  obtain ⟨h1, h2⟩ := CoreInstances.Exposure.sure_superior_nature (cap := cap) E hL
    (fun s b => by rw [hX s b, htie]; ring) hp0 hp1 (by linarith) hP hn
  refine ⟨h1, h2, fun hb hj => hj.2 lX hXf (h1.2 hb), fun hall hl hm => justifiedF_of_two hl hm fun hs => ?_⟩
  obtain ⟨b, hb⟩ := h1.1 hs
  exact hb (hall b)

theorem _root_.Lex.CoreInstances.prohibition_superior_at_tie_nature (E : Concentration.Exposure C) {lP lV : C.Law}
    {v V H c : ℝ} (hPr : ∀ s b, C.welfare lP s b = v - V) (hV : E.Gives lV (v - c) (v - H)) (hVH : V < H)
    (htie : (1 - E.p) * c + E.p * H = V) (hp0 : 0 < E.p) (hPf : lP ∈ C.feasible)
    (hP : ∑ s ∈ C.states, C.prob s = 1) (hn : ∀ b, cap b → NatureRisk C lV b) :
    (SuperiorFL C cap (kG C) lP lV ↔ ∃ b, ¬ cap b) ∧ ¬ SuperiorFL C cap (kG C) lV lP ∧
      ((∃ b, ¬ cap b) → ¬ JustifiedF C cap (kG C) lV) ∧
      ((∀ b, cap b) → lV ∈ C.feasible → (∀ m ∈ C.feasible, m = lV ∨ m = lP) → JustifiedF C cap (kG C) lV) := by
  have hp1 : E.p < 1 := by
    by_contra h
    have h1 : E.p = 1 := le_antisymm E.p_mem.2 (not_lt.1 h)
    rw [h1] at htie
    linarith
  have hcH : c < H := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨h1, h2⟩ := CoreInstances.Exposure.sure_superior_nature (cap := cap) E hV
    (fun s b => by rw [hPr s b]; linear_combination htie) hp0 hp1 (by linarith) hP hn
  refine ⟨h1, h2, fun hb hj => hj.2 lP hPf (h1.2 hb), fun hall hl hm => justifiedF_of_two hl hm fun hs => ?_⟩
  obtain ⟨b, hb⟩ := h1.1 hs
  exact hb (hall b)

end ExposureNature

theorem _root_.Lex.Insurance.noDutyToTest_superior_nature [Nonempty C.State] {G : Finset W.Being} {lT lN : C.Law}
    {a q : ℝ} {π : W.Being → ℝ} (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b)
    (hN : ∀ s, ∀ b ∈ G, C.welfare lN s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < π b₀) : SuperiorFL C cap (kG C) lN lT := by
  refine superiorFL_of_superior_sure_or_eq (fun b _ => ?_) (Insurance.noDutyToTest_superior hT hN hbud hout hb₀ hdiff)
  by_cases hb : b ∈ G
  · exact Or.inl ⟨fun s s' => by rw [hN s b hb, hN s' b hb], fun s s' => by rw [hT s b hb, hT s' b hb]⟩
  · exact Or.inr fun s => hout s b hb

theorem _root_.Lex.Insolvency.Models.cut_consistent_nature :
    Sep Insolvency.Models.cCT ∧
      ex Insolvency.Models.cCT (Insolvency.Models.cCT.welfare false) 0 =
        ex Insolvency.Models.cCT (Insolvency.Models.cCT.welfare true) 0 ∧
      ∀ cap : Finance.Models.world.Being → Prop,
        SuperiorFL Insolvency.Models.cCT cap (kG Insolvency.Models.cCT) true false ∧
          ¬ JustifiedF Insolvency.Models.cCT cap (kG Insolvency.Models.cCT) false := by
  have hs : Sep Insolvency.Models.cCT := by
    apg_sep_core
  obtain ⟨hC, hnj, -⟩ := Insolvency.Models.cut_consistent
  have hsup : Insolvency.Models.cCT.Superior true false :=
    hC.superior (Finset.mem_singleton_self 0) (s₀ := 0) (by show Insolvency.Models.wCT false 0 0 < 0; norm_num [Insolvency.Models.wCT])
  refine ⟨hs, ?_, fun cap => ⟨superiorG_of_sep cap hs hsup, not_justifiedG_of_sep cap hs hnj⟩⟩
  show ∑ s : Fin 3, (1 : ℝ) * Insolvency.Models.wCT false s 0 = ∑ s : Fin 3, (1 : ℝ) * Insolvency.Models.wCT true s 0
  simp [Insolvency.Models.wCT, Fin.sum_univ_three]
  norm_num

end APGRowsIINature

namespace JointAllII

open JointSociety APCommonFactor APGRowsII

theorem jointAllII_more_nature :
    ∑ s ∈ C₃.states, C₃.prob s * C₃.welfare (.inl lNoExit) s (4, 0) <
        ∑ s ∈ C₃.states, C₃.prob s * C₃.welfare (.inl lStar) s (4, 0) ∧
      ∀ cap : socWorld.Being → Prop,
        SuperiorFL C₃ cap (kG C₃) (.inl lStar) (.inl lNoExit) ∧ ¬ JustifiedF C₃ cap (kG C₃) (.inl lNoExit) := by
  refine ⟨?_, fun cap => ?_⟩
  · rw [mean_noExit, sum3, star4, star4, star4]
    norm_num
  · have hsup : SuperiorFL C₃ cap (kG C₃) (.inl lStar) (.inl lNoExit) :=
      superiorF_of_pareto (fun s b => by rw [noExit_eq]; split_ifs <;> linarith)
        ⟨0, (4, 0), by rw [noExit_eq, star4]; norm_num⟩
    exact ⟨hsup, fun hj => hj.2 _ star_feasibleT hsup⟩

end JointAllII
end Lex
