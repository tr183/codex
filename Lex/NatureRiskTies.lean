import Lex.APCommonFactor
import Lex.General.Cascade

open Finset Filter

namespace Lex
namespace NatureRiskTies

open Classical Contract HybridRisk APBridge APBridgeII APCommonFactor

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem filterOr_eq_of_all {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, P l) : filterOr C S P = S :=
  General.Cascade.filterOr_of_all h

theorem filterOr_eq_of_none {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, ¬ P l) : filterOr C S P = S :=
  General.Cascade.filterOr_of_none h

theorem filterOr_singleton (l : C.Law) (P : C.Law → Prop) : filterOr C {l} P = {l} :=
  General.filterOr_singleton l P

theorem filterOr_pair_left {l l' : C.Law} {P : C.Law → Prop} (h : P l) (h' : ¬ P l') :
    filterOr C {l, l'} P = {l} :=
  General.filterOr_pair h h'

theorem filterOr_pair_same {l l' : C.Law} {P : C.Law → Prop} (h : (P l ∧ P l') ∨ (¬ P l ∧ ¬ P l')) :
    filterOr C {l, l'} P = {l, l'} :=
  General.Cascade.filterOr_pair_same h

def CascadeG (C : Contract W) (cap : W.Being → Prop) (I : Institutions C) (t : ℝ) : Set C.Law :=
  stepsAfterH C cap I t (filterOr C {l | JustifiedF C cap (kG C) l} (VeiledProtectsF C cap (kG C)))

section Step1
variable {K : Type*} {κ : W.Being → C.State → K}

theorem step1_tie_excused {l l' : C.Law} (h : PrefersFL C cap κ l l') : ExcusedF C cap κ l l' := h

theorem step1_keeps_ties {l : C.Law} (h : ∀ l' ∈ C.feasible, PrefersFL C cap κ l l') :
    VeiledProtectsF C cap κ l :=
  fun l' hl' _ => h l' hl'

theorem step1_set_of_ties {S : Set C.Law} (h : ∀ l ∈ S, ∀ l' ∈ C.feasible, PrefersFL C cap κ l l') :
    filterOr C S (VeiledProtectsF C cap κ) = S :=
  filterOr_eq_of_all fun l hl => step1_keeps_ties (h l hl)

end Step1

section Step2
variable {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

theorem not_wfsH_of_tie {l : C.Law} {b : W.Being} {x : W.Liberty} (hnf : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible)
    (htie : ∀ T, valueH C cap T id (C.welfare l) ≤ valueH C cap T id (judged C compt l (lift l b x) b)) :
    ¬ WeighedFreedomStrictH C cap compt lift l := by
  intro h
  obtain ⟨T, hT⟩ := (h b x hnf hf).exists
  exact absurd (htie T) (not_le.2 hT)

theorem valueH_id_le_of_ex_le {w w' : C.State → W.Being → ℝ} (h : ∀ b, ex C w b ≤ ex C w' b) (T : ℕ) :
    valueH C cap T id w ≤ valueH C cap T id w' := by
  unfold valueH
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold pos
  split_ifs
  · exact h b
  · have := h b
    unfold ex at this
    simpa using this

theorem not_wfsH_of_mean_tie {l : C.Law} {b : W.Being} {x : W.Liberty} (hnf : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hm : ∀ c, ex C (C.welfare l) c ≤ ex C (judged C compt l (lift l b x) b) c) :
    ¬ WeighedFreedomStrictH C cap compt lift l :=
  not_wfsH_of_tie hnf hf fun T => valueH_id_le_of_ex_le hm T

theorem wfsH_of_free {l : C.Law} (h : ∀ b x, C.free l b x) : WeighedFreedomStrictH C cap compt lift l :=
  fun b x hnf _ => absurd (h b x) hnf

end Step2

section Pairs
variable (I : Institutions C) (t : ℝ)

theorem stepsAfter_mandate {lO lM : C.Law} (hO : WeighedFreedomStrictH C cap I.competent I.lift lO)
    (hM : ¬ WeighedFreedomStrictH C cap I.competent I.lift lM) :
    stepsAfterH C cap I t {lO, lM} = {lO} := by
  unfold stepsAfterH
  rw [filterOr_pair_left hO hM, filterOr_singleton, filterOr_singleton, filterOr_singleton]

theorem stepsAfter_floor {lF lN : C.Law}
    (h2 : (WeighedFreedomStrictH C cap I.competent I.lift lF ∧ WeighedFreedomStrictH C cap I.competent I.lift lN) ∨
      (¬ WeighedFreedomStrictH C cap I.competent I.lift lF ∧ ¬ WeighedFreedomStrictH C cap I.competent I.lift lN))
    (h3 : (CheckedCH C cap I.holder I.toControl lF ∧ CheckedCH C cap I.holder I.toControl lN) ∨
      (¬ CheckedCH C cap I.holder I.toControl lF ∧ ¬ CheckedCH C cap I.holder I.toControl lN))
    (h4 : (EqualRightsAmong C (Alike C lF) lF ∧ EqualRightsAmong C (Alike C lN) lN) ∨
      (¬ EqualRightsAmong C (Alike C lF) lF ∧ ¬ EqualRightsAmong C (Alike C lN) lN))
    (hF : Floor C t lF) (hN : ¬ Floor C t lN) :
    stepsAfterH C cap I t {lF, lN} = {lF} := by
  unfold stepsAfterH
  rw [filterOr_pair_same h2, filterOr_pair_same h3, filterOr_pair_same h4, filterOr_pair_left hF hN]

theorem stepsAfter_idle {l l' : C.Law}
    (h2 : (WeighedFreedomStrictH C cap I.competent I.lift l ∧ WeighedFreedomStrictH C cap I.competent I.lift l') ∨
      (¬ WeighedFreedomStrictH C cap I.competent I.lift l ∧ ¬ WeighedFreedomStrictH C cap I.competent I.lift l'))
    (h3 : (CheckedCH C cap I.holder I.toControl l ∧ CheckedCH C cap I.holder I.toControl l') ∨
      (¬ CheckedCH C cap I.holder I.toControl l ∧ ¬ CheckedCH C cap I.holder I.toControl l'))
    (h4 : (EqualRightsAmong C (Alike C l) l ∧ EqualRightsAmong C (Alike C l') l') ∨
      (¬ EqualRightsAmong C (Alike C l) l ∧ ¬ EqualRightsAmong C (Alike C l') l'))
    (h5 : (Floor C t l ∧ Floor C t l') ∨ (¬ Floor C t l ∧ ¬ Floor C t l')) :
    stepsAfterH C cap I t {l, l'} = {l, l'} := by
  unfold stepsAfterH
  rw [filterOr_pair_same h2, filterOr_pair_same h3, filterOr_pair_same h4, filterOr_pair_same h5]

theorem cascadeG_mandate {lO lM : C.Law} (hJ : {l | JustifiedF C cap (kG C) l} = {lO, lM})
    (tO : ∀ l' ∈ C.feasible, PrefersFL C cap (kG C) lO l') (tM : ∀ l' ∈ C.feasible, PrefersFL C cap (kG C) lM l')
    (hO : WeighedFreedomStrictH C cap I.competent I.lift lO)
    (hM : ¬ WeighedFreedomStrictH C cap I.competent I.lift lM) :
    CascadeG C cap I t = {lO} := by
  unfold CascadeG
  rw [hJ, step1_set_of_ties (fun l hl => by rcases hl with rfl | rfl; exacts [tO, tM])]
  exact stepsAfter_mandate I t hO hM

theorem cascadeG_floor {lF lN : C.Law} (hJ : {l | JustifiedF C cap (kG C) l} = {lF, lN})
    (tF : ∀ l' ∈ C.feasible, PrefersFL C cap (kG C) lF l') (tN : ∀ l' ∈ C.feasible, PrefersFL C cap (kG C) lN l')
    (h2 : (WeighedFreedomStrictH C cap I.competent I.lift lF ∧ WeighedFreedomStrictH C cap I.competent I.lift lN) ∨
      (¬ WeighedFreedomStrictH C cap I.competent I.lift lF ∧ ¬ WeighedFreedomStrictH C cap I.competent I.lift lN))
    (h3 : (CheckedCH C cap I.holder I.toControl lF ∧ CheckedCH C cap I.holder I.toControl lN) ∨
      (¬ CheckedCH C cap I.holder I.toControl lF ∧ ¬ CheckedCH C cap I.holder I.toControl lN))
    (h4 : (EqualRightsAmong C (Alike C lF) lF ∧ EqualRightsAmong C (Alike C lN) lN) ∨
      (¬ EqualRightsAmong C (Alike C lF) lF ∧ ¬ EqualRightsAmong C (Alike C lN) lN))
    (hF : Floor C t lF) (hN : ¬ Floor C t lN) :
    CascadeG C cap I t = {lF} := by
  unfold CascadeG
  rw [hJ, step1_set_of_ties (fun l hl => by rcases hl with rfl | rfl; exacts [tF, tN])]
  exact stepsAfter_floor I t h2 h3 h4 hF hN

end Pairs

end NatureRiskTies
end Lex
