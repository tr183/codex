import Lex.Suffering
import Lex.CriminalGaps
import Lex.ConstFamiliesII
import Lex.Simplicity
import Lex.DueProcess
import Lex.Clauses.Civil

open Finset Filter

set_option linter.unusedSectionVars false

namespace Lex
namespace Clauses
namespace Const

section A21

variable {W : World} {C : Contract W}

def C21_1 (C : Contract W) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, (∀ s c, Suffering.goods C l s c ≤ Suffering.goods C l' s c) →
    (∀ s c, C.suffering l' s c ≤ C.suffering l s c) → ∀ s c, C.suffering l' s c = C.suffering l s c

theorem C21_1_iff {l : C.Law} (h : C.Justified l) : C21_1 C l ↔ True :=
  ⟨fun _ => trivial, fun _ _ hl' hg hs => Suffering.justified_no_free_relief h hl' hg hs⟩

end A21

section A22

variable {W : World} {C : Contract W}

def C22_1_before (C : Contract W) (o : W.Being) (A : ℝ) (hon : C.State → ℝ) : Prop :=
  Contract.honestTotal C o hon < Contract.pBad C o * A

def C22_1 (C : Contract W) (o : W.Being) (A : ℝ) (hon : C.State → ℝ) : Prop :=
  Contract.honestTotal C o hon ≤ Contract.pBad C o * A

theorem C22_1_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) : C22_1 C o A hon ↔ C.Superior lR lS :=
  (CriminalGaps.rule_superior_iff hE hB hlh hd hA).symm

theorem C22_1_before_gap {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) :
    (C22_1_before C o A hon ↔ C.Superior lR lS) ↔ Contract.honestTotal C o hon ≠ Contract.pBad C o * A := by
  rw [← C22_1_iff hE hB hlh hd hA]
  unfold C22_1_before C22_1
  constructor
  · intro h heq; exact (ne_of_lt (h.2 heq.le)) heq
  · intro hne; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

end A22

section A32

open ConstFamiliesII

def C32 (p cg cv wg wv h A : ℝ) : Prop := wg + h ≤ wv - A ∧ cv * p * A ≤ cg * (1 - p) * h

def C32_derived (p cg cv wg wv h A : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → cv * p * (φ wv - φ (wv - A)) ≤ cg * (1 - p) * (φ (wg + h) - φ wg)

theorem C32_iff {p cg cv wg wv h A : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hcv : 0 < cv) (hh : 0 < h) (hA : 0 ≤ A)
    (hwv : wg ≤ wv) (hband : wv - A < wg ∨ wg + h ≤ wv - A) :
    C32 p cg cv wg wv h A ↔ C32_derived p cg cv wg wv h A := by
  constructor
  · rintro ⟨hprog, hbound⟩ φ hφ
    exact designation_prefers hφ hp0.le hp1 hcv.le hh hA hprog hbound
  · intro hall
    have hprog : wg + h ≤ wv - A := by
      rcases hband with hreg | hprog
      · exfalso
        have h1 := designation_cautious (cg := cg) hp0 hp1 hcv hh.le hreg hwv
        have h2 : cv * p * (min wv wg - min (wv - A) wg) ≤ cg * (1 - p) * (min (wg + h) wg - min wg wg) :=
          hall (fun x => min x wg) (chooser_min wg)
        linarith
      · exact hprog
    refine ⟨hprog, ?_⟩
    have h3 : cv * p * (wv - (wv - A)) ≤ cg * (1 - p) * ((wg + h) - wg) := hall id chooser_id
    have e1 : cv * p * (wv - (wv - A)) = cv * p * A := by ring
    have e2 : cg * (1 - p) * ((wg + h) - wg) = cg * (1 - p) * h := by ring
    rw [e1, e2] at h3
    exact h3

end A32

section A33

variable {W : World} {C : Contract W} {l l' : C.Law}

def C33_2_before (D : Simplicity.Detail C l l') : Prop := D.burden < D.accuracy

def C33_2 (D : Simplicity.Detail C l l') : Prop := D.burden ≤ D.accuracy

theorem C33_2_iff (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : C33_2 D ↔ C.Superior l' l :=
  (D.superior_iff hR hg).symm

theorem C33_2_before_gap (D : Simplicity.Detail C l l') {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    (C33_2_before D ↔ C.Superior l' l) ↔ D.burden ≠ D.accuracy := by
  rw [← C33_2_iff D hR hg]
  unfold C33_2_before C33_2
  constructor
  · intro h heq; exact (ne_of_lt (h.2 heq.le)) heq
  · intro hne; exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

end A33

section A40

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E]

open DueProcess

def C40_4 (T : Trial C E) (t : ℝ) : Prop :=
  C.chance T.accused * T.pen / (C.chance T.victim * T.harm) ≤ t

theorem C40_4_iff (T : Trial C E) (t : ℝ) : C40_4 T t ↔ T.tOf id ≤ t := by
  rw [C40_4, T.tOf_id]

theorem C40_4_holds (T : Trial C E) (hS : T.Severe) {φ : ℝ → ℝ} (hφ : Chooser φ) (h₂ : 0 < T.cost₂ φ) :
    C40_4 T (T.tOf φ) :=
  (C40_4_iff T _).2 (T.severe_raises hS hφ h₂)

end A40

section A42

open BandsFractions

def C42_2 (x y t : ℝ) : Prop := t = (x - y) / 2

theorem C42_2_iff (x y t : ℝ) :
    C42_2 x y t ↔ ∀ φ : ℝ → ℝ, ConcaveOn ℝ Set.univ φ → ∀ t', pairVal φ x y t' ≤ pairVal φ x y t :=
  Clauses.V24_3_fix_iff x y t

def C42_2_half (H t : ℝ) : Prop := t = H / 2

theorem C42_2_half_iff (w H t : ℝ) :
    C42_2_half H t ↔ ∀ φ : ℝ → ℝ, ConcaveOn ℝ Set.univ φ → ∀ t', pairVal φ w (w - H) t' ≤ pairVal φ w (w - H) t := by
  rw [← C42_2_iff, C42_2_half, C42_2]
  constructor <;> intro h <;> rw [h] <;> ring

end A42

end Const
end Clauses
end Lex
