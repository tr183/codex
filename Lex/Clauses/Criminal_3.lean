import Lex.Clauses.Criminal_2
import Lex.Defences
import Lex.ForceOnTheEvidence
import Lex.RetreatRegion

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R25

variable {W : World} {C : Contract W}

def R25_1 (lD c : C.Law) : Prop := c = lD

theorem R25_1_iff {lN lD : C.Law} {att vic : C.State → W.Being} (h : Contract.PairShift C lN lD att vic)
    (hm : C.feasible = {lD, lN}) (c : C.Law) : R25_1 lD c ↔ C.Justified c :=
  (pick2 hm (Defences.no_defence_not_justified h (by rw [hm]; simp)) c).symm

open RetreatRegion

def R25_4a (c f s F : ℝ) : Prop := c < f ∧ c ≤ s * f ∧ 0 < F

theorem R25_4a_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) {s : ℝ}
    (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) :
    R25_4a c f s (foughtMass C lS lR att vic c f w w) ↔ C.Superior lR lS := by
  rw [retreat_superior_iff h hc hf, R25_4a, ← hs]
  have : c ≤ s * f ↔ c * attackMass C lS lR att vic c f w w ≤ f * (s * attackMass C lS lR att vic c f w w) := by
    rw [show f * (s * attackMass C lS lR att vic c f w w) = (s * f) * attackMass C lS lR att vic c f w w by ring]
    exact (mul_le_mul_iff_of_pos_right hM).symm
  rw [this]
  tauto

def R25_4a_stand (c f F : ℝ) : Prop := f ≤ c ∨ F = 0

theorem R25_4a_stand_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    R25_4a_stand c f (foughtMass C lS lR att vic c f w w) ↔ C.Prefers lS lR := (stand_prefers_iff h hc hf).symm

def R25_4b_before (c f s : ℝ) : Prop := s * f < c ∧ c < f

def R25_4b (c f s : ℝ) : Prop := 0 < s ∧ s * f < c ∧ c < f

def R25_4b_fix (c f s : ℝ) : Prop := 0 < s ∧ s * f < c ∧ c < f

theorem R25_4b_fix_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) {s : ℝ}
    (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) :
    R25_4b_fix c f s ↔ (¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR) := by
  rw [retreat_split_iff h hc hf, R25_4b_fix, ← hs]
  have e1 : f * (s * attackMass C lS lR att vic c f w w) < c * attackMass C lS lR att vic c f w w ↔ s * f < c := by
    rw [show f * (s * attackMass C lS lR att vic c f w w) = (s * f) * attackMass C lS lR att vic c f w w by ring]
    exact mul_lt_mul_iff_of_pos_right hM
  have e2 : 0 < s * attackMass C lS lR att vic c f w w ↔ 0 < s := mul_pos_iff_of_pos_right hM
  rw [e1, e2]
  tauto

theorem R25_4b_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f w : ℝ}
    (h : RetreatAt C lS lR att vic c f w w) (hc : 0 ≤ c) (hf : 0 ≤ f) {s : ℝ}
    (hM : 0 < attackMass C lS lR att vic c f w w)
    (hs : s * attackMass C lS lR att vic c f w w = foughtMass C lS lR att vic c f w w) :
    R25_4b c f s ↔ (¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR) :=
  R25_4b_fix_iff h hc hf hM hs

theorem R25_4b_gap {c f : ℝ} (hc : 0 < c) (hcf : c < f) : R25_4b_before c f 0 ∧ ¬ R25_4b_fix c f 0 :=
  ⟨⟨by simpa using hc, hcf⟩, fun h => lt_irrefl _ h.1⟩

def R25_4c (c f s : ℝ) : Prop := c ≤ s * f

theorem R25_4c_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 ≤ f) (hw : wA ≤ wD) {s : ℝ}
    (hM : 0 < attackMass C lS lR att vic c f wA wD)
    (hs : s * attackMass C lS lR att vic c f wA wD = foughtMass C lS lR att vic c f wA wD) :
    R25_4c c f s ↔ C.Prefers lR lS := by
  rw [retreat_prefers_iff_of_le h hc hf hw, R25_4c, ← hs,
    show f * (s * attackMass C lS lR att vic c f wA wD) = (s * f) * attackMass C lS lR att vic c f wA wD by ring]
  exact (mul_le_mul_iff_of_pos_right hM).symm

def R25_4c_stand (c f δ : ℝ) : Prop := f + δ ≤ c

theorem R25_4c_stand_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 < f) (hw : wA ≤ wD)
    (hF : 0 < foughtMass C lS lR att vic c f wA wD) : R25_4c_stand c f (wD - wA) ↔ C.Prefers lS lR := by
  rw [(retreat_exact h hc hf.le).2.1, R25_4c_stand, GainCovers, max_eq_left (sub_nonneg.2 hw)]
  have hFM := foughtMass_le (C := C) (lS := lS) (lR := lR) (att := att) (vic := vic) (c := c) (f := f) (wA := wA)
    (wD := wD)
  constructor
  · intro h1
    refine Or.inr ⟨by linarith, ?_⟩
    calc _ ≤ attackMass C lS lR att vic c f wA wD * f := mul_le_mul_of_nonneg_right hFM hf.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hF.le.trans hFM)
  · rintro (h1 | h1)
    · exact absurd h1 (mul_pos hF hf).ne'
    · linarith [h1.1]

def R25_4d (c f s Δ : ℝ) : Prop := c = 0 ∨ c ≤ s * (f - Δ)

theorem R25_4d_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f wA wD : ℝ}
    (h : RetreatAt C lS lR att vic c f wA wD) (hc : 0 ≤ c) (hf : 0 ≤ f) (hw : wD < wA) {s : ℝ}
    (hM : 0 < attackMass C lS lR att vic c f wA wD)
    (hs : s * attackMass C lS lR att vic c f wA wD = foughtMass C lS lR att vic c f wA wD) :
    R25_4d c f s (wA - wD) ↔ C.Prefers lR lS := by
  rw [retreat_prefers_iff_of_lt h hc hf hw, R25_4d, ← hs, mul_eq_zero,
    show (f - (wA - wD)) * (s * attackMass C lS lR att vic c f wA wD) =
      (s * (f - (wA - wD))) * attackMass C lS lR att vic c f wA wD by ring,
    mul_le_mul_iff_of_pos_right hM]
  simp [hM.ne']

end R25

section R26_27

variable {W : World} {C : Contract W}

def R26_1 (h A f u q : ℝ) : Prop := u * f < A ∧ h / (h + (A - u * f)) < q

theorem R26_1_iff {h A f u q : ℝ} (hh : 0 ≤ h) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    R26_1 h A f u q ↔ 0 < ForceOnTheEvidence.worth A f h u q := by
  by_cases hu : u * f < A
  · rw [ForceOnTheEvidence.more_iff hh hu, R26_1, and_iff_right hu, Defences.handBelief]
  · refine iff_of_false (fun h2 => hu h2.1) (not_lt.2 ?_)
    have a := mul_le_mul_of_nonneg_left (not_lt.1 hu) h0
    have b := mul_nonneg (sub_nonneg.2 h1) hh
    unfold ForceOnTheEvidence.worth
    linarith

def R26_1_within (d h μ : ℝ) : Prop := d / (d + h) ≤ μ

theorem R26_1_within_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) : R26_1_within d h μ ↔ (1 - μ) * d ≤ μ * h :=
  (Defences.warranted_iff hd hh).symm

def R27_1 (lN c : C.Law) : Prop := c = lN

theorem R27_1_iff {lP lN : C.Law} {saved : C.State → W.Being} (h : Defences.LesserEvil C lP lN saved)
    (hm : C.feasible = {lN, lP}) (c : C.Law) : R27_1 lN c ↔ C.Justified c :=
  (pick2 hm (h.prohibition_not_justified (by rw [hm]; simp)) c).symm

open Step1DefaultsB Suffering in

def R27_4 (c d : ℝ) (x : Bool) : Prop := c < d → x = true

open Step1DefaultsB Suffering in

theorem R27_4_iff (M : SMData) (hcd : M.c < M.d) (I : Institutions (contract M.spec)) (t : ℝ) (x : Bool) :
    R27_4 M.c M.d x ↔ (contract M.spec).Cascade I t = {x} := by
  rw [R27_4_permission M hcd I t, Set.singleton_eq_singleton_iff, R27_4]
  exact ⟨fun h => (h hcd).symm, fun h _ => h.symm⟩

end R26_27

end Criminal
end Clauses
end Lex
