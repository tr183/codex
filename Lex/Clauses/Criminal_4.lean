import Lex.Clauses.Criminal_3
import Lex.CriminalGaps
import Lex.Policing
import Lex.LiabilityPayer

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R28

open Step1Veiled Suffering

def R28_4_before (m n x y : ℝ) (c : Bool) : Prop := R2_4_before m n x y c

def R28_4 (m n x y : ℝ) (P : Set Bool) : Prop :=
  (y < x → n * y < m * x → P = {false}) ∧
  (x ≤ y → m * x < n * y → P = {true}) ∧
  (y < x ∧ m * x < n * y → P = Set.univ) ∧
  (m * x = n * y → (y < x → P = {false}) ∧ (x < y → P = {true}) ∧ (x = y → P = Set.univ))

theorem R28_4_iff (M : TGData) (hyx : M.y < M.x) (P : Set Bool) :
    R28_4 M.m M.n M.x M.y P ↔ P = {l | (contract M.spec).Justified l} := by
  obtain ⟨h1, h2⟩ := tg_justified_set M hyx
  unfold R28_4
  constructor
  · rintro ⟨ha, -, hb, hc⟩
    rcases le_or_gt ((M.n : ℝ) * M.y) (M.m * M.x) with h | h
    · rw [h1 h]
      rcases h.lt_or_eq with h' | h'
      · exact ha hyx h'
      · exact (hc h'.symm).1 hyx
    · rw [h2 h]
      exact hb ⟨hyx, h⟩
  · intro hP
    exact ⟨fun _ h => hP.trans (h1 h.le), fun h' _ => absurd h' (not_le.2 hyx), fun h => hP.trans (h2 h.2),
      fun h => ⟨fun _ => hP.trans (h1 h.ge), fun h' => absurd h' (not_lt.2 hyx.le), fun h' => absurd h' hyx.ne'⟩⟩

def R28_4_fix (m n x y : ℝ) (c : Bool) : Prop := R2_4_fix m n x y c

theorem R28_4_fix_iff (M : TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) (c : Bool) :
    R28_4_fix M.m M.n M.x M.y c ↔
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {c} :=
  R2_4_fix_iff M ht0 htx hyx c

theorem R28_4_gap (m n x y : ℝ) (heq : m * x = n * y) (hyx : y < x) :
    R28_4_before m n x y true ∧ ¬ R28_4_fix m n x y true :=
  R2_4_gap m n x y heq hyx

variable {W : World} {C : Contract W}

def R28_4c (honest abuse : ℝ) : Prop := honest ≤ abuse

theorem R28_4c_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) :
    R28_4c (Contract.honestTotal C o hon) (Contract.pBad C o * A) ↔ C.Superior lR lS :=
  (CriminalGaps.rule_superior_iff hE hB hlh hd hA).symm

end R28

section R31_36

variable {W : World} {C : Contract W}

def R31_1 (l c : C.Law) : Prop := c = l

theorem R31_1_iff (L : Contract.Ledger C) {l lX : C.Law} (hm : C.feasible = {l, lX}) (hact : C.act l = C.act lX)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b) (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lX s b) (c : C.Law) : R31_1 l c ↔ C.Justified c :=
  (pick2 hm (Policing.excess_force_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R31_4 (θ β : ℝ) : Prop := θ = β

theorem R31_4_iff {β θ E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    R31_4 θ β ↔ ∀ V : ℝ, θ * E ≤ β * V ↔ E ≤ V :=
  (LiabilityPayer.share_aligns_iff hβ hE).symm

def R32_1 (lGuard c : C.Law) : Prop := c = lGuard

theorem R32_1_iff (L : Contract.Ledger C) {lGuard lPunish : C.Law} (hm : C.feasible = {lGuard, lPunish})
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) (c : C.Law) : R32_1 lGuard c ↔ C.Justified c :=
  (pick2 hm (CriminalProcedure.punish_incapable_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R32_2 (B : Evidence.Burden C) (c : C.Law) : Prop := c = B.onClaimant

theorem R32_2_iff (B : Evidence.Burden C) (hrare : B.PV < B.PN) (hm : C.feasible = {B.onClaimant, B.onDefendant})
    (c : C.Law) : R32_2 B c ↔ C.Justified c :=
  (pick2_sup hm (Defences.incapacity_burden B hrare) c).symm

def R34_1 (T p Smax : ℝ) : Prop := p * Smax < T

theorem R34_1_iff {T p Smax : ℝ} (hp : 0 ≤ p) : R34_1 T p Smax ↔ ∀ S, S ≤ Smax → p * S < T :=
  ⟨fun h S hS => Defences.duress_undeterrable hp hS h, fun h => h Smax le_rfl⟩

def R36_1 (lD c : C.Law) : Prop := c = lD

theorem R36_1_iff {lU lD : C.Law} (hm : C.feasible = {lD, lU}) (hle : ∀ s b, C.welfare lU s b ≤ C.welfare lD s b)
    (hlt : ∃ s b, C.welfare lU s b < C.welfare lD s b) (c : C.Law) : R36_1 lD c ↔ C.Justified c :=
  (pick2_sup hm (Policing.entrapment_defence_superior (by rw [hm]; simp) hle hlt).1 c).symm

end R31_36

end Criminal
end Clauses
end Lex
