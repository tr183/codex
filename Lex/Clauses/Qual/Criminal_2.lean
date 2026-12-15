import Lex.Clauses.Qual.FeaturesCriminal
import Lex.Sanctions
import Lex.HumaneLots
import Lex.Lineages
import Lex.PersonalRights
import Lex.Step1DefaultsB

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Criminal

variable {W : World} {C : Contract W}

def R16_1 (lK c : C.Law) : Prop := Picks lK c

theorem R16_1_iff (F : Windfalls C) {lN lK : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lK s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lK s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lK s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lK s b = C.welfare lN s b)
    (hm : C.feasible = {lK, lN}) (c : C.Law) : R16_1 lK c ↔ C.Justified c :=
  picks_iff_of_superior hm (Sanctions.confiscation_superior F hG hpos hgo hwo hv hrest) c

def R17_1 (lS c : C.Law) : Prop := Picks lS c

theorem R17_1_iff (L : Contract.Ledger C) {lS lL : C.Law} (hm : C.feasible = {lS, lL})
    (hact : C.act lS = C.act lL) (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b)
    {conv : C.State → W.Being → Prop} {v t t' : ℝ} (hv : 0 < v) (htt : t < t')
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) (c : C.Law) :
    R17_1 lS c ↔ C.Justified c :=
  picks_iff_of_not_justified hm
    (Sanctions.longer_term_not_justified L (by rw [hm]; simp) hact hr hv htt hS hL hN hex) c

def R17_2 (lM c : C.Law) : Prop := Picks lM c

theorem R17_2_iff (L : Contract.Ledger C) {lM lH : C.Law} (hm : C.feasible = {lM, lH}) (hact : C.act lM = C.act lH)
    (hr : ∀ s b, L.receipt lM s b = L.receipt lH s b) {h v : ℝ} (hv : 0 < v) (hvh : v < h)
    {tH tM : W.Being → ℝ} (heq : ∀ b, v * tM b = h * tH b) {rel : C.State → W.Being → ℝ}
    (hrel : ∀ s b, 0 ≤ rel s b)
    (bM : ∀ s b, L.burden lM s b = v * min (rel s b) (tM b))
    (bH : ∀ s b, L.burden lH s b = h * min (rel s b) (tH b))
    (hearly : ∃ s b, 0 < rel s b ∧ rel s b < tM b) (c : C.Law) : R17_2 lM c ↔ C.Justified c :=
  picks_iff_of_superior hm (Sanctions.humane_superior L hact hr hv hvh heq hrel bM bH hearly) c

def R17_3 (lM c : C.Law) : Prop := Picks lM c

theorem R17_3_iff {lM lH : C.Law} (huniv : ∀ k, k = lM ∨ k = lH) (hM : lM ∈ C.feasible) (hJM : C.Justified lM)
    {A : Finset W.Being} (hA : ∀ s b, b ∉ A → C.suffering lH s b = C.suffering lM s b)
    (hle : ∀ s b, C.suffering lM s b ≤ C.suffering lH s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering lM s₀ x < C.suffering lH s₀ x) (I : Institutions C) (t : ℝ) (c : C.Law) :
    R17_3 lM c ↔ c ∈ Step1Veiled.CascadeV C I t := by
  rw [(HumaneLots.humane_kept huniv hM hJM hA hle hx I t).2.2]
  exact Iff.rfl

def R18_1 (lP c : C.Law) : Prop := Picks lP c

theorem R18_1_iff (L : Contract.Ledger C) {lP lT : C.Law} (hm : C.feasible = {lP, lT}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lP lT e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R18_1 lP c ↔ C.Justified c :=
  picks_iff_of_superior hm (h.superior hpos) c

def R18_2 (lR c : C.Law) : Prop := Picks lR c

theorem R18_2_iff (L : Contract.Ledger C) {lR lD : C.Law} (hm : C.feasible = {lR, lD}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lR lD e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R18_2 lR c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (h.not_justified (by rw [hm]; simp) hpos) c

open Suffering in

def R18_3 (M : Step1DefaultsB.SMData) (c : (contract M.spec).Law) : Prop := Picks (C := contract M.spec) true c

open Suffering in

theorem R18_3_iff (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ)
    (hreg : M.c < M.d ∨ ((contract M.spec).Justified true ∧ (contract M.spec).Justified false))
    (c : (contract M.spec).Law) : R18_3 M c ↔ c ∈ (contract M.spec).Cascade I t := by
  have h : (contract M.spec).Cascade I t = {true} := by
    rcases hreg with h | ⟨h1, h2⟩
    · exact (Step1DefaultsB.R18_3_review M I t).1 h
    · exact (Step1DefaultsB.R18_3_review M I t).2 h1 h2
  exact picks_iff_cascade h c

def R19_3 (lD c : C.Law) : Prop := Picks lD c

theorem R19_3_iff (L : Contract.Ledger C) {lD lP : C.Law} (hm : C.feasible = {lD, lP}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lD lP e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R19_3 lD c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (Sanctions.distance_requirement L (by rw [hm]; simp) h hpos) c

def R19_5 (lR c : C.Law) : Prop := Picks lR c

theorem R19_5_iff (L : Contract.Ledger C) {lR lS : C.Law} (hm : C.feasible = {lR, lS}) {e : C.State → W.Being → ℝ}
    (h : Contract.Excess L lR lS e) (hpos : ∃ s b, 0 < e s b) (c : C.Law) : R19_5 lR c ↔ C.Justified c :=
  picks_iff_of_superior hm (Sanctions.restriction_superior L h hpos) c

def R20_1 (lR c : C.Law) : Prop := Picks lR c

theorem R20_1_iff {L : Contract.Ledger C} {lR lI : C.Law} (E : Sanctions.ErrorSanction L lR lI)
    (hm : C.feasible = {lR, lI})
    (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) (c : C.Law) :
    R20_1 lR c ↔ C.Justified c :=
  picks_iff_of_superior hm (E.superior herr) c

def R20_2 (lF c : C.Law) : Prop := Picks lF c

theorem R20_2_iff {lT lF : C.Law} (hm : C.feasible = {lF, lT}) (h : C.ParetoBetter lF lT) (c : C.Law) :
    R20_2 lF c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (PersonalRights.torture_punishment_rejected (by rw [hm]; simp) h) c

def R22_1 (lS c : C.Law) : Prop := Picks lS c

theorem R22_1_iff {lN lS : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare lS s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / Contract.mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lS s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lS s b) (hm : C.feasible = {lS, lN}) (c : C.Law) :
    R22_1 lS c ↔ C.Justified c :=
  picks_iff_of_superior hm (Sanctions.selfReport_superior ho hrest hgain) c

end Criminal
end Qual
end Clauses
end Lex
