import Lex.Clauses.Qual.FeaturesCriminal
import Lex.Step1DefaultsB
import Lex.Lineages
import Lex.Rectification
import Lex.ConflictOfLaws
import Lex.PersonalRights
import Lex.SpecialPart
import Lex.AIGovernance
import Lex.WarLaw

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Criminal

variable {W : World} {C : Contract W}

open Suffering in

def R5_1m (M : Step1DefaultsB.SMData) (c : (contract M.spec).Law) : Prop := Picks (C := contract M.spec) true c

open Suffering in

theorem R5_1m_iff (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ)
    (hreg : M.c < M.d ∨ ((contract M.spec).Justified true ∧ (contract M.spec).Justified false))
    (c : (contract M.spec).Law) : R5_1m M c ↔ c ∈ (contract M.spec).Cascade I t := by
  have h : (contract M.spec).Cascade I t = {true} := by
    rcases hreg with h | ⟨h1, h2⟩
    · exact (Step1DefaultsB.R5_1_measure M I t).1 h
    · exact (Step1DefaultsB.R5_1_measure M I t).2 h1 h2
  exact picks_iff_cascade h c

def R5_5 (l' c : C.Law) : Prop := Picks l' c

theorem R5_5_iff {l l' : C.Law} {c₀ : W.Being} (hm : C.feasible = {l', l})
    (hc : ∀ s, C.welfare l s c₀ ≤ C.welfare l' s c₀) (hlt : ∃ s, C.welfare l s c₀ < C.welfare l' s c₀)
    (hout : ∀ s b, b ≠ c₀ → C.welfare l s b = C.welfare l' s b) (c : C.Law) : R5_5 l' c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (Lineages.nonsharer_sanction_rejected (by rw [hm]; simp) hc hlt hout) c

def R55_4 (l' c : C.Law) : Prop := Picks l' c

theorem R55_4_iff {l l' : C.Law} {heir : W.Being} (hm : C.feasible = {l', l})
    (hc : ∀ s, C.welfare l s heir ≤ C.welfare l' s heir) (hlt : ∃ s, C.welfare l s heir < C.welfare l' s heir)
    (hout : ∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) (c : C.Law) : R55_4 l' c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (Rectification.heir_sanction_rejected (by rw [hm]; simp) hc hlt hout) c

def R54_4c (f₁ f₂ total : ℝ) : Prop := total = f₁ + max (f₂ - f₁) 0

theorem R54_4c_iff (f₁ f₂ total : ℝ) : R54_4c f₁ f₂ total ↔ total = max f₁ f₂ := by
  unfold R54_4c; rw [ConflictOfLaws.credit_restores]

def R38_1 (lB c : C.Law) : Prop := Picks lB c

theorem R38_1_iff {lP lB : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lP lB k t)
    (hm : C.feasible = {lB, lP}) (c : C.Law) : R38_1 lB c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (PersonalRights.killing_rejected h (by rw [hm]; simp)) c

def R39_2 (lB c : C.Law) : Prop := Picks lB c

theorem R39_2_iff {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop} (h : PersonalRights.RunsOn C lP lB k b dmg)
    (hm : C.feasible = {lB, lP}) (c : C.Law) : R39_2 lB c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (PersonalRights.substrate_damage_rejected h (by rw [hm]; simp)) c

def R39_3 (lN c : C.Law) : Prop := Picks lN c

theorem R39_3_iff {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : PersonalRights.ValuesJudged C compt altered) {lA lN : C.Law} {k b : W.Being} (hk : W.actor k)
    (hm : C.feasible = {lN, lA}) (hle : ∀ s, C.welfare lA s b ≤ C.welfare lN s b)
    (hbad : ∀ s, C.bad s k → altered lA s b ∧ ¬ altered lN s b ∧ compt s b ∧ V.prior lA s b < V.after lN s b)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lN s c) (c : C.Law) : R39_3 lN c ↔ C.Justified c :=
  picks_iff_of_not_justified hm
    (PersonalRights.alteration_rejected V hk (by rw [hm]; simp) hle hbad hothers) c

def R40_1 (lK c : C.Law) : Prop := Picks lK c

theorem R40_1_iff {lA lK : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lK k t)
    (hm : C.feasible = {lK, lA}) (c : C.Law) : R40_1 lK c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (SpecialPart.confinement_at_will_rejected h (by rw [hm]; simp)) c

def R44_1 (lT c : C.Law) : Prop := Picks lT c

theorem R44_1_iff (L : Contract.Ledger C) {lT lP : C.Law} (hm : C.feasible = {lT, lP}) (hact : C.act lT = C.act lP)
    (hb : ∀ s b, L.burden lT s b ≤ L.burden lP s b) (hr : ∀ s b, L.receipt lP s b ≤ L.receipt lT s b)
    (hlt : ∃ s b, L.burden lT s b < L.burden lP s b) (c : C.Law) : R44_1 lT c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (SpecialPart.civil_first L (by rw [hm]; simp) hact hb hr hlt) c

def R44_3 (l' c : C.Law) : Prop := Picks l' c

theorem R44_3_iff {l l' : C.Law} {k t : W.Being} (hm : C.feasible = {l', l})
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) (c : C.Law) :
    R44_3 l' c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (SpecialPart.office_defamation_rejected (by rw [hm]; simp) hc hD) c

open Suffering in

def R47_2 (M : Step1DefaultsB.SMData) (c : (contract M.spec).Law) : Prop := Picks (C := contract M.spec) true c

open Suffering in

theorem R47_2_iff (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ)
    (hreg : M.c < M.d ∨ ((contract M.spec).Justified true ∧ (contract M.spec).Justified false))
    (c : (contract M.spec).Law) : R47_2 M c ↔ c ∈ (contract M.spec).Cascade I t := by
  have h : (contract M.spec).Cascade I t = {true} := by
    rcases hreg with h | ⟨h1, h2⟩
    · exact (Step1DefaultsB.R47_fine M I t).1 h
    · exact (Step1DefaultsB.R47_fine M I t).2 h1 h2
  exact picks_iff_cascade h c

def R48_3 (lCt c : C.Law) : Prop := Picks lCt c

theorem R48_3_iff {lS lCt : C.Law} {b : W.Being} (hm : C.feasible = {lCt, lS})
    (hothers : ∀ s c, c ≠ b → C.welfare lS s c ≤ C.welfare lCt s c) (hb : ∀ s, C.welfare lS s b ≤ C.welfare lCt s b)
    (hlt : ∃ s, C.welfare lS s b < C.welfare lCt s b) (c : C.Law) : R48_3 lCt c ↔ C.Justified c :=
  picks_iff_of_superior hm (AIGovernance.control_beats_suspension hothers hb hlt) c

def R49_2 (l' c : C.Law) : Prop := Picks l' c

theorem R49_2_iff {l l' : C.Law} {k t : W.Being} (hm : C.feasible = {l', l})
    (hc : Speech.InterestedCensor C l l' k t) (hD : Speech.DirectHarmOnly C l l' t ∅) (c : C.Law) :
    R49_2 l' c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (SpecialPart.sedition_rejected (by rw [hm]; simp) hc hD) c

def R52_1 (lR c : C.Law) : Prop := Picks lR c

theorem R52_1_iff {lA lR : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lA lR k t)
    (hm : C.feasible = {lR, lA}) (c : C.Law) : R52_1 lR c ↔ C.Justified c :=
  picks_iff_of_not_justified hm (SpecialPart.manipulation_permitted_rejected h (by rw [hm]; simp)) c

def R53_5 (lN c : C.Law) : Prop := Picks lN c

theorem R53_5_iff {lI lN : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lI lN o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lI lN lo hi)
    (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) (hm : C.feasible = {lN, lI}) (c : C.Law) :
    R53_5 lN c ↔ C.Justified c :=
  picks_iff_of_superior hm (WarLaw.no_immunity_superior hE hB hlh hh h0 hA hp) c

end Criminal
end Qual
end Clauses
end Lex
