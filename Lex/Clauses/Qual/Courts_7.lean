import Lex.Clauses.Qual.FeaturesCourts
import Lex.CriminalProcedure
import Lex.NationalSecurity
import Lex.Defences

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K40

def K40_1 (P g e S : ℝ) : Prop := CriminalProcedure.Pleads P g S ∧ ¬ CriminalProcedure.Pleads P e S

theorem K40_1_iff (P g e S : ℝ) : K40_1 P g e S ↔ e * S ≤ P ∧ P < g * S :=
  CriminalProcedure.screens_iff

variable {E : Type} [DecidableEq E] [Fintype E]

def K40_2 (T : DueProcess.Trial C E) (r : Finset E) : Prop := ¬ C.Justified (T.law r)

theorem K40_2_imp (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {plea : E}
    (he : plea ∈ r) (hp : 0 < T.pG plea + T.pI plea) {prior : ℝ} (hpool : T.post plea ≤ prior)
    (hprior : prior < T.tOf id) : K40_2 T r :=
  CriminalProcedure.pooling_plea_not_justified T hS h₂ he hp hpool hprior

def K40_4 (P e S : ℝ) : Prop := CriminalProcedure.Pleads P e S

theorem K40_4_imp {P e S : ℝ} (he : 0 < e) (hS : P / e < S) : K40_4 P e S :=
  CriminalProcedure.trial_penalty_induces he hS

end K40

def K42_1 (lSep : C.Law) : Prop := ¬ C.Justified lSep

theorem K42_1_imp (L : Contract.Ledger C) {lAdh lSep : C.Law} (hl : lAdh ∈ C.feasible)
    (hact : C.act lAdh = C.act lSep) (hb : ∀ s b, L.burden lAdh s b ≤ L.burden lSep s b)
    (hr : ∀ s b, L.receipt lSep s b ≤ L.receipt lAdh s b) (hlt : ∃ s b, L.burden lAdh s b < L.burden lSep s b) :
    K42_1 lSep :=
  CriminalProcedure.separate_trial_not_justified L hl hact hb hr hlt

def K43_1 (p f ε : ℝ) : Prop := NationalSecurity.wrongRate p f 0 ≤ ε

theorem K43_1_iff (p f ε : ℝ) : K43_1 p f ε ↔ p * f ≤ ε := NationalSecurity.untested_meets_iff

def K43_2 (p f r ε : ℝ) : Prop := NationalSecurity.wrongRate p f r ≤ ε

theorem K43_2_iff {p f r ε : ℝ} (hpf : 0 < p * f) : K43_2 p f r ε ↔ 1 - ε / (p * f) ≤ r :=
  NationalSecurity.tested_meets_iff hpf

def K45_1 (lPunish : C.Law) : Prop := ¬ C.Justified lPunish

theorem K45_1_imp (L : Contract.Ledger C) {lGuard lPunish : C.Law} (hl : lGuard ∈ C.feasible)
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) : K45_1 lPunish :=
  CriminalProcedure.punish_incapable_not_justified L hl hact hb hr hlt

def K45_3 {X : Type*} (a : X → ℝ) (xG xJ : X) : Prop := a xJ ≤ a xG

theorem K45_3_imp {X : Type*} (a cost : X → ℝ) {S κ : ℝ} {xG xJ : X}
    (hG : ∀ x, S * a x - cost x ≤ S * a xG - cost xG) (hJ : ∀ x, κ * a x - cost x ≤ κ * a xJ - cost xJ)
    (hκ : κ < S) : K45_3 a xG xJ :=
  CriminalProcedure.guardian_investigates a cost hG hJ hκ

end Courts
end Qual
end Clauses
end Lex
