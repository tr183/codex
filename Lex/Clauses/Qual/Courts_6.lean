import Lex.Clauses.Qual.FeaturesCourts
import Lex.CriminalProcedure
import Lex.Evidence
import Lex.DueProcess

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K36

variable {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']

def K36_2 (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') (φ : ℝ → ℝ) : Prop :=
  T.cost₂ φ * ∑ e, T.pG e - T.cost₁ φ * ∑ e, T.pI e = T'.cost₂ φ * ∑ e, T'.pG e - T'.cost₁ φ * ∑ e, T'.pI e

theorem K36_2_iff (hE : C.EqualBadChance) (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') {φ : ℝ → ℝ}
    (h₁ : T.cost₁ φ = T'.cost₁ φ) (h₂ : T.cost₂ φ = T'.cost₂ φ) : K36_2 T T' φ ↔ True :=
  ⟨fun _ => trivial, fun _ => Evidence.presumption_kind_blind hE T T' h₁ h₂⟩

def K36_3 {X : Type} (obs : C.State → X) (convict : X → Prop) (b : W.Being) (s s' : C.State) : Prop :=
  (¬ convict (obs s) ∧ C.bad s b) ∨ (convict (obs s') ∧ ¬ C.bad s' b)

theorem K36_3_imp {X : Type} (obs : C.State → X) (convict : X → Prop) {b : W.Being} {s s' : C.State}
    (he : obs s = obs s') (hs : C.bad s b) (hs' : ¬ C.bad s' b) : K36_3 obs convict b s s' :=
  DueProcess.observed_errs obs convict he hs hs'

end K36

section K37

def K37_2 (p m k D κ : ℝ) : Prop := CriminalProcedure.lossChecked p m k D κ < p * D

theorem K37_2_iff (p m k D κ : ℝ) : K37_2 p m k D κ ↔ κ < p * m * k * D :=
  CriminalProcedure.checked_lt_unchecked_iff

def K37_3 (p q : ℝ) : Prop := p * (1 - q) < p

theorem K37_3_imp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : K37_3 p q :=
  CriminalProcedure.private_prosecution_lowers hp hq

def K37_4 (l : C.Law) (s : C.State) (pr : W.Being) (prosecute : C.Action) : Prop :=
  HasStake C l s pr prosecute → C.act l s pr ≠ prosecute

theorem K37_4_iff {l : C.Law} {s : C.State} {pr : W.Being} {prosecute : C.Action} (hb : W.actor pr)
    (hs : C.selfish s pr) : K37_4 l s pr prosecute ↔ True :=
  ⟨fun _ => trivial, fun _ ⟨_, ha⟩ => CriminalProcedure.dependent_prosecutor hb hs ha⟩

end K37

section K38

def K38_2 (lDet : C.Law) : Prop := ¬ C.Justified lDet

theorem K38_2_imp (L : Contract.Ledger C) {lBail lDet : C.Law} (hl : lBail ∈ C.feasible) (hact : C.act lBail = C.act lDet)
    (hb : ∀ s b, L.burden lBail s b ≤ L.burden lDet s b) (hr : ∀ s b, L.receipt lDet s b ≤ L.receipt lBail s b)
    (hlt : ∃ s b, L.burden lBail s b < L.burden lDet s b) : K38_2 lDet :=
  CriminalProcedure.detention_not_justified L hl hact hb hr hlt

def K38_2bond (lUniform : C.Law) : Prop := ¬ C.Justified lUniform

theorem K38_2bond_imp (L : Contract.Ledger C) {lScaled lUniform : C.Law} (hl : lScaled ∈ C.feasible)
    (hact : C.act lScaled = C.act lUniform) (hb : ∀ s b, L.burden lScaled s b ≤ L.burden lUniform s b)
    (hr : ∀ s b, L.receipt lUniform s b ≤ L.receipt lScaled s b)
    (hlt : ∃ s b, L.burden lScaled s b < L.burden lUniform s b) : K38_2bond lUniform :=
  CriminalProcedure.uniform_bond_not_justified L hl hact hb hr hlt

def K38_4 (π H D : ℝ) : Prop := π * H - D ≤ CriminalProcedure.detainGain π H D

theorem K38_4_imp {π H D : ℝ} (hπ : 0 ≤ π) (hD : 0 ≤ D) : K38_4 π H D :=
  CriminalProcedure.credit_le hπ hD

end K38

section K39

variable {l l' : C.Law}

def K39_1 (l l' : C.Law) : Prop := C.Superior l' l

theorem K39_1_iff (V : DueProcess.Verdicts C l l') (hO : V.OffBad) (hS : V.Severe) (hG : 0 ≤ V.dG)
    (hne : (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG ≠
      C.chance V.accused * V.pen * V.dI) :
    K39_1 l l' ↔ (C.chance V.victim * V.harm - C.chance V.accused * V.pen) * V.dG <
      C.chance V.accused * V.pen * V.dI := by
  constructor
  · intro hs
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact (V.silence_not_superior hO h hs).elim
  · intro h
    exact V.silence_superior hO hS hG h

end K39

end Courts
end Qual
end Clauses
end Lex
