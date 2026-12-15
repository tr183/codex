import Lex.Clauses.Qual.FeaturesCourts
import Lex.Evidence
import Lex.NationalSecurity
import Lex.RulesPresumptions
import Lex.TermAgeThreshold

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

section K2

variable {E : Type} [DecidableEq E] [Fintype E]

def K2_3 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (e : E) : Prop :=
  0 < T.net φ e ↔ 0 < T.cost₂ φ * Criminal.PG T - T.cost₁ φ * Criminal.PI T

theorem K2_3_imp (T : DueProcess.Trial C E) (φ : ℝ → ℝ) {e : E}
    (hcoerce : T.pG e * Criminal.PI T = T.pI e * Criminal.PG T) (hp : 0 < T.pG e + T.pI e)
    (hP : 0 < Criminal.PG T + Criminal.PI T) : K2_3 T φ e :=
  Evidence.coerced_worthless T φ hcoerce hp hP

theorem K2_3_untested (p f : ℝ) : NationalSecurity.wrongRate p f 0 = p * f :=
  NationalSecurity.untested_rate p f

end K2

section K3

variable {l l' : C.Law}

def K3_1 (R : Lex.Courts.Transfer C l l') : Prop := R.Progressive

theorem K3_1_imp (R : Lex.Courts.Transfer C l l') (h : K3_1 R) :
    (C.Prefers l' l ↔ R.levy ≤ R.relief) ∧ (R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l) :=
  ⟨R.prefers_iff h, fun hl hr => R.superior h hl hr⟩

def K3_1sys (lSys lCase : C.Law) : Prop :=
  ∃ κ : C.State → W.Being → ℝ, (∀ s b, C.welfare lCase s b = C.welfare lSys s b - κ s b) ∧ (∀ s b, 0 ≤ κ s b) ∧
    ∃ s b, 0 < κ s b

theorem K3_1sys_imp {lSys lCase : C.Law} (hS : lSys ∈ C.feasible) (h : K3_1sys lSys lCase) :
    ¬ C.Justified lCase := by
  obtain ⟨κ, hw, hκ, hpos⟩ := h
  exact RulesPresumptions.system_test_superior hS κ hw hκ hpos

def K3_2c (l l' : C.Law) (w L : ℝ) : Prop := ChargedToProtected C l l' w L

theorem K3_2c_imp {w L : ℝ} (h : K3_2c l l' w L) : ¬ C.Superior l' l := by
  obtain ⟨hfl, s₀, b₀, fee, hfee, hw⟩ := h
  exact Lex.Courts.self_funded_not_superior hfl hw hfee

def K3_4 (E : Lex.Courts.ErrorComp C l l') : Prop := E.toTransfer.Progressive

theorem K3_4_imp (E : Lex.Courts.ErrorComp C l l') (h : K3_4 E) :
    (C.Prefers l' l ↔ E.toTransfer.levy ≤ E.toTransfer.relief) ∧
      (E.toTransfer.levy ≤ E.toTransfer.relief → 0 < E.toTransfer.relief → l' ∈ C.feasible →
        C.Superior l' l ∧ ¬ C.Justified l) :=
  ⟨E.prefers_iff h, fun hl hr hf => ⟨E.superior h hl hr, E.uncompensated_not_justified h hl hr hf⟩⟩

end K3

section K4

def K4_1 (C : Contract W) : Prop := ∀ b b' : W.Being, C.chance b = C.chance b' → SameTerms C b b'

theorem K4_1_iff : K4_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _b _b' hc _l _m hm =>
    ⟨fun l' => EqualRights.superior_mirror_iff hc hm l', fun hj hmF => EqualRights.Justified.of_mirror hj hc hm hmF⟩⟩

def K4_2 {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E']
    (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') : Prop :=
  ∑ e, T.pG e = ∑ e, T'.pG e ∧ ∑ e, T.pG e < ∑ e, T.pI e

theorem K4_2_iff {E E' : Type} [DecidableEq E] [Fintype E] [DecidableEq E'] [Fintype E'] (hG : BadMinority C)
    (hE : C.EqualBadChance) (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') : K4_2 T T' ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨T.prior_eq hE T', DueProcess.Trial.prior_lt_half hG T⟩⟩

def K4_4 (k t : W.Being) (lU lC : C.Law) : Prop := Contract.GuardianCheck C k t lU lC

theorem K4_4_imp {k t : W.Being} {lU lC : C.Law} (hk : W.actor k) (hlC : lC ∈ C.feasible) (h : K4_4 k t lU lC) :
    C.Superior lC lU ∧ ¬ C.Justified lU :=
  ⟨h.superior hk, h.not_justified hk hlC⟩

end K4

section K5

def K5_1 (l : C.Law) (j : W.Being) (merits : C.State → C.Action) : Prop :=
  ∀ s, C.selfish s j → Insulated C l s j (merits s)

theorem K5_1_imp {l : C.Law} {j : W.Being} (hj : W.actor j) {merits : C.State → C.Action} (h : K5_1 l j merits) :
    ∀ s, C.selfish s j → C.act l s j = merits s :=
  fun s hs => Lex.Courts.merits_of_insulated hj hs (h s hs)

theorem K5_1_necessary {l : C.Law} {j : W.Being} (hj : W.actor j) {merits : C.State → C.Action}
    (h : ∀ s, C.selfish s j → C.act l s j = merits s) :
    ∀ s, C.selfish s j → WeaklyInsulated C l s j (merits s) := by
  intro s hs a
  by_contra hlt
  exact C.act_ne_of_lt hj hs (not_le.1 hlt) (h s hs)

def K5_2 (a c d : ℝ) (n : ℕ) (s : Finset ℕ) (p : ℕ → ℝ) : Prop :=
  ∑ m ∈ s, p m * m * (TermAgeThreshold.termAvg a c m - d) ≤ (∑ m ∈ s, p m * m) * TermAgeThreshold.termAvg a c n

theorem K5_2_iff {a c d : ℝ} {n : ℕ} (hbest : ∀ m, 1 ≤ m → TermAgeThreshold.termAvg a c m ≤
    TermAgeThreshold.termAvg a c n) (hd : 0 ≤ d) (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) (p : ℕ → ℝ)
    (hp : ∀ m ∈ s, 0 ≤ p m) : K5_2 a c d n s p ↔ True :=
  ⟨fun _ => trivial, fun _ => TermAgeThreshold.nonrenewable_best hbest hd s hs p hp⟩

theorem K5_2_strict {a c d : ℝ} {n : ℕ} (hbest : ∀ m, 1 ≤ m → TermAgeThreshold.termAvg a c m ≤
    TermAgeThreshold.termAvg a c n) (hd : 0 < d) (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) (p : ℕ → ℝ)
    (hp : ∀ m ∈ s, 0 ≤ p m) (hpos : ∃ m ∈ s, 0 < p m) :
    ∑ m ∈ s, p m * m * (TermAgeThreshold.termAvg a c m - d) < (∑ m ∈ s, p m * m) * TermAgeThreshold.termAvg a c n :=
  TermAgeThreshold.nonrenewable_strict hbest hd s hs p hp hpos

def K5_2fix (l : C.Law) (j : W.Being) (merits : C.State → C.Action) : Prop := K5_1 l j merits

theorem K5_2fix_imp {l : C.Law} {j : W.Being} (hj : W.actor j) {merits : C.State → C.Action}
    (h : K5_2fix l j merits) : ∀ s, C.selfish s j → C.act l s j = merits s :=
  K5_1_imp hj h

end K5

end Courts
end Qual
end Clauses
end Lex
