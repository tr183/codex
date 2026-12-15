import Lex.Clauses.Qual.FeaturesMarket
import Lex.Finance
import Lex.DerivedRMXII
import Lex.Securities
import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M27

open Classical

variable {W : World} {C : Contract W} {G : Finset W.Being} {lB lC : C.Law} {fail : C.State → Prop} {g Rs L t : ℝ}

def M27_2 (lB : C.Law) : Prop :=
  (∃ l' ∈ C.feasible, C.LessConcentrated .economic l' lB ∧ C.Superior l' lB) ∧ Void lB

theorem M27_2_iff (h : Finance.Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < mass C * t) (hG : G.Nonempty)
    (hpow : C.LessConcentrated .economic lC lB) (hlC : lC ∈ C.feasible) : M27_2 lB ↔ True :=
  iff_true_intro (h.too_concentrated hmean hG hpow hlC)

end M27

section M28

variable {W : World} {C : Contract W}

def M28_2 (I : Institutions C) (t : ℝ) (lI : C.Law) : Prop := KeptAlone I t lI

theorem M28_2_iff {I : Institutions C} {t : ℝ} {lI lE : C.Law}
    (h2 : stepFreedom C I {l | C.Justified l} = {lI, lE}) (hI : Independent I lI) (hE : ¬ Independent I lE) :
    M28_2 I t lI ↔ True :=
  iff_true_intro (SettledFamilies.checks_settles h2 hI hE)

def M28_3m {M : Type*} (fixed : M → C.Law) (lD : C.Law) : Prop :=
  (∀ m s b, C.welfare (fixed m) s b ≤ C.welfare lD s b) ∧ C.Justified lD

theorem M28_3m_iff {M : Type*} (fixed : M → C.Law) {lD : C.Law} {auth : W.Being}
    (mandate : C.State → C.Action) (best : C.State → M) (ha : W.actor auth) (hsel : ∀ s, C.selfish s auth)
    (hins : ∀ s a, a ≠ mandate s → C.payoffIf lD s auth a < C.payoffIf lD s auth (mandate s))
    (hD : ∀ s b, C.act lD s auth = mandate s → C.welfare lD s b = C.welfare (fixed (best s)) s b)
    (hbest : ∀ s m b, C.welfare (fixed m) s b ≤ C.welfare (fixed (best s)) s b) (hDf : lD ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = lD ∨ ∃ m, l = fixed m) : M28_3m fixed lD ↔ True :=
  iff_true_intro ⟨DerivedRMXII.delegation_ge_fixed fixed mandate best ha hsel hins hD hbest,
    (DerivedRMXII.delegation_justified fixed mandate best ha hsel hins hD hbest hDf hmenu).1⟩

end M28

section M106

variable {W : World} {C : Contract W}

def M106_1c (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M106_1c_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (h1 : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) : M106_1c I t lF ↔ True :=
  iff_true_intro ((SettledFamilies.freedom_settles hJ hx hlift hfeas hu hF).2 h1)

variable {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop} {lu lg : C.Law}
  {u : ℝ → ℝ} {c₁ c₂ : ℝ}

def M106_2 (lu : C.Law) : Prop := Void lu

theorem M106_2_iff (h : Finance.RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u) (h1 : 1 < c₁)
    (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) : M106_2 lu ↔ True :=
  iff_true_intro (Securities.formRule_not_justified h hu h1 h12 hrun hG hlg)

end M106

end Market
end Qual
end Clauses
end Lex
