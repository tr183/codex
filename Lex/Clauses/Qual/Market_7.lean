import Lex.Clauses.Qual.FeaturesMarket
import Lex.JointInsuranceLiability
import Lex.RankedRules

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

def M39_3r (σ : ℝ) : Prop := σ = 1

theorem M39_3r_iff {ϖ c σ : ℝ} (hϖ : ϖ ≠ 0) (hc : c ≠ 0) :
    M39_3r σ ↔ JointInsuranceLiability.kappa ϖ c σ = ϖ := by
  rw [JointInsuranceLiability.kappa_eq_rating_iff, M39_3r]
  constructor
  · exact fun h => Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact absurd h hϖ
    · exact absurd h hc
    · exact h

section M50

variable {W : World} {C : Contract W}

def M50_3 (C : Contract W) (l : C.Law) (p : Place) (e₀ : ℝ) : Prop := ∀ s n, e₀ ≤ C.env l s p n

theorem M50_3_iff {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {p : Place} {h : ℝ → ℝ}
    {P : W.Being → Prop} (hD : Contract.Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t) :
    M50_3 C l p e₀ ↔ True :=
  iff_true_intro fun s n => Contract.floor_protects_habitat hF hD hlow s n

end M50

section M53

variable {W : World} {C : Contract W}

def M53_3 (lM : C.Law) : Prop := Void lM

theorem M53_3_iff {lF lM : C.Law} (hF : lF ∈ C.feasible) (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b)
    (hlt : ∃ s b, C.welfare lM s b < C.welfare lF s b) : M53_3 lM ↔ True :=
  iff_true_intro ((RankedRules.verdict_of_pareto hle hlt).not_justified hF)

end M53

end Market
end Qual
end Clauses
end Lex
