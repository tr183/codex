import Lex.Clauses.Qual.FeaturesMarket
import Lex.AIGovernance
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

variable {W : World} {C : Contract W}

def M89_1 (lC lR : C.Law) : Prop := C.Superior lC lR ∧ Void lR

theorem M89_1_iff {Z Z' : Catastrophe.Hazard C} {lR lC : C.Law} {gR gC w Q ρ : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hO : LongRun.OpenRelease Z ε ρ n₀) (hF : Continues C) (hVR : LongRun.Leaky Z lR gR w)
    (hVC : LongRun.Leaky Z' lC gC w) (hwR : w ≤ gR) (hwC : w < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1)
    (hCf : lC ∈ C.feasible) : M89_1 lC lR ↔ True :=
  iff_true_intro ⟨AIGovernance.controlled_access_superior hO hF hVR hVC hwR hwC hQ hQ1,
    AIGovernance.release_not_justified hO hF hVR hVC hwR hwC hQ hQ1 hCf⟩

def M89_2 (lOff lCls : C.Law) : Prop := C.Superior lCls lOff ∧ Void lOff

theorem M89_2_iff {lOff lCls : C.Law} {k t : W.Being} (hf : lCls ∈ C.feasible)
    (hc : Speech.InterestedCensor C lOff lCls k t) (hD : Speech.DirectHarmOnly C lOff lCls t ∅) :
    M89_2 lOff lCls ↔ True :=
  iff_true_intro ⟨AIGovernance.class_rule_superior hc hD, AIGovernance.discretion_not_justified hf hc hD⟩

def M89_4 (w q H c : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w q H ≤ VeilRanked.valConf φ w c

theorem M89_4_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) : M89_4 w q H c ↔ c / H ≤ q :=
  ChoicesSettled.threshold_iff hq0 hq1 hH

def M89_5 (lR lC : C.Law) : Prop := C.Superior lR lC

theorem M89_5_iff {lR lC : C.Law} {v : ℝ} (hR : ∀ s b, C.welfare lR s b = v) (hC : ∀ s b, C.welfare lC s b ≤ v)
    (hc : ∃ s b, C.welfare lC s b < v) : M89_5 lR lC ↔ True :=
  iff_true_intro (AIGovernance.release_free_ordinary hR hC hc)

def M89_6 {σ : Type*} (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ) (p₁ d₂ : ℝ) (v D : σ → ℝ) : Prop :=
  Contract.lot S π φ D ≤ Contract.lot S π φ (fun _ => p₁ + d₂) →
    Contract.lot S π φ D ≤ Contract.lot S π φ fun s => p₁ + max d₂ (v s)

theorem M89_6_iff {σ : Type*} {S : Finset σ} {π : σ → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ) (hπ : ∀ s ∈ S, 0 ≤ π s)
    (p₁ d₂ : ℝ) (v D : σ → ℝ) : M89_6 S π φ p₁ d₂ v D ↔ True :=
  iff_true_intro fun h => AIGovernance.release_option hφ hπ p₁ d₂ v D h

def M90_2 (lOff lCls : C.Law) : Prop := C.Superior lCls lOff ∧ Void lOff

theorem M90_2_iff {lOff lCls : C.Law} {k t : W.Being} (hf : lCls ∈ C.feasible)
    (hc : Speech.InterestedCensor C lOff lCls k t) (hD : Speech.DirectHarmOnly C lOff lCls t ∅) :
    M90_2 lOff lCls ↔ True :=
  iff_true_intro ⟨AIGovernance.class_rule_superior hc hD, AIGovernance.discretion_not_justified hf hc hD⟩

end Market
end Qual
end Clauses
end Lex
