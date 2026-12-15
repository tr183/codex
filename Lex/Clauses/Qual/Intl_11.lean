import Lex.Treaties
import Lex.RankedRules
import Lex.SettledFamilies
import Lex.WeightedSupermajority

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Contract

section I34

variable {W : World}

def I34 (C : Contract W) : Prop :=
  ∀ (perp victim : W.Being) (lE lV : C.Law) (m : ℝ), Treaties.Defect C perp victim lE lV m → W.actor perp →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem I34_iff (C : Contract W) : I34 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hp hlV => h.not_justified hp hlV

def I34o (C : Contract W) : Prop :=
  ∀ (r r' : C.Law), r' ∈ C.feasible → ∀ (cost cost' : ℝ), cost' < cost → ∀ (share : C.State → W.Being → ℝ),
    (∀ s b, 0 ≤ share s b) → (∀ s b, C.welfare r' s b = C.welfare r s b + share s b * (cost - cost')) →
    (∃ s b, 0 < share s b) → ¬ C.Justified r

theorem I34o_iff (C : Contract W) : I34o C ↔ True :=
  iff_true_intro fun _ _ hr' _ _ hc share hs hw hpos =>
    SettledFamilies.cheaper_same_distribution hr' hc share hs hw hpos

end I34

section I37

variable {W : World}

def I37_1 (C : Contract W) : Prop :=
  ∀ (lE lN : C.Law) (b cp : W.Being), RankedRules.Exit C lE lN b cp → RankedRules.Verdict C lN lE

theorem I37_1_iff (C : Contract W) : I37_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ M => M.lift_verdict

def I37_1g (C : Contract W) : Prop :=
  ∀ (F : Finset W.Being) (lP lW : C.Law) (c v : C.State → ℝ), Treaties.Breach C F lP lW c v → F.Nonempty →
    (∃ s, v s < c s) → lW ∈ C.feasible → C.Superior lW lP ∧ ¬ C.Justified lP

theorem I37_1g_iff (C : Contract W) : I37_1g C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hF hc hlW => Treaties.perpetual_not_justified h hF hc hlW

def I37_3 (C : Contract W) : Prop :=
  ∀ Q : WeightedSupermajority.WVote C, Q.F₂ = 0 → 0 ≤ Q.a → 0 < Q.b → Q.b ≤ Q.F₁ → Q.b * Q.tot < Q.m * Q.F₁ →
    ∀ θ₀ : ℝ, (∀ s, ¬ Q.pass θ₀ s) → Q.law θ₀ ∈ C.feasible → ∀ θ : ℝ, C.Justified (Q.law θ) →
      ∀ s : C.State, ¬ Q.pass θ s

theorem I37_3_iff (C : Contract W) : I37_3 C ↔ True :=
  iff_true_intro fun Q hF₂ ha hb hbF hharm _ hnever hfeas _ hJ s =>
    Treaties.protective_binds Q hF₂ ha hb hbF hharm hnever hfeas hJ s

end I37

section I38

variable {W : World}

def I38 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lY lX : C.Law) (y : W.Being), Contract.SharesSure C G lY lX →
    (∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b) → y ∈ G →
    ∀ s₁ s₂ : C.State, C.welfare lY s₁ y ≠ C.welfare lY s₂ y → ¬ C.Justified lY

theorem I38_iff (C : Contract W) : I38 C ↔ True :=
  iff_true_intro fun _ _ _ _ hS hout hy _ _ hrisk =>
    Treaties.change_of_circumstances_of_sharesSure hS hout hy hrisk

end I38

section I43

variable {W : World}

def I43_2 (C : Contract W) : Prop :=
  ∀ (bu se : W.Being) (v p c : ℝ) (dmg : C.Law → ℝ) (μ : C.Law → C.State → ℝ) (trust : C.Law → Bool)
    (perf : C.Law → C.State → Bool) (lA lR : C.Law),
    Contracts.Trade C bu se v p c dmg μ trust perf lA → Contracts.Trade C bu se v p c dmg μ trust perf lR →
    lR ∈ C.feasible → W.actor se → 0 < c → c < p → p < v → (∀ s, 0 ≤ μ lA s) →
    (∀ s, ¬ C.bad s se → μ lR s = 0) → dmg lA = 0 → dmg lR = p →
    (∀ s b, b ≠ bu → b ≠ se → C.welfare lA s b ≤ C.welfare lR s b) → ¬ C.Justified lA

theorem I43_2_iff (C : Contract W) : I43_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hA hR hlR hse hc hcp hpv hμ hμg hdA hdR hrest =>
    Treaties.restrictive_immunity hA hR hlR hse hc hcp hpv hμ hμg hdA hdR hrest

def I43_2f (C : Contract W) : Prop :=
  ∀ (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
    holder R.checking = holder R.acting → ¬ C.Superior l' l

theorem I43_2f_iff (C : Contract W) : I43_2f C ↔ True :=
  iff_true_intro fun _ _ _ R h => Treaties.self_judging_not_superior R h

end I43

end Intl
end Qual
end Clauses
end Lex
