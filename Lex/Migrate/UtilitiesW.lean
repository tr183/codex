import Lex.Migrate.AxiomsW
import Lex.Utilities

namespace Lex.Migrate.UtilitiesW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem ror_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRor lCap : C.Law}
    {x Wst e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hC : lCap ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b)
    (hL : ∀ s, lossOf C G lRor lCap s ≤ L) (hc : CoverW lam L (Wst - e)) : ¬ C.Justified lRor :=
  not_justified_surplus_W hT hlam hC hR hCp hout hL (by unfold CoverW at hc ⊢; linarith)

theorem costAccess_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lCost lEcpr : C.Law} {x cE cI qE e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hE : lEcpr ∈ C.feasible) (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE))
    (hEc : Contract.Surplus C G k0 lEcpr (x - e)) (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b)
    (hL : ∀ s, lossOf C G lCost lEcpr s ≤ L) (hc : CoverW lam L ((cE - cI) * qE - e)) : ¬ C.Justified lCost :=
  not_justified_surplus_W hT hlam hE hC hEc hout hL (by unfold CoverW at hc ⊢; linarith)

theorem uniform_markup_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lR : C.Law}
    {x Du Dr e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hR : lR ∈ C.feasible)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b)
    (hL : ∀ s, lossOf C G lU lR s ≤ L) (hc : CoverW lam L (Du - Dr - e)) : ¬ C.Justified lU :=
  not_justified_surplus_W hT hlam hR hUs hRs hout hL (by unfold CoverW at hc ⊢; linarith)

theorem crossSubsidy_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {x Dx k S e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hD : lD ∈ C.feasible)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (k * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b)
    (hL : ∀ s, lossOf C G lX lD s ≤ L) (hc : CoverW lam L (Dx - (k * S + e))) : ¬ C.Justified lX :=
  not_justified_surplus_W hT hlam hD hXs hDs hout hL (by unfold CoverW at hc ⊢; linarith)

theorem crossSubsidy_not_justified_one_lam_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lD : C.Law} {x Dx S e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hD : lD ∈ C.feasible)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b)
    (hL : ∀ s, lossOf C G lX lD s ≤ L) (hc : CoverW lam L (Dx - (lam * S + e))) : ¬ C.Justified lX :=
  crossSubsidy_not_justified_W hT hlam hD hXs hDs hout hL hc

end Lex.Migrate.UtilitiesW
