import Lex.Migrate.AxiomsW
import Lex.MarketFailures

namespace Lex.Migrate.MarketFailuresW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem not_justified_of_deadweight_W [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {l l' : C.Law} {S S' : ℝ} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S')
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (S' - S)) : ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout (fun s => by linarith [hacc s]) hL hc

theorem not_justified_of_wedge_W [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {f : ℝ → ℝ} {x xo q₀ : ℝ} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo))
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L ((f xo - q₀ * xo) - (f x - q₀ * x))) :
    ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout (fun s => by linarith [hacc s]) hL hc

theorem rule_required_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {x D e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b)
    (hL : ∀ s, lossOf C G lFree lRule s ≤ L) (hc : CoverW lam L (D - e)) : ¬ C.Justified lFree :=
  not_justified_surplus_W hT hlam hR hF hRu hout hL (by unfold CoverW at hc ⊢; linarith)

theorem ban_not_justified_of_harmless_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hS : lScoped ∈ C.feasible) (hB : Contract.Surplus C G k0 lBan (x - e))
    (hSc : Contract.Surplus C G k0 lScoped x) (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b)
    (hL : ∀ s, lossOf C G lBan lScoped s ≤ L) (hc : CoverW lam L e) : ¬ C.Justified lBan :=
  not_justified_surplus_W hT hlam hS hB hSc hout hL (by unfold CoverW at hc ⊢; linarith)

end Lex.Migrate.MarketFailuresW
