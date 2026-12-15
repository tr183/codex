import Lex.MarketGapsIII
import Lex.Migrate.CommonB

namespace Lex.Migrate.MarketGapsIIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem selfpref_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {v₀ k₀ v₁ k₁ e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (v₀ - k₀)) (hRu : Contract.Surplus C G k0 lRule ((v₁ - k₁) - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (hM : ∀ s, lossOf C G lFree lRule s ≤ M)
    (hcov : max (lam - 1) 0 * M < (v₁ - k₁) - e - (v₀ - k₀)) : ¬ C.Justified lFree :=
  not_justified_of_gap hT hlam hR hout (fun s => by rw [hRu s, hF s]; ring) hM hcov

theorem discretion_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lDisc lCommit : C.Law} {x Δ H k lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hC : lCommit ∈ C.feasible) (hD : Contract.Surplus C G k0 lDisc x)
    (hCs : Contract.Surplus C G k0 lCommit (x + Δ * H - k))
    (hout : ∀ s b, b ∉ G → C.welfare lDisc s b ≤ C.welfare lCommit s b) (hM : ∀ s, lossOf C G lDisc lCommit s ≤ M)
    (hcov : max (lam - 1) 0 * M < Δ * H - k) : ¬ C.Justified lDisc :=
  not_justified_of_gap hT hlam hC hout (fun s => by rw [hCs s, hD s]; ring) hM hcov

end Lex.Migrate.MarketGapsIIIW
