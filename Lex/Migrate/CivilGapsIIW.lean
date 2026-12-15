import Lex.Migrate.AxiomsW
import Lex.CivilGapsII

namespace Lex.Migrate.CivilGapsIIW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem lossier_rule_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lX lY : C.Law} {κ : C.State → ℝ}
    {LX LY lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlY : lY ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lY s b)
    (hX : ∀ s, Contract.total C G lX s = κ s + -LX) (hY : ∀ s, Contract.total C G lY s = κ s + -LY)
    (hL : ∀ s, lossOf C G lX lY s ≤ L) (hc : CoverW lam L (LX - LY)) : ¬ C.Justified lX :=
  not_justified_total_W hT hlam hlY hout hX hY hL (by unfold CoverW at hc ⊢; linarith)

end Lex.Migrate.CivilGapsIIW
