import Lex.CommercialFinance
import Lex.Migrate.ReachA

namespace Lex.Migrate.CommercialFinanceW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}

theorem hiddenLien_not_justified_reach {lS lN : C.Law} {κ L : C.State → ℝ} (h : Costlier C G lS lN κ)
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hf : lN ∈ C.feasible) (hL : ∀ s, lossOf C G lS lN s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ κ s) (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬ C.Justified lS :=
  ReachA.Costlier.not_justified_reach h hT hlam hf hL hcov hstr

theorem uptier_not_justified_reach {lD lA : C.Law} {κ L : C.State → ℝ} (h : Costlier C G lD lA κ)
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hf : lA ∈ C.feasible) (hL : ∀ s, lossOf C G lD lA s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ κ s) (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬ C.Justified lD :=
  ReachA.Costlier.not_justified_reach h hT hlam hf hL hcov hstr

end Lex.Migrate.CommercialFinanceW
