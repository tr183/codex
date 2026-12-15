import Lex.BasicIncome
import Lex.Migrate.ReachA

namespace Lex.Migrate.BasicIncomeW

open Contract Lex.BasicIncome Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem dividend_before_needs_not_justified_reach [Nonempty C.State] {G : Finset W.Being}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) {lD l0 : C.Law} {X R D D' M : ℝ} (hl0 : l0 ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, total C G lD s + divBurden X R D' = total C G l0 s + divBurden X R D)
    (hM : ∀ s, lossOf C G lD l0 s ≤ M) (hcov : (lam - 1) * M < divBurden X R D' - divBurden X R D) :
    ¬ C.Justified lD :=
  not_justified_of_gain_reach hT hlam hl0 hout (fun s => by linarith [hacc s]) hM hcov

end Lex.Migrate.BasicIncomeW
