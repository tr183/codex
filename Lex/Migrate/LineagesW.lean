import Lex.Lineages
import Lex.Migrate.ReachA

namespace Lex.Migrate.LineagesW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

open Classical in

theorem ownership_beaten_by_contract_reach {o b : W.Being} {lO lK : C.Law} {L : C.State → ℝ}
    (hK : lK ∈ C.feasible) (hT : CostlyTransfers C {o, b} lam) (hlam : 1 ≤ lam)
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hL : ∀ s, lossOf C {o, b} lO lK s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ total C {o, b} lK s - total C {o, b} lO s)
    (hstr : ∃ s, (lam - 1) * L s < total C {o, b} lK s - total C {o, b} lO s) : ¬ C.Justified lO :=
  not_justified_states hT hlam hK hout hL hcov hstr

end Lex.Migrate.LineagesW
