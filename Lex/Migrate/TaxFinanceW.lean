import Lex.TaxFinance
import Lex.Migrate.ReachA

namespace Lex.Migrate.TaxFinanceW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem no_costly_structuring_reach [Nonempty C.State] {G : Finset W.Being} (hT : CostlyTransfers C G lam)
    (hlam : 1 ≤ lam) {l l' : C.Law} {S k M : ℝ} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (S - k) = total C G l' s - S) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : (lam - 1) * M < k) : ¬ C.Justified l :=
  not_justified_of_gain_reach hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

end Lex.Migrate.TaxFinanceW
