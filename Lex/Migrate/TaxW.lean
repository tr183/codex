import Lex.Tax
import Lex.Migrate.CommonB

namespace Lex.Migrate.TaxW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem distorting_mix_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {β h R x tp τ t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x tp τ t = total C G l' s - Tax.surplus β h R x h 1 0)
    (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < Tax.surplus β h R x h 1 0 - Tax.surplus β h R x tp τ t) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

end Lex.Migrate.TaxW
