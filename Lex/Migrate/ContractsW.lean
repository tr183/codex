import Lex.Contracts
import Lex.Migrate.CommonB

namespace Lex.Migrate.ContractsW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem justified_remedy_efficient_W [DecidableEq W.Being] {lX lE : C.Law} {bu se : W.Being} {lam : ℝ}
    (hj : C.Justified lX) (hlE : lE ∈ C.feasible) (hT : CostlyTransfers C {bu, se} lam) (hlam : 0 ≤ lam)
    (hbs : bu ≠ se) (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lX s b ≤ C.welfare lE s b) :
    ¬ ((∀ s, (lam - 1) * lossOf C {bu, se} lX lE s ≤
        (C.welfare lE s bu + C.welfare lE s se) - (C.welfare lX s bu + C.welfare lX s se)) ∧
      ∃ s, (lam - 1) * lossOf C {bu, se} lX lE s <
        (C.welfare lE s bu + C.welfare lE s se) - (C.welfare lX s bu + C.welfare lX s se)) :=
  fun ⟨hcov, hgt⟩ => General.CostlyCover.not_justified_rise hT hlam hlE (General.CostlyCover.out_pair hrest)
    (fun s => by rw [General.CostlyCover.total_pair hbs, General.CostlyCover.total_pair hbs]) hcov hgt hj

end Lex.Migrate.ContractsW
