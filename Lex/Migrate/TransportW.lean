import Lex.Transport
import Lex.Migrate.ReachA

namespace Lex.Migrate.TransportW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam : ℝ}

theorem jointCost_reach [DecidableEq W.Being] {x y : W.Being} {l l' : C.Law} {κ c c' L : C.State → ℝ}
    (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam)
    (hf : l' ∈ C.feasible) (hL : ∀ s, lossOf C {x, y} l l' s ≤ L s) (hcov : ∀ s, (lam - 1) * L s ≤ c s - c' s)
    (hstr : ∃ s, (lam - 1) * L s < c s - c' s) : ¬ C.Justified l :=
  pair_reach (g := fun s => c s - c' s) hxy hT hlam hf h.rest (fun s => by linarith [h.pair s, h.pair' s]) hL hcov
    hstr

theorem unlimitedCargo_not_justified_reach [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law}
    {κ c c' L : C.State → ℝ} (h : JointCost C x y lU lD κ c c') (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam)
    (hlam : 1 ≤ lam) (hf : lD ∈ C.feasible) (hL : ∀ s, lossOf C {x, y} lU lD s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1) * L s < c s - c' s) : ¬ C.Justified lU :=
  jointCost_reach h hxy hT hlam hf hL hcov hstr

theorem nauticalFault_not_justified_reach [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law}
    {κ c c' L : C.State → ℝ} (h : JointCost C x y lE lL κ c c') (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam)
    (hlam : 1 ≤ lam) (hf : lL ∈ C.feasible) (hL : ∀ s, lossOf C {x, y} lE lL s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1) * L s < c s - c' s) : ¬ C.Justified lE :=
  jointCost_reach h hxy hT hlam hf hL hcov hstr

end Lex.Migrate.TransportW
