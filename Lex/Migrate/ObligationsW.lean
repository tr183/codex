import Lex.Obligations
import Lex.Migrate.CommonB

namespace Lex.Migrate.ObligationsW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem cheaper_bearer_not_justified_W [DecidableEq W.Being] [Nonempty C.State] {x y : W.Being} {lE lB : C.Law}
    {κ : C.State → ℝ} {cE cB lam M : ℝ} (h : JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB)) (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam) (hf : lB ∈ C.feasible)
    (hM : ∀ s, lossOf C {x, y} lE lB s ≤ M) (hcov : max (lam - 1) 0 * M < cE - cB) : ¬ C.Justified lE :=
  jointCost_not_justified h hxy hT hlam hf hM hcov

theorem unrequested_not_justified_W [DecidableEq W.Being] [Nonempty C.State] {x y : W.Being} {lC lN : C.Law}
    {v c m lam M : ℝ}
    (h : JointCost C x y lC lN (fun _ => 0) (fun _ => - Obligations.claimSurplus v c m)
      (fun _ => - Obligations.contractSurplus v c))
    (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam) (hf : lN ∈ C.feasible)
    (hM : ∀ s, lossOf C {x, y} lC lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < Obligations.contractSurplus v c - Obligations.claimSurplus v c m) :
    ¬ C.Justified lC :=
  jointCost_not_justified h hxy hT hlam hf hM (by linarith)

end Lex.Migrate.ObligationsW
