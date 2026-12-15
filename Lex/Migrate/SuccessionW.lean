import Lex.Succession
import Lex.Migrate.ReachA

namespace Lex.Migrate.SuccessionW

open Contract Lex.Succession Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {lam M : ℝ}

theorem minority_default_not_justified_reach {ι α : Type*} [DecidableEq α] [Nonempty C.State] {G : Finset W.Being}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) {D : Finset ι} {wish : ι → α} {k : ℝ} {lDef : α → C.Law}
    {d d' : α} (hd : lDef d ∈ C.feasible) {κ : C.State → ℝ}
    (htot : ∀ x s, total C G (lDef x) s = κ s - defaultCost D wish k x)
    (hout : ∀ s b, b ∉ G → C.welfare (lDef d') s b ≤ C.welfare (lDef d) s b)
    (hM : ∀ s, lossOf C G (lDef d') (lDef d) s ≤ M)
    (hcov : (lam - 1) * M < defaultCost D wish k d' - defaultCost D wish k d) : ¬ C.Justified (lDef d') :=
  not_justified_of_gain_reach hT hlam hd hout (fun s => by rw [htot d s, htot d' s]; ring) hM hcov

theorem ForcedShare.not_justified_reach [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law} {κ : C.State → ℝ}
    {d : ℝ} (h : ForcedShare C G lN lF κ d) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hN : lN ∈ C.feasible) (hM : ∀ s, lossOf C G lF lN s ≤ M) (hcov : (lam - 1) * M < d) : ¬ C.Justified lF :=
  not_justified_of_gain_reach hT hlam hN h.outside (fun s => by rw [h.free_total s, h.forced_total s]; ring) hM hcov

end Lex.Migrate.SuccessionW
