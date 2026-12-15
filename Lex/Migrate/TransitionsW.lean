import Lex.Migrate.AxiomsW
import Lex.Transitions

namespace Lex.Migrate.TransitionsW

open Contract Transitions Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem permanent_grandfathering_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {lP lE : C.Law} (hlE : lE ∈ C.feasible) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, total C G lE s = κ s - gfCost P (effSet P h c) h c)
    (hL : ∀ s, lossOf C G lP lE s ≤ L) (hc : CoverW lam L (gfCost P P h c - gfCost P (effSet P h c) h c)) :
    ¬ C.Justified lP :=
  not_justified_W hT hlam hlE hout (fun s => by rw [hP s, hE s]; linarith) hL hc

end Lex.Migrate.TransitionsW
