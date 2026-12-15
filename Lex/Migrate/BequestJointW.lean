import Lex.BequestJoint
import Lex.Migrate.ReachA

namespace Lex.Migrate.BequestJointW

open Contract Lex.BequestJoint Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι] {lam : ℝ}

theorem rate_not_justified_reach [Nonempty C.State] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : inhL (-1 / β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    {τ : ℝ} (hM : ∀ s, lossOf C G (inhL τ) (inhL (-1 / β)) s ≤ M)
    (hcov : (lam - 1) * M <
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β) +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ (-1 / β)) (-1 / β)) -
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ)) :
    ¬ C.Justified (inhL τ) :=
  not_justified_of_total_costly hT hlam hf (fun s b hb => (hout τ (-1 / β) s b hb).le) (htot τ) (htot _) hM hcov

end Lex.Migrate.BequestJointW
