import Lex.Insurance
import Lex.Migrate.ReachA

namespace Lex.Migrate.InsuranceW

open Contract Lex.Migrate.ReachA

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}

theorem wager_not_justified_reach {lW lI : C.Law} {L : C.State → ℝ} (h : Waste C G lW lI)
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hf : lI ∈ C.feasible) (hL : ∀ s, lossOf C G lW lI s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ total C G lI s - total C G lW s)
    (hstr : ∃ s, (lam - 1) * L s < total C G lI s - total C G lW s) : ¬ C.Justified lW :=
  ReachA.Waste.not_justified_reach h hT hlam hf hL hcov hstr

theorem noRequirement_not_justified_reach {lN lK : C.Law} {τ : ℝ} {L : C.State → ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hf : lK ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lK s b) (hsure : ∀ s, total C G lK s = τ)
    (hL : ∀ s, lossOf C G lN lK s ≤ L s) (hcov : ∀ s, (lam - 1) * L s ≤ τ - total C G lN s)
    (hstr : ∃ s, (lam - 1) * L s < τ - total C G lN s) : ¬ C.Justified lN :=
  not_justified_states hT hlam hf hout hL (fun s => by rw [hsure s]; exact hcov s)
    (let ⟨s, hs⟩ := hstr; ⟨s, by rw [hsure s]; exact hs⟩)

end Lex.Migrate.InsuranceW
