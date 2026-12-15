import Lex.Migrate.AxiomsW
import Lex.ContractsII

namespace Lex.Migrate.ContractsIIW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem superiorRiskBearer_W {G : Finset W.Being} {lY lX : C.Law} {τ lam R : ℝ} {y : W.Being}
    (hW : WastefulTransfers C G lam) (hlam : 1 ≤ lam) (hf : lX ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b) (hsure : ∀ s, total C G lX s = τ)
    {c : W.Being → ℝ} (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lY s b ≤ mass C * c b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hR : ∀ s, received C G (fun s b => c b - C.welfare lX s b) s ≤ R)
    (hcov : (lam - 1) * R ≤ τ - ∑ b ∈ G, c b)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  not_justified_of_risk_W hW hf hout hmean (sure_cover_of_bound hlam hsure hR hcov) hreach hy hrisk

end Lex.Migrate.ContractsIIW
