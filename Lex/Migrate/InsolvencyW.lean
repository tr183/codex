import Lex.Migrate.AxiomsW
import Lex.Insolvency

namespace Lex.Migrate.InsolvencyW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem deviation_not_justified_W {G : Finset W.Being} {lD lA : C.Law} {lam : ℝ} (h : Waste C G lD lA)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lA ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lD lA s ≤ total C G lA s - total C G lD s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lD lA s < total C G lA s - total C G lD s) : ¬ C.Justified lD :=
  Waste.not_justified_W h hT hlam hf hc hgt

theorem valuation_not_justified_W {G : Finset W.Being} {lV lM : C.Law} {lam : ℝ} (h : Waste C G lV lM)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lM ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lV lM s ≤ total C G lM s - total C G lV s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lV lM s < total C G lM s - total C G lV s) : ¬ C.Justified lV :=
  Waste.not_justified_W h hT hlam hf hc hgt

theorem noDuty_not_justified_W {G : Finset W.Being} {lN lF : C.Law} {Vs lam R : ℝ}
    (hW : WastefulTransfers C G lam) (hlam : 1 ≤ lam) (hf : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b) (hsure : ∀ s, total C G lF s = Vs)
    {c : W.Being → ℝ} (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ mass C * c b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hR : ∀ s, received C G (fun s b => c b - C.welfare lF s b) s ≤ R)
    (hcov : (lam - 1) * R ≤ Vs - ∑ b ∈ G, c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₁ s₂ : C.State}
    (hrisk : C.welfare lN s₁ b₀ ≠ C.welfare lN s₂ b₀) : ¬ C.Justified lN :=
  not_justified_of_risk_W hW hf hout hmean (sure_cover_of_bound hlam hsure hR hcov) hreach hb₀ hrisk

end Lex.Migrate.InsolvencyW
