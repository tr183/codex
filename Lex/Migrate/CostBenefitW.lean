import Lex.Migrate.AxiomsW
import Lex.CostBenefit

namespace Lex.Migrate.CostBenefitW

open Contract CostBenefit Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem cba_compensated_W {G : Finset W.Being} {l l' : C.Law} {lam : ℝ} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hl : l ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l' l s ≤ total C G l s - total C G l' s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l' l s < total C G l s - total C G l' s) : ¬ C.Justified l' :=
  not_justified_states_W hT hlam hl hout hc hgt

theorem quota_not_justified_W {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ lam : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hP : lP ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lQ lP s ≤
      wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) - wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lQ lP s <
      wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) - wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ)) :
    ¬ C.Justified lQ :=
  not_justified_states_W hT hlam hP hout (fun s => by rw [hQ s, hPt s]; linarith [hc s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [hQ s, hPt s]; linarith⟩)

theorem price_not_justified_W {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ lam : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hQf : lQ ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lP lQ s ≤
      wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) - wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lP lQ s <
      wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) - wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s))) :
    ¬ C.Justified lP :=
  not_justified_states_W hT hlam hQf hout (fun s => by rw [hQ s, hPt s]; linarith [hc s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [hQ s, hPt s]; linarith⟩)

end Lex.Migrate.CostBenefitW
