import Lex.TaxInternational
import Lex.Migrate.CommonB

namespace Lex.Migrate.TaxInternationalW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem wedge_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ K d lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K d) =
      total C G l' s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0))
    (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) -
      TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K d)) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

theorem national_rule_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ s K lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, total C G l st - TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      total C G l' st - TaxInternational.worldY a₁ a₂ K (a₁ - a₂))
    (hM : ∀ st, lossOf C G l l' st ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.worldY a₁ a₂ K (a₁ - a₂) -
      TaxInternational.worldY a₁ a₂ K (a₁ - (1 - s) * a₂)) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun st => by linarith [hacc st]) hM hcov

theorem reach_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {μ θ t R c lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-(μ * ((1 - θ) * (t * R)))) = total C G l' s - (-c))
    (hM : ∀ s, lossOf C G l l' s ≤ M) (hcov : max (lam - 1) 0 * M < μ * ((1 - θ) * (t * R)) - c) :
    ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

theorem costlier_rule_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {cA cR lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-cA) = total C G l' s - (-cR)) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < cA - cR) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

theorem deferral_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {a₁ a₂ K τ r lam M : ℝ}
    {n : ℕ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s -
        TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      total C G l' s - TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0))
    (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K 0) -
      TaxInternational.out a₁ a₂ K (TaxInternational.kEq a₁ a₂ K (τ - τ / (1 + r) ^ n))) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

theorem exit_charge_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {g F x lam M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - TaxInternational.exitW g F x = total C G l' s - TaxInternational.exitW g F F)
    (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < TaxInternational.exitW g F F - TaxInternational.exitW g F x) :
    ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by linarith [hacc s]) hM hcov

end Lex.Migrate.TaxInternationalW
