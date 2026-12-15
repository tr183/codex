import Lex.Health
import Lex.Migrate.CommonB

namespace Lex.Migrate.HealthW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem liability_rejected_W [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₀ p₁ h k r e lag lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hA : lA ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ s, total C G lL s = κ s - p₀ * (h + k))
    (hAp : ∀ s, total C G lA s = κ s - Health.costApprove c p₁ h r e lag) (hM : ∀ s, lossOf C G lL lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < p₀ * (h + k) - Health.costApprove c p₁ h r e lag) : ¬ C.Justified lL :=
  not_justified_of_gap hT hlam hA hout (fun s => by rw [hAp s, hL s]; ring) hM hcov

theorem approval_rejected_of_deters_W [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₁ h k r e lag lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hL' : lL ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, total C G lL s = κ s - (c + p₁ * (h + k)))
    (hAp : ∀ s, total C G lA s = κ s - Health.costApprove c p₁ h r e lag) (hM : ∀ s, lossOf C G lA lL s ≤ M)
    (hcov : max (lam - 1) 0 * M < Health.costApprove c p₁ h r e lag - (c + p₁ * (h + k))) : ¬ C.Justified lA :=
  not_justified_of_gap hT hlam hL' hout (fun s => by rw [hAp s, hL s]; ring) hM hcov

open Classical in

theorem omission_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law} {κ : C.State → ℝ}
    {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hP : lP ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hlS : ∀ s, total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j))
    (hM : ∀ s, lossOf C G lS lP s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j) - ∑ j ∈ S, (g j - k * c j)) :
    ¬ C.Justified lS :=
  not_justified_of_gap hT hlam hP hout (fun s => by rw [hlP s, hlS s]; ring) hM hcov

end Lex.Migrate.HealthW
