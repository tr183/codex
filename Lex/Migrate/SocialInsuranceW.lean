import Lex.SocialInsurance
import Lex.Migrate.CommonB

namespace Lex.Migrate.SocialInsuranceW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem samaritan_mandate_W {G : Finset W.Being} {lN lM : C.Law} {τ lam : ℝ} {c : W.Being → ℝ}
    (hT : WastefulTransfers C G lam) (hf : lM ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hsure : ∀ s, total C G lM s = τ)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * ∑ b ∈ G, max (c b - C.welfare lM s b) 0 ≤ τ - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ mass C * c b)
    (hlt : ∃ b0 ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b0 < mass C * c b0) : ¬ C.Justified lN :=
  sure_not_justified hT hf hout hreach (fun s => by rw [hsure s]; exact hpay s) hmean hlt

theorem tort_not_justified_W [Nonempty C.State] {X : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lT lN : C.Law} {x0 : ℝ} {c π : X → ℝ} {H AN AT lam M : ℝ} {xN xT : X} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hlN : lN ∈ C.feasible)
    (hTs : Contract.Surplus C G k0 lT (x0 - SocialInsurance.adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - SocialInsurance.adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b) (hM : ∀ s, lossOf C G lT lN s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      SocialInsurance.adminCost c π H AT xT - SocialInsurance.adminCost c π H AN xN) : ¬ C.Justified lT :=
  not_justified_of_gap hT hlam hlN hout (fun s => by rw [hNs s, hTs s]; ring) hM hcov

theorem useTax_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lG : C.Law}
    {x0 a t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlG : lG ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + SocialInsurance.techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + SocialInsurance.techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (hM : ∀ s, lossOf C G lX lG s ≤ M)
    (hcov : max (lam - 1) 0 * M < SocialInsurance.techSurplus a a - SocialInsurance.techSurplus a (a - t)) :
    ¬ C.Justified lX :=
  not_justified_of_gap hT hlam hlG hout (fun s => by rw [hG s, hX s]; ring) hM hcov

theorem unlinked_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lC : C.Law}
    {x0 w τ v lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlC : lC ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 + SocialInsurance.laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lX lC s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) - SocialInsurance.laborSurplus w ((1 - τ) * w)) :
    ¬ C.Justified lX :=
  not_justified_of_gap hT hlam hlC hout (fun s => by rw [hC s, hX s]; ring) hM hcov

end Lex.Migrate.SocialInsuranceW
