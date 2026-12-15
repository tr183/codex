import Lex.TradeII
import Lex.Migrate.CommonB

namespace Lex.Migrate.TradeIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem largeTariff_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law} {κ : C.State → ℝ}
    {a t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + TradeII.worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + TradeII.worldSurplus a 0) (hM : ∀ s, lossOf C G lT lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.worldSurplus a 0 - TradeII.worldSurplus a t) : ¬ C.Justified lT :=
  not_justified_of_gap hT hlam hlF hout (fun s => by rw [hlF' s, hlT s]; ring) hM hcov

theorem nashTariffs_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law} {κ : C.State → ℝ}
    {a t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlB : lB ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (TradeII.payoff a t t + TradeII.payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (TradeII.payoff a 0 0 + TradeII.payoff a 0 0))
    (hM : ∀ s, lossOf C G lN lB s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      (TradeII.payoff a 0 0 + TradeII.payoff a 0 0) - (TradeII.payoff a t t + TradeII.payoff a t t)) :
    ¬ C.Justified lN :=
  not_justified_of_gap hT hlam hlB hout (fun s => by rw [hlB' s, hlN s]; ring) hM hcov

theorem discrimination_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law} {κ : C.State → ℝ}
    {p t₁ t₂ lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlM : lM ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -TradeII.supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s =
      κ s + -TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (hM : ∀ s, lossOf C G lD lM s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      TradeII.supplyCost (p - t₁) (p - t₂) - TradeII.supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2)) :
    ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hlM hout (fun s => by rw [hlM' s, hlD s]; ring) hM hcov

theorem duty_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law} {κ : C.State → ℝ}
    {α pw t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlF : lF ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0)
    (hM : ∀ s, lossOf C G lD lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < International.tariffSurplus α pw 0 - International.tariffSurplus α pw t) :
    ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hlF hout (fun s => by rw [hlF' s, hlD s]; ring) hM hcov

theorem safeguard_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law} {κ : C.State → ℝ}
    {α pw t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlC : lC ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0)
    (hM : ∀ s, lossOf C G lS lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < International.tariffSurplus α pw 0 - International.tariffSurplus α pw t) :
    ¬ C.Justified lS :=
  duty_not_justified_W hT hlam hlC hout hlS hlC' hM hcov

theorem manipulation_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law} {κ : C.State → ℝ}
    {a b t lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlF : lF ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (TradeII.worldSurplus a t + TradeII.exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (TradeII.worldSurplus a 0 + TradeII.exportWorld b 0))
    (hM : ∀ s, lossOf C G lM lF s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      (TradeII.worldSurplus a 0 + TradeII.exportWorld b 0) - (TradeII.worldSurplus a t + TradeII.exportWorld b t)) :
    ¬ C.Justified lM :=
  not_justified_of_gap hT hlam hlF hout (fun s => by rw [hlF' s, hlM s]; ring) hM hcov

theorem border_charge_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law} {κ : C.State → ℝ}
    {c h b lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlH : lH ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + TradeII.mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + TradeII.mWorld c h h h) (hM : ∀ s, lossOf C G lB lH s ≤ M)
    (hcov : max (lam - 1) 0 * M < TradeII.mWorld c h h h - TradeII.mWorld c h h b) : ¬ C.Justified lB :=
  not_justified_of_gap hT hlam hlH hout (fun s => by rw [hlH' s, hlB s]; ring) hM hcov

end Lex.Migrate.TradeIIW
