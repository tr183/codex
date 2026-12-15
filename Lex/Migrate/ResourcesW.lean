import Lex.Resources
import Lex.Migrate.CommonB

namespace Lex.Migrate.ResourcesW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem transferRule_not_justified_W [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lX lH : C.Law}
    {gX gH lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hH : lH ∈ C.feasible)
    (hX : ∀ s, total C G lX s = κ s + gX) (hHt : ∀ s, total C G lH s = κ s + gH)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b) (hM : ∀ s, lossOf C G lX lH s ≤ M)
    (hcov : max (lam - 1) 0 * M < gH - gX) : ¬ C.Justified lX :=
  not_justified_of_gap hT hlam hH hout (fun s => by rw [hHt s, hX s]; ring) hM hcov

theorem freeWater_not_justified_W [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lF lC : C.Law}
    {N p lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hC : lC ∈ C.feasible)
    (hF : ∀ s, total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lF lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < N * (p ^ 2 / 2)) : ¬ C.Justified lF :=
  transferRule_not_justified_W hT hlam hC hF hCt hout hM (by linarith)

theorem missingMoney_not_justified_W [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lCap lS : C.Law}
    {Vm e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hS : lS ∈ C.feasible)
    (hCap : ∀ s, total C G lCap s = κ s + -Vm) (hSt : ∀ s, total C G lS s = κ s + -e)
    (hout : ∀ s b, b ∉ G → C.welfare lCap s b ≤ C.welfare lS s b) (hM : ∀ s, lossOf C G lCap lS s ≤ M)
    (hcov : max (lam - 1) 0 * M < Vm - e) : ¬ C.Justified lCap :=
  transferRule_not_justified_W hT hlam hS hCap hSt hout hM (by linarith)

theorem zonal_not_justified_W [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lZ lN : C.Law}
    {Lz e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hN : lN ∈ C.feasible)
    (hZ : ∀ s, total C G lZ s = κ s + -Lz) (hNt : ∀ s, total C G lN s = κ s + -e)
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b) (hM : ∀ s, lossOf C G lZ lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < Lz - e) : ¬ C.Justified lZ :=
  transferRule_not_justified_W hT hlam hN hZ hNt hout hM (by linarith)

theorem priceSupport_not_justified_W [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ} {lS lD : C.Law}
    {N P p₀ lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hD : lD ∈ C.feasible)
    (hS : ∀ s, total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) (hDt : ∀ s, total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lS lD s ≤ M)
    (hcov : max (lam - 1) 0 * M < N * ((P - p₀) ^ 2 / 2)) : ¬ C.Justified lS :=
  transferRule_not_justified_W hT hlam hD hS hDt hout hM (by linarith)

end Lex.Migrate.ResourcesW
