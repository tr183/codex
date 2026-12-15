import Lex.Intermediaries
import Lex.Migrate.CommonB

namespace Lex.Migrate.IntermediariesW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem immunity_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hN : lN ∈ C.feasible)
    (hI : Contract.Surplus C G k0 lI (x + n * Intermediaries.immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * Intermediaries.ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hM : ∀ s, lossOf C G lI lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.ntW q v H ν φ κ c - n * Intermediaries.immW q v H) :
    ¬ C.Justified lI :=
  not_justified_of_gap hT hlam hN hout (fun s => by rw [hNS s, hI s]; ring) hM hcov

theorem nt_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lI lN : C.Law}
    {x n q v H ν φ κ c lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hI : lI ∈ C.feasible)
    (hNS : Contract.Surplus C G k0 lN (x + n * Intermediaries.ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * Intermediaries.immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hM : ∀ s, lossOf C G lN lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n * Intermediaries.ntW q v H ν φ κ c) :
    ¬ C.Justified lN :=
  not_justified_of_gap hT hlam hI hout (fun s => by rw [hIS s, hNS s]; ring) hM hcov

theorem strict_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lI : C.Law}
    {x n α q v H lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hI : lI ∈ C.feasible)
    (hSS : Contract.Surplus C G k0 lS (x + n * Intermediaries.strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * Intermediaries.immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hM : ∀ s, lossOf C G lS lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n * Intermediaries.strictW α q v H) :
    ¬ C.Justified lS :=
  not_justified_of_gap hT hlam hI hout (fun s => by rw [hIS s, hSS s]; ring) hM hcov

theorem mustcarry_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lMC lF : C.Law}
    {x u L lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hF : lF ∈ C.feasible)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hM : ∀ s, lossOf C G lMC lF s ≤ M)
    (hcov : max (lam - 1) 0 * M < u - L) : ¬ C.Justified lMC :=
  not_justified_of_gap hT hlam hF hout (fun s => by rw [hFS s, hMC s]; ring) hM hcov

theorem moderation_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lMC : C.Law}
    {x u L lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hMCf : lMC ∈ C.feasible)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hM : ∀ s, lossOf C G lF lMC s ≤ M)
    (hcov : max (lam - 1) 0 * M < L - u) : ¬ C.Justified lF :=
  not_justified_of_gap hT hlam hMCf hout (fun s => by rw [hMC s, hFS s]; ring) hM hcov

theorem lottery_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lL lA : C.Law}
    {x mean vmax e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hA : lA ∈ C.feasible)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hM : ∀ s, lossOf C G lL lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < vmax - e - mean) : ¬ C.Justified lL :=
  not_justified_of_gap hT hlam hA hout (fun s => by rw [hAS s, hLS s]; ring) hM hcov

theorem blocking_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lN : C.Law}
    {x Δ e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hN : lN ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hM : ∀ s, lossOf C G lB lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < Δ - e) : ¬ C.Justified lB :=
  not_justified_of_gap hT hlam hN hout (fun s => by rw [hNS s, hB s]; ring) hM hcov

theorem priority_ban_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lP : C.Law}
    {x n c₁ c₂ e lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hP : lP ∈ C.feasible)
    (hBan : Contract.Surplus C G k0 lBan (x - n * Intermediaries.fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * Intermediaries.prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hM : ∀ s, lossOf C G lBan lP s ≤ M)
    (hcov : max (lam - 1) 0 * M < n * ((c₁ - c₂) / 2) - e) : ¬ C.Justified lBan :=
  not_justified_of_gap hT hlam hP hout (fun s => by
    rw [hPS s, hBan s, ← Intermediaries.priority_saves c₁ c₂]; ring) hM hcov

theorem priority_without_floor_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lBan : C.Law} {x n c₁ c₂ D lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hBanf : lBan ∈ C.feasible) (hU : Contract.Surplus C G k0 lU (x - (n * Intermediaries.prioCost c₁ c₂ + D)))
    (hBan : Contract.Surplus C G k0 lBan (x - n * Intermediaries.fifoCost c₁ c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lBan s b) (hM : ∀ s, lossOf C G lU lBan s ≤ M)
    (hcov : max (lam - 1) 0 * M < D - n * ((c₁ - c₂) / 2)) : ¬ C.Justified lU :=
  not_justified_of_gap hT hlam hBanf hout (fun s => by
    rw [hBan s, hU s, ← Intermediaries.priority_saves c₁ c₂]; ring) hM hcov

end Lex.Migrate.IntermediariesW
