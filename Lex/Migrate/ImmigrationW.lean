import Lex.Immigration
import Lex.Migrate.CommonB

namespace Lex.Migrate.ImmigrationW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem quota_not_justified_W [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} {lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlC : lC ∈ C.feasible) (hQ : Contract.Surplus C G k0 lQ (Immigration.admitSurplus S v e))
    (hC : Contract.Surplus C G k0 lC (Immigration.chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lQ lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < Immigration.chargeSurplus N v e - Immigration.admitSurplus S v e) :
    ¬ C.Justified lQ :=
  not_justified_of_gap hT hlam hlC hout (fun s => by rw [hC s, hQ s]; ring) hM hcov

theorem free_entry_not_justified_W [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} {lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlC : lC ∈ C.feasible) (hF : Contract.Surplus C G k0 lF (Immigration.admitSurplus N v e))
    (hC : Contract.Surplus C G k0 lC (Immigration.chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lF lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < Immigration.chargeSurplus N v e - Immigration.admitSurplus N v e) :
    ¬ C.Justified lF :=
  quota_not_justified_W hT hlam hlC hF hC hout hM hcov

end Lex.Migrate.ImmigrationW
