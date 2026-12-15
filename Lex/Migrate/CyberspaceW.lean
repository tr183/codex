import Lex.Cyberspace
import Lex.Migrate.CommonB

namespace Lex.Migrate.CyberspaceW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem standard_beats_liability_W [Nonempty C.State] {X : Type*} {c π : X → ℝ} {H : ℝ} {xA xs : X}
    {G : Finset W.Being} {lL lS : C.Law} {κ : C.State → ℝ} {lam M : ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lS ∈ C.feasible) (hM : ∀ s, lossOf C G lL lS s ≤ M)
    (hcov : max (lam - 1) 0 * M < Torts.socialCost c π H xA - Torts.socialCost c π H xs) : ¬ C.Justified lL :=
  not_justified_of_gap hT hlam hf h.out (fun s => by rw [h.total_l s, h.total_l' s]; ring) hM hcov

theorem dst_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law} {κ : C.State → ℝ}
    {σ lam M : ℝ} (h : Contract.SocialCost C G lD lP κ σ 0) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lP ∈ C.feasible) (hM : ∀ s, lossOf C G lD lP s ≤ M) (hcov : max (lam - 1) 0 * M < σ) :
    ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hf h.out (fun s => by rw [h.total_l s, h.total_l' s]; ring) hM hcov

end Lex.Migrate.CyberspaceW
