import Lex.HumanRights
import Lex.Migrate.CommonB

namespace Lex.Migrate.HumanRightsW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

open Classical in

theorem return_rejected_with_sharing_W {G : Finset W.Being} {l l' : C.Law} {b : W.Being} {H : C.State → ℝ}
    {lam : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hb : b ∈ G)
    (hout : ∀ s c, c ∉ G → C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ s, H s ≤ C.welfare l' s b - C.welfare l s b)
    (hcov : ∀ s, (lam - 1) * lossOf C G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s)
    (hstrict : ∃ s, (lam - 1) * lossOf C G l l' s + ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) :
    ¬ C.Justified l := by
  have hdiff : ∀ s, total C G l' s - total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := by
    intro s
    unfold Contract.total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb,
      Finset.sum_sub_distrib]
    ring
  refine not_justified_of_cover hT hlam hl' hout (fun s => hdiff s) (fun s => ?_) ?_
  · linarith [hcov s, hgain s]
  · obtain ⟨s, hs⟩ := hstrict
    exact ⟨s, by linarith [hgain s]⟩

theorem quotas_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ0 : C.State → ℝ}
    {cFixed cMarket lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ0 s - cFixed) (hl'' : ∀ s, total C G l' s = κ0 s - cMarket)
    (hM : ∀ s, lossOf C G l l' s ≤ M) (hcov : max (lam - 1) 0 * M < cFixed - cMarket) : ¬ C.Justified l :=
  not_justified_of_gap hT hlam hl' hout (fun s => by rw [hl s, hl'' s]; ring) hM hcov

end Lex.Migrate.HumanRightsW
