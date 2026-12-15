import Lex.Migrate.AxiomsW
import Lex.TaxBases

namespace Lex.Migrate.TaxBasesW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem excise_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {β h R x tp τ t : ℝ} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x tp τ t = total C G l' s - Tax.surplus β h R x h τ t)
    (hL : ∀ s, lossOf C G l l' s ≤ L)
    (hc : CoverW lam L (Tax.surplus β h R x h τ t - Tax.surplus β h R x tp τ t)) : ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout (fun s => by linarith [hacc s]) hL hc

theorem pigou_exact_not_justified_flat_W [Nonempty C.State] {G : Finset W.Being} {lam L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {β h R x τ t tp' t' : ℝ} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - Tax.surplus β h R x h τ t = total C G l' s - Tax.surplus β h R x tp' τ t')
    (hL : ∀ s, lossOf C G l l' s ≤ L)
    (hc : CoverW lam L (Tax.surplus β h R x tp' τ t' - Tax.surplus β h R x h τ t)) : ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout (fun s => by linarith [hacc s]) hL hc

end Lex.Migrate.TaxBasesW
