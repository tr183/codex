import Lex.Migrate.AxiomsW
import Lex.ExportRenewal

namespace Lex.Migrate.ExportRenewalW

open Contract ExportRenewal Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem charge_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lg lB : C.Law} {κ : C.State → ℝ}
    {A b c a h f g lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlB : lB ∈ C.feasible) (hout : ∀ s x, x ∉ G → C.welfare lg s x ≤ C.welfare lB s x)
    (hg : ∀ s, total C G lg s = κ s + lWorld A b c a h g f)
    (hB : ∀ s, total C G lB s = κ s + lWorld A b c a h (exportCharge a b h f) f)
    (hL : ∀ s, lossOf C G lg lB s ≤ L)
    (hc : CoverW lam L (lWorld A b c a h (exportCharge a b h f) f - lWorld A b c a h g f)) : ¬ C.Justified lg :=
  not_justified_total_W hT hlam hlB hout hg hB hL hc

end Lex.Migrate.ExportRenewalW
