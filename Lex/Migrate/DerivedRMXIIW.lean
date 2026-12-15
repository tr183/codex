import Lex.Migrate.AxiomsW
import Lex.DerivedRMXII

namespace Lex.Migrate.DerivedRMXIIW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem costly_scheme_sum {lam : ℝ} {τ : C.State → W.Being → ℝ} {s : C.State}
    (hpay : paid C G τ s = lam * received C G τ s) : ∑ b ∈ G, τ s b = (1 - lam) * received C G τ s :=
  General.CostlyCover.costly_scheme_sum hpay

theorem costly_scheme_lowers_total {lam : ℝ} {τ : C.State → W.Being → ℝ} {l' l'' : C.Law} {s : C.State}
    (hlam : 1 < lam) (hpay : paid C G τ s = lam * received C G τ s) (hpos : 0 < received C G τ s)
    (hw : WithTransfers C G l'' l' τ) : total C G l'' s < total C G l' s := by
  rw [General.CostlyCover.withTransfers_total hw s, costly_scheme_sum hpay]
  linarith [mul_neg_of_neg_of_pos (by linarith : 1 - lam < 0) hpos]

theorem split_needs_no_transfer {lam : ℝ} {τ : C.State → W.Being → ℝ} {l' l'' : C.Law} {s : C.State}
    (hlam : 1 < lam) (hpay : paid C G τ s = lam * received C G τ s) (hw : WithTransfers C G l'' l' τ)
    (htot : total C G l'' s = total C G l' s) : ∀ b ∈ G, τ s b = 0 :=
  General.CostlyCover.balanced_costly_zero hlam.ne' hpay
    (by have := General.CostlyCover.withTransfers_total hw s; linarith)

end Lex.Migrate.DerivedRMXIIW
