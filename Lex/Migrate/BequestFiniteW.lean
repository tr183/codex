import Lex.Migrate.AxiomsW
import Lex.BequestFinite

namespace Lex.Migrate.BequestFiniteW

open Contract BequestFinite Migrate.AxiomsW

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

theorem rate_not_justified_strat_W [Nonempty C.State] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : inhL (tauN β (Fintype.card ι)) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hL : ∀ s, lossOf C G (inhL τ) (inhL (tauN β (Fintype.card ι))) s ≤ L)
    (hc : CoverW lam L
      ((∑ i, (heirS A (eqGift k β (tauN β (Fintype.card ι))) (σ (tauN β (Fintype.card ι)))
          (tauN β (Fintype.card ι)) i +
        giverS A k (eqGift k β (tauN β (Fintype.card ι))) β (σ (tauN β (Fintype.card ι)))
          (tauN β (Fintype.card ι)) i)) -
       ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))) :
    ¬ C.Justified (inhL τ) :=
  not_justified_total_W hT hlam hf (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _) hL hc

theorem rate_not_justified_strat_no_loss_W [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) (hN : 1 < (Fintype.card ι : ℝ)) {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {lam : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : inhL (tauN β (Fintype.card ι)) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hτ : τ ≠ tauN β (Fintype.card ι))
    (hL : ∀ s, lossOf C G (inhL τ) (inhL (tauN β (Fintype.card ι))) s ≤ 0) : ¬ C.Justified (inhL τ) :=
  rate_not_justified_strat_W hT hlam hf hout htot hL (coverW_no_loss (by
    linarith [total_lt_strat (A := A) hk hk1 hβ hN (σ τ) (σ (tauN β (Fintype.card ι))) hτ]))

end Lex.Migrate.BequestFiniteW
