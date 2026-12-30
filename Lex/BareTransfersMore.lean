import Lex.BareTransfersTool
import Lex.Migrate.AntitrustW
import Lex.Migrate.BequestFiniteW
import Lex.Migrate.IntermediariesW
import Lex.Migrate.MarketGapsIIIW

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem Antitrust.blocking_not_justified {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lBlock lMerge : C.Law} {x y M : ℝ} (hP : Repaid C G lam lBlock lMerge)
    (hlam : 1 ≤ lam) (hB : C.Surplus G k0 lBlock x) (hMs : C.Surplus G k0 lMerge y)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hM : ∀ (s : C.State), C.lossOf G lBlock lMerge s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬C.Justified lBlock :=
  bare% Migrate.AntitrustW.blocking_not_justified_reach

theorem Intermediaries.moderation_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lF lMC : C.Law} {x u L lam M : ℝ} (hP : Repaid C G lam lF lMC)
    (hFS : C.Surplus G k0 lF (x - L)) (hMC : C.Surplus G k0 lMC (x - u))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lMC s b)
    (hM : ∀ (s : C.State), C.lossOf G lF lMC s ≤ M) (hcov : max (lam - 1) 0 * M < L - u) : ¬C.Justified lF :=
  bare% Migrate.IntermediariesW.moderation_not_justified_W

theorem BequestFinite.rate_not_justified_strat {W : World} {C : Contract W} {ι : Type*} [Fintype ι]
    [Nonempty C.State] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {lam L : ℝ}
    (hout : ∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i,
      (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hP : Repaid C G lam (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι))))
    (hL : ∀ (s : C.State), C.lossOf G (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι))) s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β (BequestFinite.tauN β
      ↑(Fintype.card ι))) (σ (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β (BequestFinite.tauN β ↑(Fintype.card ι))) β (σ
      (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i)
      - ∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β τ) β (σ τ) τ i)))
    : ¬C.Justified (inhL τ) :=
  bare% Migrate.BequestFiniteW.rate_not_justified_strat_W

theorem MarketGapsIII.discretion_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lDisc lCommit : C.Law} {x Δ H k lam M : ℝ} (hP : Repaid C G lam lDisc lCommit)
 (hD : C.Surplus G k0 lDisc x) (hCs : C.Surplus G k0 lCommit (x + Δ * H - k))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lDisc s b ≤ C.welfare lCommit s b)
    (hM : ∀ (s : C.State), C.lossOf G lDisc lCommit s ≤ M) (hcov : max (lam - 1) 0 * M < Δ * H - k)
    : ¬C.Justified lDisc :=
  bare% Migrate.MarketGapsIIIW.discretion_not_justified_W

theorem Antitrust.blocking_not_justified_stands {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State]
    {G : Finset W.Being} (hG : BareTwoSides.EqualStanding C G) {k0 : C.State → ℝ} {lBlock lMerge : C.Law} {x y M : ℝ}
    (hlam : 1 ≤ lam) (hB : C.Surplus G k0 lBlock x) (hMs : C.Surplus G k0 lMerge y)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hM : ∀ (s : C.State), C.lossOf G lBlock lMerge s ≤ M) (hcov : (lam - 1) * M < y - x)
    : ¬C.Superior lBlock lMerge ∧ ∀ (cap : W.Being → Prop), ¬C.SuperiorAPG cap lBlock lMerge :=
  stands% Migrate.AntitrustW.blocking_not_justified_reach

theorem Intermediaries.moderation_not_justified_stands {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} (hG : BareTwoSides.EqualStanding C G) {k0 : C.State → ℝ} {lF lMC : C.Law} {x u L lam M : ℝ}
    (hFS : C.Surplus G k0 lF (x - L)) (hMC : C.Surplus G k0 lMC (x - u))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lMC s b)
    (hM : ∀ (s : C.State), C.lossOf G lF lMC s ≤ M) (hcov : max (lam - 1) 0 * M < L - u) (hlam1 : 1 ≤ lam)
    : ¬C.Superior lF lMC ∧ ∀ (cap : W.Being → Prop), ¬C.SuperiorAPG cap lF lMC :=
  stands% Migrate.IntermediariesW.moderation_not_justified_W

theorem BequestFinite.rate_not_justified_strat_stands {W : World} {C : Contract W} {ι : Type*} [Fintype ι]
    [Nonempty C.State] {A k : ι → ℝ} {β : ℝ} {σ : ℝ → ℝ} {G : Finset W.Being} (hG : BareTwoSides.EqualStanding C G)
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {lam L : ℝ}
    (hout : ∀ (τ τ' : ℝ) (s : C.State), ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ (τ : ℝ) (s : C.State), C.total G (inhL τ) s = κ s + ∑ i,
      (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β τ) β (σ τ) τ i))
    {τ : ℝ} (hL : ∀ (s : C.State), C.lossOf G (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι))) s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β (BequestFinite.tauN β
      ↑(Fintype.card ι))) (σ (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β (BequestFinite.tauN β ↑(Fintype.card ι))) β (σ
      (BequestFinite.tauN β ↑(Fintype.card ι))) (BequestFinite.tauN β ↑(Fintype.card ι)) i)
      - ∑ i, (BequestFinite.heirS A (BequestFinite.eqGift k β τ) (σ τ) τ i
      + BequestFinite.giverS A k (BequestFinite.eqGift k β τ) β (σ τ) τ i)))
    (hlam1 : 1 ≤ lam)
    : ¬C.Superior (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι))) ∧ ∀ (cap : W.Being
      → Prop), ¬C.SuperiorAPG cap (inhL τ) (inhL (BequestFinite.tauN β ↑(Fintype.card ι))) :=
  stands% Migrate.BequestFiniteW.rate_not_justified_strat_W

theorem MarketGapsIII.discretion_not_justified_stands {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} (hG : BareTwoSides.EqualStanding C G) {k0 : C.State → ℝ} {lDisc lCommit : C.Law}
    {x Δ H k lam M : ℝ} (hD : C.Surplus G k0 lDisc x) (hCs : C.Surplus G k0 lCommit (x + Δ * H - k))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lDisc s b ≤ C.welfare lCommit s b)
    (hM : ∀ (s : C.State), C.lossOf G lDisc lCommit s ≤ M) (hcov : max (lam - 1) 0 * M < Δ * H - k) (hlam1 : 1 ≤ lam)
    : ¬C.Superior lDisc lCommit ∧ ∀ (cap : W.Being → Prop), ¬C.SuperiorAPG cap lDisc lCommit :=
  stands% Migrate.MarketGapsIIIW.discretion_not_justified_W

end Lex.BareTransfers
