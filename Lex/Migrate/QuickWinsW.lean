import Lex.Migrate.AxiomsW
import Lex.QuickWins

namespace Lex.Migrate.QuickWinsW

open Contract QuickWins Migrate.AxiomsW

variable {W : World} {C : Contract W}

theorem rebate_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law} {κ : C.State → ℝ}
    {c h f lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlK : lK ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, total C G lR s = κ s + TradeII.mWorld c h 0 f) (hK : ∀ s, total C G lK s = κ s + TradeII.mWorld c h h f)
    (hL : ∀ s, lossOf C G lR lK s ≤ L) (hc : CoverW lam L (TradeII.mWorld c h h f - TradeII.mWorld c h 0 f)) :
    ¬ C.Justified lR :=
  not_justified_total_W hT hlam hlK hout hR hK hL hc

theorem one_verifier_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl2 : l2 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hL : ∀ s, lossOf C G l1 l2 s ≤ L)
    (hc : CoverW lam L ((-c - π * missChance p j * H) - -(π * missChance p e * H))) : ¬ C.Justified l1 :=
  not_justified_total_W hT hlam hl2 hout h1 h2 hL hc

theorem two_verifiers_not_justified_W [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law} {κ : C.State → ℝ}
    {π H c p e j lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl1 : l1 ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare l2 s x ≤ C.welfare l1 s x)
    (h1 : ∀ s, total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hL : ∀ s, lossOf C G l2 l1 s ≤ L)
    (hc : CoverW lam L (-(π * missChance p e * H) - (-c - π * missChance p j * H))) : ¬ C.Justified l2 :=
  not_justified_total_W hT hlam hl1 hout h2 h1 hL hc

theorem cover_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law} {κ : C.State → ℝ}
    {g μ h lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlX : lX ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hL : ∀ s, lossOf C G lI lX s ≤ L)
    (hc : CoverW lam L ((if 0 < keeps g μ h 0 then g - h else 0) - (if 0 < keeps g μ h 1 then g - h else 0))) :
    ¬ C.Justified lI :=
  not_justified_total_W hT hlam hlX hout hI hX hL hc

theorem noLiability_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law} {κ : C.State → ℝ}
    {g D lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlL : lL ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, total C G lN s = κ s + (g * D - D)) (hL0 : ∀ s, total C G lL s = κ s + 0)
    (hL : ∀ s, lossOf C G lN lL s ≤ L) (hc : CoverW lam L ((1 - g) * D)) : ¬ C.Justified lN :=
  not_justified_total_W hT hlam hlL hout hN hL0 hL (by unfold CoverW at hc ⊢; linarith)

theorem prize_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : IP.Work} {ex q lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlR : lR ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lP s x ≤ C.welfare lR s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hL : ∀ s, lossOf C G lP lR s ≤ L)
    (hc : CoverW lam L (w.surplus w.least - w.prizeSurplus ex q (w.leastPrize q))) : ¬ C.Justified lP :=
  not_justified_total_W hT hlam hlR hout hP hR hL hc

theorem right_not_justified_W [Nonempty C.State] {G : Finset W.Being} {lP lR : C.Law} {κ : C.State → ℝ}
    {w : IP.Work} {ex q lam L : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlP : lP ∈ C.feasible)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lP s x)
    (hP : ∀ s, total C G lP s = κ s + w.prizeSurplus ex q (w.leastPrize q))
    (hR : ∀ s, total C G lR s = κ s + w.surplus w.least)
    (hL : ∀ s, lossOf C G lR lP s ≤ L)
    (hc : CoverW lam L (w.prizeSurplus ex q (w.leastPrize q) - w.surplus w.least)) : ¬ C.Justified lR :=
  not_justified_total_W hT hlam hlP hout hR hP hL hc

end Lex.Migrate.QuickWinsW
