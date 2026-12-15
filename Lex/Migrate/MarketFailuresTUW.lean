import Lex.Migrate.PremisesW
import Lex.MarketFailures

namespace Lex.Migrate.MarketFailuresTUW

open Contract Migrate.AxiomsW

variable {W : World} {C : Contract W} {G : Finset W.Being} {lam L : ℝ}

theorem total_undominated_W {l l' : C.Law} (h : C.Justified l) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s) :
    ∀ s, total C G l' s - total C G l s ≤ max (lam - 1) 0 * lossOf C G l l' s := by
  intro s
  by_contra hlt
  push Not at hlt
  exact not_justified_states_W hT hlam hl' hout hc ⟨s, hlt⟩ h

theorem not_justified_of_total_lt_W {l l' : C.Law} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hl' hout hc hgt

theorem Externality.not_justified_W {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ}
    (hE : MarketFailures.Externality C G lf lp b lvl π H κ qs) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlp : lp ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lf lp s ≤ total C G lp s - total C G lf s)
    (hcs : ∀ s, total C G lf s < total C G lp s →
      max (lam - 1) 0 * lossOf C G lf lp s < total C G lp s - total C G lf s) : ¬ C.Justified lf := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  have hlt : total C G lf s0 < total C G lp s0 := by
    rw [hE.market, hE.pigou]
    have hm := MarketFailures.act_level_max hE.actor hs0 hE.level (hE.payoff s0)
    have := MarketFailures.market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
    linarith
  exact not_justified_states_W hT hlam hlp hE.outside hc ⟨s0, hcs s0 hlt⟩

theorem ban_not_justified_W [Nonempty C.State] {lb lp : C.Law} {π H : ℝ → ℝ} {κ qs : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlp : lp ∈ C.feasible)
    (hban : ∀ s, total C G lb s = π 0 - H 0 + κ) (hpig : ∀ s, total C G lp s = π qs - H qs + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lb s c ≤ C.welfare lp s c) (hL : ∀ s, lossOf C G lb lp s ≤ L)
    (hc : CoverW lam L ((π qs - H qs) - (π 0 - H 0))) : ¬ C.Justified lb :=
  not_justified_W hT hlam hlp hout (fun s => by rw [hban s, hpig s]; linarith) hL hc

theorem voluntary_not_justified_W [Nonempty C.State] {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS κ : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlc : lc ∈ C.feasible)
    (hvol : ∀ s, total C G lv s = n * v GN - GN + κ) (hcomp : ∀ s, total C G lc s = n * v GS - GS + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lv s c ≤ C.welfare lc s c) (hL : ∀ s, lossOf C G lv lc s ≤ L)
    (hc : CoverW lam L ((n * v GS - GS) - (n * v GN - GN))) : ¬ C.Justified lv :=
  not_justified_W hT hlam hlc hout (fun s => by rw [hvol s, hcomp s]; linarith) hL hc

theorem monopoly_not_justified_W [Nonempty C.State] {lm lr : C.Law} {U K : ℝ → ℝ} {qM qE κ : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlr : lr ∈ C.feasible)
    (hmon : ∀ s, total C G lm s = U qM - K qM + κ) (hreg : ∀ s, total C G lr s = U qE - K qE + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lm s c ≤ C.welfare lr s c) (hL : ∀ s, lossOf C G lm lr s ≤ L)
    (hc : CoverW lam L ((U qE - K qE) - (U qM - K qM))) : ¬ C.Justified lm :=
  not_justified_W hT hlam hlr hout (fun s => by rw [hmon s, hreg s]; linarith) hL hc

theorem nondisclosure_not_justified_W [Nonempty C.State] {ln ld : C.Law} {lg sG bG bB sB N κ : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hld : ld ∈ C.feasible)
    (hno : ∀ s, total C G ln s = N * ((1 - lg) * (bB - sB)) + κ)
    (hdis : ∀ s, total C G ld s = N * (lg * (bG - sG) + (1 - lg) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hL : ∀ s, lossOf C G ln ld s ≤ L)
    (hc : CoverW lam L (N * (lg * (bG - sG)))) : ¬ C.Justified ln :=
  not_justified_W hT hlam hld hout (fun s => by rw [hno s, hdis s]; linarith) hL hc

end Lex.Migrate.MarketFailuresTUW
