import Lex.TaxAdmin
import Lex.MarketFailures
import Lex.Administration
import Lex.BoundedTransfers

open Finset

namespace Lex.DisclosureBoundedTransfers

section Disclosure

theorem signal_strategy_cost (p p₁ σ K r : ℝ) :
    σ * r + (p - σ * p₁) * K = p * K - σ * (p₁ * K - r) := by ring

theorem signal_price_deters_iff {p p₁ σ K r : ℝ} (hσ : 0 < σ) :
    p * K ≤ σ * r + (p - σ * p₁) * K ↔ p₁ * K ≤ r := by
  rw [signal_strategy_cost]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : 0 < σ * (p₁ * K - r) := mul_pos hσ (by linarith)
    linarith
  · intro h
    have : σ * (p₁ * K - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ.le (by linarith)
    linarith

theorem signal_disclosure_deters (p p₁ σ θ te : ℝ) :
    σ * TaxAdmin.disclosure p₁ θ te + (p - σ * p₁) * ((1 + θ) * te) = p * ((1 + θ) * te) := by
  unfold TaxAdmin.disclosure; ring

theorem signal_surcharge_eq (p₁ θ te : ℝ) :
    TaxAdmin.disclosure p₁ θ te - te = (p₁ * (1 + θ) - 1) * te :=
  TaxAdmin.surcharge_eq p₁ θ te

theorem prior_price_after_signal_pays {p p₁ σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (hp : p < p₁) :
    σ * (p * K) + (p - σ * p₁) * K < p * K := by
  rw [signal_strategy_cost]
  have : 0 < σ * (p₁ * K - p * K) := mul_pos hσ (by nlinarith)
  linarith

theorem prior_price_without_signal (p σ K : ℝ) :
    σ * (p * K) + (p - σ * p) * K = p * K := by ring

theorem review_counterexample :
    (1 / 4 : ℝ) * (1 + 3) = 1 ∧
    (1 / 8 : ℝ) * 100 + (1 / 4 - 1 / 8 * 1) * ((1 + 3) * 100) = 125 / 2 ∧
    (125 / 2 : ℝ) < 1 / 4 * ((1 + 3) * 100) ∧
    (1 / 8 : ℝ) * TaxAdmin.disclosure 1 3 100 + (1 / 4 - 1 / 8 * 1) * ((1 + 3) * 100) =
      1 / 4 * ((1 + 3) * 100) := by
  unfold TaxAdmin.disclosure
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Disclosure

section Bounded

open Contract (total exists_selfish BoundedTransfers)

variable {W : World} {C : Contract W}

theorem ban_not_justified_bounded {G : Finset W.Being} {lb lp : C.Law} {π H : ℝ → ℝ} {κ qs : ℝ}
    [Nonempty C.State] (hB : BoundedTransfers C G) (hlp : lp ∈ C.feasible)
    (hban : ∀ s, total C G lb s = π 0 - H 0 + κ) (hpig : ∀ s, total C G lp s = π qs - H qs + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lb s c ≤ C.welfare lp s c)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hval : ∃ q, π 0 - H 0 < π q - H q) : ¬ C.Justified lb := by
  have h := MarketFailures.pigou_beats_ban (S := fun q => π q - H q) hs hval
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine hB.not_justified_of_redistribution hlp hout (fun s => ?_) ⟨s0, ?_⟩
  · rw [hban, hpig]; linarith [hs 0]
  · rw [hban, hpig]; linarith

theorem externality_not_justified_bounded {G : Finset W.Being} {lf lp : C.Law} {b : W.Being}
    {lvl : C.Action → ℝ} {π H : ℝ → ℝ} {κ qs : ℝ} (hE : MarketFailures.Externality C G lf lp b lvl π H κ qs)
    (hB : BoundedTransfers C G) (hlp : lp ∈ C.feasible) : ¬ C.Justified lf := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  refine hB.not_justified_of_redistribution hlp hE.outside (fun s => ?_) ⟨s0, ?_⟩
  · rw [hE.market, hE.pigou]
    linarith [hE.efficient (lvl (C.act lf s b))]
  · rw [hE.market, hE.pigou]
    have hm := MarketFailures.act_level_max hE.actor hs0 hE.level (hE.payoff s0)
    have := MarketFailures.market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
    linarith

theorem voluntary_not_justified_bounded {G : Finset W.Being} {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS g κ : ℝ}
    [Nonempty C.State] (hB : BoundedTransfers C G) (hlc : lc ∈ C.feasible)
    (hvol : ∀ s, total C G lv s = n * v GN - GN + κ) (hcomp : ∀ s, total C G lc s = n * v GS - GS + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lv s c ≤ C.welfare lc s c) (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hpos : 0 < GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) (hd : DifferentiableAt ℝ v GN) :
    ¬ C.Justified lv := by
  have h := (MarketFailures.publicGood_strict hn hv hc hg hN hpos hS hd).1
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine hB.not_justified_of_redistribution hlc hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hvol, hcomp] <;> linarith

theorem contracting_out_not_justified_bounded [Nonempty C.State] {G : Finset W.Being} {lK lG : C.Law}
    (hB : BoundedTransfers C G) (hlG : lG ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lG s b) {base : C.State → ℝ}
    {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) (hθ : (1 - lam) * σ / 2 < θ)
    (hK : ∀ s, total C G lK s = base s + Administration.hsv σ θ σ)
    (hG : ∀ s, total C G lG s = base s + Administration.hsv σ θ (lam * σ)) :
    ¬ C.Justified lK := by
  have hlt := (Administration.public_better_iff hσ hl).2 hθ
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine hB.not_justified_of_redistribution hlG hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hK, hG]; linarith
  · rw [hK, hG]; linarith

end Bounded

end Lex.DisclosureBoundedTransfers
