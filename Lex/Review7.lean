/-
Lex.Review7: corrections from an outside review of Volume 13 (13 December 2026).

1. **Disclosure priced at the chance the discloser faces** (Tax Article X37(1), Criminal Article R22(1);
   `TaxAdmin.disclosure`, `TaxAdmin.signal_lowers_cost`). The derived disclosure payment is the expected sanction.
   `TaxAdmin.disclosure p θ te` prices it at the prior chance of detection `p`. That keeps deterrence only where a
   discloser knows no more than `p` when it discloses. An evader who waits for an informal sign of a coming audit
   (chance `σ > 0` of the sign; chance `p₁` of detection given it) and discloses only then expects to pay
   `σ r + (p − σ p₁) K` instead of `p K`, where `K = (1 + θ) te` is the payment on detection and `r` the price of
   disclosure:
   - `signal_strategy_cost`: that expected cost is `p K − σ (p₁ K − r)`;
   - `signal_price_deters_iff`: the strategy costs at least `p K` exactly when `r ≥ p₁ K`, so the price that keeps
     deterrence is the expected sanction at the chance `p₁` the discloser then faces, `TaxAdmin.disclosure p₁ θ te`
     (`signal_disclosure_deters`), whose surcharge over the tax is `(p₁ (1 + θ) − 1) te` (`signal_surcharge_eq`);
   - `prior_price_after_signal_pays`: the price at the prior chance, paid after a sign that raised the chance above
     `p`, makes the strategy strictly cheaper than silence: deterrence falls;
   - `prior_price_without_signal`: without a sign (`p₁ = p`) the prior price keeps deterrence exactly;
   - `review_counterexample`: the reviewer's numbers, `p = 1/4`, `θ = 3`, `te = 100`, a sign before half of the
     audits (`σ = 1/8`, `p₁ = 1`): penalty-free disclosure at the tax costs the strategy `125/2 < 100`, though
     `p (1 + θ) = 1` (exact deterrence), and the price at the sign's chance, `400`, restores `100`.

2. **Transfers within reach for four results stated under TU** (`Contract.BoundedTransfers`). The theorems
   `MarketFailures.ban_not_justified`, `MarketFailures.Externality.not_justified`,
   `MarketFailures.voluntary_not_justified` and `Administration.contracting_out_not_justified` assume `Contract.TU`,
   which cannot hold beside the premise on the environment for a group of two or more. Each is re-proved here with
   `Contract.BoundedTransfers C G` in place of `TU C G` and every other hypothesis unchanged, through
   `Contract.BoundedTransfers.not_justified_of_redistribution`: `ban_not_justified_bounded`,
   `externality_not_justified_bounded`, `voluntary_not_justified_bounded`, `contracting_out_not_justified_bounded`.
-/
import Lex.TaxAdmin
import Lex.MarketFailures
import Lex.Administration
import Lex.BoundedTransfers

open Finset

namespace Lex.Review7

/-! ## 1. Disclosure after a sign of an audit -/

section Disclosure

/-- **The expected cost of "evade, and disclose at the sign"** (every real number). With the payment `K` on
detection, the chance `p` of detection, a sign with chance `σ` after which detection has chance `p₁` (so detection
without a sign has chance `p − σ p₁`), and the price `r` of disclosure after the sign, the expected cost is the cost
of silence `p K` less `σ (p₁ K − r)`. -/
theorem signal_strategy_cost (p p₁ σ K r : ℝ) :
    σ * r + (p - σ * p₁) * K = p * K - σ * (p₁ * K - r) := by ring

/-- **The price that keeps deterrence after a sign.** Where the sign occurs (`σ > 0`), the strategy costs at least
the cost of silence `p K` exactly when the price of disclosure is at least the expected sanction at the chance the
discloser then faces, `p₁ K`. -/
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

/-- **The derived payment at the sign's chance keeps deterrence exactly**: priced at `TaxAdmin.disclosure p₁ θ te`,
the expected sanction at the chance `p₁` of detection given the sign (with `K = (1 + θ) te`), the strategy costs
exactly what silence costs. -/
theorem signal_disclosure_deters (p p₁ σ θ te : ℝ) :
    σ * TaxAdmin.disclosure p₁ θ te + (p - σ * p₁) * ((1 + θ) * te) = p * ((1 + θ) * te) := by
  unfold TaxAdmin.disclosure; ring

/-- **Its surcharge over the tax** is `(p₁ (1 + θ) − 1) te` (`TaxAdmin.surcharge_eq` at the chance `p₁`). -/
theorem signal_surcharge_eq (p₁ θ te : ℝ) :
    TaxAdmin.disclosure p₁ θ te - te = (p₁ * (1 + θ) - 1) * te :=
  TaxAdmin.surcharge_eq p₁ θ te

/-- **The price at the prior chance, paid after a sign, lowers deterrence.** If the sign raises the chance of
detection above the prior (`p < p₁`), occurs with chance `σ > 0`, and the payment on detection `K` is positive, then
disclosing after the sign at the prior price `p K` makes the strategy strictly cheaper than silence. -/
theorem prior_price_after_signal_pays {p p₁ σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (hp : p < p₁) :
    σ * (p * K) + (p - σ * p₁) * K < p * K := by
  rw [signal_strategy_cost]
  have : 0 < σ * (p₁ * K - p * K) := mul_pos hσ (by nlinarith)
  linarith

/-- **Without an informative sign the prior price keeps deterrence exactly** (`p₁ = p`). -/
theorem prior_price_without_signal (p σ K : ℝ) :
    σ * (p * K) + (p - σ * p) * K = p * K := by ring

/-- **The reviewer's counterexample.** `p = 1/4`, `θ = 3` (so `p (1 + θ) = 1`: exact deterrence), `te = 100`, a sign
before half of the audits (`σ = 1/8`, after which detection is sure, `p₁ = 1`). Disclosure at the tax alone after
the sign gives the strategy the expected cost `125/2`, below the `100` of silence; at the sign's price
`TaxAdmin.disclosure 1 3 100 = 400` it costs `100`. -/
theorem review_counterexample :
    (1 / 4 : ℝ) * (1 + 3) = 1 ∧
    (1 / 8 : ℝ) * 100 + (1 / 4 - 1 / 8 * 1) * ((1 + 3) * 100) = 125 / 2 ∧
    (125 / 2 : ℝ) < 1 / 4 * ((1 + 3) * 100) ∧
    (1 / 8 : ℝ) * TaxAdmin.disclosure 1 3 100 + (1 / 4 - 1 / 8 * 1) * ((1 + 3) * 100) =
      1 / 4 * ((1 + 3) * 100) := by
  unfold TaxAdmin.disclosure
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Disclosure

/-! ## 2. Bounded forms of four results stated under TU -/

section Bounded

open Contract (total exists_selfish BoundedTransfers)

variable {W : World} {C : Contract W}

/-- **A ban on an activity that has value is rejected, given transfers within reach (every chooser).**
`MarketFailures.ban_not_justified` with `Contract.BoundedTransfers C G` in place of `TU C G`. -/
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

/-- **An uncorrected externality is rejected, given transfers within reach (every chooser).**
`MarketFailures.Externality.not_justified` with `Contract.BoundedTransfers C G` in place of `TU C G`. -/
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

/-- **Leaving a public good to voluntary contributions is rejected, given transfers within reach (every
chooser).** `MarketFailures.voluntary_not_justified` with `Contract.BoundedTransfers C G` in place of `TU C G`. -/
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

/-- **Contracting out where public provision has the larger surplus is rejected, given transfers within reach
(every chooser).** `Administration.contracting_out_not_justified` with `Contract.BoundedTransfers C G` in place of
`TU C G`. -/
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

end Lex.Review7
