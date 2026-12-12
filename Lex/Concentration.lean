/-
Lex.Concentration: where the veil puts the cap on concentrated power.

Adopted: power is measured per domain, and the cap on concentration is derived from the veil,
not set. The core already proves P3(c) from the veil (`Contract.Justified.not_too_concentrated`). This module says
where the veil puts the cap.

**The model.** In one domain, a law caps the largest holder's share at `x` (a finite grid of shares). A larger share
brings gains of scale: every position gets `gain x` while the holder is good. The holder of the concentrated power is
bad with chance `p` (G2: the same chance for every holder); a bad holder does harm `harm x` (after checks), so every
position gets `gain x - harm x` in the states where a bad holder holds the power. A chooser `φ` values the cap at
`capValue φ p gain harm x = (1 - p) φ(gain x) + p φ(gain x - harm x)` (`lv`, `capValue`). Section 3 proves that this
is exactly how the contract under the veil (`Contract.value`, `Contract.Superior`) ranks such laws (`superior_iff`),
whenever every position is equally exposed to a bad holder (premise X). So every result about choosers below is a
result about the veil of `Lex.Axioms`.

**Premises introduced.**
* X, `Exposure`: every position has the same chance `p` of being harmed by a bad holder (G2 carried from holders
  to the positions they can harm). The bridge premise; used only in sections 3 and 4.
* S, `ScaleAndHarm`: gains of scale do not fall as the cap rises, and a bad holder's harm is never negative.
* T (an `AntitoneOn` hypothesis, only where stated): in the bad state, welfare falls as the cap rises (the harm of
  more concentration outgrows its gains).
* `CapLaws` is vocabulary: `law x` caps the domain's power at `x` and gives the two-outcome welfare above.

**Derived. Where the veil puts the cap (every chooser).** Under S, every cap the veil does not reject lies at or below
the utilitarian cap, the largest share at which the gain of scale still covers the expected harm
(`CapLaws.justified_le_utilCap`; on power: `justified_power_le`). Every higher cap is rejected unanimously: the
utilitarian cap is weakly better for every chooser and strictly for the utilitarian. Below it, the lowest optimal
cap of every strictly increasing chooser is justified (`lowCap_justified`), and so is the most deconcentrated cap
(the maximin cap) when harm grows strictly (`maximinCap_justified`). With a unique utilitarian optimum, the veil's
cap is the greatest justified cap (`isGreatest_justified`).

**(a) The cap is lower when p is higher, when harm is larger, and for more risk-averse choosers.**
* p: every increasing chooser's lowest and highest optimal caps fall as p rises, under S's monotone gains alone
  (`lowCap_antitone_p`, `highCap_antitone_p`; concavity not needed). The veil's cap falls if harm grows with the share
  (`utilCap_antitone_p`; in the axioms `justified_le_of_p_le`).
* Harm: every chooser's caps fall when harm grows, increasingly with the share, under T (`caps_harm`). T is needed
  (`harm_premise_needed`). The veil's cap falls with no T (`utilCap_harm`).
* Risk aversion (Pratt's ordering, `g ∘ φ`): the more risk-averse chooser's lowest cap is lower, under S
  (`lowCap_averse`). Hence every chooser's cap is at most the utilitarian's (`lowCap_le_util`), and the maximin cap
  is at most every strictly increasing chooser's (`maximinCap_le`); under T it is the smallest cap
  (`maximinCap_eq_min`). Highest caps under risk aversion are not covered.

**(b) Checks and deconcentration are substitutes.** Checks that stop a bad holder with chance k act exactly like a
lower chance p(1 - k) (`stopValue_eq`), so stronger checks raise every increasing chooser's caps under S's monotone
gains (`stop_raises_cap`). Checks that cut a share k of the harm raise every chooser's caps under T
(`harmCut_raises_cap`) and the veil's cap with no T (`harmCut_raises_utilCap`).

**(c) Scale without concentrated control.** Keeping the scale but splitting control (cost κ, harm D down to Ds) is
weakly preferred by every chooser whenever κ ≤ p (D - Ds), the risk it removes (`split_every_chooser`). The
utilitarian prefers it strictly exactly when κ < p (D - Ds) (`split_util_iff`); the maximin chooser up to
κ ≤ D - Ds (`split_maximin_iff`); more risk-averse choosers accept a higher cost (`split_averse`). In the axioms the
concentrated law is then rejected (`Exposure.split_rejects_concentrated`).

**(d) Natural monopoly.** One producer under checks and regulation (net scale gain Δ = B₁ - r - Bₘ; a bad monopolist
does harm D₁ after checks) against many (a bad one does harm Dₘ). Every chooser prefers the regulated monopoly iff
Δ ≥ D₁ - Dₘ (`monopoly_unanimous_iff`); the utilitarian iff Δ ≥ p (D₁ - Dₘ) (`monopoly_util_iff`); and if
Δ ≤ p (D₁ - Dₘ), every chooser prefers the many (`many_every_chooser`). In the axioms (`Exposure.natural_monopoly`):
below p (D₁ - Dₘ) the veil rejects the monopoly, above D₁ - Dₘ it rejects the many, and in between it rejects
neither. Stronger checks lower D₁ and with it both thresholds.

**Needed and consistent.** S's monotone gains are needed (`Models.gain_mono_needed`: a world of `Lex.Axioms` with X
and nonnegative harm in which a cap above the utilitarian cap is justified). T is needed for `caps_harm`
(`harm_premise_needed`). Consistency: `Models.consistent` and `Models.consistent_cap`, a world of `Lex.Axioms` with X
and S in which the veil rejects full concentration and its cap is one half, an interior cap that binds.

**Not derivable.** The veil does not pick one cap. Every cap above the veil's cap is rejected. Below it, the caps of
the strictly increasing choosers, down to the maximin cap, are all justified (`Models.consistent`: caps 1/4 and 1/2
are justified, cap 1 is not; `Models.monopoly_open`: both the monopoly and the many are justified in the middle band
of (d)). **Suggested priority rule, below the veil (a tie-break): among justified caps, adopt the least restrictive,
the veil's cap; and strengthen checks before lowering a cap.** Reasons: the freedom principle (curtail only what
protecting others requires) and "regulation limited to market failures" both pick the least restrictive justified
cap; and by (b), checks raise every chooser's cap at once. No rule above the veil is needed, since every cap above
the veil's cap is already rejected. Left to the legislator: whether domains with irreversible harm (force, perhaps computational)
take the cautious end of the range instead.
-/
import Lex.Axioms

open Finset

namespace Lex.Concentration

open Contract (superior_irrefl chord mass)

/-! ## 1. Lotteries behind the veil -/

/-- The value, to the chooser `φ`, of an arrangement that gives every position welfare `g` when the holder of power
is good and `w` when it is bad, the holder being bad with chance `p`. -/
def lv (φ : ℝ → ℝ) (p g w : ℝ) : ℝ := (1 - p) * φ g + p * φ w

/-- **More risk-averse choosers are choosers.** If `g` is a chooser, `g ∘ φ` is a chooser more averse to risk than
`φ` (Pratt's ordering): it values welfare by a concave increasing transform of `φ`'s values. -/
theorem chooser_comp {g φ : ℝ → ℝ} (hg : Chooser g) (hφ : Chooser φ) : Chooser (g ∘ φ) :=
  ⟨hg.1.comp hφ.1, ⟨convex_univ, fun x _ y _ _ _ ha hb hab =>
    (hg.2.2 (Set.mem_univ (φ x)) (Set.mem_univ (φ y)) ha hb hab).trans
      (hg.1 (hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab))⟩⟩

/-- **Concave increments shrink.** For a concave `φ`, a step of length `e ≥ 0` gains no more at a higher point:
`φ(v) - φ(v - e) ≤ φ(u) - φ(u - e)` when `u ≤ v`. -/
theorem incr_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {u v e : ℝ} (huv : u ≤ v) (he : 0 ≤ e) :
    φ v - φ (v - e) ≤ φ u - φ (u - e) := by
  rcases eq_or_lt_of_le (show 0 ≤ v - u + e by linarith) with h | h
  · have he0 : e = 0 := by linarith
    have hvu : v = u := by linarith
    subst he0 hvu
    simp
  · have c1 := chord hφ (show u - e ≤ u by linarith) huv
    have c2 := chord hφ (show u - e ≤ v - e by linarith) (show v - e ≤ v by linarith)
    have key : (v - u + e) * (φ (u - e) + φ v) ≤ (v - u + e) * (φ u + φ (v - e)) := by nlinarith
    have := le_of_mul_le_mul_left key h
    linarith

/-- **The safer lottery (every chooser).** If an arrangement's two outcomes `a` and `b` both lie between the bad and
the good outcome (`u ≤ a, b ≤ v`) of another, and its expected welfare is no lower, every chooser weakly prefers it:
`lv g p v u ≤ lv g p a b`. (A concave chooser lies above its chord, and the chord is increasing.) -/
theorem lv_le_of_within {g : ℝ → ℝ} (hg : Chooser g) {p u v a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v)
    (hm : (1 - p) * v + p * u ≤ (1 - p) * a + p * b) : lv g p v u ≤ lv g p a b := by
  unfold lv
  rcases eq_or_lt_of_le (ha.trans ha') with h | h
  · have h1 : a = u := le_antisymm (by rw [h]; exact ha') ha
    have h2 : b = u := le_antisymm (by rw [h]; exact hb') hb
    subst h1 h2
    rw [← h]
  · have hd : 0 < v - u := sub_pos.2 h
    have ca := chord hg.2 ha ha'
    have cb := chord hg.2 hb hb'
    have hgm : g u ≤ g v := hg.1 h.le
    have key : (v - u) * ((1 - p) * g v + p * g u) ≤ (v - u) * ((1 - p) * g a + p * g b) := by
      nlinarith [mul_le_mul_of_nonneg_left ca (sub_nonneg.2 hp1), mul_le_mul_of_nonneg_left cb hp0,
        mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hgm)]
    exact le_of_mul_le_mul_left key hd

/-- **Risk aversion preserves a preference for the safer lottery.** In the configuration of `lv_le_of_within`, if
an increasing `φ` weakly prefers the inner lottery, so does every more risk-averse `g ∘ φ` (`g` a chooser). -/
theorem lv_comp_le {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {p u v a b : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ha : u ≤ a) (ha' : a ≤ v) (hb : u ≤ b) (hb' : b ≤ v) (h : lv φ p v u ≤ lv φ p a b) :
    lv (g ∘ φ) p v u ≤ lv (g ∘ φ) p a b :=
  lv_le_of_within hg hp0 hp1 (hφ ha) (hφ ha') (hφ hb) (hφ hb') h

/-- **Dominance.** An arrangement no worse in either state is weakly preferred by every increasing chooser. -/
theorem lv_mono {φ : ℝ → ℝ} (hφ : Monotone φ) {p g w g' w' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : g ≤ g')
    (hw : w ≤ w') : lv φ p g w ≤ lv φ p g' w' :=
  add_le_add (mul_le_mul_of_nonneg_left (hφ hg) (sub_nonneg.2 hp1)) (mul_le_mul_of_nonneg_left (hφ hw) hp0)

/-- **The cautious chooser.** The chooser `min · w` (a chooser by `chooser_min`) strictly prefers an arrangement
whose bad outcome is `w ≤ g` to any whose bad outcome is lower, when the bad state has positive chance. -/
theorem lv_min_lt {p g w g' w' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hw : w ≤ g) (hlt : w' < w) :
    lv (fun x => min x w) p g' w' < lv (fun x => min x w) p g w := by
  unfold lv
  simp only [min_eq_right hw, min_self, min_eq_left hlt.le]
  have h1 := mul_le_mul_of_nonneg_left (min_le_right g' w) (sub_nonneg.2 hp1)
  have h2 := mul_lt_mul_of_pos_left hlt hp
  linarith

/-- **The safer arrangement, exactly.** Let `X = (gX, wX)` be riskier than `Y = (gY, wY)`: more welfare when the
holder is good (`gY ≤ gX`), less when it is bad (`wX ≤ wY`), with `wY ≤ gY`. Every chooser weakly prefers `Y` iff
the utilitarian does, iff the gain `X` adds in the good state, weighted by its chance, is no more than the harm it
adds in the bad state, weighted by its chance: `(1 - p)(gX - gY) ≤ p (wY - wX)`. -/
theorem safer_iff {p gX wX gY wY : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : wX ≤ wY) (hg : gY ≤ gX)
    (hY : wY ≤ gY) :
    (∀ φ, Chooser φ → lv φ p gX wX ≤ lv φ p gY wY) ↔ (1 - p) * (gX - gY) ≤ p * (wY - wX) := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [lv, id] at this
    linarith
  · intro h φ hφ
    exact lv_le_of_within hφ hp0 hp1 (hw.trans hY) hg hw (hY.trans hg) (by linarith)

/-! ## 2. Caps on a grid, and how they move -/

open Classical in
/-- The caps in the grid `S` that are best for the valuation `V`. -/
noncomputable def optSet (V : ℝ → ℝ) (S : Finset ℝ) : Finset ℝ := S.filter fun x => ∀ y ∈ S, V y ≤ V x

/-- A cap is optimal for `V` iff it is in the grid and no cap in the grid is valued more. -/
theorem mem_optSet {V : ℝ → ℝ} {S : Finset ℝ} {x : ℝ} : x ∈ optSet V S ↔ x ∈ S ∧ ∀ y ∈ S, V y ≤ V x := by
  unfold optSet
  exact Finset.mem_filter

/-- A nonempty finite grid has an optimal cap. -/
theorem optSet_nonempty {V : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) : (optSet V S).Nonempty := by
  obtain ⟨x, hx, h⟩ := S.exists_max_image V hS
  exact ⟨x, mem_optSet.2 ⟨hx, h⟩⟩

/-- The lowest optimal cap for `V` (the most cautious among its optimal caps). -/
noncomputable def lowCap (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  (optSet V S).min' (optSet_nonempty hS)

/-- The highest optimal cap for `V`. -/
noncomputable def highCap (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  (optSet V S).max' (optSet_nonempty hS)

/-- The lowest optimal cap is optimal. -/
theorem lowCap_mem (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : lowCap V S hS ∈ optSet V S :=
  Finset.min'_mem _ _

/-- The highest optimal cap is optimal. -/
theorem highCap_mem (V : ℝ → ℝ) (S : Finset ℝ) (hS : S.Nonempty) : highCap V S hS ∈ optSet V S :=
  Finset.max'_mem _ _

/-- The lowest optimal cap is below every optimal cap. -/
theorem lowCap_le {V : ℝ → ℝ} {S : Finset ℝ} {hS : S.Nonempty} {x : ℝ} (h : x ∈ optSet V S) :
    lowCap V S hS ≤ x :=
  Finset.min'_le _ _ h

/-- The highest optimal cap is above every optimal cap. -/
theorem le_highCap {V : ℝ → ℝ} {S : Finset ℝ} {hS : S.Nonempty} {x : ℝ} (h : x ∈ optSet V S) :
    x ≤ highCap V S hS :=
  Finset.le_max' _ _ h

/-- **Monotone comparative statics, lowest caps.** If whenever `V` weakly prefers a lower cap to a higher one, so
does `V'` (single crossing), then `V'`'s lowest optimal cap is at most `V`'s. -/
theorem lowCap_le_lowCap {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V x ≤ V y → V' x ≤ V' y) : lowCap V' S hS ≤ lowCap V S hS := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨hyS, hy⟩ := mem_optSet.1 (lowCap_mem V S hS)
  obtain ⟨hxS, hx⟩ := mem_optSet.1 (lowCap_mem V' S hS)
  have h1 := h _ hxS _ hyS hlt.le (hy _ hxS)
  have hmem : lowCap V S hS ∈ optSet V' S := mem_optSet.2 ⟨hyS, fun z hz => (hx z hz).trans h1⟩
  exact absurd (lowCap_le (hS := hS) hmem) (not_le.2 hlt)

/-- **Monotone comparative statics, highest caps.** If whenever `V'` weakly prefers a higher cap to a lower one, so
does `V`, then `V'`'s highest optimal cap is at most `V`'s. -/
theorem highCap_le_highCap {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V' y ≤ V' x → V y ≤ V x) : highCap V' S hS ≤ highCap V S hS := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨hyS, hy⟩ := mem_optSet.1 (highCap_mem V S hS)
  obtain ⟨hxS, hx⟩ := mem_optSet.1 (highCap_mem V' S hS)
  have h1 := h _ hxS _ hyS hlt.le (hx _ hyS)
  have hmem : highCap V' S hS ∈ optSet V S := mem_optSet.2 ⟨hxS, fun z hz => (hy z hz).trans h1⟩
  exact absurd (le_highCap (hS := hS) hmem) (not_le.2 hlt)

/-- **Increasing differences move both ends.** If raising the cap gains less under `V'` than under `V`, both the
lowest and the highest optimal caps of `V'` are at most those of `V` (Topkis). -/
theorem caps_le_of_incDiff {V V' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → V' x - V' y ≤ V x - V y) :
    lowCap V' S hS ≤ lowCap V S hS ∧ highCap V' S hS ≤ highCap V S hS :=
  ⟨lowCap_le_lowCap hS fun x hx y hy hxy _ => by linarith [h x hx y hy hxy],
    highCap_le_highCap hS fun x hx y hy hxy _ => by linarith [h x hx y hy hxy]⟩

/-- The value of the cap `x` to the chooser `φ`: gains of scale `G x` when the holder is good, `G x - D x` when it
is bad (with chance `p`). -/
def capValue (φ : ℝ → ℝ) (p : ℝ) (G D : ℝ → ℝ) (x : ℝ) : ℝ := lv φ p (G x) (G x - D x)

/-- To the utilitarian, a cap is worth its gain of scale less the expected harm. -/
theorem capValue_id (p : ℝ) (G D : ℝ → ℝ) (x : ℝ) : capValue id p G D x = G x - p * D x := by
  simp only [capValue, lv, id]; ring

/-- The maximin value of a cap: its worse outcome. -/
def maximinValue (G D : ℝ → ℝ) (x : ℝ) : ℝ := min (G x) (G x - D x)

/-! ### (a) The chance of a bad holder -/

/-- Single crossing in `p` (lowest caps): if an increasing chooser weakly prefers a lower cap at chance `p > 0`, it
does at every higher chance `p'`. Needs only that gains of scale do not fall with the cap. -/
theorem sc_low_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hG : MonotoneOn G (S : Set ℝ))
    {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p G D x ≤ capValue φ p G D y →
      capValue φ p' G D x ≤ capValue φ p' G D y := by
  intro x hx y hy hxy h
  simp only [capValue, lv] at h ⊢
  have hA : φ (G y) ≤ φ (G x) := hφ (hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy)
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · have hB : φ (G x - D x) ≤ φ (G y - D y) := hφ hL
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA), mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hB)]
  · have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    have h1 : 0 ≤ (1 - p) * (φ (G x) - φ (G y)) := mul_nonneg (by linarith) (sub_nonneg.2 hA)
    have hB0 : φ (G x - D x) ≤ φ (G y - D y) := by
      by_contra hc
      replace hc := not_le.1 hc
      nlinarith [mul_pos hp (sub_pos.2 hc)]
    have hBe : φ (G x - D x) = φ (G y - D y) := le_antisymm hB0 hB
    rw [hBe] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA)]

/-- Single crossing in `p` (highest caps): if an increasing chooser weakly prefers a higher cap at chance `p'`, it
does at every lower chance `p`. -/
theorem sc_high_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hG : MonotoneOn G (S : Set ℝ))
    {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p' G D y ≤ capValue φ p' G D x →
      capValue φ p G D y ≤ capValue φ p G D x := by
  intro x hx y hy hxy h
  simp only [capValue, lv] at h ⊢
  have hA : φ (G y) ≤ φ (G x) := hφ (hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy)
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · have hB : φ (G x - D x) ≤ φ (G y - D y) := hφ hL
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hA), mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hB)]
  · have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    nlinarith [mul_nonneg (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 hA), mul_nonneg hp (sub_nonneg.2 hB)]

/-- **(a) The cap falls as the chance of a bad holder rises: every increasing chooser, lowest caps.** For
`0 < p ≤ p' ≤ 1`, the lowest optimal cap at `p'` is at most the one at `p`. Premise: gains of scale do not fall with
the cap. Concavity is not needed. -/
theorem lowCap_antitone_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    lowCap (capValue φ p' G D) S hS ≤ lowCap (capValue φ p G D) S hS :=
  lowCap_le_lowCap hS (sc_low_p hφ hG hp hpp hp')

/-- **(a) The cap falls as the chance of a bad holder rises: every increasing chooser, highest caps.** For
`0 ≤ p ≤ p' ≤ 1`, the highest optimal cap at `p'` is at most the one at `p`. Premise: gains of scale do not fall
with the cap. -/
theorem highCap_antitone_p {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    highCap (capValue φ p' G D) S hS ≤ highCap (capValue φ p G D) S hS :=
  highCap_le_highCap hS (sc_high_p hφ hG hp hpp hp')

/-- **(a) The veil's cap falls as the chance of a bad holder rises.** For the utilitarian (whose highest cap is
the veil's cap, section 3), both optimal caps at `p' ≥ p` are at most those at `p`, provided only that harm does
not fall as the cap rises. Gains of scale may do anything. -/
theorem utilCap_antitone_p {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) (hD : MonotoneOn D (S : Set ℝ))
    {p p' : ℝ} (hpp : p ≤ p') :
    lowCap (capValue id p' G D) S hS ≤ lowCap (capValue id p G D) S hS ∧
      highCap (capValue id p' G D) S hS ≤ highCap (capValue id p G D) S hS :=
  caps_le_of_incDiff hS fun x hx y hy hxy => by
    simp only [capValue_id]
    nlinarith [mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 (hD (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy))]

/-! ### (a) The size of the harm -/

/-- Larger harm, increasingly so at larger shares, makes raising the cap gain less, for every chooser, provided that
under the smaller harm the bad state already worsens as the cap rises (premise T). -/
theorem incDiff_harm {φ : ℝ → ℝ} (hφ : Chooser φ) {G D D' : ℝ → ℝ} {S : Finset ℝ} {p : ℝ} (hp0 : 0 ≤ p)
    (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hDD : ∀ x ∈ S, D x ≤ D' x)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x →
      capValue φ p G D' x - capValue φ p G D' y ≤ capValue φ p G D x - capValue φ p G D y := by
  intro x hx y hy hxy
  simp only [capValue, lv]
  have hu : G x - D x ≤ G y - D y := hL (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hex : D' y - D y ≤ D' x - D x := he (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hey : 0 ≤ D' y - D y := sub_nonneg.2 (hDD y hy)
  have k1 := incr_anti hφ.2 hu hey
  have k2 : φ (G x - D x - (D' x - D x)) ≤ φ (G x - D x - (D' y - D y)) := hφ.1 (by linarith)
  have kk : φ (G x - D' x) - φ (G y - D' y) ≤ φ (G x - D x) - φ (G y - D y) := by
    have e1 : G x - D' x = G x - D x - (D' x - D x) := by ring
    have e2 : G y - D' y = G y - D y - (D' y - D y) := by ring
    rw [e1, e2]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left kk hp0]

/-- **(a) The cap falls as harm grows: every chooser.** If the harm a bad holder does rises from `D` to `D' ≥ D`,
and rises more at larger shares, every chooser's lowest and highest optimal caps fall (weakly). Premise T: under
the smaller harm, welfare in the bad state falls as the cap rises. -/
theorem caps_harm {φ : ℝ → ℝ} (hφ : Chooser φ) {G D D' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp0 : 0 ≤ p) (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hDD : ∀ x ∈ S, D x ≤ D' x)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    lowCap (capValue φ p G D') S hS ≤ lowCap (capValue φ p G D) S hS ∧
      highCap (capValue φ p G D') S hS ≤ highCap (capValue φ p G D) S hS :=
  caps_le_of_incDiff hS (incDiff_harm hφ hp0 hL hDD he)

/-- **(a) The veil's cap falls as harm grows.** For the utilitarian, if the extra harm `D' - D` does not fall as the
cap rises, both optimal caps under `D'` are at most those under `D`. No premise T is needed. -/
theorem utilCap_harm {G D D' : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ} (hp0 : 0 ≤ p)
    (he : MonotoneOn (fun x => D' x - D x) (S : Set ℝ)) :
    lowCap (capValue id p G D') S hS ≤ lowCap (capValue id p G D) S hS ∧
      highCap (capValue id p G D') S hS ≤ highCap (capValue id p G D) S hS :=
  caps_le_of_incDiff hS fun x hx y hy hxy => by
    simp only [capValue_id]
    have := he (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
    simp only at this
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 this)]

/-! ### (a) Aversion to risk -/

/-- Single crossing in risk aversion: if an increasing `φ` weakly prefers a lower cap, so does every more
risk-averse `g ∘ φ`. Premise S (gains of scale do not fall; harm is never negative). -/
theorem sc_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    ∀ x ∈ S, ∀ y ∈ S, y ≤ x → capValue φ p G D x ≤ capValue φ p G D y →
      capValue (g ∘ φ) p G D x ≤ capValue (g ∘ φ) p G D y := by
  intro x hx y hy hxy h
  have hGxy : G y ≤ G x := hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  have hDy := hD y hy
  rcases le_total (G x - D x) (G y - D y) with hL | hL
  · exact lv_comp_le hφ hg hp0 hp1 (by linarith) hGxy hL (by linarith) h
  · simp only [capValue, lv, Function.comp] at h ⊢
    have hA : φ (G y) ≤ φ (G x) := hφ hGxy
    have hB : φ (G y - D y) ≤ φ (G x - D x) := hφ hL
    have hA0 : 0 ≤ (1 - p) * (φ (G x) - φ (G y)) := mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hA)
    have hB0 : 0 ≤ p * (φ (G x - D x) - φ (G y - D y)) := mul_nonneg hp0 (sub_nonneg.2 hB)
    have h1 : (1 - p) * (φ (G x) - φ (G y)) = 0 := le_antisymm (by linarith) hA0
    have h2 : p * (φ (G x - D x) - φ (G y - D y)) = 0 := le_antisymm (by linarith) hB0
    have h1' : (1 - p) * (g (φ (G x)) - g (φ (G y))) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rw [h, zero_mul]
      · rw [show φ (G x) = φ (G y) by linarith, sub_self, mul_zero]
    have h2' : p * (g (φ (G x - D x)) - g (φ (G y - D y))) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · rw [h, zero_mul]
      · rw [show φ (G x - D x) = φ (G y - D y) by linarith, sub_self, mul_zero]
    linarith

/-- **(a) More risk-averse choosers choose lower caps.** For every increasing `φ` and every chooser `g`, the lowest
optimal cap of the more risk-averse `g ∘ φ` is at most `φ`'s. Premise S. -/
theorem lowCap_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ}
    (hS : S.Nonempty) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ))
    (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (capValue (g ∘ φ) p G D) S hS ≤ lowCap (capValue φ p G D) S hS :=
  lowCap_le_lowCap hS (sc_averse hφ hg hp0 hp1 hG hD)

/-- **(a) Every chooser's cap is at most the utilitarian's.** Every chooser is at least as averse to risk as the
utilitarian, so its lowest optimal cap is at most the utilitarian's. Premise S. -/
theorem lowCap_le_util {g : ℝ → ℝ} (hg : Chooser g) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (capValue g p G D) S hS ≤ lowCap (capValue id p G D) S hS :=
  lowCap_averse monotone_id hg hS hp0 hp1 hG hD

/-- **(a) The maximin cap is at most every strictly increasing chooser's.** The lowest cap that maximizes the worse
outcome is at most the lowest optimal cap of every strictly increasing chooser, the utilitarian included. Premise S,
and `0 < p ≤ 1`. -/
theorem maximinCap_le {φ : ℝ → ℝ} (hφ : StrictMono φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hG : MonotoneOn G (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (maximinValue G D) S hS ≤ lowCap (capValue φ p G D) S hS := by
  refine lowCap_le_lowCap hS fun x hx y hy hxy h => ?_
  have hGxy : G y ≤ G x := hG (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hxy
  rcases le_or_gt (G x - D x) (G y - D y) with hL | hL
  · simp only [maximinValue]
    rw [min_eq_right (by linarith [hD x hx]), min_eq_right (by linarith [hD y hy])]
    exact hL
  · exfalso
    simp only [capValue, lv] at h
    have h1 := hφ hL
    have h2 := hφ.monotone hGxy
    nlinarith [mul_pos hp (sub_pos.2 h1), mul_nonneg (show 0 ≤ 1 - p by linarith) (sub_nonneg.2 h2)]

/-- **(a) Under the trade-off, the maximin cap is the most deconcentrated one.** If welfare in the bad state falls
as the cap rises (premise T) and harm is never negative, the maximin chooser's lowest optimal cap is the smallest
cap in the grid. -/
theorem maximinCap_eq_min {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hL : AntitoneOn (fun x => G x - D x) (S : Set ℝ)) (hD : ∀ x ∈ S, 0 ≤ D x) :
    lowCap (maximinValue G D) S hS = S.min' hS := by
  have hm := Finset.min'_mem S hS
  have hopt : S.min' hS ∈ optSet (maximinValue G D) S := by
    refine mem_optSet.2 ⟨hm, fun y hy => ?_⟩
    simp only [maximinValue]
    rw [min_eq_right (by linarith [hD y hy]), min_eq_right (by linarith [hD _ hm])]
    exact hL (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) (Finset.min'_le S y hy)
  exact le_antisymm (lowCap_le hopt) (Finset.min'_le S _ (mem_optSet.1 (lowCap_mem _ S hS)).1)

/-! ### (b) Checks -/

/-- The value of the cap `x` when checks stop a bad holder, before it does harm, with chance `k`. -/
def stopValue (φ : ℝ → ℝ) (p k : ℝ) (G D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - p) * φ (G x) + p * (k * φ (G x) + (1 - k) * φ (G x - D x))

/-- **Checks that stop are a lower chance of a bad holder.** Checks that stop a bad holder with chance `k` give
every chooser exactly the value of a world whose holder is bad with chance `p (1 - k)`. -/
theorem stopValue_eq (φ : ℝ → ℝ) (p k : ℝ) (G D : ℝ → ℝ) :
    stopValue φ p k G D = capValue φ (p * (1 - k)) G D := by
  funext x
  simp only [stopValue, capValue, lv]
  ring

/-- **(b) Checks and deconcentration are substitutes: checks that stop.** Stronger checks (`k ≤ k' < 1`) raise
every increasing chooser's lowest and highest optimal caps. Premise: gains of scale do not fall with the cap. -/
theorem stop_raises_cap {φ : ℝ → ℝ} (hφ : Monotone φ) {G D : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hG : MonotoneOn G (S : Set ℝ)) {p k k' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hk : 0 ≤ k) (hkk : k ≤ k')
    (hk' : k' < 1) :
    lowCap (stopValue φ p k G D) S hS ≤ lowCap (stopValue φ p k' G D) S hS ∧
      highCap (stopValue φ p k G D) S hS ≤ highCap (stopValue φ p k' G D) S hS := by
  rw [stopValue_eq, stopValue_eq]
  have h1 : 0 < p * (1 - k') := mul_pos hp (by linarith)
  have h2 : p * (1 - k') ≤ p * (1 - k) := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h3 : p * (1 - k) ≤ 1 := by nlinarith
  exact ⟨lowCap_antitone_p hφ hS hG h1 h2 h3, highCap_antitone_p hφ hS hG h1.le h2 h3⟩

/-- **(b) Checks and deconcentration are substitutes: checks that cut harm, every chooser.** If checks of strength
`k` leave a bad holder `(1 - k)` of the harm `H` it could do, stronger checks (`k ≤ k'`) raise every chooser's
lowest and highest optimal caps. Premises: `H` is nonnegative and grows with the share, and under the stronger checks
the bad state still worsens as the cap rises (premise T). -/
theorem harmCut_raises_cap {φ : ℝ → ℝ} (hφ : Chooser φ) {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p k k' : ℝ}
    (hp0 : 0 ≤ p) (hkk : k ≤ k') (hH : MonotoneOn H (S : Set ℝ)) (hH0 : ∀ x ∈ S, 0 ≤ H x)
    (hL : AntitoneOn (fun x => G x - (1 - k') * H x) (S : Set ℝ)) :
    lowCap (capValue φ p G fun x => (1 - k) * H x) S hS ≤ lowCap (capValue φ p G fun x => (1 - k') * H x) S hS ∧
      highCap (capValue φ p G fun x => (1 - k) * H x) S hS ≤
        highCap (capValue φ p G fun x => (1 - k') * H x) S hS := by
  refine caps_harm hφ hS hp0 hL (fun x hx => ?_) ?_
  · nlinarith [hH0 x hx]
  · intro a ha b hb hab
    have := hH ha hb hab
    simp only
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hkk)]

/-- **(b) Checks that cut harm raise the veil's cap.** For the utilitarian, stronger checks (`k ≤ k'`) raise both
optimal caps whenever the harm `H` grows with the share. No premise T. -/
theorem harmCut_raises_utilCap {G H : ℝ → ℝ} {S : Finset ℝ} (hS : S.Nonempty) {p k k' : ℝ} (hp0 : 0 ≤ p)
    (hkk : k ≤ k') (hH : MonotoneOn H (S : Set ℝ)) :
    lowCap (capValue id p G fun x => (1 - k) * H x) S hS ≤ lowCap (capValue id p G fun x => (1 - k') * H x) S hS ∧
      highCap (capValue id p G fun x => (1 - k) * H x) S hS ≤
        highCap (capValue id p G fun x => (1 - k') * H x) S hS := by
  refine utilCap_harm hS hp0 ?_
  intro a ha b hb hab
  have := hH ha hb hab
  simp only
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hkk)]

/-! ### (c) Scale without concentrated control -/

/-- **(c) Splitting control: every chooser.** Keeping the gains of scale `G` but splitting control costs every
position `κ ≥ 0` and cuts a bad holder's harm from `D` to `Ds` (`0 ≤ Ds ≤ D`). If it costs no more than the risk it
removes, `κ ≤ p (D - Ds)`, every chooser weakly prefers it to concentrated control. -/
theorem split_every_chooser {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ p * (D - Ds)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    lv φ p G (G - D) ≤ lv φ p (G - κ) (G - κ - Ds) := by
  have h1 : p * (D - Ds) ≤ D - Ds := by nlinarith
  refine (safer_iff hp0 hp1 (by linarith) (by linarith) (by linarith)).2 ?_ φ hφ
  nlinarith

/-- **(c) Splitting control: the utilitarian's exact threshold.** The utilitarian strictly prefers split control iff
it costs less than the expected harm it removes, `κ < p (D - Ds)`. -/
theorem split_util_iff {p G D Ds κ : ℝ} :
    lv id p G (G - D) < lv id p (G - κ) (G - κ - Ds) ↔ κ < p * (D - Ds) := by
  simp only [lv, id]
  constructor <;> intro h <;> nlinarith

/-- **(c) Splitting control: the maximin threshold.** The maximin chooser (who compares worse outcomes) weakly
prefers split control iff it costs no more than the whole harm it removes, `κ ≤ D - Ds`. -/
theorem split_maximin_iff {G D Ds κ : ℝ} (hDs : 0 ≤ Ds) (hD : 0 ≤ D) :
    min G (G - D) ≤ min (G - κ) (G - κ - Ds) ↔ κ ≤ D - Ds := by
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  constructor <;> intro h <;> linarith

/-- **(c) Splitting control: more risk-averse choosers accept a higher cost.** When splitting leaves the bad state no
worse than concentration (`κ + Ds ≤ D`), if an increasing `φ` weakly prefers it, so does every more risk-averse
`g ∘ φ`. So a chooser's threshold for `κ` rises with its aversion to risk, from `p (D - Ds)` (utilitarian) to
`D - Ds` (maximin). -/
theorem split_averse {φ g : ℝ → ℝ} (hφ : Monotone φ) (hg : Chooser g) {p G D Ds κ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hDs : 0 ≤ Ds) (hκ0 : 0 ≤ κ) (hκD : κ + Ds ≤ D)
    (h : lv φ p G (G - D) ≤ lv φ p (G - κ) (G - κ - Ds)) :
    lv (g ∘ φ) p G (G - D) ≤ lv (g ∘ φ) p (G - κ) (G - κ - Ds) :=
  lv_comp_le hφ hg hp0 hp1 (by linarith) (by linarith) (by linarith) (by linarith) h

/-- **(c) Splitting that costs more than the whole harm is rejected.** If `κ ≥ D - Ds` (and `κ ≥ 0`), concentrated
control is no worse in either state, so every increasing chooser weakly prefers it. -/
theorem split_dominated {φ : ℝ → ℝ} (hφ : Monotone φ) {p G D Ds κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ : D - Ds ≤ κ) : lv φ p (G - κ) (G - κ - Ds) ≤ lv φ p G (G - D) :=
  lv_mono hφ hp0 hp1 (by linarith) (by linarith)

/-! ### (d) Natural monopoly -/

/-- **(d) Natural monopoly: when every chooser prefers one producer.** One producer under checks and regulation
gives `B₁ - r` (output `B₁`, regulation cost `r`); if it turns bad it does harm `D₁` (after checks). Many producers
give `Bₘ`, and a bad one does harm `Dₘ` (`0 ≤ Dₘ ≤ D₁`). Every chooser weakly prefers the regulated monopoly iff the
net gain of scale covers the whole extra harm: `D₁ - Dₘ ≤ B₁ - r - Bₘ`. -/
theorem monopoly_unanimous_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ)
    (hDD : Dₘ ≤ D₁) :
    (∀ φ, Chooser φ → lv φ p Bₘ (Bₘ - Dₘ) ≤ lv φ p (B₁ - r) (B₁ - r - D₁)) ↔ D₁ - Dₘ ≤ B₁ - r - Bₘ := by
  constructor
  · intro h
    by_contra hc
    replace hc := not_le.1 hc
    have h1 := h _ (chooser_min (Bₘ - Dₘ))
    have h2 := lv_min_lt (g := Bₘ) (g' := B₁ - r) hp hp1 (by linarith) (show B₁ - r - D₁ < Bₘ - Dₘ by linarith)
    linarith
  · intro h φ hφ
    exact lv_mono hφ.1 hp.le hp1 (by linarith) (by linarith)

/-- **(d) Natural monopoly: the utilitarian's threshold.** The utilitarian weakly prefers the regulated monopoly iff
the net gain of scale covers the expected extra harm: `p (D₁ - Dₘ) ≤ B₁ - r - Bₘ`. -/
theorem monopoly_util_iff {p B₁ r Bₘ D₁ Dₘ : ℝ} :
    lv id p Bₘ (Bₘ - Dₘ) ≤ lv id p (B₁ - r) (B₁ - r - D₁) ↔ p * (D₁ - Dₘ) ≤ B₁ - r - Bₘ := by
  simp only [lv, id]
  constructor <;> intro h <;> nlinarith

/-- **(d) Natural monopoly: when every chooser prefers many producers.** If the net gain of scale is nonnegative but
no more than the expected extra harm, `0 ≤ B₁ - r - Bₘ ≤ p (D₁ - Dₘ)`, every chooser weakly prefers many producers.
-/
theorem many_every_chooser {p B₁ r Bₘ D₁ Dₘ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hDm : 0 ≤ Dₘ) (hDD : Dₘ ≤ D₁)
    (hgain : 0 ≤ B₁ - r - Bₘ) (h : B₁ - r - Bₘ ≤ p * (D₁ - Dₘ)) :
    ∀ φ, Chooser φ → lv φ p (B₁ - r) (B₁ - r - D₁) ≤ lv φ p Bₘ (Bₘ - Dₘ) := by
  have h1 : p * (D₁ - Dₘ) ≤ D₁ - Dₘ := by nlinarith
  refine (safer_iff hp0 hp1 (by linarith) (by linarith) (by linarith)).2 ?_
  nlinarith

/-! ## 3. The bridge: the contract under the veil ranks these laws as the choosers do -/

/-! The total weight of the states is the core's `Contract.mass` (this module first stated it); the chord is the
core's `Contract.chord`. -/

/-- The weight of a horizon's positions, times the states' weight, is never negative. -/
theorem weight_nonneg {W : World} (C : Contract W) (T : ℕ) : 0 ≤ mass C * ∑ b ∈ W.upto T, C.chance b :=
  mul_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) (Finset.sum_nonneg fun c _ => (C.chance_pos c).le)

open Classical in
/-- **Premise X (exposure).** Every position has the same chance `p` of being harmed by a bad holder of the
concentrated power: `exposed s b` says that in the state `s` the being `b` is exposed to a bad holder. This is G2's
equal chance, carried from the holders over to the positions they can harm. -/
structure Exposure {W : World} (C : Contract W) where
  exposed : C.State → W.Being → Prop
  p : ℝ
  uniform : ∀ b, ∑ s ∈ C.states.filter (exposed · b), C.prob s = p * ∑ s ∈ C.states, C.prob s
  inhabited : Nonempty C.State

namespace Exposure

variable {W : World} {C : Contract W} (E : Exposure C)

open Classical in
/-- The law `l` gives every being welfare `w` in the states where it is exposed to a bad holder, and `g` in the
others. -/
def Gives (l : C.Law) (g w : ℝ) : Prop := ∀ s b, C.welfare l s b = if E.exposed s b then w else g

include E in
/-- The states have positive total weight. -/
theorem mass_pos : 0 < mass C := by
  obtain ⟨s⟩ := E.inhabited
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

open Classical in
/-- The chance of exposure lies between 0 and 1. -/
theorem p_mem : 0 ≤ E.p ∧ E.p ≤ 1 := by
  obtain ⟨s⟩ := E.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  have hu : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = E.p * mass C := E.uniform b
  have h0 : 0 ≤ ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s :=
    Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h1 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s ≤ mass C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have hm := E.mass_pos
  constructor <;> nlinarith

open Classical in
/-- **The veil's value of such a law.** If `l` gives `g` to the unexposed and `w` to the exposed, its value to the
chooser `φ` over the horizon `T` (`Contract.value`) is a nonnegative weight times `lv φ p g w`. -/
theorem value_eq {l : C.Law} {g w : ℝ} (hl : E.Gives l g w) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ E.p g w := by
  have hb : ∀ b, ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = mass C * lv φ E.p g w := by
    intro b
    have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b)
      (fun s => C.prob s * φ (C.welfare l s b))
    have hsplit' := Finset.sum_filter_add_sum_filter_not C.states (fun s => E.exposed s b) C.prob
    have h1 : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s * φ (C.welfare l s b) =
        (∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s) * φ w := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hl s b, ite_eq_left (Finset.mem_filter.1 hs).2]
    have h2 : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s * φ (C.welfare l s b) =
        (∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s) * φ g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hl s b, ite_eq_right (Finset.mem_filter.1 hs).2]
    have hu : ∑ s ∈ C.states.filter (fun s => E.exposed s b), C.prob s = E.p * mass C := E.uniform b
    have hnot : ∑ s ∈ C.states.filter (fun s => ¬ E.exposed s b), C.prob s = (1 - E.p) * mass C := by
      have : mass C = ∑ s ∈ C.states, C.prob s := rfl
      linarith
    rw [← hsplit, h1, h2, hu, hnot]
    unfold lv
    ring
  unfold Contract.value
  rw [Finset.sum_comm]
  calc ∑ b ∈ W.upto T, ∑ s ∈ C.states, C.prob s * C.chance b * φ (C.welfare l s b)
      = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ b ∈ W.upto T, C.chance b * (mass C * lv φ E.p g w) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hb b]
    _ = mass C * (∑ b ∈ W.upto T, C.chance b) * lv φ E.p g w := by
        rw [← Finset.sum_mul]
        ring

include E in
/-- Over every long enough horizon the weight is positive. -/
theorem eventually_weight_pos : ∀ᶠ T in Filter.atTop, 0 < mass C * ∑ b ∈ W.upto T, C.chance b := by
  obtain ⟨s⟩ := E.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => mul_pos E.mass_pos ?_⟩
  exact Finset.sum_pos (fun c _ => C.chance_pos c) ⟨b, W.mem_upto.2 hT⟩


/-- **Behind the veil, every chooser weakly prefers one such law to another iff it weakly prefers its lottery.** -/
theorem prefers_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') :
    C.Prefers l l' ↔ ∀ φ, Chooser φ → lv φ E.p g' w' ≤ lv φ E.p g w := by
  constructor
  · intro h φ hφ
    obtain ⟨T, hT, hpos⟩ := ((h φ hφ).and E.eventually_weight_pos).exists
    rw [E.value_eq hl', E.value_eq hl] at hT
    exact le_of_mul_le_mul_left hT hpos
  · intro h φ hφ
    exact Filter.Eventually.of_forall fun T => by
      rw [E.value_eq hl', E.value_eq hl]
      exact mul_le_mul_of_nonneg_left (h φ hφ) (weight_nonneg C T)

/-- **A chooser strictly prefers one such law behind the veil iff it strictly prefers its lottery.** -/
theorem strict_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') (φ : ℝ → ℝ) :
    (∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) ↔ lv φ E.p g' w' < lv φ E.p g w := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h.exists
    rw [E.value_eq hl', E.value_eq hl] at hT
    exact lt_of_mul_lt_mul_left hT (weight_nonneg C T)
  · intro h
    filter_upwards [E.eventually_weight_pos] with T hT
    rw [E.value_eq hl', E.value_eq hl]
    exact mul_lt_mul_of_pos_left h hT

/-- **Superiority under the veil is superiority of the lotteries**: `l` is superior to `l'` iff every chooser weakly
prefers `l`'s lottery and some chooser strictly. -/
theorem superior_iff {l l' : C.Law} {g w g' w' : ℝ} (hl : E.Gives l g w) (hl' : E.Gives l' g' w') :
    C.Superior l l' ↔ (∀ φ, Chooser φ → lv φ E.p g' w' ≤ lv φ E.p g w) ∧
      ∃ φ, Chooser φ ∧ lv φ E.p g' w' < lv φ E.p g w := by
  unfold Contract.Superior
  rw [E.prefers_iff hl hl']
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨h1, φ, hφ, (E.strict_iff hl hl' φ).1 h2⟩
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨h1, φ, hφ, (E.strict_iff hl hl' φ).2 h2⟩

/-- **The veil rejects the riskier arrangement** `X` when a safer one `Y` is feasible (more welfare when the holder is
good, `gY ≤ gX`, but less when it is bad, `wX ≤ wY`, with `wY ≤ gY`) and the gain `X` adds in the good state, weighted
by its chance, is less than the harm it adds in the bad state, weighted by its chance: every chooser weakly prefers
`Y`, and the utilitarian strictly. -/
theorem not_justified_riskier {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX) (hY : E.Gives lY gY wY)
    (hYf : lY ∈ C.feasible) (hw : wX ≤ wY) (hg : gY ≤ gX) (hYY : wY ≤ gY)
    (h : (1 - E.p) * (gX - gY) < E.p * (wY - wX)) : ¬ C.Justified lX := by
  intro hJ
  apply hJ.2 lY hYf
  rw [E.superior_iff hY hX]
  refine ⟨(safer_iff E.p_mem.1 E.p_mem.2 hw hg hYY).2 h.le, id, chooser_id, ?_⟩
  simp only [lv, id]
  linarith

/-- **The veil rejects a dominated arrangement**: one no better in either state than a feasible alternative, and
worse for the utilitarian. -/
theorem not_justified_dominated {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX)
    (hY : E.Gives lY gY wY) (hXf : lX ∈ C.feasible) (hg : gY ≤ gX) (hw : wY ≤ wX)
    (h : lv id E.p gY wY < lv id E.p gX wX) : ¬ C.Justified lY := by
  intro hJ
  apply hJ.2 lX hXf
  rw [E.superior_iff hX hY]
  exact ⟨fun φ hφ => lv_mono hφ.1 E.p_mem.1 E.p_mem.2 hg hw, id, chooser_id, h⟩

/-- **The veil leaves the choice open** between a riskier arrangement `X` and a safer `Y` (`wX < wY ≤ gY`) when the
utilitarian strictly prefers `X` and the bad state has positive chance: if they are the only feasible laws, both are
justified. The utilitarian blocks `Y`, the cautious chooser `min · wY` blocks `X`. -/
theorem justified_both {lX lY : C.Law} {gX wX gY wY : ℝ} (hX : E.Gives lX gX wX) (hY : E.Gives lY gY wY)
    (hXf : lX ∈ C.feasible) (hYf : lY ∈ C.feasible) (only : ∀ l ∈ C.feasible, l = lX ∨ l = lY)
    (hp : 0 < E.p) (hYY : wY ≤ gY) (hw : wX < wY) (hu : lv id E.p gY wY < lv id E.p gX wX) :
    C.Justified lX ∧ C.Justified lY := by
  constructor
  · refine ⟨hXf, fun l hl hs => ?_⟩
    rcases only l hl with h | h
    · rw [h] at hs
      exact superior_irrefl _ hs
    · rw [h, E.superior_iff hY hX] at hs
      exact absurd (hs.1 id chooser_id) (not_le.2 hu)
  · refine ⟨hYf, fun l hl hs => ?_⟩
    rcases only l hl with h | h
    · rw [h, E.superior_iff hX hY] at hs
      exact absurd (hs.1 _ (chooser_min wY)) (not_le.2 (lv_min_lt hp E.p_mem.2 hYY hw))
    · rw [h] at hs
      exact superior_irrefl _ hs

/-- **(c) In the axioms: the veil rejects concentrated control** (`lC`: `G`, or `G - D` under a bad holder) when a
law keeping the gains of scale but splitting control (`lS`: `G - κ`, or `G - κ - Ds`) is feasible and costs less
than the risk it removes, `κ < p (D - Ds)` (`0 ≤ κ`, `0 ≤ Ds ≤ D`). -/
theorem split_rejects_concentrated {lC lS : C.Law} {G D Ds κ : ℝ} (hC : E.Gives lC G (G - D))
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds) (hDsD : Ds ≤ D)
    (hκ0 : 0 ≤ κ) (hκ : κ < E.p * (D - Ds)) : ¬ C.Justified lC := by
  have h1 : E.p * (D - Ds) ≤ D - Ds := by
    nlinarith [mul_nonneg (sub_nonneg.2 E.p_mem.2) (sub_nonneg.2 hDsD)]
  refine E.not_justified_riskier hC hS hSf (by linarith) (by linarith) (by linarith) ?_
  nlinarith

/-- **(d) In the axioms: natural monopoly.** One producer under checks and regulation (`lM`: `B₁ - r`, or
`B₁ - r - D₁` if it turns bad) against many producers (`lN`: `Bₘ`, or `Bₘ - Dₘ`), with `0 ≤ Dₘ ≤ D₁`, a nonnegative
net gain of scale `Δ = B₁ - r - Bₘ`, and the bad state of positive chance. (i) If `Δ < p (D₁ - Dₘ)`, the veil rejects
the monopoly. (ii) If `Δ > D₁ - Dₘ`, the veil rejects the many. (iii) In between, if these are the only feasible
laws, the veil rejects neither. Checks on the monopolist enter through `D₁`. -/
theorem natural_monopoly {lM lN : C.Law} {B₁ r Bₘ D₁ Dₘ : ℝ} (hM : E.Gives lM (B₁ - r) (B₁ - r - D₁))
    (hN : E.Gives lN Bₘ (Bₘ - Dₘ)) (hMf : lM ∈ C.feasible) (hNf : lN ∈ C.feasible) (hDm : 0 ≤ Dₘ)
    (hDD : Dₘ ≤ D₁) (hΔ : 0 ≤ B₁ - r - Bₘ) (hp : 0 < E.p) :
    (B₁ - r - Bₘ < E.p * (D₁ - Dₘ) → ¬ C.Justified lM) ∧
    (D₁ - Dₘ < B₁ - r - Bₘ → ¬ C.Justified lN) ∧
    ((∀ l ∈ C.feasible, l = lM ∨ l = lN) → E.p * (D₁ - Dₘ) < B₁ - r - Bₘ → B₁ - r - Bₘ < D₁ - Dₘ →
      C.Justified lM ∧ C.Justified lN) := by
  have hp1 := E.p_mem.2
  have h1 : E.p * (D₁ - Dₘ) ≤ D₁ - Dₘ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 hDD)]
  refine ⟨fun h => ?_, fun h => ?_, fun only hlo hhi => ?_⟩
  · refine E.not_justified_riskier hM hN hNf (by linarith) (by linarith) (by linarith) ?_
    nlinarith
  · refine E.not_justified_dominated hM hN hMf (by linarith) (by linarith) ?_
    simp only [lv, id]
    nlinarith
  · refine E.justified_both hM hN hMf hNf only hp (by linarith) (by linarith) ?_
    simp only [lv, id]
    nlinarith

end Exposure

/-- **Caps on a domain's power (vocabulary).** Laws `law x`, for the shares `x` in a finite grid, cap the power of
the domain `d` at `x`: no holder has more than `x` in any state, and some holder reaches it. Under `law x` every
position gets `gain x` when it is not exposed to a bad holder and `gain x - harm x` when it is. -/
structure CapLaws {W : World} {C : Contract W} (E : Exposure C) where
  d : Domain
  grid : Finset ℝ
  grid_nonempty : grid.Nonempty
  law : ℝ → C.Law
  gain : ℝ → ℝ
  harm : ℝ → ℝ
  feasible : ∀ x ∈ grid, law x ∈ C.feasible
  gives : ∀ x ∈ grid, E.Gives (law x) (gain x) (gain x - harm x)
  capped : ∀ x ∈ grid, ∀ s h, C.power (law x) s d h ≤ x
  binds : ∀ x ∈ grid, ∃ s h, C.power (law x) s d h = x

/-- **Premise S (scale and harm).** Gains of scale do not fall as the cap rises, and a bad holder's harm is never
negative. -/
structure ScaleAndHarm {W : World} {C : Contract W} {E : Exposure C} (K : CapLaws E) : Prop where
  gain_mono : MonotoneOn K.gain (K.grid : Set ℝ)
  harm_nonneg : ∀ x ∈ K.grid, 0 ≤ K.harm x

namespace CapLaws

variable {W : World} {C : Contract W} {E : Exposure C} (K : CapLaws E)

/-- **The veil's cap**: the highest cap the utilitarian finds optimal, the largest share at which the gain of scale
still covers the expected harm. -/
noncomputable def utilCap : ℝ := highCap (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty

/-- **Where the veil puts the cap (every chooser).** Under premise S, every cap that the contract under the veil
does not reject lies at or below the utilitarian cap. Every higher cap is rejected: the utilitarian cap is superior
to it, weakly for every chooser and strictly for the utilitarian. -/
theorem justified_le_utilCap (hP : ScaleAndHarm K) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) :
    x ≤ K.utilCap := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hmem : K.utilCap ∈ optSet (capValue id E.p K.gain K.harm) K.grid := highCap_mem _ _ _
  obtain ⟨hu, humax⟩ := mem_optSet.1 hmem
  have hxnot : capValue id E.p K.gain K.harm x < capValue id E.p K.gain K.harm K.utilCap := by
    by_contra hge
    replace hge := not_lt.1 hge
    have hx' : x ∈ optSet (capValue id E.p K.gain K.harm) K.grid :=
      mem_optSet.2 ⟨hx, fun y hy => (humax y hy).trans hge⟩
    exact absurd (le_highCap (hS := K.grid_nonempty) hx') (not_le.2 hlt)
  have hG : K.gain K.utilCap ≤ K.gain x := hP.gain_mono (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hx) hlt.le
  have hDu := hP.harm_nonneg _ hu
  have hL : K.gain x - K.harm x ≤ K.gain K.utilCap - K.harm K.utilCap := by
    by_contra hL
    replace hL := not_le.1 hL
    have hmono : capValue id E.p K.gain K.harm K.utilCap ≤ capValue id E.p K.gain K.harm x :=
      lv_mono monotone_id E.p_mem.1 E.p_mem.2 hG hL.le
    exact absurd hmono (not_le.2 hxnot)
  apply hJ.2 (K.law K.utilCap) (K.feasible _ hu)
  rw [E.superior_iff (K.gives _ hu) (K.gives x hx)]
  refine ⟨fun φ hφ => ?_, id, chooser_id, hxnot⟩
  exact lv_le_of_within hφ E.p_mem.1 E.p_mem.2 (by linarith) hG hL (by linarith) hxnot.le

/-- **The derived cap on power.** Under premise S, under a justified cap law no holder of the domain's power has more
than the veil's cap, in any state. -/
theorem justified_power_le (hP : ScaleAndHarm K) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x))
    (s : C.State) (h : W.Being ⊕ W.Entity) : C.power (K.law x) s K.d h ≤ K.utilCap :=
  (K.capped x hx s h).trans (K.justified_le_utilCap hP hx hJ)

/-- **(a) In the axioms: a riskier world, a lower cap.** Under premise S, if harm grows with the share, every
justified cap is at or below the utilitarian cap for every lower chance `p ≤ E.p` of a bad holder. -/
theorem justified_le_of_p_le (hP : ScaleAndHarm K) (hD : MonotoneOn K.harm (K.grid : Set ℝ)) {p : ℝ}
    (hp : p ≤ E.p) {x : ℝ} (hx : x ∈ K.grid) (hJ : C.Justified (K.law x)) :
    x ≤ highCap (capValue id p K.gain K.harm) K.grid K.grid_nonempty :=
  (K.justified_le_utilCap hP hx hJ).trans (utilCap_antitone_p K.grid_nonempty hD hp).2

/-- **The choosers' own caps are justified.** If `0 < p < 1` and the cap laws are the only feasible laws, then for
every strictly increasing chooser (the utilitarian among them) its lowest optimal cap is not rejected by the veil.
Premise S. -/
theorem lowCap_justified (hP : ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) :
    C.Justified (K.law (lowCap (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty)) := by
  have hmem := lowCap_mem (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty
  obtain ⟨hu, humax⟩ := mem_optSet.1 hmem
  set u := lowCap (capValue φ E.p K.gain K.harm) K.grid K.grid_nonempty with hu_def
  refine ⟨K.feasible u hu, fun l hl hsup => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rw [E.superior_iff (K.gives y hy) (K.gives u hu)] at hsup
  obtain ⟨hall, ψ, -, hstrict⟩ := hsup
  have hφyu := hall φ hφ
  have hyopt : y ∈ optSet (capValue φ E.p K.gain K.harm) K.grid :=
    mem_optSet.2 ⟨hy, fun z hz => (humax z hz).trans hφyu⟩
  have huy : u ≤ y := lowCap_le hyopt
  rcases eq_or_lt_of_le huy with h | h
  · rw [← h] at hstrict
    exact lt_irrefl _ hstrict
  · have hG : K.gain u ≤ K.gain y := hP.gain_mono (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hy) h.le
    have hDu := hP.harm_nonneg u hu
    rcases lt_or_ge (K.gain y - K.harm y) (K.gain u - K.harm u) with hL | hL
    · have h1 := hall _ (chooser_min (K.gain u - K.harm u))
      have h2 := lv_min_lt (g' := K.gain y) hp hp1.le (show K.gain u - K.harm u ≤ K.gain u by linarith) hL
      exact absurd h1 (not_le.2 h2)
    · have hA : φ (K.gain u) ≤ φ (K.gain y) := hφ.1 hG
      have hB : φ (K.gain u - K.harm u) ≤ φ (K.gain y - K.harm y) := hφ.1 hL
      have heq := humax y hy
      simp only [capValue, lv] at heq
      have hA0 : φ (K.gain y) ≤ φ (K.gain u) := by
        by_contra hc
        replace hc := not_le.1 hc
        nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hc), mul_nonneg hp.le (sub_nonneg.2 hB)]
      have hB0 : φ (K.gain y - K.harm y) ≤ φ (K.gain u - K.harm u) := by
        by_contra hc
        replace hc := not_le.1 hc
        nlinarith [mul_pos hp (sub_pos.2 hc), mul_nonneg (sub_pos.2 hp1).le (sub_nonneg.2 hA)]
      have eL : K.gain y - K.harm y = K.gain u - K.harm u := hs.injective (le_antisymm hB0 hB)
      have eG : K.gain y = K.gain u := hs.injective (le_antisymm hA0 hA)
      rw [eL, eG] at hstrict
      exact lt_irrefl _ hstrict

/-- **The veil's cap is the greatest justified cap.** Under premise S, with `0 < p < 1`, the cap laws the only
feasible laws, and a unique utilitarian optimum, the utilitarian cap is the greatest cap the contract under the veil
does not reject. -/
theorem isGreatest_justified (hP : ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : lowCap (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty = K.utilCap) :
    IsGreatest {x | x ∈ K.grid ∧ C.Justified (K.law x)} K.utilCap := by
  refine ⟨⟨(mem_optSet.1 (highCap_mem (capValue id E.p K.gain K.harm) K.grid K.grid_nonempty)).1, ?_⟩,
    fun x hx => K.justified_le_utilCap hP hx.1 hx.2⟩
  have h := K.lowCap_justified hP hp hp1 only chooser_id strictMono_id
  rw [huniq] at h
  exact h

/-- **The maximin cap is justified.** If welfare in the bad state falls strictly as the cap rises (strict premise
T), harm is never negative, the bad state has positive chance, and the cap laws are the only feasible laws, then the
most deconcentrated cap (the maximin cap, `maximinCap_eq_min`) is not rejected by the veil. -/
theorem maximinCap_justified (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x)
    (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)) (hp : 0 < E.p)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) := by
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  set m := K.grid.min' K.grid_nonempty with hm_def
  refine ⟨K.feasible _ hm, fun l hl hsup => ?_⟩
  obtain ⟨y, hy, rfl⟩ := only l hl
  rw [E.superior_iff (K.gives y hy) (K.gives _ hm)] at hsup
  obtain ⟨hall, ψ, -, hstrict⟩ := hsup
  rcases eq_or_lt_of_le (Finset.min'_le K.grid y hy) with h | h
  · rw [← h] at hstrict
    exact lt_irrefl _ hstrict
  · have hLy : K.gain y - K.harm y < K.gain m - K.harm m := hL (Finset.mem_coe.2 hm) (Finset.mem_coe.2 hy) h
    have h1 := hall _ (chooser_min (K.gain m - K.harm m))
    have h2 := lv_min_lt (g' := K.gain y) hp E.p_mem.2 (show K.gain m - K.harm m ≤ K.gain m by
      linarith [hD m hm]) hLy
    exact absurd h1 (not_le.2 h2)

end CapLaws

/-! ## 4. Models: the premises are consistent, and the needed ones are needed -/

/-- **Premise T is needed for `caps_harm`.** With gains `2x`, harm `x` rising to `x + 1` (the extra harm constant,
so it does not fall with the share), the bad state is better at the larger cap (`x` rises), and the cautious chooser
`min · 0` then *raises* its lowest optimal cap from 0 to 1 when the harm grows. Every other hypothesis of
`caps_harm` holds. -/
theorem harm_premise_needed :
    ¬ (lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x + 1)) ({0, 1} : Finset ℝ)
          ⟨0, by simp⟩ ≤
        lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x)) ({0, 1} : Finset ℝ)
          ⟨0, by simp⟩) := by
  have h1 : lowCap (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x) (fun x => x)) ({0, 1} : Finset ℝ)
      ⟨0, by simp⟩ ≤ 0 := by
    refine lowCap_le (mem_optSet.2 ⟨by simp, fun y hy => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num [capValue, lv, min_def]
  obtain ⟨hmem, hmax⟩ := mem_optSet.1 (lowCap_mem (capValue (fun x => min x 0) (1 / 2) (fun x => 2 * x)
    (fun x => x + 1)) ({0, 1} : Finset ℝ) ⟨0, by simp⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · have h2 := hmax 1 (by simp)
    rw [h] at h2
    norm_num [capValue, lv, min_def] at h2
  · rw [h]
    linarith

/-! ## Moved here from `Lex.Elections`: two laws with different exposures -/

/-- **First-order dominance for two outcomes** (every increasing chooser). A decision that is right with a higher
chance (error `p ≤ p'`) and gives no less in either outcome (`g' ≤ g`, `w' ≤ w`, with `w ≤ g`) is weakly preferred:
`lv φ p' g' w' ≤ lv φ p g w`. -/
theorem lv_dominance {φ : ℝ → ℝ} (hφ : Monotone φ) {p p' g w g' w' : ℝ} (hp0 : 0 ≤ p) (hpp : p ≤ p')
    (hp1 : p' ≤ 1) (hwg : w ≤ g) (hg : g' ≤ g) (hw : w' ≤ w) :
    lv φ p' g' w' ≤ lv φ p g w := by
  unfold lv
  have h1 : φ w ≤ φ g := hφ hwg
  have h2 := mul_le_mul_of_nonneg_left (hφ hg) (sub_nonneg.2 hp1)
  have h3 := mul_le_mul_of_nonneg_left (hφ hw) (hp0.trans hpp)
  have h4 := mul_le_mul_of_nonneg_right hpp (sub_nonneg.2 h1)
  nlinarith

section CommonValue

variable {W : World} {C : Contract W}

/-- **Two decisions on a question of common interest, compared behind the veil** (every chooser). Under `l` every
being gets `g` when the decision is right and `w` when it is wrong, wrong with chance `E.p` (premise X of
`Lex.Concentration`, `Exposure`, with every being exposed in the same states: a common value); under `l'` likewise with
`g'`, `w'` and `E'.p`. If every chooser prefers `l`'s lottery, every chooser prefers `l` behind the veil. -/
theorem prefers_of_lv {l l' : C.Law} (E E' : Exposure C) {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w')
    (h : ∀ φ, Chooser φ → lv φ E'.p g' w' ≤ lv φ E.p g w) : C.Prefers l l' :=
  fun φ hφ => Filter.Eventually.of_forall fun T => by
    rw [E.value_eq hl, E'.value_eq hl']
    exact mul_le_mul_of_nonneg_left (h φ hφ) (weight_nonneg C T)

/-- **The decision more often right is superior** (every chooser weakly, the utilitarian strictly): with error chances
`E.p < E'.p`, outcomes no worse (`g' ≤ g`, `w' ≤ w`) and a right decision worth more than a wrong one (`w < g`). -/
theorem superior_of_error_lt {l l' : C.Law} (E E' : Exposure C) {g w g' w' : ℝ} (hl : E.Gives l g w)
    (hl' : E'.Gives l' g' w') (hpp : E.p < E'.p) (hwg : w < g) (hg : g' ≤ g) (hw : w' ≤ w) :
    C.Superior l l' := by
  refine ⟨prefers_of_lv E E' hl hl' fun φ hφ =>
    lv_dominance hφ.1 E.p_mem.1 hpp.le E'.p_mem.2 hwg.le hg hw, id, chooser_id, ?_⟩
  filter_upwards [E.eventually_weight_pos] with T hT
  rw [E.value_eq hl, E'.value_eq hl']
  refine mul_lt_mul_of_pos_left ?_ hT
  have h1 := mul_le_mul_of_nonneg_left hg (sub_nonneg.2 E'.p_mem.2)
  have h2 := mul_le_mul_of_nonneg_left hw E'.p_mem.1
  have h3 := mul_lt_mul_of_pos_right hpp (sub_pos.2 hwg)
  simp only [lv, id]
  nlinarith

end CommonValue

namespace Models

/-- The model world: two individuals of the present generation on Earth, both actors, and one company. -/
abbrev world : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := rfl
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- The chances of the model's states `(i, e)`: actor `i` is bad, and `e = 1` when the bad actor holds the
concentrated power (chance `p`). -/
noncomputable def prob (p : ℝ) (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then p / 2 else (1 - p) / 2

/-- The model's states all have positive chance. -/
theorem prob_pos {p : ℝ} (hp : 0 < p ∧ p < 1) (s : Fin 2 × Fin 2) : 0 < prob p s := by
  unfold prob
  split_ifs <;> linarith [hp.1, hp.2]

/-- Welfare in the model: `w l` where the bad actor holds the power, `g l` elsewhere. -/
def wel {L : Type} (g w : L → ℝ) (l : L) (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then w l else g l

/-- The model's contract, for any set `F` of feasible laws, welfare `g` (unexposed) and `w` (exposed), share `pw`
of the company's power, and chance `p ∈ (0, 1)` that a bad actor holds the power. Every axiom of `Lex.Axioms` holds.
-/
noncomputable abbrev contract {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) : Contract world where
  Law := L
  feasible := F
  State := Fin 2 × Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob := prob p
  prob_pos := prob_pos hp
  bad s b := b = s.1
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.1, rfl⟩
  some_good s := ⟨s.1 + 1, trivial, (by decide : ∀ i : Fin 2, ¬ (i + 1 = i)) s.1⟩
  bad_possible b _ := ⟨⟨(b, 0), rfl⟩, ⟨(b + 1, 0), by fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := absurd h (show ¬ (Kind.human = Kind.animal) by decide)
  welfare l s _ := wel g w l s
  suffering l s _ := max (-wel g w l s) 0
  share l s _ := max (wel g w l s) 0
  good _ x _ := x
  env l s _ _ := ∑ _b : Fin 2, max (wel g w l s) 0
  use l s _ _ := ∑ _b : Fin 2, max (wel g w l s) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s _ := (max_zero_sub_max_neg_zero_eq_self (wel g w l s)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := mul_le_mul_of_nonneg_left h (by norm_num)
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ G _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s _ _ := wel g w l s
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    rw [Finset.sum_filter]
    simp only [↓reduceIte]
    have : 0 < ∑ s : Fin 2 × Fin 2, prob p s := Finset.sum_pos (fun s _ => prob_pos hp s) Finset.univ_nonempty
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ h _ := h
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power l _ _ h := if h = Sum.inr () then pw l else 0
  power_nonneg l _ _ h := by
    split_ifs
    exacts [(hpw l).1, le_rfl]
  power_total l _ _ H := by
    rw [Finset.sum_ite_eq']
    split_ifs
    exacts [(hpw l).2, zero_le_one]
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- In the model every being is exposed exactly when the bad actor holds the power, which has chance `p`
(premise X holds). -/
noncomputable abbrev exposure {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) : Exposure (contract F g w pw hpw p hp) where
  exposed s _ := s.2 = 1
  p := p
  uniform _ := by
    rw [Finset.sum_filter]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
    ring
  inhabited := ⟨(0, 0)⟩

/-- In the model every law `l` gives `g l` to the unexposed and `w l` to the exposed. -/
theorem gives {L : Type} (F : Set L) (g w pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) (p : ℝ)
    (hp : 0 < p ∧ p < 1) (l : L) : (exposure F g w pw hpw p hp).Gives l (g l) (w l) := by
  intro s b
  by_cases h : s.2 = 1 <;> simp [h, wel]

/-- The company's share of power, clamped to `[0, 1]`. -/
noncomputable def pw (x : ℝ) : ℝ := min (max x 0) 1

/-- The clamped share lies in `[0, 1]`. -/
theorem pw_mem (x : ℝ) : 0 ≤ pw x ∧ pw x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- On `[0, 1]` the clamped share is the share. -/
theorem pw_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : pw x = x := by
  unfold pw
  rw [max_eq_left h0, min_eq_left h1]

/-- Cap laws in the model: the law `x` is the cap `x`, held by the company. -/
noncomputable def capLaws (grid : Finset ℝ) (hne : grid.Nonempty) (h01 : ∀ x ∈ grid, 0 ≤ x ∧ x ≤ 1)
    (gain harm : ℝ → ℝ) : CapLaws (exposure (grid : Set ℝ) gain (fun x => gain x - harm x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩) where
  d := .economic
  grid := grid
  grid_nonempty := hne
  law x := x
  gain := gain
  harm := harm
  feasible _ hx := hx
  gives x _ := gives _ _ _ _ _ _ _ x
  capped x hx _ h := by
    show (if h = Sum.inr () then pw x else 0) ≤ x
    split_ifs
    · rw [pw_eq (h01 x hx).1 (h01 x hx).2]
    · exact (h01 x hx).1
  binds x hx := ⟨(0, 0), Sum.inr (), by
    show (if (Sum.inr () : Fin 2 ⊕ Unit) = Sum.inr () then pw x else 0) = x
    rw [ite_eq_left rfl, pw_eq (h01 x hx).1 (h01 x hx).2]⟩

/-! ### The consistency model: the veil rejects full concentration and puts the cap at one half -/

/-- The caps on offer: a quarter, a half, all. -/
noncomputable def gridA : Finset ℝ := {1 / 4, 1 / 2, 1}

/-- The consistency model's grid is nonempty. -/
theorem gridA_ne : gridA.Nonempty := ⟨1, by simp [gridA]⟩

/-- The consistency model's caps are shares. -/
theorem gridA_01 : ∀ x ∈ gridA, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- Gains of scale: the share itself. -/
noncomputable def gainA (x : ℝ) : ℝ := x

/-- A bad holder's harm: twice the square of its share. -/
noncomputable def harmA (x : ℝ) : ℝ := 2 * x ^ 2

/-- The consistency model's cap laws (chance of a bad holder one half). -/
noncomputable abbrev KA := capLaws gridA gridA_ne gridA_01 gainA harmA

/-- Premise S holds in the consistency model. -/
theorem scaleA : ScaleAndHarm KA :=
  ⟨fun _ _ _ _ h => h, fun x _ => by simp only [KA, capLaws, harmA]; positivity⟩

/-- In the consistency model the utilitarian's only optimal cap is one half. -/
theorem optA {z : ℝ} : z ∈ optSet (capValue id (1 / 2) gainA harmA) gridA ↔ z = 1 / 2 := by
  rw [mem_optSet]
  simp only [gridA, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, capValue_id, gainA,
    harmA]
  constructor
  · rintro ⟨rfl | rfl | rfl, -, h2, -⟩
    · norm_num at h2
    · norm_num
    · norm_num at h2
  · rintro rfl
    norm_num

/-- **Consistency (the axioms of `Lex.Axioms`, premises X and S).** In the model, premise S holds, the veil's cap
is one half, the veil rejects full concentration (cap 1), and it rejects neither the cap one half (the utilitarian's)
nor the cap one quarter (the maximin cap): the cap is derived, interior, and binding. -/
theorem consistent :
    ScaleAndHarm KA ∧ KA.utilCap = 1 / 2 ∧ ¬ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem
      (1 / 2) ⟨by norm_num, by norm_num⟩).Justified (1 : ℝ) ∧
    (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 / 2 : ℝ) ∧
    (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 / 4 : ℝ) := by
  have hcap : KA.utilCap = 1 / 2 := optA.1 (highCap_mem _ _ gridA_ne)
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have only : ∀ l ∈ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).feasible, ∃ x ∈ KA.grid, l = KA.law x := fun l hl => ⟨l, hl, rfl⟩
  refine ⟨scaleA, hcap, fun hJ => ?_, ?_, ?_⟩
  · have h1 := KA.justified_le_utilCap scaleA (x := 1) (by simp [KA, capLaws, gridA]) hJ
    rw [hcap] at h1
    norm_num at h1
  · have h := KA.lowCap_justified scaleA hp hp1 only chooser_id strictMono_id
    have e : KA.law (lowCap (capValue id (exposure (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem
        (1 / 2) ⟨by norm_num, by norm_num⟩).p KA.gain KA.harm) KA.grid KA.grid_nonempty) = (1 / 2 : ℝ) :=
      optA.1 (lowCap_mem _ _ gridA_ne)
    rw [e] at h
    exact h
  · have hanti : StrictAntiOn (fun x => KA.gain x - KA.harm x) (KA.grid : Set ℝ) := by
      intro a ha b hb hab
      simp only [KA, capLaws, gridA, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      simp only [KA, capLaws, gainA, harmA]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (norm_num at hab; done) | norm_num
    have h := KA.maximinCap_justified (fun x _ => by simp only [KA, capLaws, harmA]; positivity) hanti hp only
    have e : KA.law (KA.grid.min' KA.grid_nonempty) = (1 / 4 : ℝ) := by
      show gridA.min' gridA_ne = 1 / 4
      refine le_antisymm (Finset.min'_le _ _ (by simp [gridA])) (Finset.le_min' _ _ _ fun y hy => ?_)
      simp only [gridA, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> norm_num
    rw [e] at h
    exact h

/-- **In the consistency model the veil's cap is one half**: it is the greatest cap the veil does not reject. -/
theorem consistent_cap : IsGreatest {x | x ∈ KA.grid ∧ (contract (gridA : Set ℝ) gainA (fun x => gainA x - harmA x)
    pw pw_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified (KA.law x)} (1 / 2) := by
  have hcap : KA.utilCap = 1 / 2 := optA.1 (highCap_mem _ _ gridA_ne)
  have hlow : lowCap (capValue id (exposure (gridA : Set ℝ) gainA (fun x => gainA x - harmA x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).p KA.gain KA.harm) KA.grid KA.grid_nonempty = KA.utilCap := by
    rw [hcap]
    exact optA.1 (lowCap_mem _ _ gridA_ne)
  have h := KA.isGreatest_justified scaleA (by norm_num) (by norm_num) (fun l hl => ⟨l, hl, rfl⟩) hlow
  rw [hcap] at h
  exact h

/-! ### Premise S's monotone gains are needed -/

/-- Two caps, one half and all. -/
noncomputable def gridB : Finset ℝ := {1 / 2, 1}

/-- The necessity model's grid is nonempty. -/
theorem gridB_ne : gridB.Nonempty := ⟨1, by simp [gridB]⟩

/-- The necessity model's caps are shares. -/
theorem gridB_01 : ∀ x ∈ gridB, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  simp only [gridB, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- Gains that fall with concentration: 10 at cap one half, 0 at cap 1. -/
noncomputable def gainB (x : ℝ) : ℝ := if x = 1 then 0 else 10

/-- Harm: 11 at cap one half, 0 at cap 1 (concentration here protects). -/
noncomputable def harmB (x : ℝ) : ℝ := if x = 1 then 0 else 11

/-- The necessity model's cap laws. -/
noncomputable abbrev KB := capLaws gridB gridB_ne gridB_01 gainB harmB

/-- In the necessity model the utilitarian's only optimal cap is one half. -/
theorem optB {z : ℝ} : z ∈ optSet (capValue id (1 / 2) gainB harmB) gridB ↔ z = 1 / 2 := by
  rw [mem_optSet]
  simp only [gridB, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, capValue_id, gainB,
    harmB]
  constructor
  · rintro ⟨rfl | rfl, h1, -⟩
    · norm_num
    · norm_num at h1
  · rintro rfl
    norm_num

/-- **Premise S's monotone gains are needed for `justified_le_utilCap`.** In a world of `Lex.Axioms` with premise X
and nonnegative harm, but gains of scale that fall with concentration, the cap 1 is justified although the
utilitarian cap is one half: the cautious chooser blocks the move to one half. -/
theorem gain_mono_needed :
    (∀ x ∈ KB.grid, 0 ≤ KB.harm x) ∧ ¬ MonotoneOn KB.gain (KB.grid : Set ℝ) ∧
    (contract (gridB : Set ℝ) gainB (fun x => gainB x - harmB x) pw pw_mem (1 / 2)
      ⟨by norm_num, by norm_num⟩).Justified (1 : ℝ) ∧ KB.utilCap < 1 := by
  have g1 : gainB 1 = 0 := by simp [gainB]
  have g2 : gainB (1 / 2) = 10 := by norm_num [gainB]
  have k1 : harmB 1 = 0 := by simp [harmB]
  have k2 : harmB (1 / 2) = 11 := by norm_num [harmB]
  refine ⟨fun x hx => ?_, fun hm => ?_, ⟨by simp [gridB], fun l hl hs => ?_⟩, ?_⟩
  · simp only [KB, capLaws, gridB, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · rw [k2]; norm_num
    · rw [k1]
  · have := hm (show (1 / 2 : ℝ) ∈ (KB.grid : Set ℝ) by simp [KB, capLaws, gridB])
      (show (1 : ℝ) ∈ (KB.grid : Set ℝ) by simp [KB, capLaws, gridB]) (by norm_num)
    simp only [KB, capLaws] at this
    rw [g1, g2] at this
    norm_num at this
  · have hl' : l = 1 / 2 ∨ l = 1 := by simpa [gridB] using hl
    rcases hl' with rfl | rfl
    · rw [Exposure.superior_iff _ (gives _ _ _ _ _ _ _ (1 / 2 : ℝ)) (gives _ _ _ _ _ _ _ (1 : ℝ))] at hs
      have h1 := hs.1 _ (chooser_min (gainB 1 - harmB 1))
      have h2 := lv_min_lt (g' := gainB (1 / 2)) (w' := gainB (1 / 2) - harmB (1 / 2)) (p := 1 / 2)
        (by norm_num) (by norm_num) (show gainB 1 - harmB 1 ≤ gainB 1 by rw [k1]; norm_num)
        (by rw [g1, g2, k1, k2]; norm_num)
      exact absurd h1 (not_le.2 h2)
    · exact superior_irrefl _ hs
  · have hcap : KB.utilCap = 1 / 2 := optB.1 (highCap_mem _ _ gridB_ne)
    rw [hcap]
    norm_num

/-! ### Natural monopoly: the middle band is left open -/

/-- Good-state welfare: one producer under regulation `10 - 1`; many producers `3`. -/
noncomputable def gM : Bool → ℝ
  | true => 10 - 1
  | false => 3

/-- Bad-state welfare: a bad regulated monopolist does harm 10; a bad small producer none. -/
noncomputable def wM : Bool → ℝ
  | true => 10 - 1 - 10
  | false => 3 - 0

/-- The power share: all with one producer, half with many. -/
noncomputable def pwM : Bool → ℝ
  | true => 1
  | false => 1 / 2

/-- The monopoly model's shares lie in `[0, 1]`. -/
theorem pwM_mem (b : Bool) : 0 ≤ pwM b ∧ pwM b ≤ 1 := by
  cases b <;> norm_num [pwM]

/-- **(d) In a world of `Lex.Axioms`: the veil leaves the middle band open.** With chance one half of a bad holder,
a net gain of scale 6 between the thresholds `p (D₁ - Dₘ) = 5` and `D₁ - Dₘ = 10`, the regulated monopoly (`true`)
and the many producers (`false`) are both justified. -/
theorem monopoly_open :
    (contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified true ∧
    (contract Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).Justified false := by
  have hp : (exposure Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).p = 1 / 2 := rfl
  refine ((exposure Set.univ gM wM pwM pwM_mem (1 / 2) ⟨by norm_num, by norm_num⟩).natural_monopoly
    (B₁ := 10) (r := 1) (Bₘ := 3) (D₁ := 10) (Dₘ := 0) (gives _ _ _ _ _ _ _ true) (gives _ _ _ _ _ _ _ false)
    (Set.mem_univ _) (Set.mem_univ _) le_rfl (by norm_num) (by norm_num) (by rw [hp]; norm_num)).2.2
    (fun l _ => by cases l <;> simp) (by rw [hp]; norm_num) (by norm_num)

end Models

end Lex.Concentration

/-! ## Moved here: exposures that strike alike (from `Lex.AIGovernance`) -/

namespace Lex.Concentration

open Finset
variable {W : World} {C : Contract W}

open Classical in
/-- **Exposures that strike in the same states have the same chance.** -/
theorem exposure_p_eq (E₁ E₂ : Exposure C) (h : ∀ s b, E₂.exposed s b ↔ E₁.exposed s b) :
    E₂.p = E₁.p := by
  obtain ⟨s⟩ := E₁.inhabited
  obtain ⟨b, -⟩ := C.some_bad s
  have h1 := E₁.uniform b
  have h2 := E₂.uniform b
  have e : C.states.filter (E₂.exposed · b) = C.states.filter (E₁.exposed · b) :=
    Finset.filter_congr fun s _ => h s b
  rw [e, h1] at h2
  have hm : 0 < ∑ s ∈ C.states, C.prob s := E₁.mass_pos
  exact (mul_right_cancel₀ hm.ne' h2).symm

end Lex.Concentration
