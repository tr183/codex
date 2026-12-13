/-
Lex.CostBenefit: the cost–benefit method, derived from the veil. Its
model builders are `Worlds.Gen3` (`econS`, `allocC`), its shared tools `Contract.not_superior_of_regressive`,
`Contract.value_sub_eq`, `Contract.distWeight` and the quasi-option value `Lex.qov_nonneg`, all with deprecated
aliases here. Imports `Lex.ThreeActors` (which
brings `Lex.Courts`, `Lex.Tax`, `Lex.MarketFailures`, `Lex.Criminal`) and `Lex.Speech` (with
`Lex.Freedom`). Articles 006.05, 006.06, 006.07,
006.24 (part (a)), 006.26, 006.27.

PREMISES. The veil (`Contract.Justified`); G1–G3 (every model here has three actors, one bad in each state:
`Worlds.Gen3.econS_badMinority`); I (self-interest: a regulated actor, a firm facing a price, a user of a commons, a being
disposing of waste each takes the action that pays it most). "Every chooser" means every increasing concave φ (Rawls
and Harsanyi at once); where a result holds for fewer choosers it says so. The premises introduced are hypotheses:
`Courts.Separated` (who gains stays below a level, who pays above it), the core's `Contract.Transfers`, `Regressive`,
the slopes of Weitzman's economy, `Deters` (liability deters or not), learning (the value of preserving uncertain),
the decision changing with the findings, `(n - 1) h ≠ 0` for the commons.

WHAT IS DERIVED
(a) The method (006.05(a)). The veil's value is a prioritarian sum (Adler). The unweighted test (the utilitarian's net
  benefit) decides for every chooser on a separated change (`cba_iff_of_separated`, `cba_superior_of_separated`) and,
  given transfers, on a compensated one (`cba_compensated`). Otherwise it does not: a regressive measure is never
  superior to the status quo, however large its net benefit (`not_superior_of_regressive`), and the choosers split
  (`Models.kaldorHicks_split`). For each chooser, the test weighted by its distributional weights (`distWeight`,
  falling as welfare rises: `distWeight_antitone`; all 1 for the utilitarian: `distWeight_id`) brackets its verdict:
  weights at the new levels give a sufficient test, at the old levels a necessary one (`weighted_bracket`,
  `prefers_of_weighted`, `not_superior_of_weighted`).
(b) Risks to life (006.05(b)). The veil values a change by the being's chance and prospects alone (`delta_single_eq`,
  `value_change_eq`): kind- and substrate-blind for beings of equal standing (`delta_kind_blind`). Relative to the
  welfare at stake, no chooser values a better-off life more than the utilitarian (`life_value_ratio`); the cautious
  chooser values every life the same (`life_value_min`). The utilitarian's willingness to pay for a cut in the risk of
  death: `wtp_util`.
(c) Discounting (006.05(c)). No discount by date: generation does not enter (`delta_single_eq`). The Ramsey growth
  term is concavity: a later, better-off being's gain is worth per unit at most the present payer's loss per unit, for
  every chooser (`growth_discount`); for a poorer later being at least (`poorer_future_premium`). Where later beings are
  no better off the change is separated and the undiscounted test decides for every chooser (`Models.discounting_rejected`:
  a pure discount rejects a measure the veil requires). Transfers to better-off later beings lie in a band
  (`richer_future`).
(d) Irreversibility (006.05(d)). The quasi-option value is not negative (`qov_nonneg`; Arrow and Fisher, Henry), is
  zero without learning (`qov_zero_of_const`); keeping the option dominates every commitment state by state, for every
  chooser (`flexible_ge`), so a static test errs only toward the irreversible act (`henry_bias`); the option can reverse
  the static verdict (`Models.qov_reverses`, utilitarian), though not for the cautious chooser (`Models.qov_cautious`).
(e) Regulation against liability (006.06; Shavell 1984). Liability under-deters by misjudged risk, escape from suit and
  judgment-proofness, never over-deters (`liabPerHarm_le`, `deterrence_gap`); full liability deters exactly the
  efficient care (`deters_iff_of_full`); regulation is cheaper exactly when liability fails to deter and
  `c + r < (p₀ - p₁) h + p₀ k`, or deters and `r < p₁ k` (`shavell`, `reg_lt_iff_of_not_deters`,
  `liab_le_iff_of_deters`); the veil rejects the costlier regime given transfers (`costlier_not_justified`).
(f) Prices against quantities (006.07; Weitzman). State by state, the price beats the quota by exactly
  `θ² (γ - β) / (2 γ²)` (`price_sub_quota`; in expectation `weitzman_mean`): prices where marginal cost is steeper,
  quotas where marginal benefit is (thresholds, the floor) (`prices_ge`, `quota_ge`); the veil rejects the dominated
  instrument for every chooser, given transfers (`quota_not_justified`, `price_not_justified`). Both are hybrids
  (`qHybrid_zero`, `qHybrid_quota`), and a hybrid can beat both in every state with a shock (`Models.hybrid_model`).
(g) Commons of many users (006.24(a)). Each user uses `a - t` under the charge `t` (`user_best_response`); with equal
  rebates every user's loss from any charge but `(n - 1) h` is `(t - (n - 1) h)²/2` (`commons_gain`); open access and
  every other charge are rejected, for every chooser, without transfers (`charge_not_justified`).
(h) Environmental impact assessment (006.26). Its value is never negative, for every chooser (`voi_nonneg`,
  `voi_chooser_nonneg`; Blackwell via `Speech.blackwell`), positive where the findings can change the decision
  (`voi_pos`), zero where they cannot (`voi_zero_of_common_best`); it is required exactly when its value covers its cost
  (`eia_worth_iff`). Public comment as a check on the office: `Checks.Remedy.worth_iff_indep` (not re-proved).
(i) Deposit–refund (006.27). A charge on proper disposal invites dumping (`charge_invites_dumping`, `charge_cost`); a
  deposit implements the tax on dumping without monitoring (`deposit_eq_pigou`) and, equal to the harm, is efficient
  (`deposit_cost`); producer responsibility is the same instrument placed on the producer.

MODELS (section 10). Every premise is consistent with the axioms and G3 (`econS`, `allocC`, `allocC_transfers`), and
the main ones are needed: `kaldorHicks_split` (transfers or separation), `discounting_rejected`, `qov_reverses`,
`regulation_consistent` and `liability_needed` (under-deterrence), `weitzman_consistent` and `slope_needed`,
`hybrid_model`, `commons_consistent` and `openAccess_efficient_of_no_harm`, `eia_consistent` and `eia_needed`,
`deposit_consistent`.

NOT DERIVABLE, AND THE SUGGESTED RANK
1. Distributional weights for uncompensated, unseparated measures: the choosers split (`kaldorHicks_split`). Rank: a
   DEFAULT below the veil: compensate where transfers are feasible; otherwise the legislature weighs within the
   bracket of `weighted_bracket` (the utilitarian's verdict and the cautious chooser's bound the band).
2. A positive growth discount for transfers to better-off later beings: within the band of `richer_future`. Rank: the
   legislature, within the band; zero pure time preference is derived, not a rule.
3. An income-blind value of a statistical life: kind-blindness is derived; between beings of different welfare the
   choosers differ (`life_value_ratio`, `life_value_min`). Rank: DEFAULT, one value per unit of risk for every being of
   equal standing (the cautious end, which no chooser rejects as over-weighting the better off).
4. The quasi-option value for cautious choosers: they may prefer the sure irreversible act (`qov_cautious`); where the
   irreversible outcome is a harm, `Lex.Catastrophe` governs.
5. 006.24(b) (regrowth with several beings per generation, `MattersEnough` per being) is not done here; it stays with
   `Lex.Environment`'s open item.

CHOICES MADE
1. The unweighted test is the method only for separated or compensated measures; compensation is the default where
   transfers are feasible. 2. One value of a statistical life per unit of risk for all beings of equal standing
   (kind-blindness derived; income-blindness a default). 3. No pure time preference; the growth term only where later
   beings are better off. 4. Irreversible measures are tested against deferral with learning. 5. Instrument choice by
   the slopes; a hybrid where the slopes are uncertain. 6. Assessment by its information value (screening), with lists
   of project classes as a default. 7. Deposit–refund where dumping cannot be monitored.
-/
import Lex.ThreeActors
import Lex.Speech

open Finset

namespace Lex.CostBenefit

open Contract

/-! ## 0. The model worlds: `Worlds.Gen3`

The three-being world with a later generation, state-dependent welfare under G3 (`econS`) and the allocation model in
which the transfers premise holds (`allocC`) were defined here and moved to `Lex.Worlds` (`Worlds.Gen3`); the old names remain as deprecated aliases at the end of `Models`. -/

/-! ## 1. Cost–benefit analysis as the veil's test (006.05(a))

The veil's value of a law is a prioritarian sum: the chance-weighted sum, over states and beings, of an increasing
concave transform of welfare (`Contract.value`; Adler 2012). An unweighted cost–benefit test is the utilitarian's
(`Contract.value_id_sub`: the value difference is the veil-weighted net gain, `Contract.netGain`). This section says
exactly when the unweighted test decides for every chooser, and what replaces it when it does not. -/

section Method

variable {W : World} {C : Contract W}

/-- **The unweighted test decides for every chooser on a separated change** (Courts' engine, read as the method).
If the move from the status quo `l'` to the measure `l` separates every being by one level `t` (whoever gains stays
at or below `t`, whoever pays stays at or above it: the cost never falls on those the measure is for), every chooser
weakly prefers the measure exactly when its veil-weighted net benefit is eventually not negative. -/
theorem cba_iff_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b) :
    C.Prefers l l' ↔ ∀ᶠ T in Filter.atTop, 0 ≤ netGain C l l' T := by
  rw [Courts.prefers_iff_of_separated hsep]
  constructor
  · intro h
    filter_upwards [h] with T hT
    have := value_id_sub (C := C) l l' T
    linarith
  · intro h
    filter_upwards [h] with T hT
    have := value_id_sub (C := C) l l' T
    linarith

/-- **A separated measure with a positive net benefit is superior** to the status quo (every chooser weakly, the
utilitarian strictly), so the status quo is not justified where the measure is feasible. -/
theorem cba_superior_of_separated {t : ℝ} {l l' : C.Law} (hsep : ∀ b, Courts.Separated C t l' l b)
    (hnet : ∀ᶠ T in Filter.atTop, 0 < netGain C l l' T) : C.Superior l l' :=
  Courts.superior_of_separated hsep (hnet.mono fun T hT => by
    have := value_id_sub (C := C) l l' T
    linarith)

/-- **With compensation the unweighted test decides (every chooser), given transfers.** Under the one transfers
premise for the group `G` the measure affects: if the measure gives `G` at least the status quo's total in every state
and more in some, and leaves no one outside `G` worse off, the status quo is not justified. (The gain, shared out by
lump-sum transfers, is better for some and worse for none: core's `not_justified_of_redistribution`.) -/
theorem cba_compensated {G : Finset W.Being} {l l' : C.Law} (hT : Transfers C G) (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare l s b)
    (hge : ∀ s, total C G l' s ≤ total C G l s) (hgt : ∃ s, total C G l' s < total C G l s) :
    ¬ C.Justified l' :=
  not_justified_of_redistribution (hT l hl) hout hge hgt

/- `not_superior_of_regressive`, `value_sub_eq` and the distributional weights `distWeight` (with `_nonneg`, `_spec`,
`_antitone`, `_id`) were moved to the core (`Contract.*`). -/

/-- **The weighted net benefit** of `l` over `l'` over the horizon `T`, each being's change weighted by the chooser's
distributional weight at its welfare under the law `lw`. -/
noncomputable def weightedNet (C : Contract W) {φ : ℝ → ℝ} (hφ : Chooser φ) (lw : C.Law) (l l' : C.Law) (T : ℕ) :
    ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T,
    C.prob s * C.chance b * (distWeight hφ (C.welfare lw s b) * (C.welfare l s b - C.welfare l' s b))

/-- **Weighted cost–benefit analysis brackets the veil's verdict** (every chooser; Adler's prioritarian method).
For every chooser `φ` and horizon `T`, the change in `φ`'s value from `l'` to `l` is at least the net benefit
weighted at the levels under `l` (the new levels) and at most the net benefit weighted at the levels under `l'` (the
old levels). So a measure that passes the test weighted at its own levels is weakly preferred by `φ`, and one that
fails the test weighted at the status quo's levels is not. -/
theorem weighted_bracket {φ : ℝ → ℝ} (hφ : Chooser φ) (l l' : C.Law) (T : ℕ) :
    weightedNet C hφ l l l' T ≤ C.value T φ l - C.value T φ l' ∧
      C.value T φ l - C.value T φ l' ≤ weightedNet C hφ l' l l' T := by
  rw [value_sub_eq]
  constructor
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := distWeight_spec hφ (C.welfare l s b) (C.welfare l' s b)
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos s b).le
  · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := distWeight_spec hφ (C.welfare l' s b) (C.welfare l s b)
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_pos s b).le

/-- **The weighted test, sufficient form** (every chooser). If for every chooser the net benefit weighted at the
measure's own levels is not negative over every long enough horizon (one horizon for all choosers), every chooser
weakly prefers the measure. -/
theorem prefers_of_weighted {l l' : C.Law}
    (h : ∀ᶠ T in Filter.atTop, ∀ φ (hφ : Chooser φ), 0 ≤ weightedNet C hφ l l l' T) : C.Prefers l l' :=
  h.mono fun T hT φ hφ => by linarith [hT φ hφ, (weighted_bracket hφ l l' T).1]

/-- **The weighted test, necessary form** (one chooser). If the net benefit weighted at the status quo's levels by
`φ`'s weights is eventually negative, `φ` strictly prefers the status quo, so the measure is not superior. -/
theorem not_superior_of_weighted {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : C.Law}
    (h : ∀ᶠ T in Filter.atTop, weightedNet C hφ l' l l' T < 0) : ¬ C.Superior l l' :=
  not_superior_of_lt hφ (h.mono fun T hT => by linarith [(weighted_bracket hφ l l' T).2])

end Method

/-! ## 2. Valuing risks to life (006.05(b)) and 3. discounting (006.05(c)) -/

section Life

variable {W : World} {C : Contract W}

/-- **The veil values a change by a being's chance and prospects alone** (every chooser). If two beings `x` and `y`
have the same chance behind the veil, and the change from `l₁'` to `l₁` gives `x`, state by state, exactly the
welfare that the change from `l₂'` to `l₂` gives `y`, the two changes are worth the same to every chooser. Kind,
substrate, place and generation do not enter: a risk to an AI's life is valued as the same risk to a human's, and a
later generation's loss as the same loss now (no discounting by date). -/
theorem delta_single_eq {x y : W.Being} {l₁ l₁' l₂ l₂' : C.Law} (hc : C.chance x = C.chance y)
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (φ : ℝ → ℝ) : delta C {x} φ l₁ l₁' = delta C {y} φ l₂ l₂' := by
  simp only [delta, Finset.sum_singleton, hc, h, h']

/-- **The same, for the veil's value** (every chooser). If `l₁` and `l₁'` differ only for `x`, and `l₂` and `l₂'`
only for `y`, with the same chances and the same prospects, the veil's value changes by the same amount over every
long enough horizon, whatever the beings' kinds, substrates, places or generations. -/
theorem value_change_eq {x y : W.Being} {l₁ l₁' l₂ l₂' : C.Law} (hc : C.chance x = C.chance y)
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (h₁ : ∀ s b, b ∉ ({x} : Finset W.Being) → C.welfare l₁ s b = C.welfare l₁' s b)
    (h₂ : ∀ s b, b ∉ ({y} : Finset W.Being) → C.welfare l₂ s b = C.welfare l₂' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l₁ - C.value T φ l₁' = C.value T φ l₂ - C.value T φ l₂' := by
  filter_upwards [eventually_value_sub {x} h₁ φ, eventually_value_sub {y} h₂ φ] with T e1 e2
  rw [e1, e2, delta_single_eq hc h h' φ]

/-- **Kind-blind valuation of risk** (every chooser). Two beings that are not animals and are not copied (every
individual; an AI or a merged being of one copy) have the same chance (core's `chance_eq_of_single`), so the veil
values the same change in their prospects the same: the value of a statistical life is one for every kind and
substrate. For a copy of a `k`-copy lineage the chance is `1/k` of its lineage's standing (the dilution rule). -/
theorem delta_kind_blind {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal)
    (hcx : copies x = 1) (hcy : copies y = 1) {l₁ l₁' l₂ l₂' : C.Law}
    (h : ∀ s, C.welfare l₁ s x = C.welfare l₂ s y) (h' : ∀ s, C.welfare l₁' s x = C.welfare l₂' s y)
    (φ : ℝ → ℝ) : delta C {x} φ l₁ l₁' = delta C {y} φ l₂ l₂' :=
  delta_single_eq (chance_eq_of_single hx hy hcx hcy) h h' φ

/-- **Lives of the better off are not worth more, relative to the welfare at stake, than the utilitarian says**
(every chooser). With death at welfare `d` and lives at `yP ≤ yR`, every chooser's value of saving the better-off
life, `φ yR - φ d`, stands to its value of saving the worse-off life, `φ yP - φ d`, at most as `yR - d` stands to
`yP - d`. -/
theorem life_value_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {d yP yR : ℝ} (hd : d ≤ yP) (hPR : yP ≤ yR) :
    (φ yR - φ d) * (yP - d) ≤ (φ yP - φ d) * (yR - d) := by
  have := chord hφ.2 hd hPR
  nlinarith [this]

/-- **The cautious chooser values every life the same.** For the chooser `min (·, t)` with `d ≤ t ≤ yP ≤ yR`,
saving either life is worth `t - d`: one value per statistical life, whatever the welfare of the life saved. -/
theorem life_value_min {d t yP yR : ℝ} (hdt : d ≤ t) (htP : t ≤ yP) (hPR : yP ≤ yR) :
    min yR t - min d t = t - d ∧ min yP t - min d t = t - d := by
  rw [min_eq_right (htP.trans hPR), min_eq_left hdt, min_eq_right htP]
  exact ⟨rfl, rfl⟩

/-- **The utilitarian's willingness to pay for a cut in the risk of death.** A being alive with chance `p` (welfare
`y`) and dead otherwise (welfare `d`) is indifferent between paying `m` for raising its chance to `p + Δ` and not
paying exactly when `m = Δ (y - d) / (p + Δ)`: the value of a statistical life in welfare units is `(y - d) / (p + Δ)`,
the same for every being of equal standing in the same circumstances. -/
theorem wtp_util {p Δ y d m : ℝ} (hpos : 0 < p + Δ) :
    (p + Δ) * (y - m) + (1 - p - Δ) * d = p * y + (1 - p) * d ↔ m = Δ * (y - d) / (p + Δ) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- **The growth discount, from concavity alone (the Ramsey term)** (every chooser). Let a present being at `a` pay
`c ≥ 0` so that a later being at `b` gains `B ≥ 0`, the later being ending no worse off than the payer started and
starting no worse off than the payer ends. Then every chooser values the later gain, per unit, at most as much as the
present loss per unit: `(φ (b + B) - φ b) c ≤ (φ a - φ (a - c)) B`. A discount for later beings is warranted by their
being better off, never by their date. -/
theorem growth_discount {φ : ℝ → ℝ} (hφ : Chooser φ) {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h1 : a - c ≤ b) (h2 : a ≤ b + B) :
    (φ (b + B) - φ b) * c ≤ (φ a - φ (a - c)) * B := by
  have := gain_loss hφ (x := a - c) (g := c) (y := b + B) (d := B) hc hB (by linarith) (by linarith)
  simp only [add_sub_cancel_right, sub_add_cancel] at this
  exact this

/-- **A premium for poorer later beings** (every chooser). If the later being ends no better off than the payer
ends, the later gain is worth, per unit, at least the present loss per unit: the discount is then negative or zero. -/
theorem poorer_future_premium {φ : ℝ → ℝ} (hφ : Chooser φ) {a c b B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h1 : b ≤ a - c) (h2 : b + B ≤ a) :
    (φ a - φ (a - c)) * B ≤ (φ (b + B) - φ b) * c := by
  have := gain_loss hφ (x := b) (g := B) (y := a) (d := c) hB hc h1 h2
  linarith

/-- **Transfers to better-off later beings: the band** (every chooser). If moving from `l'` to `l` is regressive at
`m` (every gain at or above `m`, every loss at or below `m`: here the later, better-off beings gain and the present
pay), then (a) where the undiscounted net benefit is eventually not positive, every chooser weakly prefers `l'`; and
(b) where someone loses, `l` is never superior to `l'`, however large its net benefit. A positive discount rate for
such transfers lies in the band between the utilitarian (no discount) and the cautious chooser. -/
theorem richer_future {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m) :
    ((∀ᶠ T in Filter.atTop, netGain C l l' T ≤ 0) → C.Prefers l' l) ∧
      ((∃ s b, C.welfare l s b < C.welfare l' s b) → ¬ C.Superior l l') :=
  ⟨prefers_of_regressive hR, not_superior_of_regressive hR⟩

end Life

/-! ## 4. Irreversibility and the quasi-option value (006.05(d)) -/

/- The quasi-option value (`qov_nonneg`, `qov_zero_of_const`, `flexible_ge`, `henry_bias`) was moved to the core
(`Lex.qov_nonneg` ...), one quasi-option value for this module and `Lex.Animals`. -/

/-! ## 5. Ex ante regulation against ex post liability (006.06; Shavell 1984) -/

section Regulation

/-- What an actor expects to pay per harm under liability: the chance `q` that it is sued times what it can pay, the
harm `h` or its assets `A`, whichever is less. -/
noncomputable def liabPerHarm (q A h : ℝ) : ℝ := q * min h A

/-- **Liability deters** the actor: the care cost `c` is at most the cut in the chance of harm as the actor judges it
(`Δb`) times what it expects to pay per harm. A self-interested actor takes care exactly then (I1, core's
`Contract.act_ne_of_lt`: it does not take an action that pays it less). -/
abbrev Deters (c Δb q A h : ℝ) : Prop := c ≤ Δb * liabPerHarm q A h

/-- An actor never expects to pay more per harm than the harm, when its chance of being sued is at most one. -/
theorem liabPerHarm_le {q A h : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hh : 0 ≤ h) : liabPerHarm q A h ≤ h := by
  unfold liabPerHarm
  calc q * min h A ≤ q * h := mul_le_mul_of_nonneg_left (min_le_left _ _) hq0
    _ ≤ 1 * h := mul_le_mul_of_nonneg_right hq1 hh
    _ = h := one_mul h

/-- **The three sources of under-deterrence** (Shavell's (i)–(iii)). If the actor judges the risk no greater than it
is (`Δb ≤ Δ`), may escape suit (`q ≤ 1`) and may be unable to pay (`A` below `h`), the deterrent it faces,
`Δb · q · min h A`, is at most the harm its care prevents, `Δ h`. Liability never over-deters; it under-deters by
each of the three. -/
theorem deterrence_gap {Δb Δ q A h : ℝ} (hΔb0 : 0 ≤ Δb) (hΔb : Δb ≤ Δ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hh : 0 ≤ h) : Δb * liabPerHarm q A h ≤ Δ * h :=
  (mul_le_mul_of_nonneg_left (liabPerHarm_le hq0 hq1 hh) hΔb0).trans (mul_le_mul_of_nonneg_right hΔb hh)

/-- **Full liability deters exactly the efficient care.** With the risk judged rightly, suit certain and assets
covering the harm, the actor takes care exactly when care costs no more than the harm it prevents (Hand). -/
theorem deters_iff_of_full {c Δ A h : ℝ} (hA : h ≤ A) : Deters c Δ 1 A h ↔ c ≤ Δ * h := by
  simp [Deters, liabPerHarm, min_eq_left hA]

/-- The social cost of the activity under liability alone: with care, the care cost and, with chance `p₁`, the harm
and the cost `k` of a suit; without care, with chance `p₀`, the harm and the suit. -/
noncomputable def costLiab (c p₀ p₁ h k : ℝ) (care : Bool) : ℝ := if care then c + p₁ * (h + k) else p₀ * (h + k)

/-- The social cost under ex ante regulation: care is required and enforced, the harm comes with chance `p₁`, and
the regulator costs `r` for the activity whether or not harm occurs. -/
noncomputable def costReg (c p₁ h r : ℝ) : ℝ := c + p₁ * h + r

/-- The care an actor takes under liability alone (I1): care exactly when liability deters. -/
noncomputable def liabCare (c Δb q A h : ℝ) : Bool := decide (Deters c Δb q A h)

/-- **Where liability does not deter, regulation is better exactly when** the care cost and the regulator's cost
together are below the harm care prevents plus the suits it avoids: `c + r < (p₀ - p₁) h + p₀ k`. -/
theorem reg_lt_iff_of_not_deters {c p₀ p₁ h k r : ℝ} :
    costReg c p₁ h r < costLiab c p₀ p₁ h k false ↔ c + r < (p₀ - p₁) * h + p₀ * k := by
  simp only [costReg, costLiab, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro hx <;> linarith

/-- **Where liability deters, liability is at least as good exactly when** the cost of suits, incurred only when harm
occurs (`p₁ k`), is at most the regulator's cost `r` (Shavell's (iv), administrative cost). -/
theorem liab_le_iff_of_deters {c p₀ p₁ h k r : ℝ} :
    costLiab c p₀ p₁ h k true ≤ costReg c p₁ h r ↔ p₁ * k ≤ r := by
  simp only [costReg, costLiab, ↓reduceIte]
  constructor <;> intro hx <;> linarith

/-- **Shavell (1984), exactly.** Ex ante regulation has a lower social cost than liability alone if and only if
either liability fails to deter (the actor misjudges the risk, may escape suit, or cannot pay) and
`c + r < (p₀ - p₁) h + p₀ k`, or liability deters and the regulator costs less than the suits, `r < p₁ k`. -/
theorem shavell {c Δb q A h p₀ p₁ k r : ℝ} :
    costReg c p₁ h r < costLiab c p₀ p₁ h k (liabCare c Δb q A h) ↔
      (¬ Deters c Δb q A h ∧ c + r < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r < p₁ * k) := by
  unfold liabCare
  by_cases hD : Deters c Δb q A h
  · rw [decide_eq_true hD]
    simp only [hD, not_true_eq_false, false_and, true_and, false_or]
    rw [← not_le, liab_le_iff_of_deters, not_le]
  · rw [decide_eq_false hD, reg_lt_iff_of_not_deters]
    simp only [hD, not_false_eq_true, true_and, false_and, or_false]

variable {W : World} {C : Contract W}

end Regulation

/-! ## 6. Prices against quantities, and hybrids (006.07; Weitzman 1974; Roberts and Spence 1976) -/

section Instruments

/-- **The net benefit** of the quantity `q` when the cost shock is `θ`: benefits `b₀ q - β q²/2`, costs
`(c₀ + θ) q + γ q²/2`. `β` is the slope of marginal benefit, `γ` that of marginal cost; `θ` is known to the firms,
not to the regulator. -/
noncomputable def wz (b₀ β c₀ γ θ q : ℝ) : ℝ := b₀ * q - β * q ^ 2 / 2 - (c₀ + θ) * q - γ * q ^ 2 / 2

/-- The quantity a regulator sets without knowing `θ` (the best quota: the first best at the mean shock `0`). -/
noncomputable def qStar (b₀ β c₀ γ : ℝ) : ℝ := (b₀ - c₀) / (β + γ)

/-- The quantity firms choose under the price `c₀ + γ qStar` (the best price) when the shock is `θ`. -/
noncomputable def qPrice (b₀ β c₀ γ θ : ℝ) : ℝ := qStar b₀ β c₀ γ - θ / γ

/-- The first-best quantity when the shock is `θ`. -/
noncomputable def firstBest (b₀ β c₀ γ θ : ℝ) : ℝ := (b₀ - c₀ - θ) / (β + γ)

/-- **Firms' response to a price** (I1): profit `p q - (c₀ + θ) q - γ q²/2` is greatest at `q = (p - c₀ - θ)/γ`. -/
theorem firm_response {γ : ℝ} (hγ : 0 < γ) (p c₀ θ q : ℝ) :
    p * q - (c₀ + θ) * q - γ * q ^ 2 / 2 ≤
      p * ((p - c₀ - θ) / γ) - (c₀ + θ) * ((p - c₀ - θ) / γ) - γ * ((p - c₀ - θ) / γ) ^ 2 / 2 := by
  have key : p * ((p - c₀ - θ) / γ) - (c₀ + θ) * ((p - c₀ - θ) / γ) - γ * ((p - c₀ - θ) / γ) ^ 2 / 2 -
      (p * q - (c₀ + θ) * q - γ * q ^ 2 / 2) = γ / 2 * (q - (p - c₀ - θ) / γ) ^ 2 := by
    field_simp
    ring
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ γ / 2) (sq_nonneg (q - (p - c₀ - θ) / γ))
  linarith

/-- At the best price `c₀ + γ qStar`, firms choose `qPrice`. -/
theorem price_response {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) :
    (c₀ + γ * qStar b₀ β c₀ γ - c₀ - θ) / γ = qPrice b₀ β c₀ γ θ := by
  unfold qPrice
  field_simp
  ring

/-- **Weitzman's identity, state by state.** Whatever the shock `θ`, the price instrument's net benefit exceeds the
quota's by exactly `θ² (γ - β) / (2 γ²)`. -/
theorem price_sub_quota {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) = θ ^ 2 * (γ - β) / (2 * γ ^ 2) := by
  unfold wz qPrice qStar
  field_simp
  ring

/-- **Prices where marginal benefit is flatter** (every state). If marginal cost is at least as steep as marginal
benefit (`β ≤ γ`), the price does at least as well as the quota in every state. -/
theorem prices_ge {b₀ β c₀ γ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β ≤ γ) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) ≤ wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) := by
  have e := price_sub_quota (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith : β + γ ≠ 0) θ
  have : 0 ≤ θ ^ 2 * (γ - β) / (2 * γ ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg θ) (by linarith)) (by positivity)
  linarith

/-- **Quotas where marginal benefit is steeper** (every state): thresholds, such as the sustainability floor, make
marginal benefit steep, and then the quota does at least as well as the price in every state. -/
theorem quota_ge {b₀ β c₀ γ : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) (θ : ℝ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) ≤ wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) := by
  have e := price_sub_quota (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith : β + γ ≠ 0) θ
  have : θ ^ 2 * (γ - β) / (2 * γ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) (by linarith)) (by positivity)
  linarith

/-- The difference is strict wherever there is a shock and the slopes differ. -/
theorem price_sub_quota_ne {b₀ β c₀ γ θ : ℝ} (hγ : γ ≠ 0) (hβγ : β + γ ≠ 0) (hθ : θ ≠ 0) (hne : β ≠ γ) :
    wz b₀ β c₀ γ θ (qPrice b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ (qStar b₀ β c₀ γ) ≠ 0 := by
  rw [price_sub_quota hγ hβγ]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hθ) (sub_ne_zero.2 (Ne.symm hne)))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hγ))

/-- **Weitzman's formula, in expectation.** Over any finite distribution of shocks, the expected advantage of the price
is `(γ - β) / (2 γ²)` times the expected square of the shock. -/
theorem weitzman_mean {σ : Type*} {S : Finset σ} (π : σ → ℝ) (θ : σ → ℝ) {b₀ β c₀ γ : ℝ} (hγ : γ ≠ 0)
    (hβγ : β + γ ≠ 0) :
    ∑ s ∈ S, π s * (wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) - wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ)) =
      (γ - β) / (2 * γ ^ 2) * ∑ s ∈ S, π s * θ s ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [price_sub_quota hγ hβγ]
  ring

/-- **No instrument beats the first best** (every state): `wz` is greatest at `firstBest`. -/
theorem le_firstBest {b₀ β c₀ γ : ℝ} (hβγ : 0 < β + γ) (θ q : ℝ) :
    wz b₀ β c₀ γ θ q ≤ wz b₀ β c₀ γ θ (firstBest b₀ β c₀ γ θ) := by
  have key : wz b₀ β c₀ γ θ (firstBest b₀ β c₀ γ θ) - wz b₀ β c₀ γ θ q =
      (β + γ) / 2 * (q - firstBest b₀ β c₀ γ θ) ^ 2 := by
    unfold wz firstBest
    field_simp
    ring
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ (β + γ) / 2) (sq_nonneg (q - firstBest b₀ β c₀ γ θ))
  linarith

/-- **The hybrid** (Roberts and Spence 1976): the quota `qStar` with a price ceiling `c₀ + γ qStar + a` and a price
floor `c₀ + γ qStar - a`. Where the shock is moderate (`|θ| ≤ a`) the quota binds; above the ceiling firms buy
relief at the ceiling price, below the floor they are paid the floor price. -/
noncomputable def qHybrid (b₀ β c₀ γ a θ : ℝ) : ℝ :=
  if a < θ then qStar b₀ β c₀ γ - (θ - a) / γ else if θ < -a then qStar b₀ β c₀ γ - (θ + a) / γ
  else qStar b₀ β c₀ γ

/-- **The price is a hybrid**: the hybrid with no band (`a = 0`). -/
theorem qHybrid_zero (b₀ β c₀ γ θ : ℝ) : qHybrid b₀ β c₀ γ 0 θ = qPrice b₀ β c₀ γ θ := by
  unfold qHybrid qPrice
  split_ifs with h1 h2
  · ring
  · ring
  · have : θ = 0 := by linarith
    subst this
    ring

/-- **The quota is a hybrid**: a band wide enough to contain every shock. -/
theorem qHybrid_quota {b₀ β c₀ γ a θ : ℝ} (h : |θ| ≤ a) : qHybrid b₀ β c₀ γ a θ = qStar b₀ β c₀ γ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h1' : ¬ a < θ := not_lt.2 h2
  have h2' : ¬ θ < -a := not_lt.2 h1
  unfold qHybrid
  simp [h1', h2']

variable {W : World} {C : Contract W}

/-- **The veil rejects the quota where marginal cost is steeper** (every chooser, given transfers). Under the one
transfers premise for the group `G` the instrument affects, if the group's total is `κ s` plus the quota's net benefit
under `lQ` and `κ s` plus the price's under the feasible `lP`, marginal cost is strictly steeper than marginal benefit,
some state has a shock, and nobody outside `G` is worse off under `lP`, then `lQ` is not justified. -/
theorem quota_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : Transfers C G) (hP : lP ∈ C.feasible) (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lQ := by
  refine not_justified_of_redistribution (hT lP hP) hout (fun s => ?_) ?_
  · rw [hQ, hPt]
    linarith [prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)]
  · obtain ⟨s, hs⟩ := hθ
    refine ⟨s, ?_⟩
    rw [hQ, hPt]
    have h1 := prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)
    have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne
    have h3 : wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) < wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) :=
      lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
    linarith

/-- **The veil rejects the price where marginal benefit is steeper** (every chooser, given transfers): the mirror of
`quota_not_justified`, for thresholds and the floor. -/
theorem price_not_justified {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ} {b₀ β c₀ γ : ℝ}
    (hT : Transfers C G) (hQf : lQ ∈ C.feasible) (hγ : 0 < γ) (hβγ : γ < β)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lQ s b)
    (hQ : ∀ s, total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lP := by
  refine not_justified_of_redistribution (hT lQ hQf) hout (fun s => ?_) ?_
  · rw [hQ, hPt]
    linarith [quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)]
  · obtain ⟨s, hs⟩ := hθ
    refine ⟨s, ?_⟩
    rw [hQ, hPt]
    have h1 := quota_ge (b₀ := b₀) (c₀ := c₀) hγ hβγ.le (θ s)
    have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne'
    have h3 : wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) < wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) :=
      lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
    linarith

end Instruments

/-! ## 7. Commons of many users (006.24(a)) -/

section Commons

/-- A user's own payoff from using `x` units at the charge `t` per unit: `a x - x²/2 - t x`. -/
noncomputable def userW (a t x : ℝ) : ℝ := a * x - x ^ 2 / 2 - t * x

/-- **A self-interested user's best use** (I1): whatever the others do, under the charge `t` each user uses `a - t`. -/
theorem user_best_response (a t x : ℝ) : userW a t x ≤ userW a t (a - t) := by
  unfold userW
  nlinarith [sq_nonneg (x - (a - t))]

/-- Each user's welfare when all `n` users use `x`, each unit harming each other user by `h`, and the charge's revenue
is rebated equally: `a x - x²/2 - (n - 1) h x`. -/
noncomputable def commonsW (n : ℕ) (a h x : ℝ) : ℝ := a * x - x ^ 2 / 2 - ((n : ℝ) - 1) * h * x

/-- The bookkeeping: own payoff, less the harm from the `n - 1` others' use, plus the equal rebate of the charge. -/
theorem commons_symmetric (n : ℕ) (a h t x : ℝ) :
    userW a t x - h * (((n : ℝ) - 1) * x) + t * x = commonsW n a h x := by
  unfold userW commonsW
  ring

/-- **The many-user charge** (the many-user form of `MarketFailures.pigou_charge`). With the uniform charge `t` and
equal rebates, each user's welfare falls short of what the charge `(n - 1) h` (the marginal harm a unit does to all
the others) gives by exactly `(t - (n - 1) h)² / 2`. -/
theorem commons_gain (n : ℕ) (a h t : ℝ) :
    commonsW n a h (a - ((n : ℝ) - 1) * h) - commonsW n a h (a - t) = (t - ((n : ℝ) - 1) * h) ^ 2 / 2 := by
  unfold commonsW
  ring

variable {W : World} {C : Contract W}

/-- **Every other charge is rejected, open access included (every chooser).** If, under `lO`, every user of the
commons `G` gets the symmetric welfare at the charge `t ≠ (n - 1) h` (open access: `t = 0`), under the feasible `lC`
the welfare at the charge `(n - 1) h`, revenue rebated equally in both, and nobody outside `G` is worse off under `lC`,
then `lO` is not justified: `lC` is better for every user and worse for no one. No transfers premise is needed. -/
theorem charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ} {a h t : ℝ}
    (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO := by
  have hgain : commonsW n a h (a - t) < commonsW n a h (a - ((n : ℝ) - 1) * h) := by
    have e := commons_gain n a h t
    have hne : t - ((n : ℝ) - 1) * h ≠ 0 := sub_ne_zero.2 ht
    have : 0 < (t - ((n : ℝ) - 1) * h) ^ 2 / 2 :=
      div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) two_pos
    linarith
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hC (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hO s b hb, hCw s b hb]
      exact hgain.le
    · exact hout s b hb
  · rw [hO s₀ b₀ hb₀, hCw s₀ b₀ hb₀]
    exact hgain

/-- **The harm premise is needed**: where a unit of use harms no other user (`(n - 1) h = 0`: one user, or no harm),
open access gives each user exactly what the charge would; there is nothing to correct. -/
theorem openAccess_efficient_of_no_harm {n : ℕ} {a h : ℝ} (h0 : ((n : ℝ) - 1) * h = 0) :
    commonsW n a h (a - 0) = commonsW n a h (a - ((n : ℝ) - 1) * h) := by
  rw [h0]

end Commons

/-! ## 8. Environmental impact assessment as the value of information (006.26) -/

section EIA

variable {Θ X A : Type*} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]

/-- Deciding without the assessment: the experiment `P` garbled to a single signal. -/
noncomputable def noInfo (P : Θ → X → ℝ) : Θ → Unit → ℝ := Speech.garble P (Speech.det fun _ : X => ())

/-- **The value of the assessment** in the office's decision problem (prior `π`, utility `u` of each decision in each
state of nature, the assessment an experiment `P`): what acting on its findings adds to acting without them. -/
noncomputable def voi (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) : ℝ :=
  Speech.value π u P - Speech.value π u (noInfo P)

/-- **An assessment never lowers the value of the decision** (Blackwell, through `Speech.blackwell`). -/
theorem voi_nonneg (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) : 0 ≤ voi π u P :=
  sub_nonneg.2 (Speech.blackwell (Speech.stochastic_det _))

/-- **For every chooser** (`Speech.blackwell_chooser`): valued by any `φ`, the assessment's value is not negative. -/
theorem voi_chooser_nonneg (φ : ℝ → ℝ) (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) :
    0 ≤ voi π (fun a θ => φ (u a θ)) P :=
  voi_nonneg π _ P

/-- **The assessment has value where the decision may change** (`Speech.blackwell_strict`). If two findings call for
decisions that no single action serves best on both, the assessment is worth strictly more than nothing. -/
theorem voi_pos {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} {x₁ x₂ : X}
    (hno : ∀ a, Speech.gain π u P a x₁ < Speech.best π u P x₁ ∨ Speech.gain π u P a x₂ < Speech.best π u P x₂) :
    0 < voi π u P :=
  sub_pos.2 (Speech.blackwell_strict (Speech.stochastic_det _) (y := ()) (by simp [Speech.det])
    (by simp [Speech.det]) hno)

/-- **Where one decision is best whatever the findings, the assessment is worth nothing.** -/
theorem voi_zero_of_common_best {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (a₀ : A)
    (h : ∀ x a, Speech.gain π u P a x ≤ Speech.gain π u P a₀ x) : voi π u P = 0 := by
  have hb : ∀ x, Speech.best π u P x = Speech.gain π u P a₀ x := fun x =>
    le_antisymm (by unfold Speech.best; exact Finset.sup'_le _ _ fun a _ => h x a) (Speech.gain_le_best a₀ x)
  have hge : Speech.value π u P ≤ Speech.value π u (noInfo P) := by
    calc Speech.value π u P = ∑ x, Speech.gain π u P a₀ x := by
          unfold Speech.value
          exact Finset.sum_congr rfl fun x _ => hb x
      _ = Speech.gain π u (noInfo P) a₀ () := by
          rw [noInfo, Speech.gain_garble]
          simp [Speech.det]
      _ ≤ Speech.best π u (noInfo P) () := Speech.gain_le_best a₀ ()
      _ = Speech.value π u (noInfo P) := by simp [Speech.value]
  have hle := voi_nonneg π u P
  unfold voi at *
  linarith

/-- **The assessment is required exactly when its value covers its cost** `k` (the veil's test applied to the office's
decision; proportionality: no assessment that cannot change the decision). -/
theorem eia_worth_iff (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) :
    Speech.value π u (noInfo P) ≤ Speech.value π u P - k ↔ k ≤ voi π u P := by
  unfold voi
  constructor <;> intro hx <;> linarith

end EIA

/-! ## 9. Waste and deposit–refund (006.27; Fullerton and Kinnaman 1995) -/

section Deposit

/-- **The being disposes properly** under a charge `t` on proper disposal, a tax `τ` on dumping (possible only where
dumping can be monitored) and a deposit `d` paid on purchase and refunded on return: proper disposal costs it the
effort `c` and the charge, dumping costs it the tax and the forfeited deposit (I1: it takes the cheaper). -/
abbrev Proper (c t τ d : ℝ) : Prop := c + t ≤ τ + d

/-- The disposal a self-interested being chooses (`true`: proper). -/
noncomputable def choice (c t τ d : ℝ) : Bool := decide (Proper c t τ d)

/-- The social cost of a disposal: the effort `c` if proper, the harm `h` of dumping otherwise. -/
noncomputable def socialCost (c h : ℝ) (proper : Bool) : ℝ := if proper then c else h

/-- **A charge on proper disposal invites dumping.** Where dumping cannot be monitored, a being whose proper disposal
costs anything dumps under any charge on disposal. -/
theorem charge_invites_dumping {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) : choice c t 0 0 = false := by
  unfold choice Proper
  simp only [decide_eq_false_iff_not, not_le]
  linarith

/-- **The deposit implements the Pigouvian tax on dumping without monitoring.** A deposit `d` refunded on return
leads the being to exactly the choice a tax `d` on dumping would. -/
theorem deposit_eq_pigou (c d : ℝ) : choice c 0 0 d = choice c 0 d 0 := by
  unfold choice Proper
  simp

/-- **A deposit equal to the harm is efficient**: the being disposes properly exactly when that costs no more than
the harm, and the social cost is the least of the two, `min c h`. (The same holds for producer responsibility: the
deposit placed on the producer, refunded per unit collected.) -/
theorem deposit_cost (c h : ℝ) : socialCost c h (choice c 0 0 h) = min c h := by
  unfold socialCost choice Proper
  by_cases hch : c ≤ h
  · simp [hch]
  · simp [hch, min_eq_right (not_le.1 hch).le]

/-- **The disposal charge's social cost is the harm** wherever proper disposal costs anything. -/
theorem charge_cost {c t : ℝ} (h : ℝ) (hc : 0 < c) (ht : 0 ≤ t) : socialCost c h (choice c t 0 0) = h := by
  rw [charge_invites_dumping hc ht]
  rfl

end Deposit

/-! ## 10. Models: every premise consistent with the axioms and G3, and the main ones needed -/

namespace Models

open Worlds.Gen3 (world B3 upto_univ econS econS_badMinority econS_value allocC allocC_transfers)

/-! ### (a) Transfers, or a separated change, are needed: the choosers split on an uncompensated measure -/

/-- A measure that raises the better-off being 1 from 3 to 5 and lowers the worse-off being 0 from 1 to 1/2. -/
noncomputable def wK (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![1 / 2, 5, 0] b else ![1, 3, 0] b

/-- The contract: the status quo (`false`) and the measure (`true`), both feasible, no transfers. -/
noncomputable abbrev khC : Contract world := econS Bool Set.univ wK

/-- The measure's move is regressive at the level 1: its gain goes to a being at or above 1, its loss to a being at
or below 1. -/
theorem kh_regressive : Regressive khC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wK]

/-- The measure has a positive net benefit over every horizon from 1 on (it passes an unweighted test). -/
theorem kh_netGain {T : ℕ} (hT : 1 ≤ T) : 0 < netGain khC true false T := by
  rw [← value_id_sub, econS_value hT, econS_value hT]
  norm_num [Fin.sum_univ_three, wK]

/-- **The choosers split; the unweighted test does not decide** (premise needed: a separated change or transfers).
Both the status quo and the measure are justified: the utilitarian strictly prefers the measure, the chooser
`min (·, 1)` strictly prefers the status quo. G3 holds. -/
theorem kaldorHicks_split : khC.Justified false ∧ khC.Justified true ∧ BadMinority khC := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_regressive kh_regressive ⟨0, 0, by norm_num [wK]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wK]
    · exact superior_irrefl _

/-! ### (b) No discounting by date: a model across two generations -/

/-- A measure costing the present being 0 one unit (3 to 2) and giving the next generation's being 1 one and a half
(0 to 3/2). -/
noncomputable def wD (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 3 / 2, 0] b else ![3, 0, 0] b

/-- The contract: the status quo (`false`) and the measure (`true`). -/
noncomputable abbrev discC : Contract world := econS Bool Set.univ wD

/-- The measure separates at the level 2: the later being gains and stays at or below 2, the present being pays and
stays at or above 2. -/
theorem disc_separated (b : B3) : Courts.Separated discC 2 false true b := by
  fin_cases b
  · exact Or.inr (Or.inr (Or.inl fun s => by norm_num [wD]))
  · exact Or.inr (Or.inl fun s => by norm_num [wD])
  · exact Or.inl fun s => by norm_num [wD]

/-- **A discounted test rejects the measure, the veil requires it** (every chooser). Any pure discount factor
`δ < 2/3` on the next generation makes the discounted net benefit `δ · 3/2 - 1` negative, yet the measure is superior
to the status quo, so the status quo is not justified. G3 holds. -/
theorem discounting_rejected {δ : ℝ} (hδ : δ < 2 / 3) :
    δ * (3 / 2) - 1 < 0 ∧ discC.Superior true false ∧ ¬ discC.Justified false ∧ BadMinority discC := by
  have hsup : discC.Superior true false :=
    Courts.superior_of_separated disc_separated (Filter.eventually_atTop.2 ⟨1, fun T hT => by
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wD]⟩)
  exact ⟨by linarith, hsup, fun h => h.2 true (Set.mem_univ _) hsup, econS_badMinority⟩

/-! ### (c) The quasi-option value reverses a static decision -/

/-- The uncertain value of preserving in the second period: 0 or 19/5, equally likely. -/
noncomputable def vq : Fin 2 → ℝ := ![0, 19 / 5]

/-- **Learning reverses the static verdict** (a clean model). Developing now gives 3 for sure. Committing to preserve
gives `1 + v` (mean 2.9); preserving now and developing later gives 2: the static test prefers development (the
utilitarian strictly). Preserving now and deciding after learning gives `1 + max 1 v` (mean 3.4): the utilitarian
strictly prefers it to development. The quasi-option value is `E max(1, v) - max(1, E v) = 1/2`. -/
theorem qov_reverses :
    lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun s => 1 + vq s) < lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) ∧
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 1 + 1) < lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) ∧
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun _ => 3) <
        lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) id (fun s => 1 + max 1 (vq s)) ∧
      ∑ s, (1 / 2 : ℝ) * max 1 (vq s) - max 1 (∑ s, (1 / 2 : ℝ) * vq s) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [lot, Fin.sum_univ_two, vq, max_def]

/-- **But not for the cautious chooser.** The chooser `min (·, 3)` prefers the sure development: the option value is
an expected-value notion, and for cautious choosers the irreversibility of harms is governed by `Lex.Catastrophe`. -/
theorem qov_cautious :
    lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => min x 3) (fun s => 1 + max 1 (vq s)) <
      lot (univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) (fun x => min x 3) (fun _ => 3) := by
  norm_num [lot, Fin.sum_univ_two, vq, max_def, min_def]

/-! ### (d) Regulation against liability: a judgment-proof actor -/

/-- The liability law: the actor (0) bears nothing, the victim (1) the expected harm 2. -/
noncomputable def lL : Fin 3 → B3 → ℝ := fun _ => ![0, -2, 0]

/-- The regulation law: the actor bears care and the regulator's fee, 3/2; the victim nothing. -/
noncomputable def lR : Fin 3 → B3 → ℝ := fun _ => ![-3 / 2, 0, 0]

/-- **Regulation beats liability for a judgment-proof actor** (consistency of the premises of `shavell` and
`costlier_not_justified`). Care costs 1 and cuts the chance of harm 4 from 1/2 to 0; the actor is sued for sure but
holds assets 1, so liability does not deter (`Deters` fails) though care is efficient; suits cost nothing, the
regulator 1/2. Regulation's social cost 3/2 is below liability's 2, and in the allocation model (transfers, G3) the
liability law is not justified. -/
theorem regulation_consistent :
    ¬ Deters 1 (1 / 2) 1 1 4 ∧ (1 : ℝ) ≤ 1 / 2 * 4 ∧
      costReg 1 0 4 (1 / 2) < costLiab 1 (1 / 2) 0 4 0 (liabCare 1 (1 / 2) 1 1 4) ∧
      ¬ (allocC fun _ => -3 / 2).Justified lL ∧ BadMinority (allocC fun _ => -3 / 2) := by
  have hD : ¬ Deters 1 (1 / 2) 1 1 4 := by norm_num [Deters, liabPerHarm]
  refine ⟨hD, by norm_num, ?_, ?_, econS_badMinority⟩
  · rw [shavell]
    left
    exact ⟨hD, by norm_num⟩
  · have : Nonempty (allocC fun _ => -3 / 2).State := ⟨(0 : Fin 3)⟩
    refine costlier_not_justified (G := {0, 1}) (l' := lR) (κ := fun _ => 0) (x := 2) (y := 3 / 2)
      (allocC_transfers _) (fun s => ⟨by norm_num [lR], by norm_num [lR]⟩) (fun s b hb => ?_) (fun s => ?_)
      (fun s => ?_) (by norm_num)
    · fin_cases b <;> simp_all [lL, lR]
    · simp [Contract.total, lL]
    · norm_num [Contract.total, lR]

/-- The liability law with full liability: the actor takes care (cost 1), and with `p₁ = 0` no harm occurs. -/
noncomputable def lC : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

/-- **The under-deterrence premise is needed.** Where liability deters (assets 4 cover the harm 4; care costs 1 and
cuts the chance of harm from 1/2 to 0), suits cost nothing and the regulator 1/2, regulation is not cheaper
(`shavell`): liability's social cost is 1, regulation's 3/2, and in the allocation model (transfers, G3) the
regulation law is not justified. -/
theorem liability_needed :
    Deters 1 (1 / 2) 1 4 4 ∧ ¬ costReg 1 0 4 (1 / 2) < costLiab 1 (1 / 2) 0 4 0 (liabCare 1 (1 / 2) 1 4 4) ∧
      ¬ (allocC fun _ => -1).Justified lR ∧ BadMinority (allocC fun _ => -1) := by
  have hD : Deters 1 (1 / 2) 1 4 4 := by norm_num [Deters, liabPerHarm]
  refine ⟨hD, ?_, ?_, econS_badMinority⟩
  · rw [shavell]
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact h1 hD
    · norm_num at h2
  · have : Nonempty (allocC fun _ => -1).State := ⟨(0 : Fin 3)⟩
    refine costlier_not_justified (G := {0, 1}) (l' := lC) (κ := fun _ => 0) (x := 3 / 2) (y := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lC], by norm_num [lC]⟩) (fun s b hb => ?_) (fun s => ?_)
      (fun s => ?_) (by norm_num)
    · fin_cases b <;> simp_all [lR, lC]
    · norm_num [Contract.total, lR]
    · norm_num [Contract.total, lC]

/-! ### (e) Prices against quantities: consistent, and the slope premise needed -/

/-- The shocks of the three states: `-1`, `0`, `1`. -/
noncomputable def θv : Fin 3 → ℝ := ![-1, 0, 1]

/-- The quota law (benefits `3 q - q²/2`, costs `(1 + θ) q + q²`): being 0 gets the net benefit. -/
noncomputable def wQ : Fin 3 → B3 → ℝ := fun s b => if b = 0 then wz 3 1 1 2 (θv s) (qStar 3 1 1 2) else 0

/-- The price law of the same economy. -/
noncomputable def wP : Fin 3 → B3 → ℝ :=
  fun s b => if b = 0 then wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s)) else 0

/-- **The premises of `quota_not_justified` are consistent with the axioms and G3.** Marginal cost (slope 2) is
steeper than marginal benefit (slope 1); in the allocation model with transfers the quota law is not justified. -/
theorem weitzman_consistent :
    ¬ (allocC fun s => wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s))).Justified wQ ∧
      BadMinority (allocC fun s => wz 3 1 1 2 (θv s) (qPrice 3 1 1 2 (θv s))) := by
  refine ⟨?_, econS_badMinority⟩
  refine quota_not_justified (G := {0, 1}) (lP := wP) (κ := fun _ => 0) (θ := θv) (b₀ := 3) (β := 1) (c₀ := 1)
    (γ := 2) (allocC_transfers _) (fun s => ⟨by simp [wP], by simp [wP]⟩) (by norm_num) (by norm_num) (by norm_num)
    (fun s b hb => ?_) (fun s => ?_) (fun s => ?_) ⟨0, by norm_num [θv]⟩
  · fin_cases b <;> simp_all [wQ, wP]
  · simp [Contract.total, wQ]
  · simp [Contract.total, wP]

/-- The same economy with marginal benefit steeper (slope 2) than marginal cost (slope 1): quota (`false`) and price
(`true`), no transfers. -/
noncomputable def wSq : Bool → Fin 3 → ℝ
  | true, s => wz 3 2 1 1 (θv s) (qPrice 3 2 1 1 (θv s))
  | false, s => wz 3 2 1 1 (θv s) (qStar 3 2 1 1)

/-- Being 0 gets the net benefit of the instrument; the others nothing. -/
noncomputable def wS (l : Bool) (s : Fin 3) (b : B3) : ℝ := if b = 0 then wSq l s else 0

/-- **The slope premise is needed.** Where marginal benefit is steeper, the quota is justified and the price is not
(every chooser, Pareto). G3 holds. -/
theorem slope_needed :
    (econS Bool Set.univ wS).Justified false ∧ ¬ (econS Bool Set.univ wS).Justified true ∧
      BadMinority (econS Bool Set.univ wS) := by
  have hle : ∀ s b, wS true s b ≤ wS false s b := by
    intro s b
    by_cases hb : b = 0
    · simp only [wS, hb, ite_true]
      exact quota_ge (b₀ := 3) (β := 2) (c₀ := 1) (γ := 1) (by norm_num) (by norm_num) (θv s)
    · simp [wS, hb]
  have hlt : wS true 0 0 < wS false 0 0 := by
    norm_num [wS, wSq, θv, wz, qPrice, qStar]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => ?_, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => hle s b
  · exact not_justified_of_better (C := econS Bool Set.univ wS) (Set.mem_univ false) (fun s b => hle s b)
      ⟨(0 : Fin 3), (0 : B3), hlt⟩ h

/-- **The hybrid beats both pure instruments** (a clean model; Roberts and Spence). Benefits `3 q - q²/2`, costs
`(1 + θ) q + q²/2` (equal slopes, so price and quota tie in every state), shocks `-1, 0, 1`: the quota with a price
ceiling and floor at distance `1/2` chooses the first-best quantity in every state, strictly above both pure
instruments when there is a shock. Under transfers the pure instruments are then not justified (core's
`not_justified_of_redistribution`), for every chooser. -/
theorem hybrid_model (s : Fin 3) :
    wz 3 1 1 1 (θv s) (qStar 3 1 1 1) ≤ wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
      wz 3 1 1 1 (θv s) (qPrice 3 1 1 1 (θv s)) ≤ wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
      (θv s ≠ 0 → wz 3 1 1 1 (θv s) (qStar 3 1 1 1) < wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s)) ∧
        wz 3 1 1 1 (θv s) (qPrice 3 1 1 1 (θv s)) < wz 3 1 1 1 (θv s) (qHybrid 3 1 1 1 (1 / 2) (θv s))) ∧
      qHybrid 3 1 1 1 (1 / 2) (θv s) = firstBest 3 1 1 1 (θv s) := by
  fin_cases s <;> norm_num [wz, qStar, qPrice, qHybrid, firstBest, θv]

/-! ### (f) The commons: consistent, with three users -/

/-- Three users of a commons (`a = 2`, harm `h = 1/2` per unit to each other user): open access (`false`) or the
charge `(3 - 1) · 1/2 = 1` with equal rebates (`true`). -/
noncomputable def wCm (l : Bool) (_ : Fin 3) (_ : B3) : ℝ :=
  if l then commonsW 3 2 (1 / 2) (2 - (((3 : ℕ) : ℝ) - 1) * (1 / 2)) else commonsW 3 2 (1 / 2) (2 - 0)

/-- **The premises of `charge_not_justified` are consistent with the axioms and G3**: open access is not justified
where the many-user charge is feasible (every user gains `1/2`). -/
theorem commons_consistent : ¬ (econS Bool Set.univ wCm).Justified false ∧ BadMinority (econS Bool Set.univ wCm) := by
  have : Nonempty (econS Bool Set.univ wCm).State := ⟨(0 : Fin 3)⟩
  refine ⟨charge_not_justified (G := Finset.univ) (n := 3) (a := 2) (h := 1 / 2) (t := 0) (lC := true)
    (Set.mem_univ _) (by norm_num) (Finset.mem_univ (0 : B3)) (fun s b _ => ?_) (fun s b _ => ?_)
    (fun s b hb => absurd (Finset.mem_univ b) hb), econS_badMinority⟩
  · simp [wCm]
  · simp [wCm]

/-! ### (g) The assessment: of value where the decision may change, of none where it cannot -/

/-- A perfect assessment of which of two states of nature holds. -/
noncomputable def PE (θ x : Bool) : ℝ := if θ = x then 1 else 0

/-- The office gains 1 by matching its decision to the state of nature. -/
noncomputable def uE (a θ : Bool) : ℝ := if a = θ then 1 else 0

/-- **The assessment is worth something where the decision may change** (consistency of `voi_pos`'s premise). -/
theorem eia_consistent : 0 < voi (fun _ : Bool => (1 / 2 : ℝ)) uE PE := by
  refine voi_pos (x₁ := true) (x₂ := false) fun a => ?_
  cases a
  · left
    exact lt_of_lt_of_le (by norm_num [Speech.gain, uE, PE, Fintype.sum_bool]) (Speech.gain_le_best true true)
  · right
    exact lt_of_lt_of_le (by norm_num [Speech.gain, uE, PE, Fintype.sum_bool]) (Speech.gain_le_best false false)

/-- **The premise is needed**: where no decision does better than another whatever the findings, the same assessment
is worth nothing. -/
theorem eia_needed : voi (fun _ : Bool => (1 / 2 : ℝ)) (fun (_ _ : Bool) => (0 : ℝ)) PE = 0 :=
  voi_zero_of_common_best true fun x a => by simp [Speech.gain]

/-! ### (h) Deposit–refund -/

/-- **Deposit–refund in numbers.** Proper disposal costs 1, dumping harms 3: with a deposit of 3 the being returns
the item (social cost 1); with a charge of 1/2 on disposal it dumps (social cost 3). -/
theorem deposit_consistent :
    choice 1 0 0 3 = true ∧ choice 1 (1 / 2) 0 0 = false ∧ socialCost 1 3 (choice 1 0 0 3) = 1 ∧
      socialCost 1 3 (choice 1 (1 / 2) 0 0) = 3 := by
  refine ⟨by norm_num [choice, Proper], charge_invites_dumping (by norm_num) (by norm_num), ?_,
    charge_cost 3 (by norm_num) (by norm_num)⟩
  rw [deposit_cost]
  norm_num

/-! ### Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias econS := Worlds.Gen3.econS
@[deprecated (since := "2026-12-11")] alias econS_badMinority := Worlds.Gen3.econS_badMinority
@[deprecated (since := "2026-12-11")] alias econS_value := Worlds.Gen3.econS_value
@[deprecated (since := "2026-12-11")] alias gen_one := Worlds.Gen3.gen_one
@[deprecated (since := "2026-12-11")] alias allocC := Worlds.Gen3.allocC
@[deprecated (since := "2026-12-11")] alias allocC_transfers := Worlds.Gen3.allocC_transfers

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias not_superior_of_regressive := Contract.not_superior_of_regressive
@[deprecated (since := "2026-12-11")] alias value_sub_eq := Contract.value_sub_eq
@[deprecated (since := "2026-12-11")] alias distWeight := Contract.distWeight
@[deprecated (since := "2026-12-11")] alias distWeight_nonneg := Contract.distWeight_nonneg
@[deprecated (since := "2026-12-11")] alias distWeight_spec := Contract.distWeight_spec
@[deprecated (since := "2026-12-11")] alias distWeight_antitone := Contract.distWeight_antitone
@[deprecated (since := "2026-12-11")] alias distWeight_id := Contract.distWeight_id
@[deprecated (since := "2026-12-11")] alias qov_nonneg := Lex.qov_nonneg
@[deprecated (since := "2026-12-11")] alias qov_zero_of_const := Lex.qov_zero_of_const
@[deprecated (since := "2026-12-11")] alias flexible_ge := Lex.flexible_ge
@[deprecated (since := "2026-12-11")] alias henry_bias := Lex.henry_bias

end Lex.CostBenefit

/-! ## Names moved (deprecated aliases, continued) -/

namespace Lex.CostBenefit

@[deprecated (since := "2026-12-11")] alias costlier_not_justified := Contract.costlier_not_justified

/-! ## The loss from a wrong price (from `Lex.Resources`) -/

/-- **The cost of a wrong price.** Where the social marginal cost of a unit is `m` (the cost of supplying it, the harm
it does, the scarcity value it takes from others) and the user faces the price `p`, its use `a - p` falls short of the
best use `a - m` by exactly `(p - m)²/2` of social surplus. Free water (`p = 0`), consumption subsidies, price caps
and support prices are all instances. -/
theorem misprice_loss (a m p : ℝ) :
    userW a m (a - m) - userW a m (a - p) = (p - m) ^ 2 / 2 := by
  unfold userW
  ring

/-- **The loss is strict wherever the price is wrong.** -/
theorem misprice_loss_pos {m p : ℝ} (h : p ≠ m) : 0 < (p - m) ^ 2 / 2 := by
  have hne : p - m ≠ 0 := sub_ne_zero.2 h
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) two_pos

end Lex.CostBenefit
