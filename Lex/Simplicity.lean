/-
Lex.Simplicity: simplicity of the law, derived from the veil as a corollary of efficiency (P6).
Imports `Lex.Axioms` only; what it needs of
`Lex.Courts` (the error model) is restated. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi
at once); where a result holds for fewer choosers, it says so.

TOOLS IN THE CORE: the optimisation tools (`IsBest`, `IsLargestBest`, the first-order and
crossing lemmas) moved to the core as `Lex.IsBest` etc. (deprecated aliases here); "progressive detail" is the core's
`Contract.ProgressiveChange` (an alias of `Contract.Regressive`, read from the simpler law to the detailed one).

The premise of the module: avoiding unnecessary complexity is a corollary of efficiency.

WHAT IS DERIVED
(a) Unnecessary complexity is never justified (every chooser; no premise). `Complexity` reads welfare as the law's
  effects (`gross`) less the costs of its complexity (`cost ≥ 0`: compliance, learning, administration, enforcement,
  the errors and abuse it invites). Every contract has such a reading (`Complexity.zero`), so it restricts nothing. If a
  feasible law has the same effects, costs no being more and some being less (`SimplerSame`), the more complex law is
  not justified: `unnecessary_complexity_never_justified` (from `Contract.Justified.efficient`, through
  `SimplerSame.paretoBetter`); `justified_not_unnecessarilyComplex`, `not_efficient_of_unnecessarilyComplex`. The
  simplest version of a justified law is justified (`justified_of_simplerWeak`).
(b) Necessary complexity: Kaplow's trade-off (Kaplow 1992, "Rules versus Standards"; 1995, "A Model of the Optimal
  Complexity of Legal Rules"). `Detail C l l'`: `l'` is `l` with a more detailed rule, adding an accuracy gain and a
  complexity cost, `accuracy` and `burden` their expectations behind the veil.
  - Utilitarian, exactly: the utilitarian prefers the detail iff its expected accuracy gain is at least its expected
    cost (`Detail.util_prefers_iff`; strictly, `util_strict_iff`). Whatever the incidence, detail worth its cost is
    never beaten by its omission, nor its omission by detail not worth its cost (`not_superior_simpler`,
    `not_superior_detailed`).
  - Every chooser, progressive detail (its cost does not fall on those its accuracy protects: going back to the simpler
    law is `Contract.Regressive` at some level, the pattern of `Lex.Checks` and `Lex.Courts`): the detailed law is
    superior iff its accuracy gain is at least its cost (`Detail.superior_iff`), and it is never rejected for its
    omission (`not_superior_simpler_of_progressive`). With these two laws alone, the detailed law is always justified
    and the simpler one exactly when the detail is not worth its cost (`Detail.two_laws_progressive`).
  - Every chooser, regressive detail (its cost falls on beings no better off than those it benefits): the simpler law is
    superior iff the accuracy gain is at most the cost (`Detail.simpler_superior_iff`, `two_laws_regressive`,
    `not_superior_detailed_of_regressive`).
  - The optimal level of detail (`Ladder`: rules `lvl 0, lvl 1, …`, each one step more detailed), utilitarian: under
    diminishing returns (`Ladder.Diminishing`) the best level is where the marginal accuracy gain falls to the marginal
    cost (`Ladder.best_of_crossing`); it is interior when the first step is worth its cost and the last is not
    (`Ladder.best_interior`, `exists_interior_best`). Every chooser: the veil puts a floor under detail below which
    every level is beaten by the next (`Ladder.not_justified_below`, progressive steps worth their cost) and a ceiling
    over regressive detail (`Ladder.not_justified_above`).
  - Detail that buys no accuracy is (a) again (`Detail.paretoBetter_of_no_gain`).
(c) Complexity and bad actors (G). `Loopholes`: each branch of level `n` lets an actor, if bad, harm others, and the
  harm rises with the level (more branches, more loopholes); what the exploiter gains is malice, not counted. Under G2
  (every actor bad with the same chance `p`) the expected exploitation is `p` times the loopholes
  (`Loopholes.expected_exploit`), so each further branch adds `p` times the loopholes it opens to the cost side of (b)
  (`step_value`, `step_exploit`), strictly whenever it opens any (`step_exploit_pos`, from `Contract.pBad_pos`).
  Utilitarian: the optimal complexity is lower under G than without bad actors (`Loopholes.lower`, `best_le`) and the
  lower the likelier bad actors are (`simpler_when_likelier`; `p = 0` is the world without them). Every chooser: a
  branch that adds nothing is rejected even if it costs nothing to keep, since by G2 its exploiter is bad in some state
  (`useless_branch_rejected`).
(d) Complexity and courts. `CourtErrors` restates `Lex.Courts`' error model: a wrong decision costs the being its stake;
  complexity raises the error rate (errors nest; `errRate_mono`). Utilitarian: every step of detail is worth no more
  than if errors stayed at the simplest rule's (`CourtErrors.step_le`: rising errors lower the value of the accuracy the
  detail buys), and the optimal complexity is lower (`CourtErrors.lower`, `best_le`). Every chooser: detail that adds
  nothing but errors is rejected (`Drag.not_justified_of_useless`).
  (c) and (d) share `Drag` (a base less a drag that rises with detail) and the discrete monotone comparative statics of
  section 0 (`sub_lt_of_isLargestBest`, `le_of_isBest_sub`: a form of Topkis's theorem).
(e) Dead provisions (every chooser; no premise). A provision whose deletion leaves every being's welfare apart from
  complexity costs unchanged and saves some being something (`Dead`) is never in force in a justified law
  (`justified_no_dead`); deleting it is feasible and superior (`delete_dead`); it is not suitable (`Dead.not_suitable`),
  so no proportionate law has one (`proportionateV_no_dead`). One that does nothing and costs nothing may stay or go
  (`justified_delete_of_same`).

PREMISES, NEEDED AND CONSISTENT (models built by `Models.mk`: two individuals, two states, every axiom of Lex.Axioms)
- (a) needs no premise beyond its hypothesis, and each clause of `SimplerSame` is needed: the same effects
  (`ModelA.effects_needed`), no more costly for anyone (`ModelA.shift_needed`), strictly less costly for someone
  (`ModelA.strict_needed`), feasibility (`ModelA.feasible_needed`). Consistent: `ModelA.complex_rejected`,
  `ModelA.simple_justified`.
- (b) Progressive incidence is needed for every chooser (`ModelB1.progressive_needed`, `ModelB1.not_progressive`: a
  detail worth its cost whose cost falls on the being it fails to protect; the simple rule stays justified). It is
  consistent with diminishing returns and an interior optimum (`ModelB2`: `diminishing`, `best`, `interior`,
  `progressive`; `justified_iff`: of the levels 0–3 exactly 2 and 3 are justified). Diminishing returns are needed for
  the first-order condition to suffice (`foc_needs_diminishing`).
- (c) `Loopholes` is consistent (`ModelC`: without bad actors the best level is 2, `honest_best`; under G it is 1,
  `G_best`; level 3 is rejected by every chooser, `three_rejected`). The rising drag is needed (`rising_drag_needed`:
  detail that closes loopholes can raise the best level).
- (d) `CourtErrors` is consistent (`ModelD`: `errRate_rises`; with errors held fixed the best level is 2, `fixed_best`;
  with rising errors it is 1, `rising_best`). Rising errors are needed (`rising_drag_needed`).
- (e) Consistent: `ModelE.dead_rejected`.

NOT DERIVABLE, AND THE SUGGESTED PRIORITY RULE
- The exact level of detail, for every chooser. The veil fixes a floor (below the first progressive step not worth its
  cost) and, for regressive detail, a ceiling; in between it is silent: progressive detail beyond the utilitarian
  optimum stays justified, since risk-averse choosers want it (`ModelB2.three_justified`). Where the incidence is mixed
  (the cost falls on those the detail fails to protect), not even the floor is derived (`ModelB1`).
- That the optimal complexity is lower under G (c) or with rising errors (d) is derived for the utilitarian chooser;
  for every chooser only for branches or detail that add nothing. A drag moves the distribution of welfare, so other
  choosers' rankings of the levels in between can move either way.
- Suggested priority rule: below the veil, a DEFAULT for the legislature (not a cascade step): among the levels of
  detail the contract does not reject, the least detailed. Reason: it never overrides the veil, and in the ladder models
  it is the utilitarian optimum (`Ladder.not_justified_below`, `Ladder.util_best`, `ModelB2.justified_iff`), so the cost
  of complexity, borne by everyone who must learn the law, stays as low as the contract allows.
-/
import Lex.Axioms

open Finset Filter

namespace Lex.Simplicity

variable {W : World} {C : Contract W}

/-! ## 0. Tools: the utilitarian count, and the best level of detail -/

/-- **The utilitarian count of a profile on a finite set of beings.** For a profile `f` (a number for every being in
every state) and a finite set `A` of beings: `∑ₛ ∑_{b ∈ A} prob s · chance b · f s b`, what the utilitarian chooser
counts of `f` among the beings of `A`. -/
noncomputable def uval (C : Contract W) (A : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ A, C.prob s * C.chance b * f s b

/-- The count of a difference is the difference of the counts. -/
theorem uval_sub (A : Finset W.Being) (f g : C.State → W.Being → ℝ) :
    uval C A (fun s b => f s b - g s b) = uval C A f - uval C A g := by
  unfold uval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- A profile no lower everywhere has a count no lower. -/
theorem uval_le (A : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b ≤ g s b) :
    uval C A f ≤ uval C A g :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h s b) (Contract.weight_pos s b).le

/-- Profiles that agree everywhere have the same count. -/
theorem uval_congr (A : Finset W.Being) {f g : C.State → W.Being → ℝ} (h : ∀ s b, f s b = g s b) :
    uval C A f = uval C A g := by
  simp only [uval, h]

/-- Every long enough horizon covers a finite set of beings. -/
theorem eventually_covers (A : Finset W.Being) : ∀ᶠ T in atTop, A ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨A.sup W.gen, fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

/-- **The utilitarian's value difference is a difference of counts.** If two laws give every being outside the
finite set `A` the same welfare, then over every horizon that covers `A` the utilitarian chooser's value difference
between them is the difference of their counts on `A`. -/
theorem value_id_sub {l l' : C.Law} (A : Finset W.Being)
    (hout : ∀ s b, b ∉ A → C.welfare l s b = C.welfare l' s b) {T : ℕ} (hT : A ⊆ W.upto T) :
    C.value T id l - C.value T id l' = uval C A (C.welfare l) - uval C A (C.welfare l') := by
  rw [Contract.value_sub_eq_delta A hout id fun b hb => W.mem_upto.1 (hT hb), ← uval_sub]
  simp only [Contract.delta, uval, id]

/-! ### The best level of detail

`IsBest`, `IsLargestBest` and their lemmas (`exists_isLargestBest`, `sub_lt_of_isLargestBest`, `le_of_isBest_sub`,
`foc_of_isBest`, `isBest_of_crossing`, `isBest_interior`: pure arithmetic on levels `0, 1, 2, …`) moved to the core
(`Lex.IsBest`, …); the old names here are deprecated aliases. -/

/-! ## 1. (a) Unnecessary complexity is never justified (every chooser, no premise) -/

/-- **Complexity as costs borne by beings.** A reading of the contract's welfare as what a law gives a being apart
from the costs of its complexity (`gross`: the law's effects), less those costs (`cost ≥ 0`: complying with the law,
learning it, administering and enforcing it, and the errors and abuse its complexity invites). Every contract has such
a reading (`Complexity.zero`, all costs zero), so the structure restricts nothing: it names the part of welfare that
complexity costs. -/
structure Complexity (C : Contract W) where
  /-- What the law gives the being in the state apart from the costs of its complexity: the law's effects. -/
  gross : C.Law → C.State → W.Being → ℝ
  /-- What the law's complexity costs the being in the state. -/
  cost : C.Law → C.State → W.Being → ℝ
  cost_nonneg : ∀ l s b, 0 ≤ cost l s b
  welfare_eq : ∀ l s b, C.welfare l s b = gross l s b - cost l s b

/-- **Every contract has a reading with no complexity costs**: the decomposition is vocabulary, not a premise. -/
def Complexity.zero (C : Contract W) : Complexity C where
  gross := C.welfare
  cost _ _ _ := 0
  cost_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := (sub_zero _).symm

/-- **`l'` is a simpler law with the same effects as `l`**: it gives every being, in every state, the same apart from
complexity costs; its complexity costs no being more, in any state; and it costs some being less, in some state. -/
def SimplerSame (K : Complexity C) (l' l : C.Law) : Prop :=
  (∀ s b, K.gross l' s b = K.gross l s b) ∧ (∀ s b, K.cost l' s b ≤ K.cost l s b) ∧
    ∃ s b, K.cost l' s b < K.cost l s b

/-- **`l'` has the same effects as `l` and is no more costly for anyone**: `SimplerSame` without the strict part. -/
def SimplerWeak (K : Complexity C) (l' l : C.Law) : Prop :=
  (∀ s b, K.gross l' s b = K.gross l s b) ∧ ∀ s b, K.cost l' s b ≤ K.cost l s b

/-- **`l` is unnecessarily complex**: some feasible law is simpler with the same effects (`SimplerSame`). -/
def UnnecessarilyComplex (K : Complexity C) (l : C.Law) : Prop :=
  ∃ l' ∈ C.feasible, SimplerSame K l' l

variable {K : Complexity C} {l l' : C.Law}

/-- A law with the same effects and complexity costs no higher for anyone leaves no being worse off. -/
theorem SimplerWeak.welfare_le (h : SimplerWeak K l' l) (s : C.State) (b : W.Being) :
    C.welfare l s b ≤ C.welfare l' s b := by
  rw [K.welfare_eq, K.welfare_eq, h.1 s b]
  linarith [h.2 s b]

/-- A simpler law with the same effects is in particular no more costly for anyone. -/
theorem SimplerSame.toWeak (h : SimplerSame K l' l) : SimplerWeak K l' l := ⟨h.1, h.2.1⟩

/-- **A simpler law with the same effects is better for some being and worse for none.** -/
theorem SimplerSame.paretoBetter (h : SimplerSame K l' l) : C.ParetoBetter l' l := by
  refine ⟨h.toWeak.welfare_le, ?_⟩
  obtain ⟨s, b, hb⟩ := h.2.2
  exact ⟨s, b, by rw [K.welfare_eq, K.welfare_eq, h.1 s b]; linarith⟩

/-- **A simpler law with the same effects is superior** (every chooser weakly, the utilitarian strictly). -/
theorem SimplerSame.superior (h : SimplerSame K l' l) : C.Superior l' l :=
  Contract.superior_of_paretoBetter h.paretoBetter

/-- Every chooser weakly prefers a law with the same effects whose complexity costs no being more. -/
theorem SimplerWeak.prefers (h : SimplerWeak K l' l) : C.Prefers l' l :=
  Contract.prefers_of_le h.welfare_le

/-- **An unnecessarily complex law is wasteful**: it is not efficient (P6). -/
theorem not_efficient_of_unnecessarilyComplex (h : UnnecessarilyComplex K l) : ¬ C.Efficient l :=
  fun he => he (h.imp fun _ ⟨hl', hs⟩ => ⟨hl', hs.paretoBetter⟩)

/-- **(a) Unnecessary complexity is never justified** (every chooser; no premise). If a feasible law gives every
being, in every state, the same apart from the costs of complexity, and costs no being more and some being less, the
more complex law is rejected by the contract under the veil. It is a corollary of P6 (`Contract.Justified.efficient`):
the simpler law is better for some and worse for none. -/
theorem unnecessary_complexity_never_justified (h : UnnecessarilyComplex K l) : ¬ C.Justified l :=
  fun hj => not_efficient_of_unnecessarilyComplex h hj.efficient

/-- **(a), read forwards.** No justified law is unnecessarily complex, under any reading of complexity costs. -/
theorem justified_not_unnecessarilyComplex (hj : C.Justified l) (K : Complexity C) :
    ¬ UnnecessarilyComplex K l :=
  fun h => unnecessary_complexity_never_justified h hj

/-- **The simplest version of a justified law is justified.** A feasible law with the same effects as a justified law,
whose complexity costs no being more, is justified too. -/
theorem justified_of_simplerWeak (hj : C.Justified l) (hf : l' ∈ C.feasible) (h : SimplerWeak K l' l) :
    C.Justified l' :=
  ⟨hf, fun l'' h'' hs => hj.2 l'' h'' (Contract.superior_of_superior_of_prefers hs h.prefers)⟩

/-! ## 2. (b) Necessary complexity: Kaplow's trade-off

A more detailed rule classifies conduct more accurately (Kaplow 1992, "Rules versus Standards"; 1995, "A Model of the
Optimal Complexity of Legal Rules"): fewer errors in classifying conduct, better incentives and outcomes. It also costs
more to write, learn, apply and enforce. `Detail C l l'`: the law `l'` is `l` with more detail, adding an accuracy gain
and a complexity cost, both confined to a finite set of beings. -/

/-- **Added detail** (the premises of Kaplow's trade-off made concrete). The law `l'` is the law `l` with a more
detailed rule. In each state it adds to each being the accuracy gain `gain s b ≥ 0` (what the fewer errors in
classifying conduct are worth to the being, through better incentives and outcomes) and subtracts the complexity cost
`cost s b ≥ 0` (writing, learning, applying, enforcing the detail). All else is equal, and both are confined to the
finite set `affected`. -/
structure Detail (C : Contract W) (l l' : C.Law) where
  affected : Finset W.Being
  gain : C.State → W.Being → ℝ
  cost : C.State → W.Being → ℝ
  gain_nonneg : ∀ s b, 0 ≤ gain s b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  gain_out : ∀ s b, b ∉ affected → gain s b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0
  welfare_eq : ∀ s b, C.welfare l' s b = C.welfare l s b + gain s b - cost s b

/-- **Progressive detail is never rejected in favour of its omission** (every chooser): if going back from the more
detailed `l'` to the simpler `l` is regressive at `m` (those the detail protects at or below `m`, those who bear its
cost at or above) and the detail helps some being somewhere, the simpler law is not superior, whatever the detail
costs: the cautious chooser `min (·, m)` objects. Adding the detail is then a progressive change
(`Contract.ProgressiveChange C l l' m`, the core's name for this reading of `Regressive`). -/
theorem not_superior_simpler_of_progressive {m : ℝ} (hR : Contract.Regressive C l l' m) {s₀ : C.State}
    {b₀ : W.Being} (h₀ : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) : ¬ C.Superior l l' :=
  Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

/-- **Regressive detail is never required** (every chooser): if adding the detail (going from `l` to `l'`) is
regressive at `m` (its cost falls on beings at or below `m`, its benefits on beings at or above) and it costs some being
something somewhere, the more detailed law is not superior, however accurate. -/
theorem not_superior_detailed_of_regressive {m : ℝ} (hR : Contract.Regressive C l' l m) {s₀ : C.State}
    {b₀ : W.Being} (h₀ : C.welfare l' s₀ b₀ < C.welfare l s₀ b₀) : ¬ C.Superior l' l :=
  Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

namespace Detail

variable (D : Detail C l l')

/-- The detail's **expected accuracy gain** behind the veil (unnormalized): over the states and the beings one may
be. -/
noncomputable def accuracy : ℝ := uval C D.affected D.gain

/-- The detail's **expected complexity cost** behind the veil (unnormalized). -/
noncomputable def burden : ℝ := uval C D.affected D.cost

/-- Outside the beings it affects, the detail changes nothing. -/
theorem welfare_out {s : C.State} {b : W.Being} (hb : b ∉ D.affected) : C.welfare l s b = C.welfare l' s b := by
  rw [D.welfare_eq, D.gain_out s b hb, D.cost_out s b hb]
  ring

/-- The detail raises the utilitarian count on the affected beings by its accuracy gain less its cost. -/
theorem count_sub : uval C D.affected (C.welfare l') - uval C D.affected (C.welfare l) = D.accuracy - D.burden := by
  rw [← uval_sub, accuracy, burden, ← uval_sub]
  exact uval_congr _ fun s b => by rw [D.welfare_eq]; ring

/-- **The utilitarian value of the detail** is its expected accuracy gain less its expected cost, over every horizon
that covers the beings it affects. -/
theorem value_sub {T : ℕ} (hT : D.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l = D.accuracy - D.burden := by
  rw [value_id_sub D.affected (fun s b hb => (D.welfare_out hb).symm) hT, D.count_sub]

/-- Over every long enough horizon, the utilitarian value of the detail is its accuracy gain less its cost. -/
theorem eventually_value_sub : ∀ᶠ T in atTop, C.value T id l' - C.value T id l = D.accuracy - D.burden :=
  (eventually_covers D.affected).mono fun _ hT => D.value_sub hT

/-- The veil-weighted net gain of going back to the simpler law is the detail's cost less its accuracy gain. -/
theorem eventually_netGain : ∀ᶠ T in atTop, Contract.netGain C l l' T = D.burden - D.accuracy :=
  D.eventually_value_sub.mono fun T hT => by rw [← Contract.value_id_sub]; linarith

/-- The veil-weighted net gain of adding the detail is its accuracy gain less its cost. -/
theorem eventually_netGain' : ∀ᶠ T in atTop, Contract.netGain C l' l T = D.accuracy - D.burden :=
  D.eventually_value_sub.mono fun T hT => by rw [← Contract.value_id_sub]; exact hT

/-- **(b) The trade-off, utilitarian, exactly.** The utilitarian chooser weakly prefers the more detailed law (over
every long enough horizon) if and only if the detail's expected accuracy gain is at least its expected cost. -/
theorem util_prefers_iff : (∀ᶠ T in atTop, C.value T id l ≤ C.value T id l') ↔ D.burden ≤ D.accuracy := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_value_sub).exists
    linarith
  · intro h
    exact D.eventually_value_sub.mono fun T hT => by linarith

/-- **The strict form.** The utilitarian chooser strictly prefers the more detailed law if and only if its expected
accuracy gain exceeds its expected cost. -/
theorem util_strict_iff : (∀ᶠ T in atTop, C.value T id l < C.value T id l') ↔ D.burden < D.accuracy := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_value_sub).exists
    linarith
  · intro h
    exact D.eventually_value_sub.mono fun T hT => by linarith

/-- **Detail worth its cost is never beaten by its omission** (any incidence): if the expected accuracy gain exceeds
the expected cost, the simpler law is not superior (the utilitarian objects). -/
theorem not_superior_simpler (h : D.burden < D.accuracy) : ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id (D.util_strict_iff.2 h)

/-- **Detail not worth its cost never beats its omission** (any incidence): if the expected cost exceeds the expected
accuracy gain, the more detailed law is not superior (the utilitarian objects). -/
theorem not_superior_detailed (h : D.accuracy < D.burden) : ¬ C.Superior l' l :=
  Contract.not_superior_of_lt chooser_id (D.eventually_value_sub.mono fun T hT => by linarith)

/-- **(b) The trade-off, every chooser, for progressive detail.** Let the detail's cost not fall on those its accuracy
protects: going back from `l'` to the simpler `l` is regressive at some level `m` (`Contract.Regressive C l l' m`: those
the detail protects are at or below `m`, those who bear its cost at or above `m`; the pattern of `Lex.Checks` and
`Lex.Courts`), and the detail helps some being somewhere. Then the more detailed law is superior to the simpler one,
and the contract rejects the simpler law in its favour, if and only if the detail's expected accuracy gain is at least
its expected cost. (Adding such detail is a `Contract.ProgressiveChange C l l' m`.) -/
theorem superior_iff {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ↔ D.burden ≤ D.accuracy := by
  rw [Contract.superior_iff_of_regressive hR hg]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_netGain).exists
    linarith
  · intro h
    exact D.eventually_netGain.mono fun T hT => by linarith

/-- **(b) The trade-off, every chooser, for regressive detail.** Let the detail's cost fall on beings no better off
than those its accuracy benefits: adding it is regressive at some level `m` (`Contract.Regressive C l' l m`), and it
costs some being something somewhere. Then the simpler law is superior, and the contract rejects the detail, if and
only if its expected accuracy gain is at most its expected cost. -/
theorem simpler_superior_iff {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) : C.Superior l l' ↔ D.accuracy ≤ D.burden := by
  rw [Contract.superior_iff_of_regressive hR hc]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and D.eventually_netGain').exists
    linarith
  · intro h
    exact D.eventually_netGain'.mono fun T hT => by linarith

/-- **The simpler law is rejected when progressive detail is worth its cost** (every chooser; progressive: a
`Contract.ProgressiveChange C l l' m`). -/
theorem not_justified_simpler {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) (hw : D.burden ≤ D.accuracy) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf ((D.superior_iff hR hg).2 hw)

/-- **The detailed law is rejected when regressive detail is not worth its cost** (every chooser). -/
theorem not_justified_detailed {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) (hw : D.accuracy ≤ D.burden) (hf : l ∈ C.feasible) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hf ((D.simpler_superior_iff hR hc).2 hw)

/-- **(b) The veil's verdict between a simple rule and a progressive detailed one** (every chooser). Where the two
laws are the only feasible ones, the detail is progressive and helps some being somewhere: the detailed law is always
justified, and the simpler law is justified exactly when the detail's expected accuracy gain is below its expected
cost. So the contract requires the detail exactly when it is worth its cost, and otherwise leaves the choice open.
(Progressive: adding the detail is a `Contract.ProgressiveChange C l l' m`.) -/
theorem two_laws_progressive {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hg : ∃ s b, C.welfare l s b < C.welfare l' s b) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (htwo : ∀ x ∈ C.feasible, x = l ∨ x = l') :
    (C.Justified l ↔ D.accuracy < D.burden) ∧ C.Justified l' := by
  refine ⟨⟨fun hj => not_le.1 fun h => hj.2 l' hl' ((D.superior_iff hR hg).2 h), fun h => ⟨hl, fun x hx hs => ?_⟩⟩,
    ⟨hl', fun x hx hs => ?_⟩⟩
  · rcases htwo x hx with rfl | rfl
    · exact Contract.superior_irrefl _ hs
    · exact absurd ((D.superior_iff hR hg).1 hs) (not_le.2 h)
  · rcases htwo x hx with rfl | rfl
    · obtain ⟨s, b, h⟩ := hg
      exact not_superior_simpler_of_progressive hR h hs
    · exact Contract.superior_irrefl _ hs

/-- **(b) The veil's verdict between a simple rule and a regressive detailed one** (every chooser). Where the two laws
are the only feasible ones, the detail is regressive and costs some being something somewhere: the simpler law is
always justified, and the detailed law is justified exactly when its expected accuracy gain exceeds its expected
cost. -/
theorem two_laws_regressive {m : ℝ} (hR : Contract.Regressive C l' l m)
    (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (htwo : ∀ x ∈ C.feasible, x = l ∨ x = l') :
    (C.Justified l' ↔ D.burden < D.accuracy) ∧ C.Justified l := by
  refine ⟨⟨fun hj => not_le.1 fun h => hj.2 l hl ((D.simpler_superior_iff hR hc).2 h),
    fun h => ⟨hl', fun x hx hs => ?_⟩⟩, ⟨hl, fun x hx hs => ?_⟩⟩
  · rcases htwo x hx with rfl | rfl
    · exact absurd ((D.simpler_superior_iff hR hc).1 hs) (not_le.2 h)
    · exact Contract.superior_irrefl _ hs
  · rcases htwo x hx with rfl | rfl
    · exact Contract.superior_irrefl _ hs
    · obtain ⟨s, b, h⟩ := hc
      exact not_superior_detailed_of_regressive hR h hs

/-- **Detail that buys no accuracy is unnecessary complexity** (the link between (a) and (b)): if the detail gains no
being anything and costs some being something, the simpler law is better for some and worse for none. -/
theorem paretoBetter_of_no_gain (h0 : ∀ s b, D.gain s b = 0) (hc : ∃ s b, 0 < D.cost s b) :
    C.ParetoBetter l l' := by
  refine ⟨fun s b => by rw [D.welfare_eq, h0]; linarith [D.cost_nonneg s b], ?_⟩
  obtain ⟨s, b, h⟩ := hc
  exact ⟨s, b, by rw [D.welfare_eq, h0]; linarith⟩

end Detail

/-! ### The optimal level of detail: a ladder of rules -/

/-- **A ladder of detail** (Kaplow 1995): the laws `lvl 0, lvl 1, …`, each a rule one step more detailed than the
last. Step `n` (from `lvl n` to `lvl (n + 1)`) adds the accuracy gain `gain n s b ≥ 0` and the complexity cost
`cost n s b ≥ 0`; all else is equal, and every step is confined to the finite set `affected`. -/
structure Ladder (C : Contract W) where
  lvl : ℕ → C.Law
  affected : Finset W.Being
  gain : ℕ → C.State → W.Being → ℝ
  cost : ℕ → C.State → W.Being → ℝ
  gain_nonneg : ∀ n s b, 0 ≤ gain n s b
  cost_nonneg : ∀ n s b, 0 ≤ cost n s b
  gain_out : ∀ n s b, b ∉ affected → gain n s b = 0
  cost_out : ∀ n s b, b ∉ affected → cost n s b = 0
  welfare_succ : ∀ n s b, C.welfare (lvl (n + 1)) s b = C.welfare (lvl n) s b + gain n s b - cost n s b

namespace Ladder

variable (L : Ladder C)

/-- Step `n` of the ladder, as added detail. -/
def step (n : ℕ) : Detail C (L.lvl n) (L.lvl (n + 1)) where
  affected := L.affected
  gain := L.gain n
  cost := L.cost n
  gain_nonneg := L.gain_nonneg n
  cost_nonneg := L.cost_nonneg n
  gain_out := L.gain_out n
  cost_out := L.cost_out n
  welfare_eq := L.welfare_succ n

/-- The utilitarian count of level `n` on the affected beings. -/
noncomputable def U (n : ℕ) : ℝ := uval C L.affected (C.welfare (L.lvl n))

/-- Each step raises the count by its expected accuracy gain less its expected cost. -/
theorem U_succ (n : ℕ) : L.U (n + 1) - L.U n = (L.step n).accuracy - (L.step n).burden :=
  (L.step n).count_sub

/-- Outside the affected beings every level is alike. -/
theorem welfare_out (n : ℕ) {s : C.State} {b : W.Being} (hb : b ∉ L.affected) :
    C.welfare (L.lvl n) s b = C.welfare (L.lvl 0) s b := by
  induction n with
  | zero => rfl
  | succ k ih => rw [← ih]; exact ((L.step k).welfare_out hb).symm

/-- Over every horizon covering the affected beings, the utilitarian's value difference between two levels is the
difference of their counts. -/
theorem value_sub {T : ℕ} (hT : L.affected ⊆ W.upto T) (m n : ℕ) :
    C.value T id (L.lvl m) - C.value T id (L.lvl n) = L.U m - L.U n :=
  value_id_sub L.affected (fun s b hb => by rw [L.welfare_out m hb, L.welfare_out n hb]) hT

/-- **The utilitarian's optimal level of detail.** A best level of the count is, over every long enough horizon, at
least as good for the utilitarian chooser as every level up to `K`. -/
theorem util_best {K q : ℕ} (hq : IsBest L.U K q) :
    ∀ᶠ T in atTop, ∀ m ≤ K, C.value T id (L.lvl m) ≤ C.value T id (L.lvl q) :=
  (eventually_covers L.affected).mono fun T hT m hm => by
    have h1 := L.value_sub hT m q
    have h2 := hq.2 m hm
    linarith

/-- **Diminishing returns to detail** (Kaplow 1995): each further step of detail adds no more expected accuracy than
the one before, and costs no less. -/
def Diminishing : Prop :=
  Antitone (fun n => (L.step n).accuracy) ∧ Monotone (fun n => (L.step n).burden)

/-- Under diminishing returns the net value of the steps falls. -/
theorem net_antitone (hD : L.Diminishing) : Antitone fun n => L.U (n + 1) - L.U n := by
  intro a b hab
  show L.U (b + 1) - L.U b ≤ L.U (a + 1) - L.U a
  rw [L.U_succ, L.U_succ]
  have h1 : (L.step b).accuracy ≤ (L.step a).accuracy := hD.1 hab
  have h2 : (L.step a).burden ≤ (L.step b).burden := hD.2 hab
  linarith

/-- **(b) The optimal level of detail is where the marginal accuracy gain falls to the marginal cost** (utilitarian;
Kaplow's first-order condition, sufficient under diminishing returns). If the step into level `q` was worth its cost
and the step out of it is not, `q` is a best level among `0, …, K` (any `K ≥ q`). -/
theorem best_of_crossing (hD : L.Diminishing) {K q : ℕ} (hqK : q ≤ K)
    (hbefore : 0 < q → (L.step (q - 1)).burden ≤ (L.step (q - 1)).accuracy)
    (hat : (L.step q).accuracy ≤ (L.step q).burden) : IsBest L.U K q := by
  refine isBest_of_crossing (L.net_antitone hD) hqK (fun hq => ?_) ?_
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have h := L.U_succ k
    have h2 : (L.step k).burden ≤ (L.step k).accuracy := hbefore hq
    show L.U k ≤ L.U (k + 1)
    linarith
  · have h := L.U_succ q
    linarith

/-- **(b) The optimal level of detail is interior** (utilitarian). If the first step of detail is worth more than it
costs and the last feasible one (to `K`) costs more than it is worth, every best level lies strictly between `0` (the
crudest rule) and `K` (the most detailed). -/
theorem best_interior {K p : ℕ} (hK : 1 ≤ K) (hfirst : (L.step 0).burden < (L.step 0).accuracy)
    (hlast : (L.step (K - 1)).accuracy < (L.step (K - 1)).burden) (hp : IsBest L.U K p) : 0 < p ∧ p < K := by
  refine isBest_interior hK ?_ ?_ hp
  · have h : L.U 1 - L.U 0 = (L.step 0).accuracy - (L.step 0).burden := L.U_succ 0
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h := L.U_succ k
    have h2 : (L.step k).accuracy < (L.step k).burden := hlast
    show L.U (k + 1) < L.U k
    linarith

/-- **An interior optimum exists** under the same conditions: some level strictly between the crudest and the most
detailed rule is best. -/
theorem exists_interior_best {K : ℕ} (hK : 1 ≤ K) (hfirst : (L.step 0).burden < (L.step 0).accuracy)
    (hlast : (L.step (K - 1)).accuracy < (L.step (K - 1)).burden) : ∃ q, IsBest L.U K q ∧ 0 < q ∧ q < K := by
  obtain ⟨q, hq⟩ := exists_isLargestBest L.U K
  exact ⟨q, hq.1, L.best_interior hK hfirst hlast hq.1⟩

/-- **(b) Every chooser: the veil puts a floor under detail.** If every step below `q` is progressive (its cost does
not fall on those it protects), worth its cost, and helps some being somewhere, and the levels up to `q` are feasible,
then no level below `q` is justified: each is beaten by the next. -/
theorem not_justified_below {q : ℕ} (hfeas : ∀ n ≤ q, L.lvl n ∈ C.feasible)
    (hprog : ∀ n < q, ∃ m, Contract.Regressive C (L.lvl n) (L.lvl (n + 1)) m)
    (hworth : ∀ n < q, (L.step n).burden ≤ (L.step n).accuracy)
    (hgain : ∀ n < q, ∃ s b, C.welfare (L.lvl n) s b < C.welfare (L.lvl (n + 1)) s b)
    {n : ℕ} (hn : n < q) : ¬ C.Justified (L.lvl n) := by
  obtain ⟨m, hR⟩ := hprog n hn
  exact (L.step n).not_justified_simpler hR (hgain n hn) (hworth n hn) (hfeas (n + 1) hn)

/-- **(b) Every chooser: a ceiling over regressive detail.** If every step from `q` up to `K` is regressive (its cost
falls on beings no better off than those it benefits), not worth its cost, and costs some being something somewhere,
and the levels up to `K` are feasible, then no level above `q` (up to `K`) is justified: each is beaten by the one
below. -/
theorem not_justified_above {q K : ℕ} (hfeas : ∀ n ≤ K, L.lvl n ∈ C.feasible)
    (hreg : ∀ n, q ≤ n → n < K → ∃ m, Contract.Regressive C (L.lvl (n + 1)) (L.lvl n) m)
    (hnot : ∀ n, q ≤ n → n < K → (L.step n).accuracy ≤ (L.step n).burden)
    (hcost : ∀ n, q ≤ n → n < K → ∃ s b, C.welfare (L.lvl (n + 1)) s b < C.welfare (L.lvl n) s b)
    {n : ℕ} (hqn : q ≤ n) (hnK : n < K) : ¬ C.Justified (L.lvl (n + 1)) := by
  obtain ⟨m, hR⟩ := hreg n hqn hnK
  exact (L.step n).not_justified_detailed hR (hcost n hqn hnK) (hnot n hqn hnK) (hfeas n hnK.le)

end Ladder

/-! ## 3. A drag on detail: what (c) and (d) share

In (c) and (d) the welfare a level of detail gives is a base (what it would give without the effect studied) less a
drag that rises with the level: the exploitation of loopholes by bad actors, or the losses from courts' errors. A drag
that rises with detail lowers the value of every step of detail and moves the best level down. -/

/-- **A drag on detail.** Over the levels `lvl 0, lvl 1, …`, each being's welfare is a base less a drag, and the drag
rises (weakly) with the level. Outside the finite set `affected` every level is alike. -/
structure Drag (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  base : ℕ → C.State → W.Being → ℝ
  drag : ℕ → C.State → W.Being → ℝ
  drag_mono : ∀ n s b, drag n s b ≤ drag (n + 1) s b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = base n s b - drag n s b
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace Drag

variable {lvl : ℕ → C.Law} (D : Drag C lvl)

/-- The utilitarian count of the base at level `n`: the level's value without the drag. -/
noncomputable def Ub (n : ℕ) : ℝ := uval C D.affected (D.base n)

/-- The utilitarian count of the drag at level `n`. -/
noncomputable def Dg (n : ℕ) : ℝ := uval C D.affected (D.drag n)

/-- The utilitarian count of level `n` as it is. -/
noncomputable def U (n : ℕ) : ℝ := uval C D.affected (C.welfare (lvl n))

/-- A level's count is the count of its base less the count of its drag. -/
theorem U_eq (n : ℕ) : D.U n = D.Ub n - D.Dg n := by
  unfold U Ub Dg
  rw [← uval_sub]
  exact uval_congr _ fun s b => D.welfare_eq n s b

/-- The drag's count rises with the level. -/
theorem Dg_mono : Monotone D.Dg :=
  monotone_nat_of_le_succ fun n => uval_le _ fun s b => D.drag_mono n s b

/-- **A rising drag lowers the value of every step of detail** (utilitarian): each step is worth no more than it would
be without the drag. -/
theorem step_le (n : ℕ) : D.U (n + 1) - D.U n ≤ D.Ub (n + 1) - D.Ub n := by
  rw [D.U_eq, D.U_eq]
  have := D.Dg_mono (Nat.le_succ n)
  linarith

/-- Over every horizon covering the affected beings, the utilitarian's value difference between two levels is the
difference of their counts. -/
theorem value_sub {T : ℕ} (hT : D.affected ⊆ W.upto T) (m n : ℕ) :
    C.value T id (lvl m) - C.value T id (lvl n) = D.U m - D.U n :=
  value_id_sub D.affected (fun s b hb => by rw [D.welfare_out m s b hb, D.welfare_out n s b hb]) hT

/-- **A rising drag lowers the optimal level of detail** (utilitarian). If `q` is the largest best level without the
drag (among `0, …, K`), then with the drag every more detailed level up to `K` is strictly worse than `q` for the
utilitarian chooser, over every long enough horizon. -/
theorem lower {K q : ℕ} (hq : IsLargestBest D.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  (eventually_covers D.affected).mono fun T hT => by
    have h1 := D.value_sub hT m q
    have h2 := sub_lt_of_isLargestBest hq D.Dg_mono hqm hmK
    rw [D.U_eq, D.U_eq] at h1
    linarith

/-- With the drag, no level more detailed than the largest best level without it is superior to that level. -/
theorem not_superior_above {K q : ℕ} (hq : IsLargestBest D.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ¬ C.Superior (lvl m) (lvl q) :=
  Contract.not_superior_of_lt chooser_id (D.lower hq hqm hmK)

/-- **The best level with the drag is no higher than without it** (utilitarian). -/
theorem best_le {K p q : ℕ} (hp : IsBest D.U K p) (hq : IsLargestBest D.Ub K q) : p ≤ q := by
  refine le_of_isBest_sub (h := D.Dg) ⟨hp.1, fun m hm => ?_⟩ hq D.Dg_mono
  show D.Ub m - D.Dg m ≤ D.Ub p - D.Dg p
  rw [← D.U_eq, ← D.U_eq]
  exact hp.2 m hm

/-- **The drag can make the last step of detail not worth taking** (utilitarian): if the step into level `q` adds less
to the base than to the drag, level `q - 1` beats level `q`. -/
theorem lt_of_step {q : ℕ} (h : D.Ub q - D.Ub (q - 1) < D.Dg q - D.Dg (q - 1)) : D.U q < D.U (q - 1) := by
  rw [D.U_eq, D.U_eq]
  linarith

/-- **Detail that adds nothing but drag is rejected** (every chooser). If the step from level `n` to `n + 1` raises no
being's base in any state, and raises the drag on some being in some state, the more detailed law is not justified
(where level `n` is feasible): the simpler law is better for some and worse for none. -/
theorem not_justified_of_useless {n : ℕ} (huse : ∀ s b, D.base (n + 1) s b ≤ D.base n s b)
    (hrise : ∃ s b, D.drag n s b < D.drag (n + 1) s b) (hf : lvl n ∈ C.feasible) :
    ¬ C.Justified (lvl (n + 1)) := by
  refine Contract.not_justified_of_better hf (fun s b => ?_) ?_
  · rw [D.welfare_eq, D.welfare_eq]
    linarith [huse s b, D.drag_mono n s b]
  · obtain ⟨s, b, h⟩ := hrise
    exact ⟨s, b, by rw [D.welfare_eq, D.welfare_eq]; linarith [huse s b]⟩

end Drag

/-! ## 4. (c) Complexity and bad actors (G)

Every additional exception or branch is a potential loophole. Under G every actor is bad with the same chance `p`, and
nobody can tell which ex ante, so the law cannot open a branch to the good and close it to the bad: its provisions do
not depend on the state. A bad actor exploits every branch open to it. -/

open Classical in
/-- **Loopholes** (G made concrete for detail). Over the levels `lvl 0, lvl 1, …`, `honest n s b` is what level `n`
would give the being `b` in the state `s` if no one exploited its branches; `harm n a b ≥ 0` is the harm the actor `a`,
if bad, does to `b` through the branches of level `n` (its exploitation; what `a` gains from it is malice, which the
veil does not count). More branches, more loopholes: `harm` rises with the level. In each state every bad actor among
`actors` exploits every branch open to it, so the welfare is the honest welfare less the harm of the bad. Outside the
finite set `affected` every level is alike. -/
structure Loopholes (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  actors : Finset W.Being
  actor_mem : ∀ a ∈ actors, W.actor a
  honest : ℕ → C.State → W.Being → ℝ
  harm : ℕ → W.Being → W.Being → ℝ
  harm_nonneg : ∀ n a b, 0 ≤ harm n a b
  harm_mono : ∀ n a b, harm n a b ≤ harm (n + 1) a b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = honest n s b - ∑ a ∈ actors, if C.bad s a then harm n a b else 0
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace Loopholes

variable {lvl : ℕ → C.Law} (X : Loopholes C lvl)

open Classical in
/-- The harm done to `b` in the state `s` through the branches of level `n`: the harm of every actor that is bad
there. -/
noncomputable def exploit (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  ∑ a ∈ X.actors, if C.bad s a then X.harm n a b else 0

/-- The exploitation of the branches rises with the level. -/
theorem exploit_mono (n : ℕ) (s : C.State) (b : W.Being) : X.exploit n s b ≤ X.exploit (n + 1) s b :=
  Finset.sum_le_sum fun a _ => by
    split_ifs
    · exact X.harm_mono n a b
    · exact le_rfl

/-- Loopholes are a drag on detail: the honest welfare is the base, the exploitation the drag. -/
noncomputable def toDrag : Drag C lvl where
  affected := X.affected
  base := X.honest
  drag := X.exploit
  drag_mono := X.exploit_mono
  welfare_eq := X.welfare_eq
  welfare_out := X.welfare_out

/-- **The loopholes of level `n`**: the harm its branches would do, weighted by the victims' chances behind the veil, if
every actor exploited them. -/
noncomputable def potential (n : ℕ) : ℝ := ∑ a ∈ X.actors, ∑ b ∈ X.affected, C.chance b * X.harm n a b

/-- The loopholes rise with the level. -/
theorem potential_mono : Monotone X.potential :=
  monotone_nat_of_le_succ fun n => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (X.harm_mono n a b) (C.chance_pos b).le

open Classical in
/-- **G at work: the expected exploitation is `p` times the loopholes.** If every actor is bad with the chance `p` (G2:
the same for all, `Contract.bad_chance_eq`), the utilitarian count of the exploitation at level `n` is `p` times the
harm its branches would do if every actor exploited them. -/
theorem expected_exploit {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.Dg n = p * X.potential n := by
  calc X.toDrag.Dg n
      = ∑ s ∈ C.states, ∑ b ∈ X.affected, ∑ a ∈ X.actors,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := by
        simp only [Drag.Dg, uval, toDrag, exploit, Finset.mul_sum]
    _ = ∑ b ∈ X.affected, ∑ s ∈ C.states, ∑ a ∈ X.actors,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := Finset.sum_comm
    _ = ∑ b ∈ X.affected, ∑ a ∈ X.actors, ∑ s ∈ C.states,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ X.actors, ∑ b ∈ X.affected, ∑ s ∈ C.states,
          C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0) := Finset.sum_comm
    _ = ∑ a ∈ X.actors, ∑ b ∈ X.affected, p * (C.chance b * X.harm n a b) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
        have h := Contract.sum_ite_bad (C := C) a (X.harm n a b) 0
        rw [hp a ha] at h
        calc ∑ s ∈ C.states, C.prob s * C.chance b * (if C.bad s a then X.harm n a b else 0)
            = C.chance b * ∑ s ∈ C.states, C.prob s * (if C.bad s a then X.harm n a b else 0) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ => by ring
          _ = p * (C.chance b * X.harm n a b) := by rw [h]; ring
    _ = p * X.potential n := by simp only [potential, Finset.mul_sum]

/-- Under G2 every two actors are bad with the same chance. -/
theorem pBad_eq {a₀ : W.Being} (ha₀ : a₀ ∈ X.actors) : ∀ a ∈ X.actors, Contract.pBad C a = Contract.pBad C a₀ :=
  fun a ha => C.bad_chance_eq a a₀ (X.actor_mem a ha) (X.actor_mem a₀ ha₀)

/-- **(c) Each further branch raises the cost side of the trade-off by `p` times the loopholes it opens** (G). The
expected exploitation added by the step from level `n` to `n + 1` is `p` times the rise in the loopholes. -/
theorem step_exploit {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.Dg (n + 1) - X.toDrag.Dg n = p * (X.potential (n + 1) - X.potential n) := by
  rw [X.expected_exploit hp, X.expected_exploit hp]
  ring

/-- **(c) Under G a branch that opens a loophole always costs something in expectation**: if the loopholes rise at the
step from `n` to `n + 1` and there is an actor, the expected exploitation rises strictly, since every actor is bad with
a positive chance (G2). -/
theorem step_exploit_pos {a₀ : W.Being} (ha₀ : a₀ ∈ X.actors) {n : ℕ} (hpot : X.potential n < X.potential (n + 1)) :
    X.toDrag.Dg n < X.toDrag.Dg (n + 1) := by
  have h := X.step_exploit (X.pBad_eq ha₀) n
  have hpos := mul_pos (Contract.pBad_pos (C := C) (X.actor_mem a₀ ha₀)) (sub_pos.2 hpot)
  linarith

/-- **(c) The cost side of the trade-off, under G, exactly** (utilitarian). The value of the step from level `n` to
`n + 1` is its honest value (what it would add if no one exploited the branches: accuracy gain less complexity cost)
less `p` times the loopholes it opens. -/
theorem step_value {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.U (n + 1) - X.toDrag.U n =
      (X.toDrag.Ub (n + 1) - X.toDrag.Ub n) - p * (X.potential (n + 1) - X.potential n) := by
  rw [Drag.U_eq, Drag.U_eq]
  have := X.step_exploit hp n
  linarith

/-- The loopholes are never negative. -/
theorem potential_nonneg (n : ℕ) : 0 ≤ X.potential n :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (C.chance_pos b).le (X.harm_nonneg n a b)

/-- **(c) The likelier bad actors are, the simpler the law** (utilitarian; monotone comparative statics in `p`). Value
each level at its honest value less `p` times its loopholes. If `p ≤ p'`, every best level at `p'` is at most the
largest best level at `p`. With `p = 0` (the levels as they would be without bad actors) and `p'` the actors' chance of
being bad, this is "the optimal complexity is lower under G than without bad actors" (the values at `p'` are the
values under G, `expected_exploit`). -/
theorem simpler_when_likelier {p p' : ℝ} (hpp : p ≤ p') {K q r : ℕ}
    (hq : IsLargestBest (fun n => X.toDrag.Ub n - p * X.potential n) K q)
    (hr : IsBest (fun n => X.toDrag.Ub n - p' * X.potential n) K r) : r ≤ q := by
  refine le_of_isBest_sub (h := fun n => (p' - p) * X.potential n) ⟨hr.1, fun m hm => ?_⟩ hq
    fun a b hab => mul_le_mul_of_nonneg_left (X.potential_mono hab) (sub_nonneg.2 hpp)
  have := hr.2 m hm
  simp only at this ⊢
  linarith

/-- **The values under G are the honest values less `p` times the loopholes.** -/
theorem U_eq_sub {p : ℝ} (hp : ∀ a ∈ X.actors, Contract.pBad C a = p) (n : ℕ) :
    X.toDrag.U n = X.toDrag.Ub n - p * X.potential n := by
  rw [Drag.U_eq, X.expected_exploit hp]

/-- **(c) Under G each step of detail is worth less than it would be without bad actors** (utilitarian): its value is
at most its honest value (`honest`, what it would be worth if no one exploited the branches). -/
theorem step_le (n : ℕ) : X.toDrag.U (n + 1) - X.toDrag.U n ≤ X.toDrag.Ub (n + 1) - X.toDrag.Ub n :=
  X.toDrag.step_le n

/-- **(c) Under G the optimal complexity is lower than without bad actors** (utilitarian). If `q` is the largest best
level of the honest values (what the levels would be worth without bad actors), then under G every more detailed level
up to `K` is strictly worse than `q` for the utilitarian chooser. -/
theorem lower {K q : ℕ} (hq : IsLargestBest X.toDrag.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  X.toDrag.lower hq hqm hmK

/-- **(c) The best level under G is no higher than without bad actors** (utilitarian). -/
theorem best_le {K p q : ℕ} (hp : IsBest X.toDrag.U K p) (hq : IsLargestBest X.toDrag.Ub K q) : p ≤ q :=
  X.toDrag.best_le hp hq

/-- **(c) A branch that adds nothing is rejected under G, even if it costs nothing to keep** (every chooser). If the
step from level `n` to `n + 1` raises no being's honest welfare in any state, but lets some actor `a`, if bad, harm
some being `b` more, then the more detailed law is not justified (where level `n` is feasible): by G2, `a` is bad in
some state, and there the branch is exploited. -/
theorem useless_branch_rejected {n : ℕ} (huse : ∀ s b, X.honest (n + 1) s b ≤ X.honest n s b) {a b : W.Being}
    (ha : a ∈ X.actors) (hab : X.harm n a b < X.harm (n + 1) a b) (hf : lvl n ∈ C.feasible) :
    ¬ C.Justified (lvl (n + 1)) := by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) (X.actor_mem a ha)
  refine X.toDrag.not_justified_of_useless huse ⟨s, b, ?_⟩ hf
  show X.exploit n s b < X.exploit (n + 1) s b
  unfold exploit
  refine Finset.sum_lt_sum (fun a' _ => ?_) ⟨a, ha, ?_⟩
  · split_ifs
    · exact X.harm_mono n a' b
    · exact le_rfl
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact hab

end Loopholes

/-! ## 5. (d) Complexity and courts

Restated from `Lex.Courts` (not imported): a court decides a being's case rightly or wrongly; a wrong decision costs
the being a loss. Here the error depends on the law's complexity: a court that errs in applying a simpler rule errs in
applying a more complex one too (errors nest), so the rate of wrong decisions rises with complexity. -/

open Classical in
/-- **Courts' errors under a ladder of detail** (`Lex.Courts`' error model, restated). At level `n` the court decides
the case of the being `b` in the state `s` wrongly when `wrong n s b`. Decided rightly, the rule of level `n` gives
`acc n b` (its accuracy at work: more detail classifies conduct better, so `acc` rises with `n`); decided wrongly, it
gives `-loss b`, no more than a right decision (`acc 0 b + loss b ≥ 0`, the stake). `cost` is the complexity cost.
Complexity raises errors: a case decided wrongly at level `n` is decided wrongly at `n + 1` (`wrong_mono`). Outside
the finite set `affected` every level is alike. -/
structure CourtErrors (C : Contract W) (lvl : ℕ → C.Law) where
  affected : Finset W.Being
  acc : ℕ → W.Being → ℝ
  loss : W.Being → ℝ
  cost : ℕ → C.State → W.Being → ℝ
  wrong : ℕ → C.State → W.Being → Prop
  wrong_mono : ∀ n s b, wrong n s b → wrong (n + 1) s b
  acc_mono : ∀ n b, acc n b ≤ acc (n + 1) b
  stake_nonneg : ∀ b, 0 ≤ acc 0 b + loss b
  welfare_eq : ∀ n s b, C.welfare (lvl n) s b = (if wrong n s b then -loss b else acc n b) - cost n s b
  welfare_out : ∀ n s b, b ∉ affected → C.welfare (lvl n) s b = C.welfare (lvl 0) s b

namespace CourtErrors

variable {lvl : ℕ → C.Law} (E : CourtErrors C lvl)

/-- A case decided wrongly at a level is decided wrongly at every more complex level. -/
theorem wrong_of_le {n n' : ℕ} (h : n ≤ n') {s : C.State} {b : W.Being} (hw : E.wrong n s b) :
    E.wrong n' s b := by
  induction n', h using Nat.le_induction with
  | base => exact hw
  | succ k _ ih => exact E.wrong_mono k s b ih

/-- The value of a right decision rises with the level of detail. -/
theorem acc_le {n n' : ℕ} (h : n ≤ n') (b : W.Being) : E.acc n b ≤ E.acc n' b :=
  monotone_nat_of_le_succ (fun k => E.acc_mono k b) h

/-- The stake is never negative at any level: a wrong decision is never better than a right one. -/
theorem stake_nonneg' (n : ℕ) (b : W.Being) : 0 ≤ E.acc n b + E.loss b := by
  have := E.acc_le (Nat.zero_le n) b
  linarith [E.stake_nonneg b]

open Classical in
/-- **The rate of wrong decisions** in `b`'s case at level `n` (unnormalized). -/
noncomputable def errRate (n : ℕ) (b : W.Being) : ℝ := ∑ s ∈ C.states with E.wrong n s b, C.prob s

open Classical in
/-- **Complexity raises the courts' error rate.** -/
theorem errRate_mono (b : W.Being) : Monotone fun n => E.errRate n b :=
  monotone_nat_of_le_succ fun n => Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, E.wrong_mono n s b (Finset.mem_filter.1 hs).2⟩)
    (fun s _ _ => (C.prob_pos s).le)

open Classical in
/-- What level `n` would give if the courts erred no more than under the simplest rule (level 0). -/
noncomputable def base (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  (if E.wrong 0 s b then -E.loss b else E.acc n b) - E.cost n s b

open Classical in
/-- What the errors added by complexity cost: the stake of every case decided wrongly at level `n` but rightly at
level 0. -/
noncomputable def drag (n : ℕ) (s : C.State) (b : W.Being) : ℝ :=
  if E.wrong n s b ∧ ¬ E.wrong 0 s b then E.acc n b + E.loss b else 0

/-- A level's welfare is its base (errors as under the simplest rule) less the cost of the errors complexity adds. -/
theorem welfare_eq_drag (n : ℕ) (s : C.State) (b : W.Being) :
    C.welfare (lvl n) s b = E.base n s b - E.drag n s b := by
  rw [E.welfare_eq]
  unfold base drag
  by_cases h0 : E.wrong 0 s b
  · rw [ite_eq_left (E.wrong_of_le (Nat.zero_le n) h0), ite_eq_left h0, ite_eq_right fun h => h.2 h0]
    ring
  · by_cases hn : E.wrong n s b
    · rw [ite_eq_left hn, ite_eq_right h0, ite_eq_left ⟨hn, h0⟩]
      ring
    · rw [ite_eq_right hn, ite_eq_right h0, ite_eq_right fun h => hn h.1]
      ring

/-- The cost of the errors complexity adds rises with the level. -/
theorem drag_mono (n : ℕ) (s : C.State) (b : W.Being) : E.drag n s b ≤ E.drag (n + 1) s b := by
  unfold drag
  by_cases h : E.wrong n s b ∧ ¬ E.wrong 0 s b
  · rw [ite_eq_left h, ite_eq_left ⟨E.wrong_mono n s b h.1, h.2⟩]
    linarith [E.acc_mono n b]
  · rw [ite_eq_right h]
    split_ifs
    · exact E.stake_nonneg' (n + 1) b
    · exact le_rfl

/-- Courts' errors are a drag on detail: the base is the law with errors as under the simplest rule. -/
noncomputable def toDrag : Drag C lvl where
  affected := E.affected
  base := E.base
  drag := E.drag
  drag_mono := E.drag_mono
  welfare_eq := E.welfare_eq_drag
  welfare_out := E.welfare_out

/-- **(d) Errors that rise with complexity lower the value of the law's accuracy** (utilitarian): every step of
detail is worth no more than it would be if the courts erred no more than under the simplest rule. -/
theorem step_le (n : ℕ) : E.toDrag.U (n + 1) - E.toDrag.U n ≤ E.toDrag.Ub (n + 1) - E.toDrag.Ub n :=
  E.toDrag.step_le n

/-- **(d) Errors that rise with complexity lower the optimal complexity** (utilitarian): every level more detailed
than the largest best level with errors held at the simplest rule's is strictly worse. -/
theorem lower {K q : ℕ} (hq : IsLargestBest E.toDrag.Ub K q) {m : ℕ} (hqm : q < m) (hmK : m ≤ K) :
    ∀ᶠ T in atTop, C.value T id (lvl m) < C.value T id (lvl q) :=
  E.toDrag.lower hq hqm hmK

/-- **(d) The best level with rising errors is no higher than with errors held fixed** (utilitarian). -/
theorem best_le {K p q : ℕ} (hp : IsBest E.toDrag.U K p) (hq : IsLargestBest E.toDrag.Ub K q) : p ≤ q :=
  E.toDrag.best_le hp hq

end CourtErrors

/-! ## 6. (e) Dead provisions -/

/-- **A dead provision.** The measure `m` of the law `l` does nothing and costs something to keep: deleting it
(`C.without l m`) leaves every being's welfare apart from complexity costs unchanged, costs no being more, and saves
some being something in some state. -/
def Dead (K : Complexity C) (l : C.Law) (m : C.Measure) : Prop := SimplerSame K (C.without l m) l

/-- Deleting a dead provision is superior. -/
theorem Dead.superior {m : C.Measure} (h : Dead K l m) : C.Superior (C.without l m) l :=
  SimplerSame.superior h

/-- **A dead provision is not suitable** (P2): nobody is better off with it than without it. -/
theorem Dead.not_suitable {m : C.Measure} (h : Dead K l m) : ¬ Contract.Suitable C l m := by
  rintro ⟨s, b, hb⟩
  exact absurd (SimplerWeak.welfare_le (SimplerSame.toWeak h) s b) (not_le.2 hb)

/-- **(e) The veil requires deleting dead provisions** (every chooser; no premise). No justified law has a provision in
force that does nothing and costs something to keep: the law without it is feasible and superior. -/
theorem justified_no_dead (hj : C.Justified l) (K : Complexity C) (m : C.Measure) (hm : C.inForce l m) :
    ¬ Dead K l m :=
  fun hd => hj.2 _ (C.without_feasible l m hj.1 hm) hd.superior

/-- **Deleting a dead provision**: from any feasible law with a dead provision in force, the law without it is feasible
and superior. -/
theorem delete_dead (hl : l ∈ C.feasible) {m : C.Measure} (hm : C.inForce l m) (hd : Dead K l m) :
    C.without l m ∈ C.feasible ∧ C.Superior (C.without l m) l :=
  ⟨C.without_feasible l m hl hm, hd.superior⟩

/-- **A proportionate law has no dead provision** (P2, derived form): every measure in force is suitable. -/
theorem proportionateV_no_dead (hp : C.ProportionateV l) (K : Complexity C) (m : C.Measure) (hm : C.inForce l m) :
    ¬ Dead K l m :=
  fun hd => hd.not_suitable (hp m hm).1

/-- **A provision that does nothing and costs nothing may stay or go**: if deleting it changes no being's welfare, the
law without it is justified whenever the law is (and conversely, `Contract.justified_congr`). -/
theorem justified_delete_of_same (hj : C.Justified l) {m : C.Measure} (hm : C.inForce l m)
    (h : ∀ s b, C.welfare (C.without l m) s b = C.welfare l s b) : C.Justified (C.without l m) :=
  Contract.justified_congr hj (C.without_feasible l m hj.1 hm) h

/-- **Diminishing returns are needed for the first-order condition to suffice.** Without them, a level into which the
step raised the value and out of which the next step lowers it need not be best: `0, 1, 0, 5`. -/
theorem foc_needs_diminishing :
    ∃ g : ℕ → ℝ, g 0 ≤ g 1 ∧ g 2 ≤ g 1 ∧ ¬ IsBest g 3 1 :=
  ⟨fun n => if n = 3 then 5 else if n = 1 then 1 else 0, by norm_num, by norm_num,
    fun h => by have := h.2 3 le_rfl; norm_num at this⟩

/-- **The rising drag is needed** (premise of (c) and (d)): a drag that falls with detail (detail that closes
loopholes, or makes courts err less) can raise the best level. Values `0, -1` without it, the drag `2, 0`: the best
level moves from 0 to 1. -/
theorem rising_drag_needed :
    ∃ g h : ℕ → ℝ, Antitone h ∧ IsLargestBest g 1 0 ∧ IsBest (fun n => g n - h n) 1 1 := by
  refine ⟨fun n => if n = 0 then 0 else -1, fun n => if n = 0 then 2 else 0, ?_, ⟨⟨le_rfl.trans zero_le_one,
    fun m hm => ?_⟩, fun m h1 h2 => ?_⟩, ⟨le_rfl, fun m hm => ?_⟩⟩
  · intro a b hab
    simp only
    split_ifs <;> first | omega | norm_num
  · interval_cases m <;> norm_num
  · interval_cases m
    norm_num
  · interval_cases m <;> norm_num

/-! ## 7. Models: every premise consistent, and the premises needed

The models are contracts over a world of two individuals (`Models.world`), with two states (in each, one of them is
bad), built by `Models.mk` so that every axiom of `Lex.Axioms` holds. -/

namespace Models

open Classical

/-- Two individuals of the present generation on Earth, both actors and parties to the contract; no legal
entities. -/
abbrev world : World where
  Being := Fin 2
  Entity := Empty
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := show Substrate.body = Substrate.body from rfl
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party _ h := by cases h
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- Every horizon covers both individuals. -/
theorem upto_eq (T : ℕ) : world.upto T = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le T)

/-- **The model builder.** A contract over `world` with the laws `L` and the feasible laws `F`; two states, each of
weight 1, in state `s` the individual `s` bad and the other good (G1, G2); chance and standing 1 for each individual;
welfare `w ≤ 0`, read as minus a suffering; one kind of measure, in force in `l` when `inF l`, whose deletion turns `l`
into `wo l`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev mk (L : Type) (F : Set L) (w : L → Fin 2 → Fin 2 → ℝ) (hw : ∀ l s b, w l s b ≤ 0)
    (inF : L → Prop) (wo : L → L) (hwo : ∀ l, l ∈ F → inF l → wo l ∈ F) : Contract world where
  Law := L
  feasible := F
  State := Fin 2
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, by fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, ⟨b + 1, by fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split x := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨x, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s b := w l s b
  suffering l s b := -w l s b
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg l s b := by show 0 ≤ -w l s b; linarith [hw l s b]
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num [filter_true]
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce l _ := inF l
  without l _ := wo l
  without_feasible l _ hl hm := hwo l hl hm
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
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

/-- A law's worth to a chooser in a built model. -/
theorem value_mk {L : Type} {F : Set L} {w : L → Fin 2 → Fin 2 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}
    {inF : L → Prop} {wo : L → L} {hwo : ∀ l, l ∈ F → inF l → wo l ∈ F} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk L F w hw inF wo hwo).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) := by
  simp [Contract.value, upto_eq]

/-- The utilitarian count of a profile on both individuals, in a built model. -/
theorem uval_mk {L : Type} {F : Set L} {w : L → Fin 2 → Fin 2 → ℝ} {hw : ∀ l s b, w l s b ≤ 0}
    {inF : L → Prop} {wo : L → L} {hwo : ∀ l, l ∈ F → inF l → wo l ∈ F} (f : Fin 2 → Fin 2 → ℝ) :
    uval (mk L F w hw inF wo hwo) univ f = ∑ s : Fin 2, ∑ b : Fin 2, f s b := by
  simp [uval]

/-! ### Model A: (a) consistent, and each clause of "simpler with the same effects" needed -/

namespace ModelA

/-- Four laws for one purpose: `complex` (a complex rule), `simple` (a simpler rule with the same effects), `shifted`
(the same effects, complexity costs lower in total but higher for one individual), `crude` (no complexity cost, but it
misclassifies one individual's conduct in one state). -/
inductive Law
  | complex
  | simple
  | shifted
  | crude
  deriving DecidableEq

open Law

/-- What each law gives apart from complexity costs. -/
noncomputable def gross : Law → Fin 2 → Fin 2 → ℝ
  | crude, s, b => if s = 0 ∧ b = 0 then -3 else 0
  | _, _, _ => 0

/-- What each law's complexity costs. -/
noncomputable def cost : Law → Fin 2 → Fin 2 → ℝ
  | complex, _, _ => 1
  | simple, _, _ => 0
  | shifted, _, b => if b = 1 then 3 / 2 else 0
  | crude, _, _ => 0

/-- Each law's welfare: what it gives less what its complexity costs. -/
noncomputable def w (l : Law) (s b : Fin 2) : ℝ := gross l s b - cost l s b

/-- Complexity costs are never negative in the model. -/
theorem cost_nonneg (l : Law) (s b : Fin 2) : 0 ≤ cost l s b := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [cost]

/-- Welfare is never positive in the model (it is read as minus a suffering). -/
theorem w_nonpos (l : Law) (s b : Fin 2) : w l s b ≤ 0 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w, gross, cost]

/-- The model's contract, with the feasible laws `F`. -/
noncomputable abbrev c (F : Set Law) : Contract world :=
  mk Law F w w_nonpos (fun _ => False) id (fun _ h _ => h)

/-- A law's worth to a chooser in model A. -/
theorem value_c (F : Set Law) (T : ℕ) (φ : ℝ → ℝ) (l : Law) :
    (c F).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

/-- The reading of complexity costs. -/
noncomputable def KA (F : Set Law) : Complexity (c F) where
  gross := gross
  cost := cost
  cost_nonneg := cost_nonneg
  welfare_eq _ _ _ := rfl

/-- `simple` is simpler than `complex`, with the same effects. -/
theorem simple_simpler (F : Set Law) : SimplerSame (KA F) simple complex :=
  ⟨fun _ _ => rfl, fun s b => by show cost simple s b ≤ cost complex s b; norm_num [cost],
    0, 0, by show cost simple 0 0 < cost complex 0 0; norm_num [cost]⟩

/-- **(a) in the model.** With every law feasible, the complex rule is rejected: unnecessary complexity is never
justified. -/
theorem complex_rejected : ¬ (c Set.univ).Justified complex :=
  unnecessary_complexity_never_justified ⟨simple, Set.mem_univ _, simple_simpler _⟩

/-- The simple rule is justified: (a)'s premises are consistent with a justified law. -/
theorem simple_justified : (c Set.univ).Justified simple :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
    show w l s b ≤ w simple s b
    have h : w simple s b = 0 := by simp [w, gross, cost]
    rw [h]
    exact w_nonpos l s b⟩

/-- **"No more costly for anyone" is needed.** `shifted` has the same effects as `complex` and complexity costs lower in
total, but higher for one individual; where only these two are feasible, the complex rule is justified (the cautious
chooser `min (·, -1)` objects to the shift). -/
theorem shift_needed :
    (∀ s b, gross shifted s b = gross complex s b) ∧
    (∑ s : Fin 2, ∑ b : Fin 2, cost shifted s b < ∑ s : Fin 2, ∑ b : Fin 2, cost complex s b) ∧
    cost complex 0 1 < cost shifted 0 1 ∧ (c {complex, shifted}).Justified complex := by
  refine ⟨fun _ _ => rfl, by norm_num [cost, Fin.sum_univ_two], by norm_num [cost], by simp, fun l hl hs => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, gross, cost, Fin.sum_univ_two, min_def]

/-- **"The same effects" is needed.** `crude` costs every individual less, in every state, than `complex`, but
misclassifies one individual's conduct in one state; where only these two are feasible, the complex rule is
justified. -/
theorem effects_needed :
    (∀ s b, cost crude s b < cost complex s b) ∧ gross crude 0 0 < gross complex 0 0 ∧
    (c {complex, crude}).Justified complex := by
  refine ⟨fun _ _ => by norm_num [cost], by norm_num [gross], by simp, fun l hl hs => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, gross, cost, Fin.sum_univ_two, min_def]

/-- **"Strictly less costly for someone" is needed**: without it a law is "simpler" than itself, and a justified law
stays justified. -/
theorem strict_needed :
    SimplerWeak (KA {complex}) complex complex ∧ ¬ SimplerSame (KA {complex}) complex complex ∧
    (c {complex}).Justified complex :=
  ⟨⟨fun _ _ => rfl, fun _ _ => le_rfl⟩, fun h => by obtain ⟨s, b, hb⟩ := h.2.2; exact lt_irrefl _ hb,
    Contract.justified_of_feasible_eq_singleton rfl⟩

/-- **Feasibility is needed**: a simpler law with the same effects that cannot be adopted does not reject the complex
one. -/
theorem feasible_needed : SimplerSame (KA {complex}) simple complex ∧ (c {complex}).Justified complex :=
  ⟨simple_simpler _, Contract.justified_of_feasible_eq_singleton rfl⟩

end ModelA

/-! ### Model B1: (b) the progressive premise is needed -/

namespace ModelB1

/-- Level 0 (a simple rule) leaves individual 0 at `-2`; level 1 (a detailed rule) helps it in state 0 (accuracy gain
2) and costs it 1 in state 1, where the detail fails: its cost falls on the very individual it is meant to protect. -/
noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ :=
  if b = 0 then (if n = 0 then -2 else if s = 0 then 0 else -3) else 0

/-- Welfare is never positive in model B1. -/
theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  split_ifs <;> norm_num

/-- Model B1's contract: the simple rule (level 0) and the detailed rule (level 1) are feasible. -/
noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 1) w w_nonpos (fun _ => False) id (fun _ h _ => h)

/-- A law's worth to a chooser in model B1. -/
theorem value_c (T : ℕ) (φ : ℝ → ℝ) (l : ℕ) : c.value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

/-- The detail's accuracy gain: 2 for individual 0 in state 0. -/
noncomputable def gain (n : ℕ) (s b : Fin 2) : ℝ := if n = 0 ∧ s = 0 ∧ b = 0 then 2 else 0

/-- The detail's cost: 1 for individual 0 in state 1, where the detail fails. -/
noncomputable def cost (n : ℕ) (s b : Fin 2) : ℝ := if n = 0 ∧ s = 1 ∧ b = 0 then 1 else 0

/-- Model B1's ladder: level 0 is the simple rule, level 1 the detailed one. -/
noncomputable def L : Ladder c where
  lvl n := n
  affected := univ
  gain := gain
  cost := cost
  gain_nonneg n s b := by unfold gain; split_ifs <;> norm_num
  cost_nonneg n s b := by unfold cost; split_ifs <;> norm_num
  gain_out _ _ b hb := absurd (mem_univ b) hb
  cost_out _ _ b hb := absurd (mem_univ b) hb
  welfare_succ n s b := by
    show w (n + 1) s b = w n s b + gain n s b - cost n s b
    rcases n with _ | n <;> fin_cases s <;> fin_cases b <;> norm_num [w, gain, cost]

/-- The detail is worth its cost: expected accuracy gain 2, expected cost 1. -/
theorem worth : (L.step 0).burden < (L.step 0).accuracy := by
  show uval c univ (cost 0) < uval c univ (gain 0)
  rw [uval_mk, uval_mk]
  simp only [Fin.sum_univ_two]
  norm_num [gain, cost]

/-- Its cost falls on those it protects: going back to the simple rule is regressive at no level. -/
theorem not_progressive : ¬ ∃ m, Contract.Regressive c (L.lvl 0) (L.lvl 1) m := by
  rintro ⟨m, hR⟩
  have h1 := (hR 1 0).1
  have h2 := (hR 0 0).2
  have e1 : c.welfare (L.lvl 0) 1 0 = -2 := by show w 0 1 0 = -2; norm_num [w]
  have e2 : c.welfare (L.lvl 1) 1 0 = -3 := by show w 1 1 0 = -3; norm_num [w]
  have e3 : c.welfare (L.lvl 0) 0 0 = -2 := by show w 0 0 0 = -2; norm_num [w]
  have e4 : c.welfare (L.lvl 1) 0 0 = 0 := by show w 1 0 0 = 0; norm_num [w]
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have h3 := h1 (by norm_num)
  have h4 := h2 (by norm_num)
  linarith

/-- **The progressive premise is needed** (for every chooser). The detail is worth its cost (the utilitarian strictly
prefers it), yet the simple rule is justified: the cautious chooser `min (·, -2)` objects to the detail, whose cost
falls on the individual it fails to protect. -/
theorem progressive_needed : (L.step 0).burden < (L.step 0).accuracy ∧ c.Justified (L.lvl 0) := by
  refine ⟨worth, show (0 : ℕ) ≤ 1 by norm_num, fun l hl hs => ?_⟩
  have hl1 : l ≤ 1 := hl
  interval_cases l
  · exact Contract.superior_irrefl _ hs
  · refine Contract.not_superior_of_lt (chooser_min (-2)) (Eventually.of_forall fun T => ?_) hs
    rw [value_c, value_c]
    norm_num [w, L, Fin.sum_univ_two, min_def]

end ModelB1

/-! ### Model B2: (b) consistent; Kaplow's interior optimum; the veil's floor under detail -/

namespace ModelB2

/-- Halving: `e n = (1/2)ⁿ`. -/
noncomputable def e (n : ℕ) : ℝ := (1 / 2) ^ n

/-- Halving. -/
theorem e_succ (n : ℕ) : e (n + 1) = e n / 2 := by
  unfold e
  rw [pow_succ]
  ring

/-- Halves are positive. -/
theorem e_pos (n : ℕ) : 0 < e n := by
  unfold e
  positivity

/-- Halving falls with `n`. -/
theorem e_anti : Antitone e :=
  antitone_nat_of_succ_le fun n => by rw [e_succ]; linarith [e_pos n]

/-- Level `n` of detail: individual 0, whom the rule protects, is at `-10 - 8 (1/2)ⁿ` (each step halves its loss from
misclassified conduct); individual 1 pays `3/2` per step. -/
noncomputable def w (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then -10 - 8 * e n else -(3 / 2) * n

/-- Welfare is never positive in model B2. -/
theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  split_ifs
  · linarith [e_pos n]
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Model B2's contract: the levels 0 to 3 are feasible. -/
noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

/-- A law's worth to a chooser in model B2. -/
theorem value_c (T : ℕ) (φ : ℝ → ℝ) (l : ℕ) : c.value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) :=
  value_mk T φ l

/-- Step `n`'s accuracy gain: `4 (1/2)ⁿ` for the protected individual 0. -/
noncomputable def gain (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 4 * e n else 0

/-- Each step's cost: `3/2` for the payer, individual 1. -/
noncomputable def cost (_n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 0 else 3 / 2

/-- Model B2's ladder of detail. -/
noncomputable def L : Ladder c where
  lvl n := n
  affected := univ
  gain := gain
  cost := cost
  gain_nonneg n s b := by
    unfold gain
    split_ifs
    · linarith [e_pos n]
    · exact le_rfl
  cost_nonneg n s b := by unfold cost; split_ifs <;> norm_num
  gain_out _ _ b hb := absurd (mem_univ b) hb
  cost_out _ _ b hb := absurd (mem_univ b) hb
  welfare_succ n s b := by
    show w (n + 1) s b = w n s b + gain n s b - cost n s b
    unfold w gain cost
    split_ifs
    · rw [e_succ]
      ring
    · push_cast
      ring

/-- Step `n`'s expected accuracy gain is `8 (1/2)ⁿ` (two states). -/
theorem accuracy_eq (n : ℕ) : (L.step n).accuracy = 8 * e n := by
  show uval c univ (gain n) = 8 * e n
  rw [uval_mk]
  simp only [gain, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

/-- Each step's expected cost is 3 (two states). -/
theorem burden_eq (n : ℕ) : (L.step n).burden = 3 := by
  show uval c univ (cost n) = 3
  rw [uval_mk]
  norm_num [cost, Fin.sum_univ_two]

/-- Diminishing returns hold: accuracy gains halve, the cost per step is constant. -/
theorem diminishing : L.Diminishing := by
  refine ⟨fun a b hab => ?_, fun a b _ => ?_⟩
  · show (L.step b).accuracy ≤ (L.step a).accuracy
    rw [accuracy_eq, accuracy_eq]
    have := e_anti hab
    linarith
  · show (L.step a).burden ≤ (L.step b).burden
    rw [burden_eq, burden_eq]

/-- **Kaplow's first-order condition in the model**: the steps' expected accuracy gains are 8, 4, 2, 1 and their cost
3, so level 2 is best among the levels 0–3. -/
theorem best : IsBest L.U 3 2 :=
  L.best_of_crossing diminishing (by norm_num)
    (fun _ => by rw [accuracy_eq, burden_eq]; norm_num [e])
    (by rw [accuracy_eq, burden_eq]; norm_num [e])

/-- **The optimum is interior**: every best level lies strictly between the crudest rule and the most detailed. -/
theorem interior {p : ℕ} (hp : IsBest L.U 3 p) : 0 < p ∧ p < 3 :=
  L.best_interior (by norm_num) (by rw [accuracy_eq, burden_eq]; norm_num [e])
    (by rw [accuracy_eq, burden_eq]; norm_num [e]) hp

/-- The first two steps are progressive: the protected individual stays at or below `-5`, the payer at or above. -/
theorem progressive (n : ℕ) (hn : n ≤ 1) : Contract.Regressive c (L.lvl n) (L.lvl (n + 1)) (-5) := by
  intro s b
  show Contract.Sorted (-5) (w n s b) (w (n + 1) s b)
  interval_cases n <;> fin_cases b <;> norm_num [Contract.Sorted, w, e]

/-- Level 2, the utilitarian optimum, is justified. -/
theorem two_justified : c.Justified (2 : ℕ) := by
  refine ⟨show (2 : ℕ) ≤ 3 by norm_num, fun l hl hs => ?_⟩
  have hl3 : l ≤ 3 := hl
  interval_cases l
  all_goals first
    | exact Contract.superior_irrefl _ hs
    | exact Contract.not_superior_of_lt chooser_id (Eventually.of_forall fun T => by
        rw [value_c, value_c]; norm_num [w, e, Fin.sum_univ_two]) hs

/-- Level 3, more detailed than the utilitarian optimum, is justified too: the cautious chooser `min (·, -5)` prefers
it, since its further accuracy goes to the individual it protects and its cost to the better-off payer. -/
theorem three_justified : c.Justified (3 : ℕ) := by
  refine ⟨show (3 : ℕ) ≤ 3 by norm_num, fun l hl hs => ?_⟩
  have hl3 : l ≤ 3 := hl
  interval_cases l
  all_goals first
    | exact Contract.superior_irrefl _ hs
    | exact Contract.not_superior_of_lt (chooser_min (-5)) (Eventually.of_forall fun T => by
        rw [value_c, value_c]; norm_num [w, e, Fin.sum_univ_two, min_def]) hs

/-- **The veil's verdict on the level of detail in the model** (every chooser): among the levels 0–3, exactly the levels
2 and 3 are justified. The veil puts a floor under detail at the utilitarian optimum (2) and leaves the more detailed,
progressive level 3 open. -/
theorem justified_iff (n : ℕ) (hn : n ≤ 3) : c.Justified n ↔ 2 ≤ n := by
  have below : ∀ k < 2, ¬ c.Justified (L.lvl k) := fun k hk =>
    L.not_justified_below (q := 2) (fun j hj => show j ≤ 3 by omega)
      (fun j hj => ⟨-5, progressive j (by omega)⟩)
      (fun j hj => by rw [accuracy_eq, burden_eq]; interval_cases j <;> norm_num [e])
      (fun j hj => ⟨0, 0, by show w j 0 0 < w (j + 1) 0 0; interval_cases j <;> norm_num [w, e]⟩) hk
  interval_cases n
  · exact iff_of_false (below 0 (by norm_num)) (by norm_num)
  · exact iff_of_false (below 1 (by norm_num)) (by norm_num)
  · exact iff_of_true two_justified (by norm_num)
  · exact iff_of_true three_justified (by norm_num)

end ModelB2

/-! ### Model C: (c) loopholes under G lower the optimal level of detail -/

namespace ModelC

/-- The honest value of level `n` for individual 0 (what the level would give it if no one exploited its branches). -/
noncomputable def hv : ℕ → ℝ
  | 0 => -8
  | 1 => -3
  | 2 => -2
  | _ => -3

/-- The honest values are never positive. -/
theorem hv_nonpos (n : ℕ) : hv n ≤ 0 := by
  rcases n with _ | _ | _ | n <;> norm_num [hv]

/-- What level `n` gives if no one exploits its branches: `hv n` for individual 0, nothing for individual 1. -/
noncomputable def honest (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then hv n else 0

/-- The `n` branches of level `n` let a bad individual harm the other by 3 each. -/
noncomputable def harm (n : ℕ) (a b : Fin 2) : ℝ := if b = a then 0 else 3 * n

/-- In state `s` individual `s` is bad and exploits every branch. -/
noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ := honest n s b - harm n s b

/-- The honest welfare is never positive. -/
theorem honest_nonpos (n : ℕ) (s b : Fin 2) : honest n s b ≤ 0 := by
  unfold honest
  split_ifs
  · exact hv_nonpos n
  · exact le_rfl

/-- Harm through a loophole is never negative. -/
theorem harm_nonneg (n : ℕ) (a b : Fin 2) : 0 ≤ harm n a b := by
  unfold harm
  split_ifs
  · exact le_rfl
  · positivity

/-- Welfare is never positive in model C. -/
theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  unfold w
  linarith [honest_nonpos n s b, harm_nonneg n s b]

/-- Model C's contract: the levels 0 to 3 are feasible. -/
noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

/-- The model's loopholes. -/
noncomputable def X : Loopholes c (fun n => n) where
  affected := univ
  actors := univ
  actor_mem _ _ := trivial
  honest := honest
  harm := harm
  harm_nonneg := harm_nonneg
  harm_mono n a b := by
    unfold harm
    split_ifs
    · exact le_rfl
    · push_cast
      linarith
  welfare_eq n s b := by
    rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases b <;> simp [w, honest, harm]
  welfare_out _ _ b hb := absurd (mem_univ b) hb

/-- Each individual is bad with chance 1 (of total weight 2): `p = 1/2`. -/
theorem pBad_one (a : Fin 2) : Contract.pBad c a = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter, Fin.sum_univ_two]
  fin_cases a <;> simp

/-- The expected exploitation of level `n`, by `Loopholes.expected_exploit` (G2): `6 n`. -/
theorem Dg_eq (n : ℕ) : X.toDrag.Dg n = 6 * n := by
  rw [X.expected_exploit (p := 1) fun a _ => pBad_one a]
  simp [Loopholes.potential, X, harm, Fin.sum_univ_two]
  ring

/-- Without bad actors, level `n` is worth `2 hv n` (two states). -/
theorem Ub_eq (n : ℕ) : X.toDrag.Ub n = 2 * hv n := by
  show uval c univ (honest n) = 2 * hv n
  rw [uval_mk]
  simp [honest]

/-- Under G, level `n` is worth `2 hv n - 6 n`. -/
theorem U_eq' (n : ℕ) : X.toDrag.U n = 2 * hv n - 6 * n := by
  rw [Drag.U_eq, Ub_eq, Dg_eq]

/-- **Without bad actors the best level of detail is 2** (the honest values are `-16, -6, -4, -6`). -/
theorem honest_best : IsLargestBest X.toDrag.Ub 3 2 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, fun m h1 h2 => ?_⟩
  · rw [Ub_eq, Ub_eq]
    interval_cases m <;> norm_num [hv]
  · rw [Ub_eq, Ub_eq]
    interval_cases m
    norm_num [hv]

/-- **Under G the best level of detail is 1** (the values are `-16, -12, -16, -24`): lower, as `Loopholes.best_le`
says it must be, and strictly. -/
theorem G_best : IsBest X.toDrag.U 3 1 ∧ X.toDrag.U 2 < X.toDrag.U 1 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, ?_⟩
  · rw [U_eq', U_eq']
    interval_cases m <;> norm_num [hv]
  · rw [U_eq', U_eq']
    norm_num [hv]

/-- **A useless branch is rejected by every chooser** (`Loopholes.useless_branch_rejected`): level 3 adds no honest
value over level 2 but one more branch, which the bad individual exploits. -/
theorem three_rejected : ¬ c.Justified (3 : ℕ) :=
  X.useless_branch_rejected (n := 2)
    (fun s b => by
      show honest 3 s b ≤ honest 2 s b
      unfold honest
      split_ifs <;> norm_num [hv])
    (a := 0) (b := 1) (mem_univ 0) (by show harm 2 0 1 < harm 3 0 1; norm_num [harm])
    (show (2 : ℕ) ≤ 3 by norm_num)

end ModelC

/-! ### Model D: (d) errors that rise with complexity lower the optimal level of detail -/

namespace ModelD

/-- What a right decision under the rule of level `n` gives individual 0. -/
noncomputable def av : ℕ → ℝ
  | 0 => -8
  | 1 => -4
  | 2 => -2
  | _ => -1

/-- Right decisions are never worth more than nothing in the model (welfare is read as minus a suffering). -/
theorem av_nonpos (n : ℕ) : av n ≤ 0 := by
  rcases n with _ | _ | _ | n <;> norm_num [av]

/-- More detail makes a right decision worth more. -/
theorem av_mono (n : ℕ) : av n ≤ av (n + 1) := by
  rcases n with _ | _ | _ | n <;> norm_num [av]

/-- From level 2 on, the court errs in individual 0's case in state 0. -/
def wrongM (n : ℕ) (s b : Fin 2) : Prop := b = 0 ∧ s = 0 ∧ 2 ≤ n

/-- What a right decision gives each individual at level `n`. -/
noncomputable def accM (n : ℕ) (b : Fin 2) : ℝ := if b = 0 then av n else 0

/-- What a wrong decision costs individual 0. -/
noncomputable def lossM (b : Fin 2) : ℝ := if b = 0 then 8 else 0

/-- Individual 1 pays `3/2` per level of detail. -/
noncomputable def costM (n : ℕ) (_s b : Fin 2) : ℝ := if b = 0 then 0 else 3 / 2 * n

/-- Model D's welfare: a wrong decision gives `-lossM`, a right one `accM`, less the complexity cost. -/
noncomputable def w (n : ℕ) (s b : Fin 2) : ℝ :=
  (if b = 0 ∧ s = 0 ∧ 2 ≤ n then -lossM b else accM n b) - costM n s b

/-- Welfare is never positive in model D. -/
theorem w_nonpos (n : ℕ) (s b : Fin 2) : w n s b ≤ 0 := by
  have h1 : 0 ≤ costM n s b := by
    unfold costM
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : accM n b ≤ 0 := by
    unfold accM
    split_ifs
    · exact av_nonpos n
    · exact le_rfl
  have h3 : 0 ≤ lossM b := by unfold lossM; split_ifs <;> norm_num
  unfold w
  split_ifs <;> linarith

/-- Model D's contract: the levels 0 to 3 are feasible. -/
noncomputable abbrev c : Contract world := mk ℕ (Set.Iic 3) w w_nonpos (fun _ => False) id (fun _ h _ => h)

/-- The model's courts. -/
noncomputable def E : CourtErrors c (fun n => n) where
  affected := univ
  acc := accM
  loss := lossM
  cost := costM
  wrong := wrongM
  wrong_mono _ _ _ h := ⟨h.1, h.2.1, Nat.le_succ_of_le h.2.2⟩
  acc_mono n b := by
    unfold accM
    split_ifs
    · exact av_mono n
    · exact le_rfl
  stake_nonneg b := by unfold accM lossM; split_ifs <;> norm_num [av]
  welfare_eq n s b := by
    show w n s b = _
    unfold w
    by_cases h : b = 0 ∧ s = 0 ∧ 2 ≤ n
    · rw [ite_eq_left h, ite_eq_left (show wrongM n s b from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ wrongM n s b from h)]
  welfare_out _ _ b hb := absurd (mem_univ b) hb

/-- **Complexity raises the error rate** in the model: individual 0's case is never decided wrongly at level 1 and is
decided wrongly in state 0 at level 2. -/
theorem errRate_rises : E.errRate 1 0 < E.errRate 2 0 := by
  unfold CourtErrors.errRate
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [E, wrongM]

/-- With errors held at the simplest rule's, level `n` is worth `2 av n - 3 n`. -/
theorem Ub_eq (n : ℕ) : E.toDrag.Ub n = 2 * av n - 3 * n := by
  show uval c univ (E.base n) = 2 * av n - 3 * n
  rw [uval_mk]
  simp [CourtErrors.base, E, wrongM, accM, costM, Fin.sum_univ_two]
  ring

/-- Model D's count of level `n`, as it is. -/
theorem U_formula (n : ℕ) : E.toDrag.U n = ∑ s : Fin 2, ∑ b : Fin 2, w n s b := by
  show uval c univ (fun s b => w n s b) = _
  rw [uval_mk]

/-- **With errors held at the simplest rule's, the best level of detail is 2** (values `-16, -11, -10, -11`). -/
theorem fixed_best : IsLargestBest E.toDrag.Ub 3 2 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, fun m h1 h2 => ?_⟩
  · rw [Ub_eq, Ub_eq]
    interval_cases m <;> norm_num [av]
  · rw [Ub_eq, Ub_eq]
    interval_cases m
    norm_num [av]

/-- **With errors rising with complexity, the best level of detail is 1** (values `-16, -11, -16, -18`): lower, as
`CourtErrors.best_le` says it must be, and strictly. -/
theorem rising_best : IsBest E.toDrag.U 3 1 ∧ E.toDrag.U 2 < E.toDrag.U 1 := by
  refine ⟨⟨by norm_num, fun m hm => ?_⟩, ?_⟩
  · rw [U_formula, U_formula]
    interval_cases m <;> norm_num [w, wrongM, accM, lossM, costM, av, Fin.sum_univ_two]
  · rw [U_formula, U_formula]
    norm_num [w, wrongM, accM, lossM, costM, av, Fin.sum_univ_two]

end ModelD

/-! ### Model E: (e) a dead provision -/

namespace ModelE

/-- The law `true` keeps a provision that does nothing and costs each individual 1 to learn; `false` deletes it. -/
noncomputable def w (l : Bool) (_s _b : Fin 2) : ℝ := if l then -1 else 0

/-- Welfare is never positive in model E. -/
theorem w_nonpos (l : Bool) (s b : Fin 2) : w l s b ≤ 0 := by
  unfold w
  split_ifs <;> norm_num

/-- Model E's contract: keeping the provision (`true`) and deleting it (`false`) are both feasible. -/
noncomputable abbrev c : Contract world :=
  mk Bool Set.univ w w_nonpos (fun l => l = true) (fun _ => false) (fun _ _ _ => Set.mem_univ _)

/-- Model E's reading of complexity costs: the provision costs each individual 1 to learn and gives nothing. -/
noncomputable def KE : Complexity c where
  gross _ _ _ := 0
  cost l _ _ := if l then 1 else 0
  cost_nonneg l _ _ := by split_ifs <;> norm_num
  welfare_eq l s b := by
    show w l s b = 0 - (if l then 1 else 0)
    unfold w
    split_ifs <;> norm_num

/-- The provision is dead. -/
theorem dead : Dead KE true () := by
  refine ⟨fun _ _ => rfl, fun s b => ?_, 0, 0, ?_⟩
  · show KE.cost false s b ≤ KE.cost true s b
    simp [KE]
  · show KE.cost false 0 0 < KE.cost true 0 0
    simp [KE]

/-- **(e) in the model**: the law that keeps the dead provision is not justified, and not proportionate; the law that
deletes it is justified. -/
theorem dead_rejected : ¬ c.Justified true ∧ ¬ c.ProportionateV true ∧ c.Justified false :=
  ⟨fun hj => justified_no_dead hj KE () rfl dead, fun hp => proportionateV_no_dead hp KE () rfl dead,
    ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
      show w l s b ≤ w false s b
      have h : w false s b = 0 := rfl
      rw [h]
      exact w_nonpos l s b⟩⟩

end ModelE

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias IsBest := Lex.IsBest
@[deprecated (since := "2026-12-11")] alias IsLargestBest := Lex.IsLargestBest
@[deprecated (since := "2026-12-11")] alias exists_isLargestBest := Lex.exists_isLargestBest
@[deprecated (since := "2026-12-11")] alias sub_lt_of_isLargestBest := Lex.sub_lt_of_isLargestBest
@[deprecated (since := "2026-12-11")] alias le_of_isBest_sub := Lex.le_of_isBest_sub
@[deprecated (since := "2026-12-11")] alias foc_of_isBest := Lex.foc_of_isBest
@[deprecated (since := "2026-12-11")] alias isBest_of_crossing := Lex.isBest_of_crossing
@[deprecated (since := "2026-12-11")] alias isBest_interior := Lex.isBest_interior

end Lex.Simplicity
