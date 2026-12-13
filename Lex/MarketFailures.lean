/-
Lex.MarketFailures: market failures, their least restrictive corrections, and the test for regulation.

Premise I and its conclusion: people mostly follow their self-interest; hence a free market economy, with regulation
limited to market failures. `Lex.Markets` derives the free market (first and second welfare theorems; the justified
law is a free market after a redistribution). This module derives the other half: where the market fails, the veil
rejects leaving the failure uncorrected and prefers the least restrictive correction; and, because regulators are
actors who may be bad (G), the veil rejects a regulation whose expected cost exceeds the failure's.

**What is derived** (every result below holds for every increasing concave chooser unless marked).

From the veil, in the general axiom system (any world, any contract):
- `total_undominated`, `not_justified_of_total_lt`: under TU, a justified law's total surplus over the affected
  group is not beaten, state by state, by a feasible law (Kaldor–Hicks with compensation, as a Pareto argument).
- (a) Externality: `Externality.not_justified` uses I1 (the actor's level maximizes its own payoff) and I2 (it is
  self-interested in some state): laissez-faire is not justified when the Pigouvian law is feasible.
  `ban_not_justified`: a ban on an activity that has value is not justified either. `env_next_le` and
  `later_welfare_le` show that the axioms E1–E2 build in the intergenerational externality: what one generation
  takes, the next lacks, and the veil counts the next generation.
- (b) `voluntary_not_justified`, (c) `monopoly_not_justified`, (d) `nondisclosure_not_justified`: the same for
  public goods left to voluntary contributions, an unregulated monopoly and a market without disclosure.
- (e) `Regulation.test`: a justified regulation's expected outcome is at least the market's, i.e. the market
  failure's cost is at least the expected cost of regulating, regulatory failure included (Jensen).
  `Regulation.capture_test` writes it with the chance of capture: `P_bad · Rbad + P_good · Rgood ≤ P · (S* - m)`.
  `Regulation.needs_failure`: by G2 the regulator is bad with positive chance, so a regulation that is costly when
  captured is justified only where the market fails (`m < S*`): **regulation limited to market failures**.
  Converses: `Regulation.utilitarian` (utilitarian choosers only: the expected-cost test is sufficient for them) and
  `Regulation.paretoBetter` (every chooser, when the regulation beats the market even when captured).
- (f) `equalize_superior`, `unequal_not_justified`: a costless safety net that gives everyone in a group the mean is
  superior (every chooser weakly, a maximin-type chooser strictly): the veil is the missing pre-birth insurance
  market. `laffer_not_justified`: with distorting taxes, rates above the top of the revenue curve are rejected.

In clean economic models (stated as hypotheses on real functions; no veil):
- (a) `overproduction` (no smoothness), `market_inefficient`, `strict_overproduction` (Fermat), `pigou_charge` (a
  per-unit charge equal to marginal harm makes the efficient level the actor's best, for concave payoffs),
  `pigou_beats_ban`, `quad_externality` (worked case: deadweight loss `h²/2`).
- (b) `publicGood_underprovision`, `publicGood_strict`: Nash contributions below the Samuelson level, with a strict
  surplus loss; compulsory financing reaches it.
- (c) `monopoly_inefficient` (general demand and cost), `linear_monopoly` (deadweight loss `(a - c)²/(8b) > 0`),
  `price_cap`, `price_cap_surplus` (a cap between marginal cost and the monopoly price restores output).
- (d) `lemons_unravel`, `lemons_only_bad_trade`, `lemons_iff` (Akerlof, two types), `disclosure_gain`.
- (f) `effort_best` (taxes reduce effort), `budget_balanced`, `laffer` (every chooser), `maximin_interior` (maximin
  only: a unique interior optimum `t* = (X - m)/(2X - m)` in `(0, 1/2]`), `utilitarian_corner` (utilitarian only:
  no tax in this quasi-linear economy), `smooth_chooser_wants_net` (every differentiable chooser with
  `φ'(poorer) > φ'(richer)`: some tax in `(0, 1/2)` beats none), `choosers_disagree_on_net`.

**Premises introduced** (each a hypothesis or a `structure … : Prop`):
- `TU C G` (transferable welfare within `G`; the core's `Contract.TU`, which follows from the one transfers premise
  `Contract.Transfers C G` by `Contract.Transfers.tu`): needed (`Models.modelB_not_TU`: without it laissez-faire is
  justified although the Pigouvian law has the larger total) and consistent (`Models.modelA_TU`).
- `Externality C G lf lp b lvl π H κ qs` (the economy of (a)): consistent (`Models.modelA_externality`,
  `Models.modelB_externality`). Analogous economy hypotheses for (b)–(d) are stated inline.
- `Regulation C G lf lr base m y` (the market's outcome is the same in every state; the regulation's depends on the
  state): consistent (`Models.bandC_regulation`); the certainty of the market's outcome is needed
  (`Models.risky_regulation_justified`: a justified regulation with a worse expected outcome than a risky market).
- For (f): a feasible costless equalizer (consistent: `Models.modelA_unequal_not_justified`), and the tax-law family
  of `laffer_not_justified`.
All models are `Contract`s over a three-being world (`Models.econ`), so every axiom of `Lex.Axioms` holds in them.

**Not derivable, with the suggested priority rules.**
1. Whether to regulate when the expected cost of regulating is below the failure's cost but the cost of a captured
   regulation is above it: choosers disagree, and both laws are justified (`Models.band_both_justified`). Suggested:
   a tie-break below the veil, the expected-cost test (regulate iff the failure costs more than the expected cost of
   regulating), which makes "limited to market failures" an exact test. (The alternative, a presumption for the
   market in this band, is left to the legislator.)
2. The size of the safety net when taxes distort: every chooser rejects rates above the revenue-maximizing rate; a
   smooth strictly concave chooser wants a positive rate; the utilitarian chooser in a quasi-linear economy wants
   none (`choosers_disagree_on_net`). Suggested: a tie-break below the veil (the legislature chooses within
   `[0, 1/2]`, or within `(0, 1/2]` if the choosers are fixed as strictly concave).
3. Correcting a failure whose gains cannot be shared (no TU) is not derived for every chooser (`Models.modelB_*`).
   No rule suggested: TU is a premise about the world, met where lump-sum transfers are feasible.
-/
import Lex.Axioms
import Lex.Worlds

open Finset Filter Topology

namespace Lex.MarketFailures

open Contract (superior_irrefl total Compensates TU paretoBetter_of_compensates exists_selfish not_superior_of_lt
  superior_of_groupState Regulation value_by_being sum_prob_add)

/-! ## 1. The bridge from the veil to total surplus -/

section Bridge

variable {W : World} {C : Contract W}

/-! Moved to the core: `Contract.total`, `Contract.Compensates`, premise
`Contract.TU` (which follows from the one transfers premise, `Contract.Transfers.tu`) and
`Contract.paretoBetter_of_compensates`; `Contract.exists_selfish` (I2 at work); `Contract.not_superior_of_lt` (was
`not_superior_of_value_lt`); `Contract.state_compare` (§8, whose `equalize_superior` now goes through
`Contract.superior_of_groupState`). -/

/-- **Kaldor–Hicks with compensation, derived from the veil (every chooser).** Under TU, a justified law gives the
group `G` a total that no feasible law beats in every state, among the laws that leave non-members no worse off:
if a feasible law gives `G` at least as much in every state, it gives no more in any state. -/
theorem total_undominated {G : Finset W.Being} {l l' : C.Law} (h : C.Justified l) (hTU : TU C G)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : ∀ s, total C G l' s ≤ total C G l s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨l'', hl'', hc⟩ := hTU l h.1 l' hl' hge
  exact h.efficient ⟨l'', hl'', paretoBetter_of_compensates hc hout hge hlt⟩

/-- **The veil rejects a law whose total surplus a feasible law beats (every chooser).** Under TU: if a feasible
`l'` gives `G` at least `l`'s total in every state and more in some state, and leaves non-members no worse off, then
`l` is not justified. -/
theorem not_justified_of_total_lt {G : Finset W.Being} {l l' : C.Law} (hTU : TU C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l := fun h => by
  obtain ⟨s, hs⟩ := hgt
  exact absurd (total_undominated h hTU hl' hout hge s) (not_le.2 hs)

/-- **I1 at work.** A self-interested actor whose payoff depends on its action only through a level it can set to
any value chooses a level that maximizes that payoff. -/
theorem act_level_max {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {lvl : C.Action → ℝ} (hlvl : Function.Surjective lvl) {π : ℝ → ℝ}
    (hpay : ∀ a, C.payoffIf l s b a = π (lvl a)) : ∀ q, π q ≤ π (lvl (C.act l s b)) := by
  intro q
  obtain ⟨a, rfl⟩ := hlvl q
  rw [← hpay, ← hpay]
  exact C.self_interest l s b hb hs a

end Bridge

/-! ## 2. Calculus tools -/

/-- A maximum over all of `ℝ` is a local maximum. -/
theorem isLocalMax_of_forall {f : ℝ → ℝ} {x : ℝ} (h : ∀ y, f y ≤ f x) : IsLocalMax f x :=
  Filter.Eventually.of_forall h

/-- A maximum over a half-line `[c, ∞)` with `c < x` is a local maximum. -/
theorem isLocalMax_of_forall_ge {f : ℝ → ℝ} {x c : ℝ} (hc : c < x) (h : ∀ y, c ≤ y → f y ≤ f x) :
    IsLocalMax f x :=
  Filter.eventually_of_mem (Ioi_mem_nhds hc) fun y hy => h y (le_of_lt hy)

/-- The tangent line lies above a concave function. -/
theorem concave_tangent {f : ℝ → ℝ} {x d : ℝ} (hf : ConcaveOn ℝ Set.univ f) (hd : HasDerivAt f d x) (y : ℝ) :
    f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have := hf.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at this
    nlinarith
  · simp
  · have := hf.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hyx hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hyx)] at this
    nlinarith

/-! ## 3. (a) Externalities -/

section Externality

/-- **(a) The market overproduces a harmful activity.** An actor chooses the level `qm` that maximizes its own
payoff `π`; the efficient level `qs` maximizes the surplus `π - H`, where `H` is the harm to others, strictly
increasing in the level. Then the market level is at least the efficient one. No smoothness or concavity is
assumed. -/
theorem overproduction {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hH : StrictMono H) : qs ≤ qm := by
  by_contra h
  push Not at h
  have h1 := hH h
  have h2 := hm qs
  have h3 := hs qm
  linarith

/-- **(a) The market level is inefficient.** If the actor's level `qm` maximizes its own payoff `π`, and the
marginal harm to others is positive there (`π`, `H` differentiable at `qm`), then `qm` gives a strictly lower
surplus than the efficient level `qs`. (Fermat: at `qm` the surplus has derivative `-H'(qm) < 0`.) -/
theorem market_inefficient {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hπ : DifferentiableAt ℝ π qm) (hH : DifferentiableAt ℝ H qm)
    (hh : 0 < deriv H qm) : π qm - H qm < π qs - H qs := by
  by_contra hle
  push Not at hle
  have hmax : IsLocalMax (fun q => π q - H q) qm := isLocalMax_of_forall fun q => (hs q).trans hle
  have h1 := hmax.hasDerivAt_eq_zero (hπ.hasDerivAt.sub hH.hasDerivAt)
  have h2 : deriv π qm = 0 := (isLocalMax_of_forall hm).deriv_eq_zero
  linarith

/-- **(a) Strict overproduction.** Under the hypotheses of `overproduction` and `market_inefficient`, the market
level is strictly above the efficient level. -/
theorem strict_overproduction {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hH : StrictMono H) (hπ : DifferentiableAt ℝ π qm)
    (hH' : DifferentiableAt ℝ H qm) (hh : 0 < deriv H qm) : qs < qm :=
  lt_of_le_of_ne (overproduction hm hs hH) fun h => by
    have := market_inefficient hm hs hπ hH' hh
    rw [h] at this
    exact lt_irrefl _ this

/-- **(a) The Pigouvian charge restores the efficient level.** With a concave private payoff `π`, a charge per unit
equal to the marginal harm at the efficient level, `t = H'(qs)`, makes the efficient level `qs` a best level for the
actor: `π q - t q ≤ π qs - t qs` for every `q`. The harm `H` need not be linear or convex. (With linear harm
`H q = h q` the charge is `h` and the actor's objective is the surplus itself.) -/
theorem pigou_charge {π H : ℝ → ℝ} {qs : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hπ : DifferentiableAt ℝ π qs)
    (hH : DifferentiableAt ℝ H qs) (hs : ∀ q, π q - H q ≤ π qs - H qs) :
    ∀ q, π q - deriv H qs * q ≤ π qs - deriv H qs * qs := by
  have h0 := (isLocalMax_of_forall hs).hasDerivAt_eq_zero (hπ.hasDerivAt.sub hH.hasDerivAt)
  intro q
  have h1 := concave_tangent hc hπ.hasDerivAt q
  have h2 : deriv π qs = deriv H qs := by linarith
  rw [h2] at h1
  linarith

/-- **(a) The charge beats a ban when the activity has value.** If some level gives more surplus than none, the
ban (level `0`) gives strictly less surplus than the efficient level. -/
theorem pigou_beats_ban {S : ℝ → ℝ} {qs : ℝ} (hs : ∀ q, S q ≤ S qs) (hval : ∃ q, S 0 < S q) : S 0 < S qs := by
  obtain ⟨q, hq⟩ := hval
  exact hq.trans_le (hs q)

/-- **(a) A worked case.** Private payoff `a q - q²/2`, harm `h q`, `0 < h < a`. The market level is `a`, the
efficient level `a - h`, the charge `h` makes `a - h` the actor's best level, the deadweight loss of the market is
`h²/2 > 0`, and a ban loses `(a - h)²/2 > 0`. -/
theorem quad_externality {a h : ℝ} (hh : 0 < h) (ha : h < a) :
    (∀ q, a * q - q ^ 2 / 2 ≤ a * a - a ^ 2 / 2) ∧
    (∀ q, a * q - q ^ 2 / 2 - h * q ≤ a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) ∧
    (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) - (a * a - a ^ 2 / 2 - h * a) = h ^ 2 / 2 ∧
    (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) = (a - h) ^ 2 / 2 ∧ 0 < h ^ 2 / 2 ∧ 0 < (a - h) ^ 2 / 2 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - a)], fun q => by nlinarith [sq_nonneg (q - (a - h))],
    by ring, by ring, by positivity, by nlinarith [sq_pos_of_pos (sub_pos.2 ha)]⟩

variable {W : World} {C : Contract W}

/-- **The economy premise for (a).** Under the laissez-faire law `lf` the actor `b` (an actor) sets an activity
level through its action (`lvl`, onto); its payoff is `π` of the level, and the total welfare of the group `G` is
the surplus `π - H` at the level the actor sets, plus a constant `κ` (the rest of the members' welfare). Under the
Pigouvian law `lp` the group gets the efficient surplus (by `pigou_charge` the charge makes the efficient level the
actor's choice). Non-members are no worse off under `lp`. `π`, `H` are differentiable, and the marginal harm is
positive. -/
structure Externality (C : Contract W) (G : Finset W.Being) (lf lp : C.Law) (b : W.Being) (lvl : C.Action → ℝ)
    (π H : ℝ → ℝ) (κ qs : ℝ) : Prop where
  actor : W.actor b
  level : Function.Surjective lvl
  payoff : ∀ s a, C.payoffIf lf s b a = π (lvl a)
  market : ∀ s, total C G lf s = π (lvl (C.act lf s b)) - H (lvl (C.act lf s b)) + κ
  pigou : ∀ s, total C G lp s = π qs - H qs + κ
  outside : ∀ s c, c ∉ G → C.welfare lf s c ≤ C.welfare lp s c
  efficient : ∀ q, π q - H q ≤ π qs - H qs
  smooth_payoff : Differentiable ℝ π
  smooth_harm : Differentiable ℝ H
  harm : ∀ q, 0 < deriv H q

/-- **(a) The veil rejects leaving an externality uncorrected (every chooser).** Derived from the veil, I1 and I2,
under TU and the economy premise: the actor is self-interested in some state (I2), so there it sets the market level
(I1), which wastes surplus (`market_inefficient`); in every other state the market does no better than the efficient
level. The Pigouvian law, with the gain shared out (TU), is then better for some being and worse for none, so the
laissez-faire law is not justified. -/
theorem Externality.not_justified {G : Finset W.Being} {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hE : Externality C G lf lp b lvl π H κ qs) (hTU : TU C G)
    (hlp : lp ∈ C.feasible) : ¬ C.Justified lf := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  refine not_justified_of_total_lt hTU hlp hE.outside (fun s => ?_) ⟨s0, ?_⟩
  · rw [hE.market, hE.pigou]
    linarith [hE.efficient (lvl (C.act lf s b))]
  · rw [hE.market, hE.pigou]
    have hm := act_level_max hE.actor hs0 hE.level (hE.payoff s0)
    have := market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
    linarith

/-- **(a) The veil rejects a ban on an activity that has value (every chooser).** Under TU: if the ban gives `G`
the surplus of level `0` and the Pigouvian law the efficient surplus, and some level of the activity is worth more
than none, the ban is not justified. -/
theorem ban_not_justified {G : Finset W.Being} {lb lp : C.Law} {π H : ℝ → ℝ} {κ qs : ℝ} [Nonempty C.State]
    (hTU : TU C G) (hlp : lp ∈ C.feasible) (hban : ∀ s, total C G lb s = π 0 - H 0 + κ)
    (hpig : ∀ s, total C G lp s = π qs - H qs + κ) (hout : ∀ s c, c ∉ G → C.welfare lb s c ≤ C.welfare lp s c)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hval : ∃ q, π 0 - H 0 < π q - H q) : ¬ C.Justified lb := by
  have h := pigou_beats_ban (S := fun q => π q - H q) hs hval
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlp hout (fun s => ?_) ⟨s0, ?_⟩
  · rw [hban, hpig]; linarith [hs 0]
  · rw [hban, hpig]; linarith

/-- **The intergenerational externality is built into the axioms (E2).** If, at a place and in a generation, a
law starts from no better an environment and takes at least as much from it as another law, the next generation
finds there an environment no better than under the other law. -/
theorem env_next_le {l l' : C.Law} {s s' : C.State} {p : Place} {n : ℕ}
    (henv : C.env l s p n ≤ C.env l' s' p n) (huse : C.use l' s' p n ≤ C.use l s p n) :
    C.env l s p (n + 1) ≤ C.env l' s' p (n + 1) := by
  rw [C.env_step, C.env_step]
  linarith [C.regen_mono p henv]

/-- **Later generations bear the present's use (E1, E2).** A being of the next generation at a place, with the
same share and the same suffering, is no better off under the law that leaves its place's environment no better: what
one generation takes is a harm to the next, which the present actor's payoff does not count. The veil counts it,
because every generation sits behind it; so `Externality.not_justified` applies with the later generation in `G`. -/
theorem later_welfare_le {l l' : C.Law} {s s' : C.State} {c : W.Being}
    (henv : C.env l s (W.place c) (W.gen c) ≤ C.env l' s' (W.place c) (W.gen c))
    (hshare : C.share l s c = C.share l' s' c) (hsuf : C.suffering l s c = C.suffering l' s' c) :
    C.welfare l s c ≤ C.welfare l' s' c := by
  rw [C.welfare_eq, C.welfare_eq, hshare, hsuf]
  linarith [C.good_mono_env c (C.share l' s' c) henv]

end Externality

/-! ## 4. (b) Public goods -/

section PublicGood

/-- A contributor's best response is a global best response. If, with every other contribution fixed, a contributor
who gives `g > 0` could not gain by moving the total `G` to any `x ≥ GN - g` (it can give any amount `≥ 0`), and the
value `v` of the good is concave, then no total `x` at all would give it more `v x - x`. -/
theorem nash_global {v : ℝ → ℝ} {GN g : ℝ} (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g)
    (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN) : ∀ x, v x - x ≤ v GN - GN := by
  have hcc : ConcaveOn ℝ Set.univ (fun x => v x - x) := hc.sub (convexOn_id convex_univ)
  exact IsMaxOn.of_isLocalMax_of_convex_univ (isLocalMax_of_forall_ge (by linarith) hN) hcc

/-- **(b) Voluntary contributions underprovide a public good.** `n > 1` beings each value the good at `v` of its
level (`v` strictly increasing and concave) and pay for their contributions one for one. In a Nash equilibrium with
total `GN`, a contributor giving `g > 0` best-responds (I1). The Samuelson level `GS` maximizes the total surplus
`n v x - x` over `x ≥ 0`. Then `GN ≤ GS`. -/
theorem publicGood_underprovision {v : ℝ → ℝ} {n GN GS g : ℝ} (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hGN : 0 ≤ GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) : GN ≤ GS := by
  have h1 := nash_global hc hg hN GS
  have h2 := hS GN hGN
  by_contra h
  push Not at h
  have h4 := hv h
  nlinarith [mul_pos (sub_pos.2 hn) (sub_pos.2 h4)]

/-- **(b) Strict underprovision and its cost.** If moreover `v` is differentiable at `GN > 0`, the Nash total is
strictly below the Samuelson level and gives strictly less total surplus: at `GN` each contributor's marginal value is
`1`, so the group's is `n > 1`. Compulsory financing of `GS` (a levy, which no one can avoid) reaches the Samuelson
level, so it gains `n v GS - GS - (n v GN - GN) > 0`. -/
theorem publicGood_strict {v : ℝ → ℝ} {n GN GS g : ℝ} (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hpos : 0 < GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) (hd : DifferentiableAt ℝ v GN) :
    n * v GN - GN < n * v GS - GS ∧ GN < GS := by
  have hglob := nash_global hc hg hN
  have h1 := (isLocalMax_of_forall hglob).hasDerivAt_eq_zero (hd.hasDerivAt.sub (hasDerivAt_id' GN))
  have hW : n * v GN - GN < n * v GS - GS := by
    by_contra hle
    push Not at hle
    have hmax : IsLocalMax (fun x => n * v x - x) GN :=
      isLocalMax_of_forall_ge (c := 0) hpos fun x hx => (hS x hx).trans hle
    have h2 := hmax.hasDerivAt_eq_zero ((hd.hasDerivAt.const_mul n).sub (hasDerivAt_id' GN))
    have h3 : deriv v GN = 1 := by linarith
    rw [h3] at h2
    linarith
  refine ⟨hW, lt_of_le_of_ne (publicGood_underprovision hn hv hc hg hN hpos.le hS) fun h => ?_⟩
  rw [h] at hW
  exact lt_irrefl _ hW

variable {W : World} {C : Contract W}

/-- **(b) The veil rejects leaving a public good to voluntary contributions (every chooser).** Under TU: if under
the voluntary law `lv` the group `G` (the `n` beneficiaries) gets the surplus at the Nash total, and under the
compulsory law `lc` the surplus at the Samuelson level (each plus the same `κ`), then `lv` is not justified. -/
theorem voluntary_not_justified {G : Finset W.Being} {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS g κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hlc : lc ∈ C.feasible)
    (hvol : ∀ s, total C G lv s = n * v GN - GN + κ) (hcomp : ∀ s, total C G lc s = n * v GS - GS + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lv s c ≤ C.welfare lc s c) (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hpos : 0 < GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) (hd : DifferentiableAt ℝ v GN) :
    ¬ C.Justified lv := by
  have h := (publicGood_strict hn hv hc hg hN hpos hS hd).1
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlc hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hvol, hcomp] <;> linarith

end PublicGood

/-! ## 5. (c) Monopoly -/

section Monopoly

/-- **(c) A monopoly produces too little: the deadweight loss is positive.** Inverse demand `P` (decreasing at the
monopoly output, `P' < 0`), cost `K`, consumers' gross benefit `U` with `U' = P`. The monopolist's output `qM > 0`
maximizes its profit `q P q - K q` over `q ≥ 0` (I1), and `qE` maximizes the total surplus `U - K` over `q ≥ 0`. Then
the monopoly's total surplus is strictly below the efficient one. (At `qM` the surplus has slope
`-qM P'(qM) > 0`.) -/
theorem monopoly_inefficient {U P K : ℝ → ℝ} {qM qE : ℝ} (hU : HasDerivAt U (P qM) qM)
    (hP : DifferentiableAt ℝ P qM) (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM)
    (hM : ∀ q, 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) (hE : ∀ q, 0 ≤ q → U q - K q ≤ U qE - K qE) :
    U qM - K qM < U qE - K qE := by
  have h1 := (isLocalMax_of_forall_ge (c := 0) hq hM).hasDerivAt_eq_zero
    (((hasDerivAt_id' qM).mul hP.hasDerivAt).sub hK.hasDerivAt)
  by_contra hle
  push Not at hle
  have h2 := (isLocalMax_of_forall_ge (c := 0) hq fun q hq0 => (hE q hq0).trans hle).hasDerivAt_eq_zero
    (hU.sub hK.hasDerivAt)
  nlinarith [mul_pos hq (neg_pos.2 hslope)]

/-- **(c) Linear demand.** Inverse demand `a - b q`, constant marginal cost `c < a`, `b > 0`. The monopoly output
`qM` (`2 b qM = a - c`) maximizes profit, the efficient output `qE` (`b qE = a - c`) maximizes total surplus
`(a - c) q - b q²/2`, `qM < qE`, and the deadweight loss is `b qM²/2 = (a - c)²/(8 b) > 0`. -/
theorem linear_monopoly {a b c qM qE : ℝ} (hb : 0 < b) (hac : c < a) (hqM : 2 * b * qM = a - c)
    (hqE : b * qE = a - c) :
    (∀ q, (a - b * q - c) * q ≤ (a - b * qM - c) * qM) ∧
    (∀ q, (a - c) * q - b * q ^ 2 / 2 ≤ (a - c) * qE - b * qE ^ 2 / 2) ∧ qM < qE ∧
    ((a - c) * qE - b * qE ^ 2 / 2) - ((a - c) * qM - b * qM ^ 2 / 2) = b * qM ^ 2 / 2 ∧
    b * qM ^ 2 / 2 = (a - c) ^ 2 / (8 * b) ∧ 0 < (a - c) ^ 2 / (8 * b) := by
  have hE2 : qE = 2 * qM := by
    have : b * qE = b * (2 * qM) := by linarith
    exact mul_left_cancel₀ hb.ne' this
  have hqMpos : 0 < qM := by nlinarith
  have ha : a = 2 * b * qM + c := by linarith
  subst hE2 ha
  refine ⟨fun q => ?_, fun q => ?_, by linarith, ?_, ?_, by positivity⟩
  · nlinarith [mul_nonneg hb.le (sq_nonneg (q - qM))]
  · nlinarith [mul_nonneg hb.le (sq_nonneg (q - 2 * qM))]
  · ring
  · field_simp
    ring

/-- **(c) A price cap restores output.** With linear demand, a cap `p` on the price between marginal cost and the
monopoly price (`c ≤ p`, `2 p ≤ a + c`) makes the output `qc` that consumers demand at `p` (`b qc = a - p`) the
monopolist's best output (I1): no output earns more under the cap. At `p = c` that output is the efficient one. The
cap leaves the firm free to choose its output, and keeps a margin `p - c`. -/
theorem price_cap {a b c p qc : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c) (hqc : b * qc = a - p) :
    ∀ q, 0 ≤ q → (min (a - b * q) p - c) * q ≤ (min (a - b * qc) p - c) * qc := by
  intro q hq
  have hqc' : a - b * qc = p := by linarith
  rw [hqc', min_self]
  rcases le_total p (a - b * q) with h | h
  · rw [min_eq_right h]
    have : q ≤ qc := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · rw [min_eq_left h]
    have hq' : qc ≤ q := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hq') (by nlinarith : (0 : ℝ) ≤ b * (q + qc) - (a - c))]

/-- **(c) The cap raises total surplus.** Under the hypotheses of `price_cap`, with `2 b qM = a - c`: the output under
the cap is at least the monopoly output, and the total surplus `(a - c) q - b q²/2` is at least the monopoly's;
strictly more when the cap is below the monopoly price (`2 p < a + c`). -/
theorem price_cap_surplus {a b c p qc qM : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c)
    (hqc : b * qc = a - p) (hqM : 2 * b * qM = a - c) :
    qM ≤ qc ∧ (a - c) * qM - b * qM ^ 2 / 2 ≤ (a - c) * qc - b * qc ^ 2 / 2 ∧
    (2 * p < a + c → (a - c) * qM - b * qM ^ 2 / 2 < (a - c) * qc - b * qc ^ 2 / 2) := by
  have h1 : qM ≤ qc := by nlinarith
  have h2 : qc ≤ 2 * qM := by nlinarith
  refine ⟨h1, ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · have h1' : qM < qc := by nlinarith
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1') (by linarith : (0 : ℝ) < 3 * qM - qc + (qc - qM)))]

variable {W : World} {C : Contract W}

/-- **(c) The veil rejects an unregulated monopoly when a correction is feasible (every chooser).** Under TU: if
under `lm` the group `G` (firm and consumers) gets the surplus at the monopoly output, and under `lr` (a price cap
or competition) the efficient surplus, then `lm` is not justified. -/
theorem monopoly_not_justified {G : Finset W.Being} {lm lr : C.Law} {U P K : ℝ → ℝ} {qM qE κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hlr : lr ∈ C.feasible)
    (hmon : ∀ s, total C G lm s = U qM - K qM + κ) (hreg : ∀ s, total C G lr s = U qE - K qE + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lm s c ≤ C.welfare lr s c) (hU : HasDerivAt U (P qM) qM)
    (hP : DifferentiableAt ℝ P qM) (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM)
    (hM : ∀ q, 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) (hE : ∀ q, 0 ≤ q → U q - K q ≤ U qE - K qE) :
    ¬ C.Justified lm := by
  have h := monopoly_inefficient hU hP hK hslope hq hM hE
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlr hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hmon, hreg] <;> linarith

end Monopoly

/-! ## 6. (d) Hidden information: lemons -/

section Lemons

open Classical in
/-- What a buyer expects a car offered at price `p` to be worth, in Akerlof's two-type market: a share `lam` of the
cars is good. Good cars are worth `sG` to their sellers and `bG` to buyers, bad cars `sB` and `bB`. Sellers offer a
car when the price is at least what it is worth to them (I1), so at a price `p ≥ sG` both types are offered and the
buyer expects the average; below `sG` only bad cars are offered. -/
noncomputable def lemonValue (lam sG bG bB p : ℝ) : ℝ := if sG ≤ p then lam * bG + (1 - lam) * bB else bB

/-- **(d) Unravelling.** If the average value to buyers falls short of what a good car is worth to its seller,
`lam bG + (1 - lam) bB < sG`, then at every competitive price (one equal to what buyers expect a car offered at that
price to be worth) the good cars are kept off the market, although each is worth more to buyers than to its seller. -/
theorem lemons_unravel {lam sG bG bB : ℝ} (hfail : lam * bG + (1 - lam) * bB < sG) :
    ∀ p, p = lemonValue lam sG bG bB p → p < sG := by
  intro p hp
  by_contra h
  push Not at h
  simp only [lemonValue, h, ↓reduceIte] at hp
  linarith

/-- **(d) Only lemons trade.** In the same market, if bad cars are worth more to buyers than to sellers
(`sB ≤ bB`) and `bB < sG`, the price `bB` is competitive: bad cars trade at it, good ones do not. -/
theorem lemons_only_bad_trade {lam sG bG bB sB : ℝ} (hB : sB ≤ bB) (hBG : bB < sG) :
    sB ≤ bB ∧ bB = lemonValue lam sG bG bB bB ∧ bB < sG := by
  refine ⟨hB, ?_, hBG⟩
  simp only [lemonValue, not_le.2 hBG, ↓reduceIte]

/-- **(d) Exactly when good cars trade.** With `sB ≤ sG`, there is a competitive price at which good cars are offered
if and only if the average value to buyers is at least what a good car is worth to its seller. -/
theorem lemons_iff {lam sG bG bB sB : ℝ} (hs : sB ≤ sG) :
    (∃ p, sB ≤ p ∧ p = lemonValue lam sG bG bB p ∧ sG ≤ p) ↔ sG ≤ lam * bG + (1 - lam) * bB := by
  constructor
  · rintro ⟨p, -, hp, hsp⟩
    simp only [lemonValue, hsp, ↓reduceIte] at hp
    linarith
  · intro h
    refine ⟨lam * bG + (1 - lam) * bB, by linarith, ?_, h⟩
    simp only [lemonValue, h, ↓reduceIte]

/-- **(d) Disclosure restores trade.** When quality is disclosed, good cars trade at any price in `[sG, bG]` and bad
cars at any price in `[sB, bB]`, and both sides gain. The gains from trade rise from `(1 - lam)(bB - sB)` (only lemons
trade) to `lam (bG - sG) + (1 - lam)(bB - sB)`: by `lam (bG - sG) > 0` when some cars are good and worth more to
buyers. -/
theorem disclosure_gain {lam sG bG bB sB : ℝ} (hlam : 0 < lam) (hG : sG < bG) :
    (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB) := by
  nlinarith [mul_pos hlam (sub_pos.2 hG)]

variable {W : World} {C : Contract W}

/-- **(d) The veil rejects a market without disclosure when disclosure is feasible (every chooser).** Under TU: if
under `ln` the group `G` (buyers and sellers, with `N > 0` cars) gets only the lemons' gains from trade, and under
the disclosure law `ld` all the gains, then `ln` is not justified. -/
theorem nondisclosure_not_justified {G : Finset W.Being} {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hld : ld ∈ C.feasible)
    (hno : ∀ s, total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln := by
  have h := mul_lt_mul_of_pos_left (disclosure_gain (bB := bB) (sB := sB) hlam hG) hN
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hld hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hno, hdis] <;> linarith

end Lemons

/-! ## 7. (e) Regulators are actors too: the test for regulation -/

section Regulation

/- `jensen_weighted`, `value_by_being`, `sum_prob_add` and the regulation premise (`Regulation` and its
theorems) moved to the core (`Lex.jensen_weighted`, `Lex.Contract.Regulation`, …; deprecated aliases at the end). -/

end Regulation

/-! ## 8. (f) The missing pre-birth insurance market

`Lex.Markets` derives that a justified law is a free market after a lump-sum redistribution
(`Justified.marketAfterRedistribution`), and that laissez-faire from unequal endowments can be rejected
(`laissezFaire_rejected`). Read the redistribution as the correction of a missing market: nobody can insure, before
birth, against the position they will be born into. This section gives the general reason at the level of welfare,
for any contract (Jensen), and the next one shows how incentives bound it when the redistribution must use a tax that
distorts. -/

section Insurance

variable {W : World} {C : Contract W}

/-- The chance-weighted mean welfare of `G` under `l` in state `s`. -/
noncomputable def mean (C : Contract W) (G : Finset W.Being) (l : C.Law) (s : C.State) : ℝ :=
  (∑ b ∈ G, C.chance b * C.welfare l s b) / ∑ b ∈ G, C.chance b

/-- **(f) The veil is the missing pre-birth insurance market (every chooser).** Nobody can insure, before birth,
against the position they will be born into. Let `le` give every being in `G` the chance-weighted mean of what `lu`
gives `G`, state by state, and leave everyone else as under `lu` (a safety net that costs nothing in total). If `lu`
is unequal within `G` in some state, every increasing concave chooser weakly prefers `le` (Jensen) and a maximin-type
chooser (`min · μ`) strictly: `le` is superior. -/
theorem equalize_superior {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ mean C G lu s) : C.Superior le lu := by
  obtain ⟨s0, b1, hb1, hne1⟩ := hne
  have hGle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare lu s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare le s b) := by
    intro φ hφ s
    have e : ∑ b ∈ G, C.chance b * φ (C.welfare le s b) = ∑ b ∈ G, C.chance b * φ (mean C G lu s) :=
      Finset.sum_congr rfl fun b hb => by rw [hin s b hb]
    rw [e, ← Finset.sum_mul]
    exact jensen_weighted hφ.2 G C.chance (C.welfare lu s) fun b _ => C.chance_pos b
  -- the strict part, for `φ = min · μ` with `μ` the mean in state `s0`
  have hlt0 : ∑ b ∈ G, C.chance b * min (C.welfare lu s0 b) (mean C G lu s0) <
      ∑ b ∈ G, C.chance b * min (C.welfare le s0 b) (mean C G lu s0) := by
    have hr : ∑ b ∈ G, C.chance b * min (C.welfare le s0 b) (mean C G lu s0) =
        ∑ b ∈ G, C.chance b * mean C G lu s0 :=
      Finset.sum_congr rfl fun b hb => by rw [hin s0 b hb, min_self]
    rw [hr]
    have hP : 0 < ∑ b ∈ G, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b1, hb1⟩
    obtain ⟨b2, hb2, hlt2⟩ : ∃ b ∈ G, C.welfare lu s0 b < mean C G lu s0 := by
      by_contra hcon
      push Not at hcon
      have hgt1 : mean C G lu s0 < C.welfare lu s0 b1 := lt_of_le_of_ne (hcon b1 hb1) (Ne.symm hne1)
      have hsum : ∑ b ∈ G, C.chance b * mean C G lu s0 < ∑ b ∈ G, C.chance b * C.welfare lu s0 b :=
        Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hcon b hb) (C.chance_pos b).le)
          ⟨b1, hb1, mul_lt_mul_of_pos_left hgt1 (C.chance_pos b1)⟩
      have hμ : mean C G lu s0 * ∑ b ∈ G, C.chance b = ∑ b ∈ G, C.chance b * C.welfare lu s0 b := by
        rw [mean, div_mul_cancel₀ _ hP.ne']
      rw [← Finset.sum_mul] at hsum
      linarith
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (C.chance_pos b).le)
      ⟨b2, hb2, mul_lt_mul_of_pos_left (by rw [min_eq_left hlt2.le]; exact hlt2) (C.chance_pos b2)⟩
  exact superior_of_groupState hout hGle ⟨fun x => min x (mean C G lu s0), chooser_min _, s0, hlt0⟩

/-- **(f) The veil rejects leaving positions unequal when a costless safety net is feasible (every chooser).** -/
theorem unequal_not_justified {G : Finset W.Being} {lu le : C.Law} (hle : le ∈ C.feasible)
    (hin : ∀ s b, b ∈ G → C.welfare le s b = mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ mean C G lu s) : ¬ C.Justified lu := fun h =>
  h.2 le hle (equalize_superior hin hout hne)

end Insurance

/-! ## 9. (f) Incentives bound the safety net

A lump-sum redistribution needs to know whom to tax. Productivity is private, so a real safety net taxes income,
and the tax blunts effort (I1). The model: each position has a productivity `a`, chooses its effort, pays a flat tax
`t` on what it produces, and receives an equal share of the revenue. -/

section Tax

/-- **I1 in the labour market.** A worker of productivity `a` who keeps the share `1 - t` of what it produces and
bears the effort cost `e²/2` does best with effort `(1 - t) a`, and then gets `(1 - t)² a² / 2`. Taxes reduce effort:
effort falls as `t` rises. -/
theorem effort_best (t a e : ℝ) :
    (1 - t) * a * e - e ^ 2 / 2 ≤ (1 - t) * a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 ∧
    (1 - t) * a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 = (1 - t) ^ 2 * a ^ 2 / 2 :=
  ⟨by nlinarith [sq_nonneg (e - (1 - t) * a)], by ring⟩

variable {ι : Type*} [Fintype ι]

/-- The average of `x` over the positions. -/
noncomputable def avg (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- The welfare of position `i` (productivity squared `x i`) under a flat tax `t` whose revenue is paid back equally
to all: its own net income `(1 - t)² x i / 2` at its best effort, plus its share of the revenue,
`t (1 - t) · avg x`. -/
noncomputable def taxWelfare (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1 - t) ^ 2 * x i / 2 + t * (1 - t) * avg x

/-- **The budget balances.** At the best efforts `(1 - t) a i`, the revenue `Σ t · a i · (1 - t) a i` is exactly
what paying back `t (1 - t) · avg (a²)` to each position costs. -/
theorem budget_balanced [Nonempty ι] (t : ℝ) (a : ι → ℝ) :
    ∑ i, t * a i * ((1 - t) * a i) = Fintype.card ι * (t * (1 - t) * avg (fun i => a i ^ 2)) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card ι : ℝ) * (t * (1 - t) * avg (fun i => a i ^ 2)) = t * (1 - t) * ∑ i, a i ^ 2 := by
    unfold avg
    field_simp
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **(f) Incentives bound the safety net (every chooser).** Taxes above `1/2` (the top of the revenue curve) leave
every position strictly worse off than the tax `1/2`, whenever average productivity is positive. -/
theorem laffer (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hX : 0 < avg x) {t : ℝ} (ht : 1 / 2 < t) (ht1 : t ≤ 1)
    (i : ι) : taxWelfare x t i < taxWelfare x (1 / 2) i := by
  unfold taxWelfare
  have h1 : (1 - t) ^ 2 ≤ (1 - 1 / 2) ^ 2 := by nlinarith
  have h2 : t * (1 - t) < 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_pos_of_pos (sub_pos.2 ht)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hx i), mul_lt_mul_of_pos_right h2 hX]

/-- The tax that maximizes the worst-off position's welfare: `(X - m) / (2 X - m)`, with `X` the average and `m` the
lowest productivity. -/
noncomputable def tstar (X m : ℝ) : ℝ := (X - m) / (2 * X - m)

/-- **(f) The maximin chooser's safety net is interior.** Let `i0` have the lowest productivity `m = x i0 ≥ 0`,
below the average `X`. At every tax `i0` is the worst-off position, and its welfare is uniquely maximized at
`t* = (X - m)/(2X - m)`, with `0 < t* ≤ 1/2`, and `t* < 1/2` when `m > 0`: some redistribution, never full
equalization. -/
theorem maximin_interior (x : ι → ℝ) {i0 : ι} (hmin : ∀ i, x i0 ≤ x i) (h0 : 0 ≤ x i0) (hlt : x i0 < avg x) :
    0 < tstar (avg x) (x i0) ∧ tstar (avg x) (x i0) ≤ 1 / 2 ∧ (0 < x i0 → tstar (avg x) (x i0) < 1 / 2) ∧
    (∀ t i, taxWelfare x t i0 ≤ taxWelfare x t i) ∧
    (∀ t, t ≠ tstar (avg x) (x i0) → taxWelfare x t i0 < taxWelfare x (tstar (avg x) (x i0)) i0) := by
  set X := avg x with hXdef
  set m := x i0 with hm
  have hD : 0 < 2 * X - m := by linarith
  have hts : X - m = (2 * X - m) * tstar X m := by
    unfold tstar
    rw [mul_div_assoc', eq_div_iff hD.ne']
    ring
  refine ⟨div_pos (by linarith) hD, ?_, fun hm0 => ?_, fun t i => ?_, fun t ht => ?_⟩
  · unfold tstar; rw [div_le_iff₀ hD]; linarith
  · unfold tstar; rw [div_lt_iff₀ hD]; linarith
  · unfold taxWelfare
    nlinarith [mul_le_mul_of_nonneg_left (hmin i) (sq_nonneg (1 - t))]
  · have key : taxWelfare x (tstar X m) i0 - taxWelfare x t i0 = (2 * X - m) / 2 * (t - tstar X m) ^ 2 := by
      unfold taxWelfare
      rw [← hXdef, ← hm]
      linear_combination (tstar X m - t) * hts
    have : 0 < (t - tstar X m) ^ 2 := by
      have : t - tstar X m ≠ 0 := sub_ne_zero.2 ht
      positivity
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (2 * X - m) / 2) this]

/-- **(f) The utilitarian chooser's net is zero in this economy.** Welfare here is linear in income, so the sum of
welfare is `n X (1 - t²) / 2`, strictly highest at `t = 0`: a utilitarian chooser buys no insurance against its
position when insurance blunts effort. -/
theorem utilitarian_corner [Nonempty ι] (x : ι → ℝ) (hX : 0 < avg x) {t : ℝ} (ht : t ≠ 0) :
    ∑ i, taxWelfare x t i < ∑ i, taxWelfare x 0 i := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ t, ∑ i, taxWelfare x t i = Fintype.card ι * avg x * (1 - t ^ 2) / 2 := by
    intro t
    have hx : ∑ i, x i = Fintype.card ι * avg x := by
      unfold avg; field_simp
    simp only [taxWelfare, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, hx]
    ring
  rw [hsum, hsum]
  have : 0 < t ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos hn hX) this]

/-- **(f) Choosers disagree on the size of the net.** Where productivities differ, the utilitarian chooser
strictly prefers no tax to the maximin chooser's tax `t*`, and the worst-off position strictly prefers `t*` to no tax.
So neither law is superior to the other, and the veil leaves the size of the net open between `0` and `1/2`. -/
theorem choosers_disagree_on_net [Nonempty ι] (x : ι → ℝ) {i0 : ι} (hmin : ∀ i, x i0 ≤ x i) (h0 : 0 ≤ x i0)
    (hlt : x i0 < avg x) :
    ∑ i, taxWelfare x (tstar (avg x) (x i0)) i < ∑ i, taxWelfare x 0 i ∧
      taxWelfare x 0 i0 < taxWelfare x (tstar (avg x) (x i0)) i0 := by
  obtain ⟨hpos, -, -, -, hmax⟩ := maximin_interior x hmin h0 hlt
  exact ⟨utilitarian_corner x (by linarith) hpos.ne', hmax 0 hpos.ne⟩

/-- The welfare of a position with productivity squared `x` under the tax `t`, in a two-position economy with
productivities squared `xL` and `xH`, written as a polynomial in `t`. -/
noncomputable def u2 (xL xH x : ℝ) : ℝ → ℝ := fun t => x / 2 + ((xL + xH) / 2 - x) * t + (x / 2 - (xL + xH) / 2) * t ^ 2

/-- `u2` is the two-position tax welfare. -/
theorem u2_eq (xL xH x t : ℝ) : u2 xL xH x t = (1 - t) ^ 2 * x / 2 + t * (1 - t) * ((xL + xH) / 2) := by
  unfold u2; ring

theorem u2_hasDerivAt (xL xH x : ℝ) : HasDerivAt (u2 xL xH x) ((xL + xH) / 2 - x) 0 := by
  unfold u2
  exact ((((hasDerivAt_id' (0 : ℝ)).const_mul ((xL + xH) / 2 - x)).const_add (x / 2)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (x / 2 - (xL + xH) / 2))).congr_deriv (by simp)

/-- **(f) Every smooth chooser that values the poorer position's marginal welfare more wants a positive net.** In a
two-position economy (equal chances, productivities squared `xL < xH`), a chooser `φ` differentiable at the two
positions' untaxed welfare with `φ'(xL/2) > φ'(xH/2)` (strictly concave between them) strictly prefers some tax in
`(0, 1/2)` to no tax. With `laffer`, such a chooser's best tax, if it has one, lies in `(0, 1/2]`. A utilitarian
chooser (`φ' = 1` everywhere) is the exception: see `utilitarian_corner`. -/
theorem smooth_chooser_wants_net {φ : ℝ → ℝ} {xL xH d₁ d₂ : ℝ} (hx : xL < xH)
    (h1 : HasDerivAt φ d₁ (xL / 2)) (h2 : HasDerivAt φ d₂ (xH / 2)) (hd : d₂ < d₁) :
    ∃ t, 0 < t ∧ t < 1 / 2 ∧
      φ (u2 xL xH xL 0) + φ (u2 xL xH xH 0) < φ (u2 xL xH xL t) + φ (u2 xL xH xH t) := by
  have e1 : u2 xL xH xL 0 = xL / 2 := by simp [u2]
  have e2 : u2 xL xH xH 0 = xH / 2 := by simp [u2]
  have hL : HasDerivAt (fun t => φ (u2 xL xH xL t)) (d₁ * ((xL + xH) / 2 - xL)) 0 :=
    (e1 ▸ h1 : HasDerivAt φ d₁ (u2 xL xH xL 0)).comp 0 (u2_hasDerivAt xL xH xL)
  have hH : HasDerivAt (fun t => φ (u2 xL xH xH t)) (d₂ * ((xL + xH) / 2 - xH)) 0 :=
    (e2 ▸ h2 : HasDerivAt φ d₂ (u2 xL xH xH 0)).comp 0 (u2_hasDerivAt xL xH xH)
  have hV := hL.add hH
  have hpos : 0 < d₁ * ((xL + xH) / 2 - xL) + d₂ * ((xL + xH) / 2 - xH) := by
    nlinarith [mul_pos (sub_pos.2 hd) (sub_pos.2 hx)]
  have ev1 := hV.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht1, ht2⟩ := (ev1.and ev2).exists
  simp only [zero_add, smul_eq_mul] at ht1
  refine ⟨t, ht2.1, ht2.2, ?_⟩
  have := mul_pos ht2.1 ht1
  rw [← mul_assoc, mul_inv_cancel₀ ht2.1.ne', one_mul] at this
  simp only [Pi.add_apply] at this
  linarith

variable {W : World} {C : Contract W}

/-- **(f) The veil rejects taxes above the top of the revenue curve (every chooser).** If the laws `tax t` give
each being `b` in `G` the welfare of its position `pos b` under the tax `t`, and treat everyone else alike, then for
`1/2 < t ≤ 1` the law `tax t` is not justified when `tax (1/2)` is feasible. -/
theorem laffer_not_justified {G : Finset W.Being} (hG : G.Nonempty) [Nonempty C.State] {tax : ℝ → C.Law}
    {pos : W.Being → ι} {x : ι → ℝ} (hin : ∀ t s b, b ∈ G → C.welfare (tax t) s b = taxWelfare x t (pos b))
    (hout : ∀ t t' s b, b ∉ G → C.welfare (tax t) s b = C.welfare (tax t') s b)
    (hfeas : tax (1 / 2) ∈ C.feasible) (hx : ∀ i, 0 ≤ x i) (hX : 0 < avg x) {t : ℝ} (ht : 1 / 2 < t)
    (ht1 : t ≤ 1) : ¬ C.Justified (tax t) := by
  intro h
  refine h.efficient ⟨tax (1 / 2), hfeas, fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hin _ _ _ hb, hin _ _ _ hb]
      exact (laffer x hx hX ht ht1 (pos b)).le
    · rw [hout t (1 / 2) s b hb]
  · obtain ⟨s0⟩ := ‹Nonempty C.State›
    obtain ⟨b, hb⟩ := hG
    exact ⟨s0, b, by rw [hin _ _ _ hb, hin _ _ _ hb]; exact laffer x hx hX ht ht1 (pos b)⟩

end Tax

/-! ## Moved here (from `Lex.TaxBases` and `Lex.SocialInsurance`): deadweight losses and price
wedges, beside `not_justified_of_total_lt`; pools of a common shock, beside `equalize_superior` -/

section Core5

variable {W : World} {C : Contract W}

/-- **A pure deadweight loss is rejected (every chooser, given transfers).** Let the law `l` and a feasible law `l'`
differ only in how revenue is raised, so that the group's total welfare under each is a clean economy's total surplus
(`S` under `l`, `S'` under `l'`) plus the same remainder, and leave the beings outside the group no worse off. If
lump-sum transfers within the group are feasible (`Contract.Transfers`) and `S < S'`, then `l` is not justified: the
gain can be shared so that every being is at least as well off and some better off. Every chooser. -/
theorem not_justified_of_deadweight [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.Transfers C G)
    {l l' : C.Law} {S S' : ℝ} (hlt : S < S') (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S') : ¬ C.Justified l := by
  refine not_justified_of_total_lt hTr.tu hl' hout (fun s => ?_) ?_
  · linarith [hacc s]
  · obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, by linarith [hacc s]⟩

/-- **A price wedge costs surplus (clean).** Let `xo` be the only maximizer of `f x - q₀ x` (the surplus at the true
price `q₀`), and let the chooser face the price `q ≠ q₀` (a tax or subsidy wedge) and pick `x`, a maximizer of
`f x - q x` at which `f` has a derivative. Then `x` gives strictly less surplus at the true price than `xo`. -/
theorem wedge_loss {f : ℝ → ℝ} {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x)
    (hd : HasDerivAt f d x) (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) :
    f x - q₀ * x < f xo - q₀ * xo := by
  have h1 : d - q = 0 :=
    (isLocalMax_of_forall (f := fun x' => f x' - q * x') hx).hasDerivAt_eq_zero
      (hd.sub ((hasDerivAt_id' x).const_mul q) |>.congr_deriv (by ring))
  refine hxo x fun he => hq ?_
  subst he
  have hmax : ∀ x', f x' - q₀ * x' ≤ f x - q₀ * x := fun x' => by
    rcases eq_or_ne x' x with rfl | hne
    · exact le_rfl
    · exact (hxo x' hne).le
  have h2 : d - q₀ = 0 :=
    (isLocalMax_of_forall (f := fun x' => f x' - q₀ * x') hmax).hasDerivAt_eq_zero
      (hd.sub ((hasDerivAt_id' x).const_mul q₀) |>.congr_deriv (by ring))
  linarith

/-- **The veil rejects a price wedge (every chooser, given transfers).** Under the hypotheses of `wedge_loss`: if the
law `l` leaves the choice at the wedge and a feasible law `l'` at the true price, the laws differ only in that (the
group's totals differ by the surplus `f · - q₀ ·` at the two choices), and beings outside the group are no worse off,
then `l` is not justified. It covers a tax on an intermediate input (`input_tax_loss`: VAT's credit chain, robots and
computation as inputs), a deduction at a rate other than the external benefit (`deduction_wrong_rate`), a reduced or
raised rate on one good where tastes are separable, and an excise above the harm on competent buyers. -/
theorem not_justified_of_wedge [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.Transfers C G) {f : ℝ → ℝ}
    {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo)) : ¬ C.Justified l :=
  not_justified_of_deadweight hTr (wedge_loss hx hd hxo hq) hl' hout hacc

/-- Under a common shock every member's welfare in a state is the group's mean there. -/
theorem mean_of_common {G : Finset W.Being} {l : C.Law} {v : C.State → ℝ} (hG : G.Nonempty)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = v s) (s : C.State) : mean C G l s = v s := by
  unfold mean
  have hpos : 0 < ∑ b ∈ G, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) hG
  have e : ∑ b ∈ G, C.chance b * C.welfare l s b = (∑ b ∈ G, C.chance b) * v s := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [h s b hb]
  rw [e, mul_div_cancel_left₀ _ hpos.ne']

/-- **(a) Within a common shock, pooling among the exposed buys nothing (every chooser).** If every member of `G`
gets the same welfare `v s` in each state under `l` (the workers of a trade in a recession), a mutual scheme that gives
each member the group's mean in each state, and leaves everyone else as under `l`, changes nobody's welfare: neither
law is superior to the other. Insurance of a common shock must reach beyond the exposed group (across beings not
exposed, `equalize_superior`, or across generations): a private mutual of the exposed cannot do it. -/
theorem pool_useless {G : Finset W.Being} {l lM : C.Law} {v : C.State → ℝ} (hG : G.Nonempty)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = v s)
    (hM : ∀ s, ∀ b ∈ G, C.welfare lM s b = mean C G l s)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare l s b) :
    (∀ s b, C.welfare lM s b = C.welfare l s b) ∧ ¬ C.Superior lM l ∧ ¬ C.Superior l lM := by
  have heq : ∀ s b, C.welfare lM s b = C.welfare l s b := by
    intro s b
    by_cases hb : b ∈ G
    · rw [hM s b hb, mean_of_common hG h s, h s b hb]
    · exact hout s b hb
  exact ⟨heq, Contract.not_superior_of_le fun s b => (heq s b).le,
    Contract.not_superior_of_le fun s b => (heq s b).ge⟩

end Core5

/-! ## 10. Models: every axiom of `Lex.Axioms` holds -/

namespace Models

open Worlds.Gen3 (B3 genM world upto_univ)

/-- In state 0 the producer and the consumer are bad actors; in state 1 the official is. -/
def badM (s : Fin 2) (b : B3) : Prop := (s = 0 ∧ b ≠ 2) ∨ (s = 1 ∧ b = 2)

/-- **A contract over the models' world for any finite economy.** The laws are `L`, the feasible ones `F`; `w` is
each being's welfare under each law in each state (bounded); an actor's action is a real number, `act` the one it
takes and `pay` its payoff, and `act` is a best response (I1). Two states, equally likely, which differ in who is bad
(G1, G2); every actor is self-interested (I2); resources and the environment are slack. Every axiom of `Lex.Axioms`
holds.
Superseded under G3 by `econ3`. -/
noncomputable abbrev econ (L : Type) (F : Set L) (w : L → Fin 2 → B3 → ℝ)
    (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200) (act : L → Fin 2 → B3 → ℝ)
    (pay : L → Fin 2 → B3 → ℝ → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world where
  Law := L
  feasible := F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨2, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badM]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := ℝ
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l s b => by rw [hpay, add_zero]
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hbr l s b a
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-- The veil's value in an `econ` contract, from the horizon `1` on. -/
theorem econ_value {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200}
    {act : L → Fin 2 → B3 → ℝ} {pay : L → Fin 2 → B3 → ℝ → ℝ} {hpay : ∀ l s b, pay l s b (act l s b) = w l s b}
    {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econ L F w hw act pay hpay hbr).value T φ l = ∑ s : Fin 2, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

/-! ### Models A and B: the externality, with and without transfers -/

/-- Splits of welfare between the producer and the consumer, within the model's bounds. (Welfare, not goods: the
goods-level allocations of `Lex.Markets` are not needed here.) -/
abbrev Split := {p : ℝ × ℝ // -100 ≤ p.1 ∧ p.1 ≤ 200 ∧ -100 ≤ p.2 ∧ p.2 ≤ 200}

/-- Welfare under a split: the producer gets the first part, the consumer the second, the official `0`. -/
def wA (p : Split) (_ : Fin 2) (b : B3) : ℝ := if b = 0 then p.1.1 else if b = 1 then p.1.2 else 0

theorem wA_bounds (p : Split) (s : Fin 2) (b : B3) : -100 ≤ wA p s b ∧ wA p s b ≤ 200 := by
  rcases p with ⟨⟨x, y⟩, h1, h2, h3, h4⟩
  unfold wA
  split_ifs
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩
  · norm_num

/-- The producer's payoff from the activity level `q`: `2q - q²/2`, plus its other welfare `c`. -/
noncomputable def πc (c q : ℝ) : ℝ := 2 * q - q ^ 2 / 2 + c

open Classical in
/-- Under the laissez-faire split `x0` the producer sets the activity level `2`, its best; nobody else acts. -/
noncomputable def actA (x0 : ℝ × ℝ) (p : Split) (_ : Fin 2) (b : B3) : ℝ := if p.1 = x0 ∧ b = 0 then 2 else 0

open Classical in
/-- Under the laissez-faire split the producer's payoff is `πc c` of its level; otherwise payoffs are welfare. -/
noncomputable def payA (x0 : ℝ × ℝ) (c : ℝ) (p : Split) (s : Fin 2) (b : B3) (a : ℝ) : ℝ :=
  if p.1 = x0 ∧ b = 0 then πc c a else wA p s b

theorem payA_act (c d : ℝ) (p : Split) (s : Fin 2) (b : B3) :
    payA (2 + c, d) c p s b (actA (2 + c, d) p s b) = wA p s b := by
  unfold payA actA
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    simp only [wA, h1, ↓reduceIte, πc]
    ring
  · rfl

theorem payA_best (c d : ℝ) (p : Split) (s : Fin 2) (b : B3) (a : ℝ) :
    payA (2 + c, d) c p s b a ≤ payA (2 + c, d) c p s b (actA (2 + c, d) p s b) := by
  unfold payA actA
  split_ifs
  · unfold πc
    nlinarith [sq_nonneg (a - 2)]
  · exact le_rfl

/-- The externality contracts: a producer whose activity harms the consumer (of the next generation) one for one;
under the laissez-faire split `(2 + c, d)` the producer sets its best level `2`. -/
noncomputable abbrev extC (F : Set Split) (c d : ℝ) : Contract world :=
  econ Split F wA wA_bounds (actA (2 + c, d)) (payA (2 + c, d) c) (payA_act c d) (payA_best c d)

theorem extC_value (F : Set Split) (c d : ℝ) {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : Split) :
    (extC F c d).value T φ p = 2 * (φ p.1.1 + φ p.1.2 + φ 0) := by
  rw [econ_value hT]
  simp [Fin.sum_univ_three, wA]
  ring

theorem extC_total (F : Set Split) (c d : ℝ) (p : Split) (s : (extC F c d).State) :
    total (extC F c d) {0, 1} p s = p.1.1 + p.1.2 := by
  simp [total, wA]

/-- Model A's feasible laws: every split whose total is at most the efficient surplus `1/2`. -/
noncomputable def FA : Set Split := {p | p.1.1 + p.1.2 ≤ 1 / 2}

/-- Model A's laissez-faire law: the producer sets level `2` and gets `2`, the consumer bears the harm `2`. -/
noncomputable def lfA : Split := ⟨(2, -2), by norm_num⟩
/-- Model A's Pigouvian law: level `1`, the charge `1` paid to the consumer. -/
noncomputable def lpA : Split := ⟨(1 / 2, 0), by norm_num⟩
/-- Model A's equal split of the efficient surplus. -/
noncomputable def eqA : Split := ⟨(1 / 4, 1 / 4), by norm_num⟩

/-- **The externality premise is consistent (Model A).** With payoff `2q - q²/2`, harm `q` and the efficient level
`1`, every field of `Externality` holds, in a contract where every axiom holds.
Superseded under G3 by `modelA3_externality`. -/
theorem modelA_externality :
    Externality (extC FA 0 (-2)) {0, 1} lfA lpA 0 id (πc 0) id 0 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by simp [payA, lfA]
  market := fun s => by
    rw [extC_total]
    simp [actA, lfA, πc]
    norm_num
  pigou := fun s => by
    rw [extC_total]
    simp [lpA, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

/-- **TU is consistent (Model A).** Every gain in the producer's and consumer's total can be shared out.
Superseded under G3 by `modelA3_TU`. -/
theorem modelA_TU : TU (extC FA 0 (-2)) {0, 1} := by
  intro p hp p' hp' hge
  have hd := hge 0
  rw [extC_total, extC_total] at hd
  obtain ⟨⟨x, y⟩, h1, h2, h3, h4⟩ := p
  obtain ⟨⟨x', y'⟩, h1', h2', h3', h4'⟩ := p'
  have hp2 : x' + y' ≤ 1 / 2 := hp'
  simp only at hd h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨⟨(x + (x' + y' - (x + y)) / 2, y + (x' + y' - (x + y)) / 2),
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    show (x + (x' + y' - (x + y)) / 2) + (y + (x' + y' - (x + y)) / 2) ≤ 1 / 2 by linarith, fun s b => ?_⟩
  rw [extC_total, extC_total]
  fin_cases b <;> simp [wA]

/-- **(a) In Model A the veil rejects laissez-faire**, as `Externality.not_justified` says.
Superseded under G3 by `modelA3_laissezFaire_not_justified`. -/
theorem modelA_laissezFaire_not_justified : ¬ (extC FA 0 (-2)).Justified lfA :=
  Externality.not_justified modelA_externality modelA_TU (show (1 / 2 : ℝ) + 0 ≤ 1 / 2 by norm_num)

/-- With total at most `1/2`, only the equal split gets `1/2` from the chooser `min · (1/4)`. -/
theorem min_sum_lt {x y : ℝ} (hxy : x + y ≤ 1 / 2) (hne : (x, y) ≠ (1 / 4, 1 / 4)) :
    min x (1 / 4) + min y (1 / 4) < 1 / 2 := by
  rcases lt_or_ge x (1 / 4) with hx | hx
  · have := min_le_right y (1 / 4)
    rw [min_eq_left hx.le]
    linarith
  · rcases lt_or_ge y (1 / 4) with hy | hy
    · have := min_le_right x (1 / 4)
      rw [min_eq_left hy.le]
      linarith
    · exfalso
      apply hne
      ext <;> simp <;> linarith

/-- **In Model A a justified law exists, and it corrects the externality:** the equal split of the efficient
surplus is justified.
Superseded under G3 by `modelA3_equal_justified`. -/
theorem modelA_equal_justified : (extC FA 0 (-2)).Justified eqA := by
  refine ⟨show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num, fun p' hp' => ?_⟩
  by_cases h : p' = eqA
  · subst h
    exact superior_irrefl _
  refine not_superior_of_lt (chooser_min (1 / 4)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  rw [extC_value _ _ _ hT, extC_value _ _ _ hT]
  have hne : (p'.1.1, p'.1.2) ≠ (1 / 4, 1 / 4) := fun he => h (Subtype.ext (by simpa [eqA] using he))
  have := min_sum_lt (show p'.1.1 + p'.1.2 ≤ 1 / 2 from hp') hne
  simp only [eqA, min_self]
  norm_num
  linarith

/-- **(f) In Model A the veil also rejects an unequal split of the efficient surplus** when the equal split is
feasible, as `unequal_not_justified` says: the safety-net premise is consistent.
Superseded under G3 by `modelA3_unequal_not_justified`. -/
theorem modelA_unequal_not_justified : ¬ (extC FA 0 (-2)).Justified lpA := by
  refine unequal_not_justified (G := {0, 1}) (le := eqA) (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num)
    (fun s b hb => ?_) (fun s b hb => ?_) ⟨0, 0, by simp, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [mean, wA, eqA, lpA] <;> norm_num
  · fin_cases b <;> simp_all [wA]
  · simp [mean, wA, lpA]
    norm_num

/-- Model B's laissez-faire law: the producer is poor (`-1`), the consumer rich (`1`). -/
noncomputable def lfB : Split := ⟨(-1, 1), by norm_num⟩
/-- Model B's Pigouvian law with the charge paid to the consumer: `(-5/2, 3)`. -/
noncomputable def lpB : Split := ⟨(-5 / 2, 3), by norm_num⟩
/-- Model B's feasible laws: only these two; no transfers. -/
noncomputable def FB : Set Split := {lfB, lpB}

/-- Model B satisfies the externality premise: payoff `2q - q²/2 - 3`, harm `q`, efficient level `1`.
Superseded under G3 by `modelB3_externality`. -/
theorem modelB_externality :
    Externality (extC FB (-3) 1) {0, 1} lfB lpB 0 id (πc (-3)) id 3 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by
    simp [payA, lfB]
    norm_num
  market := fun s => by
    rw [extC_total]
    simp [actA, lfB, πc]
    norm_num
  pigou := fun s => by
    rw [extC_total]
    simp [lpB, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

/-- **Without TU the veil may leave an externality uncorrected (Model B).** The laissez-faire law is justified,
although the Pigouvian law gives the producer and the consumer a larger total: the maximin-type chooser
`min · (-1)` prefers laissez-faire, because the charge falls on the poorer being.
Superseded under G3 by `modelB3_justified`. -/
theorem modelB_justified : (extC FB (-3) 1).Justified lfB ∧
    total (extC FB (-3) 1) {0, 1} lfB 0 < total (extC FB (-3) 1) {0, 1} lpB 0 := by
  refine ⟨⟨Or.inl rfl, fun p' hp' => ?_⟩, ?_⟩
  · simp only [FB, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [extC_value _ _ _ hT, extC_value _ _ _ hT]
      simp only [lfB, lpB, min_def]
      norm_num
  · rw [extC_total, extC_total]
    simp [lfB, lpB]
    norm_num

/-- **TU is needed.** In Model B every hypothesis of `Externality.not_justified` holds except TU, and its
conclusion fails; so TU fails there, and without it the veil does not reject laissez-faire.
Superseded under G3 by `modelB3_not_TU`. -/
theorem modelB_not_TU : ¬ TU (extC FB (-3) 1) {0, 1} := fun hTU =>
  Externality.not_justified modelB_externality hTU (Or.inr rfl) modelB_justified.1

/-! ### Models C and D: the test for regulation -/

/-- Welfare in the regulation models: only the consumer (being 1) is affected, with `f s` under the market law
(`false`) and `g s` under the regulation (`true`). -/
def wR (f g : Fin 2 → ℝ) (l : Bool) (s : Fin 2) (b : B3) : ℝ := if b = 1 then (if l then g s else f s) else 0

theorem wR_bounds {f g : Fin 2 → ℝ} (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200) (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200)
    (l : Bool) (s : Fin 2) (b : B3) : -100 ≤ wR f g l s b ∧ wR f g l s b ≤ 200 := by
  unfold wR
  split_ifs
  · exact hg s
  · exact hf s
  · norm_num

/-- The regulation contracts: two laws, the market (`false`) and the regulation (`true`), both feasible. -/
noncomputable abbrev regC (f g : Fin 2 → ℝ) (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200)
    (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200) : Contract world :=
  econ Bool Set.univ (wR f g) (wR_bounds hf hg) (fun _ _ _ => 0) (fun l s b _ => wR f g l s b)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

theorem regC_value {f g : Fin 2 → ℝ} {hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200} {hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Bool) :
    (regC f g hf hg).value T φ l = 4 * φ 0 + (φ (wR f g l 0 1) + φ (wR f g l 1 1)) := by
  rw [econ_value hT]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, wR]
  ring

/-- Model C, the market: the consumer gets `0` in both states. -/
noncomputable def fC : Fin 2 → ℝ := fun _ => 0
/-- Model C, the regulation: `2` when the official (being 2) is good (state 0), `-1` when it is bad and captured
(state 1). -/
noncomputable def gC : Fin 2 → ℝ := fun s => if s = 0 then 2 else -1

theorem fC_bounds : ∀ s, -100 ≤ fC s ∧ fC s ≤ 200 := fun s => by norm_num [fC]
theorem gC_bounds : ∀ s, -100 ≤ gC s ∧ gC s ≤ 200 := fun s => by
  unfold gC; split_ifs <;> norm_num

/-- Model C. -/
noncomputable abbrev bandC : Contract world := regC fC gC fC_bounds gC_bounds

/-- **The regulation premise is consistent (Model C).**
Superseded under G3 by `bandC3_regulation`. -/
theorem bandC_regulation : Regulation bandC {1} false true (fun _ => 0) 0 gC where
  market := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR, fC]
  regulated := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR]
  outside := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    simp [wR, hb]

/-- In Model C the official is bad exactly in state 1, where the regulation is captured: it does worse than the
best attainable `2`, and never better. So `Regulation.needs_failure`'s hypotheses hold, and its conclusion too: the
market (`0`) fails.
Superseded under G3 by `bandC3_capture`. -/
theorem bandC_capture : (∀ s, gC s ≤ 2) ∧ (∀ s, bandC.bad s 2 → gC s < 2) ∧ (0 : ℝ) < 2 := by
  refine ⟨fun s => ?_, fun s hs => ?_, by norm_num⟩
  · unfold gC; split_ifs <;> norm_num
  · fin_cases s
    · exact absurd hs (by simp [badM])
    · norm_num [gC]

/-- **Where the expected cost of regulating is below the failure's cost but the worst case is not, the veil does
not decide (Model C).** Both the market and the regulation are justified: the utilitarian chooser prefers the
regulation (expected outcome `1/2 > 0`), the maximin-type chooser `min · 0` the market (worst case `-1 < 0`).
Superseded under G3 by `band3_both_justified`. -/
theorem band_both_justified : bandC.Justified false ∧ bandC.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ⟨Set.mem_univ _, fun p' _ => ?_⟩⟩
  · cases p'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 0) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      simp [wR, fC, gC]
  · cases p'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      norm_num [wR, fC, gC]
    · exact superior_irrefl _

/-- Model D, the market: a fraud by the bad actors of state 0 costs the consumer `3`; otherwise it gets `2`. -/
noncomputable def fD : Fin 2 → ℝ := fun s => if s = 0 then -3 else 2
/-- Model D, the regulation: `-1` in both states. -/
noncomputable def gD : Fin 2 → ℝ := fun _ => -1

theorem fD_bounds : ∀ s, -100 ≤ fD s ∧ fD s ≤ 200 := fun s => by
  unfold fD; split_ifs <;> norm_num
theorem gD_bounds : ∀ s, -100 ≤ gD s ∧ gD s ≤ 200 := fun s => by norm_num [gD]

/-- Model D. -/
noncomputable abbrev riskyD : Contract world := regC fD gD fD_bounds gD_bounds

/-- **The premise that the market's outcome does not depend on the state is needed for the test (Model D).** When
the market is itself risky, a regulation whose expected outcome is worse than the market's (`-1` against `-1/2`)
can be justified: the maximin-type chooser `min · (-1)` prefers its certainty.
Superseded under G3 by `risky3_regulation_justified`. -/
theorem risky_regulation_justified : riskyD.Justified true ∧ ∑ s, gD s < ∑ s, fD s := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ?_⟩
  · cases p'
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      simp only [wR, fD, gD, min_def]
      norm_num
    · exact superior_irrefl _
  · simp [fD, gD, Fin.sum_univ_two]
    norm_num

/-! ### A safety net in numbers -/

/-- **(f) In numbers.** Two positions with productivities squared `1` and `3`: average `2`, and the worst-off
position's best tax is `t* = 1/3`, strictly inside `(0, 1/2)`. -/
theorem tax_example : avg (![1, 3] : Fin 2 → ℝ) = 2 ∧ tstar 2 1 = 1 / 3 ∧ 0 < tstar 2 1 ∧ tstar 2 1 < 1 / 2 := by
  refine ⟨by simp [avg, Fin.sum_univ_two]; norm_num, ?_, ?_, ?_⟩ <;> simp [tstar] <;> norm_num

/-! ### G3: the models with one bad actor per state

`econ` has two states: in state 0 the producer and the consumer are bad, in state 1 the official; so every being is bad
with chance one half, and G3 (bad actors a minority, the core's `BadMinority`) fails in every model above. `econ3` has
three equally likely states, in each of which the being of the same index is bad and no other (`Worlds.oneBad 3`), so
every being is bad with chance one third and G3 holds (`econ3_badMinority`). Models A–D are restated over it with the
same conclusions. In Models C and D the state-dependent outcomes follow the bad actor they name: the regulation is
captured where the official is bad (state 2), the market's fraud happens where the producer is bad (state 0). -/

/-- **A contract over the models' world with one bad actor per state** (`econ` with G3). The laws are `L`, the
feasible ones `F`; `w` is each being's welfare under each law in each of three states (bounded); `act` is a best
response (I1). In state `s` the being `s` is bad and no other (`Worlds.oneBad 3`, G1, G2); every actor is
self-interested (I2); resources and the environment are slack. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev econ3 (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ)
    (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200) (act : L → Fin 3 → B3 → ℝ)
    (pay : L → Fin 3 → B3 → ℝ → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 3
  bad_actor := fun _ _ _ => trivial
  some_bad := Worlds.oneBad_some_bad
  some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible := fun b _ => Worlds.oneBad_possible (by norm_num) b
  bad_chance_eq := fun b b' _ _ => Worlds.oneBad_chance_eq b b'
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by cases h
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := ℝ
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l s b => by rw [hpay, add_zero]
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hbr l s b a
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-- **G3 holds in every `econ3` contract**: one bad actor per state among three (`BadMinority.of_unique`). -/
theorem econ3_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 3 → B3 → ℝ} {pay : L → Fin 3 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    BadMinority (econ3 L F w hw act pay hpay hbr) :=
  BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

/-- The veil's value in an `econ3` contract, from the horizon `1` on. -/
theorem econ3_value {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 3 → B3 → ℝ} {pay : L → Fin 3 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econ3 L F w hw act pay hpay hbr).value T φ l = ∑ s : Fin 3, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

/-- Welfare under a split, with three states: the producer gets the first part, the consumer the second, the
official `0`. -/
def wA3 (p : Split) (_ : Fin 3) (b : B3) : ℝ := if b = 0 then p.1.1 else if b = 1 then p.1.2 else 0

theorem wA3_bounds (p : Split) (s : Fin 3) (b : B3) : -100 ≤ wA3 p s b ∧ wA3 p s b ≤ 200 := by
  rcases p with ⟨⟨x, y⟩, h1, h2, h3, h4⟩
  unfold wA3
  split_ifs
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩
  · norm_num

open Classical in
/-- Under the laissez-faire split `x0` the producer sets the activity level `2`; nobody else acts. -/
noncomputable def actA3 (x0 : ℝ × ℝ) (p : Split) (_ : Fin 3) (b : B3) : ℝ := if p.1 = x0 ∧ b = 0 then 2 else 0

open Classical in
/-- Under the laissez-faire split the producer's payoff is `πc c` of its level; otherwise payoffs are welfare. -/
noncomputable def payA3 (x0 : ℝ × ℝ) (c : ℝ) (p : Split) (s : Fin 3) (b : B3) (a : ℝ) : ℝ :=
  if p.1 = x0 ∧ b = 0 then πc c a else wA3 p s b

theorem payA3_act (c d : ℝ) (p : Split) (s : Fin 3) (b : B3) :
    payA3 (2 + c, d) c p s b (actA3 (2 + c, d) p s b) = wA3 p s b := by
  unfold payA3 actA3
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    simp only [wA3, h1, ↓reduceIte, πc]
    ring
  · rfl

theorem payA3_best (c d : ℝ) (p : Split) (s : Fin 3) (b : B3) (a : ℝ) :
    payA3 (2 + c, d) c p s b a ≤ payA3 (2 + c, d) c p s b (actA3 (2 + c, d) p s b) := by
  unfold payA3 actA3
  split_ifs
  · unfold πc
    nlinarith [sq_nonneg (a - 2)]
  · exact le_rfl

/-- The externality contracts with G3 (`extC` over `econ3`). -/
noncomputable abbrev extC3 (F : Set Split) (c d : ℝ) : Contract world :=
  econ3 Split F wA3 wA3_bounds (actA3 (2 + c, d)) (payA3 (2 + c, d) c) (payA3_act c d) (payA3_best c d)

theorem extC3_value (F : Set Split) (c d : ℝ) {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : Split) :
    (extC3 F c d).value T φ p = 3 * (φ p.1.1 + φ p.1.2 + φ 0) := by
  rw [econ3_value hT]
  simp [Fin.sum_univ_three, wA3]
  ring

theorem extC3_total (F : Set Split) (c d : ℝ) (p : Split) (s : (extC3 F c d).State) :
    total (extC3 F c d) {0, 1} p s = p.1.1 + p.1.2 := by
  simp [total, wA3]

/-- **The externality premise is consistent with G3 (Model A).** As `modelA_externality`, in a contract where bad
actors are a minority. -/
theorem modelA3_externality :
    Externality (extC3 FA 0 (-2)) {0, 1} lfA lpA 0 id (πc 0) id 0 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by simp [payA3, lfA]
  market := fun s => by
    rw [extC3_total]
    simp [actA3, lfA, πc]
    norm_num
  pigou := fun s => by
    rw [extC3_total]
    simp [lpA, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA3]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

/-- **TU is consistent with G3 (Model A).** -/
theorem modelA3_TU : TU (extC3 FA 0 (-2)) {0, 1} := by
  intro p hp p' hp' hge
  have hd := hge 0
  rw [extC3_total, extC3_total] at hd
  obtain ⟨⟨x, y⟩, h1, h2, h3, h4⟩ := p
  obtain ⟨⟨x', y'⟩, h1', h2', h3', h4'⟩ := p'
  have hp2 : x' + y' ≤ 1 / 2 := hp'
  simp only at hd h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨⟨(x + (x' + y' - (x + y)) / 2, y + (x' + y' - (x + y)) / 2),
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    show (x + (x' + y' - (x + y)) / 2) + (y + (x' + y' - (x + y)) / 2) ≤ 1 / 2 by linarith, fun s b => ?_⟩
  rw [extC3_total, extC3_total]
  fin_cases b <;> simp [wA3]

/-- **(a) With G3 the veil rejects laissez-faire (Model A).** -/
theorem modelA3_laissezFaire_not_justified : ¬ (extC3 FA 0 (-2)).Justified lfA :=
  Externality.not_justified modelA3_externality modelA3_TU (show (1 / 2 : ℝ) + 0 ≤ 1 / 2 by norm_num)

/-- **With G3 a justified law exists in Model A, and it corrects the externality:** the equal split of the efficient
surplus is justified. -/
theorem modelA3_equal_justified : (extC3 FA 0 (-2)).Justified eqA := by
  refine ⟨show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num, fun p' hp' => ?_⟩
  by_cases h : p' = eqA
  · subst h
    exact superior_irrefl _
  refine not_superior_of_lt (chooser_min (1 / 4)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  rw [extC3_value _ _ _ hT, extC3_value _ _ _ hT]
  have hne : (p'.1.1, p'.1.2) ≠ (1 / 4, 1 / 4) := fun he => h (Subtype.ext (by simpa [eqA] using he))
  have := min_sum_lt (show p'.1.1 + p'.1.2 ≤ 1 / 2 from hp') hne
  simp only [eqA, min_self]
  norm_num
  linarith

/-- **(f) With G3 the veil also rejects an unequal split of the efficient surplus (Model A).** -/
theorem modelA3_unequal_not_justified : ¬ (extC3 FA 0 (-2)).Justified lpA := by
  refine unequal_not_justified (G := {0, 1}) (le := eqA) (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num)
    (fun s b hb => ?_) (fun s b hb => ?_) ⟨0, 0, by simp, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [mean, wA3, eqA, lpA] <;> norm_num
  · fin_cases b <;> simp_all [wA3]
  · simp [mean, wA3, lpA]
    norm_num

/-- Model B with G3 satisfies the externality premise. -/
theorem modelB3_externality :
    Externality (extC3 FB (-3) 1) {0, 1} lfB lpB 0 id (πc (-3)) id 3 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by
    simp [payA3, lfB]
    norm_num
  market := fun s => by
    rw [extC3_total]
    simp [actA3, lfB, πc]
    norm_num
  pigou := fun s => by
    rw [extC3_total]
    simp [lpB, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA3]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

/-- **Without TU the veil may leave an externality uncorrected, with G3 (Model B).** -/
theorem modelB3_justified : (extC3 FB (-3) 1).Justified lfB ∧
    total (extC3 FB (-3) 1) {0, 1} lfB 0 < total (extC3 FB (-3) 1) {0, 1} lpB 0 := by
  refine ⟨⟨Or.inl rfl, fun p' hp' => ?_⟩, ?_⟩
  · simp only [FB, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [extC3_value _ _ _ hT, extC3_value _ _ _ hT]
      simp only [lfB, lpB, min_def]
      norm_num
  · rw [extC3_total, extC3_total]
    simp [lfB, lpB]
    norm_num

/-- **TU is needed, with G3 (Model B).** -/
theorem modelB3_not_TU : ¬ TU (extC3 FB (-3) 1) {0, 1} := fun hTU =>
  Externality.not_justified modelB3_externality hTU (Or.inr rfl) modelB3_justified.1

/-- Welfare in the regulation models with three states: only the consumer (being 1) is affected. -/
def wR3 (f g : Fin 3 → ℝ) (l : Bool) (s : Fin 3) (b : B3) : ℝ := if b = 1 then (if l then g s else f s) else 0

theorem wR3_bounds {f g : Fin 3 → ℝ} (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200) (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200)
    (l : Bool) (s : Fin 3) (b : B3) : -100 ≤ wR3 f g l s b ∧ wR3 f g l s b ≤ 200 := by
  unfold wR3
  split_ifs
  · exact hg s
  · exact hf s
  · norm_num

/-- The regulation contracts with G3. -/
noncomputable abbrev regC3 (f g : Fin 3 → ℝ) (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200)
    (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200) : Contract world :=
  econ3 Bool Set.univ (wR3 f g) (wR3_bounds hf hg) (fun _ _ _ => 0) (fun l s b _ => wR3 f g l s b)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

theorem regC3_value {f g : Fin 3 → ℝ} {hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200} {hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Bool) :
    (regC3 f g hf hg).value T φ l = 6 * φ 0 + (φ (wR3 f g l 0 1) + φ (wR3 f g l 1 1) + φ (wR3 f g l 2 1)) := by
  rw [econ3_value hT]
  simp [Fin.sum_univ_three, wR3]
  ring

/-- Model C with G3, the market: the consumer gets `0` in every state. -/
noncomputable def fC3 : Fin 3 → ℝ := fun _ => 0
/-- Model C with G3, the regulation: `2` when the official (being 2) is good, `-1` in the state where it is bad
(state 2) and the regulation is captured. -/
noncomputable def gC3 : Fin 3 → ℝ := fun s => if s = 2 then -1 else 2

theorem fC3_bounds : ∀ s, -100 ≤ fC3 s ∧ fC3 s ≤ 200 := fun s => by norm_num [fC3]
theorem gC3_bounds : ∀ s, -100 ≤ gC3 s ∧ gC3 s ≤ 200 := fun s => by
  unfold gC3; split_ifs <;> norm_num

/-- Model C with G3. -/
noncomputable abbrev bandC3 : Contract world := regC3 fC3 gC3 fC3_bounds gC3_bounds

/-- **The regulation premise is consistent with G3 (Model C).** -/
theorem bandC3_regulation : Regulation bandC3 {1} false true (fun _ => 0) 0 gC3 where
  market := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR3, fC3]
  regulated := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR3]
  outside := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    simp [wR3, hb]

/-- In Model C with G3 the official is bad exactly in state 2, where the regulation is captured: it does worse than
the best attainable `2`, and never better. -/
theorem bandC3_capture : (∀ s, gC3 s ≤ 2) ∧ (∀ s, bandC3.bad s 2 → gC3 s < 2) ∧ (0 : ℝ) < 2 := by
  refine ⟨fun s => ?_, fun s hs => ?_, by norm_num⟩
  · unfold gC3; split_ifs <;> norm_num
  · have h : s = 2 := (show (2 : Fin 3) = s from hs).symm
    subst h
    norm_num [gC3]

/-- **With G3 the veil does not decide in the band either (Model C).** Both the market and the regulation are
justified: the utilitarian chooser prefers the regulation (`3 > 0`), the maximin-type chooser `min · 0` the market
(worst case `-1 < 0`). -/
theorem band3_both_justified : bandC3.Justified false ∧ bandC3.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ⟨Set.mem_univ _, fun p' _ => ?_⟩⟩
  · cases p'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 0) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      norm_num [wR3, fC3, gC3]
  · cases p'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      norm_num [wR3, fC3, gC3]
    · exact superior_irrefl _

/-- Model D with G3, the market: a fraud by the producer where it is bad (state 0) costs the consumer `3`;
otherwise it gets `2`. -/
noncomputable def fD3 : Fin 3 → ℝ := fun s => if s = 0 then -3 else 2
/-- Model D with G3, the regulation: `-1` in every state. -/
noncomputable def gD3 : Fin 3 → ℝ := fun _ => -1

theorem fD3_bounds : ∀ s, -100 ≤ fD3 s ∧ fD3 s ≤ 200 := fun s => by
  unfold fD3; split_ifs <;> norm_num
theorem gD3_bounds : ∀ s, -100 ≤ gD3 s ∧ gD3 s ≤ 200 := fun s => by norm_num [gD3]

/-- Model D with G3. -/
noncomputable abbrev riskyD3 : Contract world := regC3 fD3 gD3 fD3_bounds gD3_bounds

/-- **With G3 too, the premise that the market's outcome does not depend on the state is needed (Model D).** A
regulation whose expected outcome is worse than the market's (`-3` against `1` over the three states) is justified:
the maximin-type chooser `min · (-1)` prefers its certainty. -/
theorem risky3_regulation_justified : riskyD3.Justified true ∧ ∑ s, gD3 s < ∑ s, fD3 s := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ?_⟩
  · cases p'
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      simp only [wR3, fD3, gD3, min_def]
      norm_num
    · exact superior_irrefl _
  · simp [fD3, gD3, Fin.sum_univ_three]
    norm_num

/-- **G3 holds in every restated model** (Models A–D with one bad actor per state). -/
theorem models3_badMinority : BadMinority (extC3 FA 0 (-2)) ∧ BadMinority (extC3 FB (-3) 1) ∧
    BadMinority bandC3 ∧ BadMinority riskyD3 :=
  ⟨econ3_badMinority, econ3_badMinority,
    BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩,
    BadMinority.of_unique (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩⟩

/-! ### The model world moved to `Lex.Worlds` (`Worlds.Gen3`; deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias B3 := Worlds.Gen3.B3
@[deprecated (since := "2026-12-11")] alias genM := Worlds.Gen3.genM
@[deprecated (since := "2026-12-11")] alias world := Worlds.Gen3.world
@[deprecated (since := "2026-12-11")] alias upto_univ := Worlds.Gen3.upto_univ

end Models

end Lex.MarketFailures

/-! ## Moved here: the scoped conduct rule, Article M4's least restrictive correction (from `Lex.Antitrust`) -/

namespace Lex.MarketFailures

open Finset
variable {W : World} {C : Contract W}

/-- **A rule against a harmful conduct is required (every chooser, given transfers).** In a market (the beings of
`G`: the sellers' owners, their buyers, the rivals) where a conduct the law leaves free lowers the market's surplus
by `D` (a deadweight loss, a foreclosed efficiency, a wasted cost), and a rule that forbids it there costs `e` to
administer and obey, the law without the rule is not justified whenever `e < D`: the law with the rule, its gain
shared out by transfers (Const. Art. 129), is better for some being and worse for none
(`Contract.Transfers.not_justified_of_surplus`). -/
theorem rule_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {x D e : ℝ} (hT : Contract.Transfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : ¬ C.Justified lFree :=
  Contract.Transfers.not_justified_of_surplus hT hR hF hRu hout (by linarith)

/-- **A ban that reaches a harmless case is not justified (every chooser, given transfers).** Where the conduct does
no harm (the single monopoly profit, no recoupment, buyers who can coordinate, an unconcentrated market), a ban that
reaches it still costs `e > 0` (enforcement, and the efficient conduct it chills), while a rule scoped to the harmful
cases costs nothing there. The ban that reaches the harmless case is not justified. -/
theorem ban_not_justified_of_harmless [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e : ℝ} (hT : Contract.Transfers C G) (hS : lScoped ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lBan (x - e)) (hSc : Contract.Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : ¬ C.Justified lBan :=
  Contract.Transfers.not_justified_of_surplus hT hS hB hSc hout (by linarith)

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias jensen_weighted := Lex.jensen_weighted
@[deprecated (since := "2026-12-11")] alias value_by_being := Contract.value_by_being
@[deprecated (since := "2026-12-11")] alias sum_prob_add := Contract.sum_prob_add
@[deprecated (since := "2026-12-11")] alias Regulation := Contract.Regulation
@[deprecated (since := "2026-12-11")] alias Regulation.being_le := Contract.Regulation.being_le
@[deprecated (since := "2026-12-11")] alias Regulation.test := Contract.Regulation.test
@[deprecated (since := "2026-12-11")] alias Regulation.needs_failure := Contract.Regulation.needs_failure
@[deprecated (since := "2026-12-11")] alias Regulation.capture_test := Contract.Regulation.capture_test
@[deprecated (since := "2026-12-11")] alias Regulation.utilitarian := Contract.Regulation.utilitarian
@[deprecated (since := "2026-12-11")] alias Regulation.paretoBetter := Contract.Regulation.paretoBetter

end Lex.MarketFailures
