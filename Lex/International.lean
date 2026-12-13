/-
Lex.International: international (and interplanetary) law. Chapter 7. Imports `Lex.Axioms` and (for one shared
delay function) `Lex.Subsidiarity`, whose light delay `dist / Subsidiarity.lightSpeed` is the delay
here (`mars_light_delay` is `Subsidiarity.mars_delay` at Mars's closest and farthest; `lightDelay_iff_delay`: this
module's `LightDelay` with that delay is Subsidiarity's premise `Delay`); results of `Lex.Freedom`,
`Lex.Concentration`, `Lex.Catastrophe`, `Lex.Markets` are restated in words, not imported.

Premises: the veil (`Contract.Justified`), G (bad actors, governments included, an equal chance for every actor,
not identifiable ex ante), I (self-interest, polities' governments included), the environment axioms E1–E2 (a place's
environment is its own) and W5 (one planet now; colonies later). Subsidiarity's results, restated: a task goes to the
smallest level able to handle it; a spillover is internalized at the level that reaches all it affects; light delay
forces local decisions in a colony. "Every chooser" means every increasing concave valuation (Rawls and Harsanyi at
once); where a result holds for fewer choosers, it says which.

**What is derived.**

§1 (a) **One veil over birthplace.** `Contract.chance_eq_of_human` (in the core), `chance_eq_of_copies`: two
individuals (persons with as
many copies) weigh the same behind the veil, whatever polity, place or generation they are born into (from W7 and the
standing axioms). `value_by_polity` (every chooser): for any borders, a law's worth behind the veil is the sum, polity
by polity, of what each member can expect at its chance; a representative who does not know its polity values exactly
the one veil: the contract among polities is the same contract, and polities get no weight of their own.
`justified_iff_of_welfare` (every chooser): laws equal for every being are equally justified, however they treat
polities as such (prerogatives, territory, prestige): like legal entities, polities have no standing of their own;
they are levels of government, and international rules are judged by the same veil. `prefers_equalize` (every
chooser): equalizing like positions across a border is valued exactly as within one. `oneWeight_depends_on_borders`
and `veil_ignores_borders` (every chooser): a "one polity, one weight" contract reverses its verdict when a polity
splits; the veil's verdict does not change.

§2 (b) **Global public goods.** `le_of_argmax` (any cost function, no smoothness): the abatement a polity chooses for
its own benefit is never above the one that counts everyone's. In the climate economy (`Economy`: per-head benefit
`β i` of each unit of anyone's abatement, quadratic per-head cost of the polity's own): the Nash level `aN` is each
government's dominant strategy and the only best reply (`nash_dominant`, `best_eq_aN`; I); under-abatement
`aN ≤ aE`, strictly where abatement benefits others (`aN_le_aE`, `aN_lt_aE`); the exact surplus loss
`S aE - S a = ∑ n κ (a - aE)² / 2` (`S_gap`, `S_le`, `nash_loss`); balanced transfers `τ` make every polity strictly
better off (`τ_balanced`, `τ_gain`); an enforced treaty charging each polity, per unit short, the benefit to the
others makes `aE` each government's dominant strategy and only best reply (`treaty_dominant`, `treaty_best_eq`);
without spillover the polity's own choice is already efficient (`local_efficient`). From the veil (premise
`ClimateLaws`; every chooser): `ClimateLaws.paretoBetter`, `ClimateLaws.not_justified`: the veil rejects
under-abatement whenever an enforced treaty (the planetary level) is feasible. `Unenforced.same_as_nash`,
`Unenforced.not_justified` (I; every chooser): a treaty without enforcement gives exactly the Nash outcome and is
rejected too. Placement (P4, core and derived forms): `planetary_of_global(_v2)`: a planet-wide spillover goes to a
level reaching the whole planet; `not_above_able`, `not_above_capable`: a task some smaller level can handle never
goes above it: the planetary level for planet-wide spillovers only (`subsidiary_model`: Earth's climate goes to
Earth's level, not the interplanetary one).

§3 (c) **Trade.** `ricardo`: with different opportunity costs, specialization makes as much of one good and strictly
more of the other with the same labour; `gains_from_trade`: both polities can be made strictly better off (the
feasible set expands for both). `tariff_loss`: a tariff `t` costs the importing polity exactly `t²` of total surplus,
revenue counted. `compensation`: a gain in the total, shared out by lump-sum transfers on top of the old allocation,
leaves everyone strictly better off. From the veil (premise `TradeLaws`; every chooser): `TradeLaws.paretoBetter`,
`TradeLaws.not_justified`: free trade with compensation for the losers is better for some and worse for none than
autarky or a tariff, so the veil rejects these whenever compensation is feasible (the redistribution of starting
endowments supplies the lump-sum transfers; `Lex.Markets`: the justified law is a free market after a
redistribution). `uncompensated_not_superior`: without compensation free trade is not unanimous (the cautious
chooser objects when a loser falls below the restriction's floor).

§4 (d) **Migration.** A restriction on movement is a curtailment of liberty, judged by the derived P7.
`restriction_rejected` (every chooser): a restriction whose lift harms no other being in any state, and helps the
mover in some, breaks P7 (derived form): a presumption of free movement. `ExAnteFreedom.protects`,
`Justified.restriction_protects` (every chooser): under the derived P7, and under the veil itself (with the mover
never worse off for being free to move), every restriction that stands protects some other being.
`migration_weighing`, `migration_passes_iff` (utilitarian choosers; the weak weighing, `WeighedFreedom`): a
restriction passes the ex ante weighing exactly when the others' expected protection, at their standing, is at least
the mover's expected gain, at its standing: the migration condition. In its strict form (`migration_passes_strict_iff`;
the freedom step, step 2 of the cascade, `WeighedFreedomStrict`: in doubt, freedom) the protection must strictly
exceed the gain. `WeighedFreedom.movement`, `WeighedFreedomStrict.movement`, `cascade_movement`,
`cascade_movement_strict`: every law the cascade admits meets the strict condition, provided some law left by step 1
(`cascadeSuffering`) passes the strict weighing. `migration_persons`: among individuals the condition is a head count, so
membership of the receiving polity adds no weight. `mover_risk_same` (G2): the risk that a mover is a bad actor equals
a resident's, so the risk of bad actors alone gives no ground to restrict movers more than residents.

§5 (e) **War and peace.** `bargaining_range`, `bargaining_range_nonempty` (Fearon): war is negative-sum, so a
settlement both sides strictly prefer exists. `War.paretoBetter`, `War.not_justified` (every chooser): a settlement
with the same transfer and no destruction beats war (a bad government's malice is not welfare). Deterrence:
`deterred_iff`, `deterred_iff_threshold`: an attack does not pay exactly when the chance of collective defence is at
least `g / (g + k)`; `deterred_mono`, `deterred_of_le`; `deters_all` (G, I): a guarantee credible enough for the worst
government deters every government in every state; `undeterred`: an incredible one deters nothing. From the veil
(premise `Security`): `Security.prefers` (every chooser), `Security.superior` (every chooser weakly, the utilitarian
strictly): the veil prefers collective security whose cost is no more than each being's expected loss from aggression
(`two_point`). `force_cap_governments`: polities' governments are holders of force, capped like any holder; for force
the veil's cap is the cautious one (`Lex.Concentration`, `Lex.Catastrophe`: with a recurring irreversible hazard,
harm growing with the share and a continuing future, the least restrictive justified cap is the cautious cap).

§6 (f) **Colonies and cyberspace.** `mars_light_delay`: Mars is 182 to 1338 s away. `colony_decides` (P4 derived
form, premise `LightDelay`) and `Justified.decides_at_site` (the veil, premises `LightDelay` and U `UnableBeaten`;
every chooser): a fast task goes to a level seated where it arises: colonies govern themselves for fast tasks.
`env_own` (E2), `welfare_congr_place` (E1), `colonist_unaffected`: a place's environment is its own, and Earth's
environmental policy does not reach a colonist. `cyber_on_earth_now` (W5): a present cyber being's hardware is on
Earth. `Territorial.same_place`, `decided_at_hardware`: under territorial jurisdiction a cyber being falls under
exactly the levels of its hardware's place, and its fast tasks are decided there: substrate is no ground.

**Premises introduced** (each a `structure … : Prop` over a `Contract`, or hypotheses of a clean model):
`Economy` (the climate economy: a clean model), `ClimateLaws`, `Unenforced`, `TradeLaws`, `War`, `Security`,
`LightDelay` (with `Fast`), `UnableBeaten` (premise U of `Lex.Subsidiarity`, restated), `Territorial`. Consistent,
in models where every axiom of `Lex.Axioms` holds (§7: a world of two polities on Earth, one with an AI living in
cyberspace, and a colonist): `climate_consistent` (ClimateLaws, Unenforced), `trade_consistent`,
`migration_consistent`, `security_consistent`, `war_consistent`, `colony_consistent` (LightDelay, UnableBeaten,
Territorial), `subsidiary_model`, `birthplace_model`. Needed: the enforced treaty (`climate_needs_enforcement`: with
only an unenforced treaty feasible, under-abatement is justified), the treaty's transfers (`transfers_needed`),
compensation (`trade_needs_compensation`: tariff and uncompensated free trade both justified), protection of others
(`migration_needs_protection`: where moving costs the receiving members more than it gains the mover, the
restriction is justified and meets P7), the fair cost (`security_needs_fair`), U (`colony_needs_unable`).

**Not derivable, and the suggested priority rules.**
1. Which transfers the treaty and free trade make (how the gain is shared): every balanced sharing that leaves no
   polity or being worse off is a Pareto improvement; the veil does not pick one for every chooser. Suggested: below
   the veil, the cascade's equal-rights step (an equal share per being of the gain, as `τ` and `TradeLaws` do), then
   the majority step.
2. A tie in the migration weighing (protection exactly equal to the gain) lets the restriction stand under the weak
   weighing (`WeighedFreedom`). Settled by the cascade: its freedom step is the strict weighing
   (`WeighedFreedomStrict`, "in doubt, freedom"), under which a tie goes to free movement
   (`migration_passes_strict_iff`, `cascade_movement_strict`). That makes the presumption of free movement exact.
   (`FreestJustified` is not the strict form: it is the freest justified law, a different tie-break.)
3. Where moving helps some others and harms others, choosers other than the utilitarian may disagree; the cascade's
   freedom step uses the utilitarian weighing (an adopted choice), which settles it.
4. Collective security whose cost exceeds some being's expected loss is not preferred by every chooser
   (`security_needs_fair`); its credibility `π` is taken as given, not derived (no repeated game here).
5. Territorial jurisdiction for cyber beings is a premise (`Territorial`), supported by E1 (welfare depends on the
   hardware's environment) and light delay, not derived from the veil alone. Suggested: below the veil, a tie-break:
   jurisdiction follows the hardware's place (the core's `place`).
6. A large polity can gain from a tariff at others' expense (the optimal tariff); not modelled. Behind the veil over
   birthplace the others' losses count, and `tariff_loss` with `TradeLaws` covers the small-polity case.
-/
import Lex.Axioms
import Lex.Subsidiarity

open Finset Filter

namespace Lex.International

open Contract

/-! ## 0. Bridges (general axiom system, every chooser)

Pareto rejects (`Contract.not_justified_of_better`), Pareto for welfare profiles (`Contract.superiorP_of_le`) and the
utilitarian value as a sum of expected welfare (`Contract.value_id_eq`) were proved here; they are in the core
(with `open Contract`, the names below are the core's). -/

/-! ## 1. (a) One veil over birthplace -/

section Birthplace

variable {W : World} {C : Contract W}

/-! An individual is a lineage of one (`Contract.copies_human`, W7), and **the veil over birthplace**, any two
individuals have the same chance behind the veil of being who one turns out to be, whichever polity, place or
generation they are born into (`Contract.chance_eq_of_human`): both were proved here (`copies_eq_one_of_human`,
`chance_eq_of_human`) and are in the core. -/

/-- **Persons with as many copies weigh the same behind the veil, wherever they live.** Two beings that are not
animals and have the same number of copies have the same chance behind the veil. Place (Earth or a colony), polity,
generation, kind and substrate do not enter: standing is shared equally by a lineage's copies (`copies_mul_chance`)
and persons have equal standing (`persons_equal`). -/
theorem chance_eq_of_copies {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal)
    (h : copies b = copies b') : C.chance b = C.chance b' := by
  have e := copies_mul_chance (C := C) b
  have e' := copies_mul_chance (C := C) b'
  rw [C.persons_equal b b' hb hb', ← e', h] at e
  have hpos : (0 : ℝ) < (copies b' : ℝ) := by exact_mod_cast copies_pos b'
  exact mul_left_cancel₀ hpos.ne' e

/-- **The contract among polities is the one contract** (every chooser). For any division of the beings into
polities (`pol`, any borders at all), a law's worth behind the veil is the sum, polity by polity, of what each member
can expect, weighted by the member's chance behind the veil. A representative who does not know which polity it
will belong to (the veil over birthplace) therefore weighs each polity by the standing of its members and values
exactly what the one veil values: there is no second contract among polities, and no weight for a polity as such. -/
theorem value_by_polity {ι : Type*} [DecidableEq ι] (pol : W.Being → ι) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ p ∈ (W.upto T).image pol,
      ∑ b ∈ (W.upto T).filter (fun b => pol b = p), C.chance b * expect C φ l b := by
  rw [value_eq]
  exact (Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem pol hb) _).symm

/-- **Polities have no standing of their own** (every chooser). Whether a law is justified depends only on what it
gives the beings: two feasible laws that give every being the same welfare in every state are both justified or both
not, however differently they treat polities as such (their governments' prerogatives, territory, prestige). As with a
legal entity, a polity's standing is its members'. -/
theorem justified_iff_of_welfare {l l' : C.Law} (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  ⟨fun hj => justified_congr hj hl' h, fun hj => justified_congr hj hl fun s b => (h s b).symm⟩

open Classical in
/-- **The veil does not stop at borders** (every chooser). Let `b` and `b'` weigh the same behind the veil (two
individuals born in different polities, say: `Contract.chance_eq_of_human`). If `l'` gives each of them, in every
state, the mean of what `l` gives them, and every other being what `l` gives it, every chooser weakly prefers `l'`: equalizing
like positions across a border is valued exactly as within one. -/
theorem prefers_equalize {b b' : W.Being} (hne : b ≠ b') (hch : C.chance b = C.chance b') {l l' : C.Law}
    (hb : ∀ s, C.welfare l' s b = (C.welfare l s b + C.welfare l s b') / 2)
    (hb' : ∀ s, C.welfare l' s b' = (C.welfare l s b + C.welfare l s b') / 2)
    (hrest : ∀ s c, c ≠ b → c ≠ b' → C.welfare l' s c = C.welfare l s c) : C.Prefers l' l := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ hφ => ?_⟩
  have hbT : b ∈ W.upto T := W.mem_upto.2 (le_trans (le_max_left _ _) hT)
  have hb'T : b' ∈ (W.upto T).erase b :=
    Finset.mem_erase.2 ⟨hne.symm, W.mem_upto.2 (le_trans (le_max_right _ _) hT)⟩
  have split : ∀ f : W.Being → ℝ, ∑ c ∈ W.upto T, f c =
      f b + (f b' + ∑ c ∈ ((W.upto T).erase b).erase b', f c) := fun f => by
    rw [← Finset.add_sum_erase _ f hbT, ← Finset.add_sum_erase _ f hb'T]
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  rw [split, split]
  have hrest' : ∑ c ∈ ((W.upto T).erase b).erase b', C.prob s * C.chance c * φ (C.welfare l s c) =
      ∑ c ∈ ((W.upto T).erase b).erase b', C.prob s * C.chance c * φ (C.welfare l' s c) :=
    Finset.sum_congr rfl fun c hc => by
      rw [hrest s c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)]
  rw [hrest', hb s, hb' s, hch]
  have hconc := hφ.2.2 (Set.mem_univ (C.welfare l s b)) (Set.mem_univ (C.welfare l s b'))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hm : (1 / 2 : ℝ) * C.welfare l s b + 1 / 2 * C.welfare l s b' =
      (C.welfare l s b + C.welfare l s b') / 2 := by ring
  rw [hm] at hconc
  have hw := mul_le_mul_of_nonneg_left hconc (weight_pos (C := C) s b').le
  nlinarith

end Birthplace

/-- A "one polity, one weight" contract on three beings, with polities `{0, 1}` and `{2}`: each polity counts once,
by its members' average welfare (a utilitarian one). -/
noncomputable def oneWeightMerged (w : Fin 3 → ℝ) : ℝ := (w 0 + w 1) / 2 + w 2

/-- The same contract with the polity `{0, 1}` split in two: polities `{0}`, `{1}`, `{2}`. -/
noncomputable def oneWeightSplit (w : Fin 3 → ℝ) : ℝ := w 0 + w 1 + w 2

/-- **Polities as parties with standing of their own make the verdict depend on borders** (worked example). With
the welfare profiles `x = (0, 0, 3)` and `y = (2, 2, 0)` of three beings, the one-polity-one-weight contract prefers
`x` while beings 0 and 1 form one polity, and `y` once that polity splits in two. -/
theorem oneWeight_depends_on_borders :
    oneWeightMerged ![2, 2, 0] < oneWeightMerged ![0, 0, 3] ∧
      oneWeightSplit ![0, 0, 3] < oneWeightSplit ![2, 2, 0] := by
  constructor <;> norm_num [oneWeightMerged, oneWeightSplit]

/-- **The one veil's verdict does not depend on borders** (every chooser; same example). With equal chances, every
chooser weakly prefers `y = (2, 2, 0)` to `x = (0, 0, 3)` (the utilitarian strictly), whatever the polities: the veil's
value never mentions them (`value_by_polity`). -/
theorem veil_ignores_borders {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 0 + φ 0 + φ 3 ≤ φ 2 + φ 2 + φ 0 := by
  have h := chord_le hφ.2 (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
  have h3 := hφ.1 (by norm_num : (0 : ℝ) ≤ 3)
  have e : (φ 3 - φ 0) / (3 - 0) * (2 - 0) = 2 / 3 * (φ 3 - φ 0) := by ring
  rw [e] at h
  linarith

/-! ## 2. (b) Global public goods: climate and the shared environment -/

/-- **Free-riding, in general** (no smoothness, no convexity). If `x` is best for the objective `β z - c z` and `y`
for `β' z - c z` on the same set of options, with `β < β'`, then `x ≤ y`. Read `c` as a polity's cost of abating,
`β` as the benefit of a unit of abatement to the polity itself and `β'` as its benefit to everyone it reaches: the
abatement a polity chooses for itself is never above the abatement that counts everyone's benefit. -/
theorem le_of_argmax {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) :
    x ≤ y := by
  have h1 := hxmax y hy
  have h2 := hymax x hx
  by_contra h
  have h' := not_le.1 h
  nlinarith

/-- **The climate economy.** Polities `ι` with `n i > 0` members each. Each unit of abatement, by any polity, is
worth `β i ≥ 0` to each member of polity `i` (the shared environment: a spillover on all); polity `i`'s abatement
`a i` costs each of its members `κ i (a i)² / 2` (`κ i > 0`). -/
structure Economy (ι : Type*) [Fintype ι] where
  n : ι → ℝ
  β : ι → ℝ
  κ : ι → ℝ
  n_pos : ∀ i, 0 < n i
  β_nonneg : ∀ i, 0 ≤ β i
  κ_pos : ∀ i, 0 < κ i

namespace Economy

variable {ι : Type*} [Fintype ι] (E : Economy ι)

/-- What a member of polity `i` gets under the abatement profile `a`. -/
noncomputable def U (a : ι → ℝ) (i : ι) : ℝ := E.β i * ∑ j, a j - E.κ i * a i ^ 2 / 2

/-- What a member of polity `i` gets when its polity abates `x` and the others abate `R` in all. -/
noncomputable def own (i : ι) (R x : ℝ) : ℝ := E.β i * (x + R) - E.κ i * x ^ 2 / 2

/-- The total surplus: every being's welfare, summed. -/
noncomputable def S (a : ι → ℝ) : ℝ := ∑ i, E.n i * E.U a i

/-- The benefit of a unit of abatement to everyone: `B = ∑ n j β j`. -/
noncomputable def B : ℝ := ∑ j, E.n j * E.β j

/-- The number of beings. -/
noncomputable def N : ℝ := ∑ j, E.n j

/-- The abatement a polity's government chooses on its own (the Nash level). -/
noncomputable def aN (i : ι) : ℝ := E.β i / E.κ i

/-- The efficient abatement, which counts the benefit to everyone. -/
noncomputable def aE (i : ι) : ℝ := E.B / (E.n i * E.κ i)

/-- The treaty's transfers per member of polity `i`: what moving from the Nash profile to the efficient one costs
it, plus an equal share of the gain. -/
noncomputable def τ (i : ι) : ℝ := E.U E.aN i - E.U E.aE i + (E.S E.aE - E.S E.aN) / E.N

/-- A member's welfare, split into its own polity's abatement and the others'. -/
theorem U_eq_own [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    E.U a i = E.own i (∑ j ∈ Finset.univ.erase i, a j) (a i) := by
  unfold U own
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ i)]

/-- The loss from abating `x` instead of the Nash level, for the polity itself. -/
theorem own_gap (i : ι) (R x : ℝ) : E.own i R (E.aN i) - E.own i R x = E.κ i / 2 * (x - E.aN i) ^ 2 := by
  have hk := (E.κ_pos i).ne'
  unfold own aN
  field_simp
  ring

/-- **The Nash level is each government's best, whatever the others do** (I, for polities' governments): it is a
dominant strategy. -/
theorem nash_dominant (i : ι) (R x : ℝ) : E.own i R x ≤ E.own i R (E.aN i) := by
  have h := E.own_gap i R x
  have h2 : 0 ≤ E.κ i / 2 * (x - E.aN i) ^ 2 :=
    mul_nonneg (by linarith [E.κ_pos i]) (sq_nonneg _)
  linarith

/-- **A self-interested government chooses the Nash level** (I): an abatement that is a best reply to some total of
the others' is the Nash level. -/
theorem best_eq_aN {i : ι} {R y : ℝ} (h : ∀ x, E.own i R x ≤ E.own i R y) : y = E.aN i := by
  have h1 := h (E.aN i)
  have h2 := E.own_gap i R y
  have hk := E.κ_pos i
  have h3 : (y - E.aN i) ^ 2 ≤ 0 := by nlinarith
  have h4 : (y - E.aN i) ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

/-- The total surplus, polity by polity. -/
theorem S_eq (a : ι → ℝ) : E.S a = ∑ i, (E.B * a i - E.n i * E.κ i * a i ^ 2 / 2) := by
  unfold S U B
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- **The surplus lost to any profile, exactly**: `S aE - S a = ∑ n i κ i (a i - aE i)² / 2`. -/
theorem S_gap (a : ι → ℝ) : E.S E.aE - E.S a = ∑ i, E.n i * E.κ i / 2 * (a i - E.aE i) ^ 2 := by
  rw [E.S_eq, E.S_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold aE
  field_simp
  ring

/-- **The efficient profile maximizes the total surplus.** -/
theorem S_le (a : ι → ℝ) : E.S a ≤ E.S E.aE := by
  have h := E.S_gap a
  have h0 : 0 ≤ ∑ i, E.n i * E.κ i / 2 * (a i - E.aE i) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (mul_pos (E.n_pos i) (E.κ_pos i)).le (by norm_num)) (sq_nonneg _)
  linarith

/-- The gap between the efficient and the Nash level: the benefit to the others, per unit of the polity's cost. -/
theorem aE_sub_aN (i : ι) : E.aE i - E.aN i = (E.B - E.n i * E.β i) / (E.n i * E.κ i) := by
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold aE aN
  field_simp

/-- A polity's own benefit is part of everyone's. -/
theorem nβ_le_B (i : ι) : E.n i * E.β i ≤ E.B :=
  Finset.single_le_sum (f := fun j => E.n j * E.β j)
    (fun j _ => mul_nonneg (E.n_pos j).le (E.β_nonneg j)) (Finset.mem_univ i)

/-- **Under-abatement** (the public-goods result): every polity's Nash abatement is at most its efficient
abatement. -/
theorem aN_le_aE (i : ι) : E.aN i ≤ E.aE i := by
  have h := E.aE_sub_aN i
  have : 0 ≤ (E.B - E.n i * E.β i) / (E.n i * E.κ i) :=
    div_nonneg (by linarith [E.nβ_le_B i]) (mul_pos (E.n_pos i) (E.κ_pos i)).le
  linarith

/-- **Strict under-abatement**: a polity whose abatement benefits others (`n i β i < B`) abates strictly less than
the efficient level. -/
theorem aN_lt_aE {i : ι} (h : E.n i * E.β i < E.B) : E.aN i < E.aE i := by
  have e := E.aE_sub_aN i
  have : 0 < (E.B - E.n i * E.β i) / (E.n i * E.κ i) :=
    div_pos (by linarith) (mul_pos (E.n_pos i) (E.κ_pos i))
  linarith

/-- **The Nash equilibrium wastes surplus**: if some polity's abatement benefits others, the Nash profile's total
surplus is strictly below the efficient one. -/
theorem nash_loss (h : ∃ i, E.n i * E.β i < E.B) : E.S E.aN < E.S E.aE := by
  obtain ⟨i, hi⟩ := h
  have hg := E.S_gap E.aN
  have hlt := E.aN_lt_aE hi
  have hsq : 0 < (E.aN i - E.aE i) ^ 2 := by nlinarith
  have hpos : 0 < ∑ j, E.n j * E.κ j / 2 * (E.aN j - E.aE j) ^ 2 := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg
      (div_nonneg (mul_pos (E.n_pos j) (E.κ_pos j)).le (by norm_num)) (sq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (div_pos (mul_pos (E.n_pos i) (E.κ_pos i)) (by norm_num)) hsq
  linarith

/-- **The treaty's transfers balance**: the transfers to the members of all polities add up to nothing. -/
theorem τ_balanced [Nonempty ι] : ∑ i, E.n i * E.τ i = 0 := by
  have hN : 0 < E.N := Finset.sum_pos (fun i _ => E.n_pos i) Finset.univ_nonempty
  have e3 : ∑ i, E.n i * ((E.S E.aE - E.S E.aN) / E.N) = E.S E.aE - E.S E.aN := by
    rw [← Finset.sum_mul]
    change E.N * _ = _
    field_simp
  unfold τ
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e3]
  change E.S E.aN - E.S E.aE + (E.S E.aE - E.S E.aN) = 0
  ring

/-- **The treaty with transfers makes every polity better off**: if some polity's abatement benefits others, then
under the efficient profile with the treaty's (balanced) transfers, every member of every polity gets strictly more
than in the Nash equilibrium. -/
theorem τ_gain [Nonempty ι] (h : ∃ i, E.n i * E.β i < E.B) (i : ι) : E.U E.aN i < E.U E.aE i + E.τ i := by
  have hN : 0 < E.N := Finset.sum_pos (fun i _ => E.n_pos i) Finset.univ_nonempty
  have hg := E.nash_loss h
  have : 0 < (E.S E.aE - E.S E.aN) / E.N := div_pos (by linarith) hN
  unfold τ
  linarith

/-- A polity's payoff under an enforced treaty: its own payoff, less a charge, per unit by which it falls short of
the efficient level, equal to the benefit of that unit to the others (`B / n i - β i` per member). -/
noncomputable def charged (i : ι) (R x : ℝ) : ℝ := E.own i R x - (E.B / E.n i - E.β i) * (E.aE i - x)

/-- The loss from abating `x` instead of the efficient level, under the treaty's charge. -/
theorem charged_gap (i : ι) (R x : ℝ) :
    E.charged i R (E.aE i) - E.charged i R x = E.κ i / 2 * (x - E.aE i) ^ 2 := by
  have hn := (E.n_pos i).ne'
  have hk := (E.κ_pos i).ne'
  unfold charged own aE
  field_simp
  ring

/-- **An enforced treaty makes the efficient level each government's own best** (I): with the charge, abating the
efficient level is a dominant strategy. -/
theorem treaty_dominant (i : ι) (R x : ℝ) : E.charged i R x ≤ E.charged i R (E.aE i) := by
  have h := E.charged_gap i R x
  have h2 : 0 ≤ E.κ i / 2 * (x - E.aE i) ^ 2 := mul_nonneg (by linarith [E.κ_pos i]) (sq_nonneg _)
  linarith

/-- Under the enforced treaty, a self-interested government chooses the efficient level and nothing else. -/
theorem treaty_best_eq {i : ι} {R y : ℝ} (h : ∀ x, E.charged i R x ≤ E.charged i R y) : y = E.aE i := by
  have h1 := h (E.aE i)
  have h2 := E.charged_gap i R y
  have hk := E.κ_pos i
  have h3 : (y - E.aE i) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))

/-- **No spillover, no gain from the planetary level**: if a polity's abatement benefits only its own members
(`n i β i = B`), the level it chooses on its own is the efficient one. -/
theorem local_efficient {i : ι} (h : E.n i * E.β i = E.B) : E.aN i = E.aE i := by
  have e := E.aE_sub_aN i
  rw [h, sub_self, zero_div] at e
  linarith

end Economy

section ClimateVeil

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

/-- **Premise (the climate laws).** Under `lN` (no treaty) every polity's government abates the Nash level, and a
member of polity `i` gets `U aN i`; under `lT` (a treaty enforced by the planetary level, with its transfers) every
polity abates the efficient level and a member of polity `i` gets `U aE i + τ i`. Beings outside every polity of the
economy (`pol b = none`: a colonist, whose environment is its own) are not affected. -/
structure ClimateLaws (C : Contract W) (E : Economy ι) (pol : W.Being → Option ι) (lN lT : C.Law) : Prop where
  nash : ∀ s b i, pol b = some i → C.welfare lN s b = E.U E.aN i
  treaty : ∀ s b i, pol b = some i → C.welfare lT s b = E.U E.aE i + E.τ i
  outside : ∀ s b, pol b = none → C.welfare lT s b = C.welfare lN s b

/-- **The enforced treaty is better for some being and worse for none** (every chooser), whenever some polity's
abatement benefits others and some being lives in a polity of the economy. -/
theorem ClimateLaws.paretoBetter [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT : C.Law}
    (h : ClimateLaws C E pol lN lT) (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i)
    (hst : Nonempty C.State) : C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · cases hp : pol b with
    | none => rw [h.outside s b hp]
    | some i => rw [h.nash s b i hp, h.treaty s b i hp]; exact (E.τ_gain hspill i).le
  · obtain ⟨b, i, hp⟩ := hb
    obtain ⟨s⟩ := hst
    exact ⟨s, b, by rw [h.nash s b i hp, h.treaty s b i hp]; exact E.τ_gain hspill i⟩

/-- **The veil rejects under-abatement** (every chooser). If an enforced treaty (or the planetary level) is
feasible, the law that leaves each polity to abate on its own is not justified. -/
theorem ClimateLaws.not_justified [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT : C.Law}
    (h : ClimateLaws C E pol lN lT) (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i)
    (hst : Nonempty C.State) (hT : lT ∈ C.feasible) : ¬ C.Justified lN :=
  fun hj => hj.2 lT hT (superior_of_paretoBetter (h.paretoBetter hspill hb hst))

/-- **Premise (an unenforced treaty).** Under `lU` each polity's government chooses its abatement `a i` freely, and
by I (self-interest, polities' governments included) a best reply to whatever the others do; a member of polity `i`
gets `U a i`. Beings outside the economy get what they get under `lN`. -/
structure Unenforced (C : Contract W) (E : Economy ι) (pol : W.Being → Option ι) (lN lU : C.Law) (a : ι → ℝ) :
    Prop where
  best : ∀ i R x, E.own i R x ≤ E.own i R (a i)
  welfare : ∀ s b i, pol b = some i → C.welfare lU s b = E.U a i
  outside : ∀ s b, pol b = none → C.welfare lU s b = C.welfare lN s b

/-- **A treaty without enforcement is no treaty** (I). Under an unenforced treaty every self-interested government
abates the Nash level, so every being gets exactly what it gets with no treaty. -/
theorem Unenforced.same_as_nash {E : Economy ι} {pol : W.Being → Option ι} {lN lT lU : C.Law} {a : ι → ℝ}
    (hU : Unenforced C E pol lN lU a) (hN : ClimateLaws C E pol lN lT) (s : C.State) (b : W.Being) :
    C.welfare lU s b = C.welfare lN s b := by
  have ha : a = E.aN := funext fun i => E.best_eq_aN (hU.best i 0)
  cases hp : pol b with
  | none => exact hU.outside s b hp
  | some i => rw [hU.welfare s b i hp, hN.nash s b i hp, ha]

/-- **The veil rejects an unenforced treaty too** (every chooser), whenever the enforced treaty is feasible. -/
theorem Unenforced.not_justified [Nonempty ι] {E : Economy ι} {pol : W.Being → Option ι} {lN lT lU : C.Law}
    {a : ι → ℝ} (hU : Unenforced C E pol lN lU a) (hN : ClimateLaws C E pol lN lT)
    (hspill : ∃ i, E.n i * E.β i < E.B) (hb : ∃ b i, pol b = some i) (hst : Nonempty C.State)
    (hT : lT ∈ C.feasible) : ¬ C.Justified lU := by
  have hp := hN.paretoBetter hspill hb hst
  refine not_justified_of_better hT (fun s b => ?_) ?_
  · rw [hU.same_as_nash hN]; exact hp.1 s b
  · obtain ⟨s, b, h⟩ := hp.2
    exact ⟨s, b, by rw [hU.same_as_nash hN]; exact h⟩

/-- **Planet-wide spillovers go to a level that reaches the whole planet** (P4, first half; the core's form). If a
task affects every being in a set `G` (all of Earth, for the climate), a subsidiary law assigns it to a level whose
scope contains `G`. -/
theorem planetary_of_global {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {G : Set W.Being}
    (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  ht.trans (C.able_scope _ _ (hP4 t).1)

/-- **Only spillovers that need it go up** (P4, second half; the core's form). If a level `j` (a polity's) is able
to handle a task, a subsidiary law does not assign the task to any level above `j` (the planetary level): a task
whose spillovers stay within a polity stays with it. -/
theorem not_above_able {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {j : C.Level} (hj : C.able j t) :
    ¬ C.smaller j (C.assigned l t) :=
  fun h => (hP4 t).2 j h hj

/-- **The same, for P4 in its derived form** (`SubsidiaryCapable`): a task affecting all of `G` goes to a
level reaching all of `G`. -/
theorem planetary_of_global_v2 (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} {G : Set W.Being} (ht : G ⊆ C.affected t) : G ⊆ C.scope (C.assigned l t) :=
  ht.trans (hP4 t).1.1

/-- **The same, for P4 in its derived form**: a task some level `j` is capable of never goes above `j`. -/
theorem not_above_capable (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} {j : C.Level} (hj : C.Capable V.move V.can j t) : ¬ C.smaller j (C.assigned l t) :=
  fun h => (hP4 t).2 j h hj

end ClimateVeil

/-! ## 3. (c) Trade -/

/-- **Ricardo: specialization by comparative advantage produces more.** Polity A needs `a₁`, `a₂` units of labour
per unit of goods 1 and 2, polity B `b₁`, `b₂` (all positive), and A's opportunity cost of good 1 is lower:
`a₁ / a₂ < b₁ / b₂`, i.e. `a₁ b₂ < a₂ b₁`. From any production in which A makes some of good 2 and B some of good 1,
there is a production that uses the same labour in each polity, makes as much of good 1 in all, and strictly more of
good 2 (A moves toward good 1, B toward good 2). -/
theorem ricardo {a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hca : a₁ * b₂ < a₂ * b₁) (hA₁ : 0 ≤ qA₁) (hA₂ : 0 < qA₂) (hB₁ : 0 < qB₁) (hB₂ : 0 ≤ qB₂) :
    ∃ pA₁ pA₂ pB₁ pB₂ : ℝ, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧
      a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧
      pA₁ + pB₁ = qA₁ + qB₁ ∧ qA₂ + qB₂ < pA₂ + pB₂ := by
  have ha₂' := ha₂.ne'
  have hb₂' := hb₂.ne'
  set e := min qB₁ (a₂ * qA₂ / a₁) with he
  have he0 : 0 < e := lt_min hB₁ (div_pos (mul_pos ha₂ hA₂) ha₁)
  have he1 : e ≤ qB₁ := min_le_left _ _
  have he2 : e ≤ a₂ * qA₂ / a₁ := min_le_right _ _
  rw [le_div_iff₀ ha₁] at he2
  refine ⟨qA₁ + e, qA₂ - a₁ * e / a₂, qB₁ - e, qB₂ + b₁ * e / b₂, by linarith, ?_, by linarith, ?_, ?_, ?_,
    by ring, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ ha₂]
    linarith
  · exact add_nonneg hB₂ (div_nonneg (mul_nonneg hb₁.le he0.le) hb₂.le)
  · field_simp
    ring
  · field_simp
    ring
  · have e1 : b₁ * e / b₂ - a₁ * e / a₂ = e * (a₂ * b₁ - a₁ * b₂) / (a₂ * b₂) := by
      field_simp
    have e2 : 0 < e * (a₂ * b₁ - a₁ * b₂) / (a₂ * b₂) :=
      div_pos (mul_pos he0 (by linarith)) (mul_pos ha₂ hb₂)
    linarith

/-- **Gains from trade for both polities.** Under the hypotheses of `ricardo`, for any welfare functions of the two
goods that rise strictly with good 2, there are consumption bundles for A and B, adding up to a production that
uses the same labour in each polity as autarky, that leave each polity strictly better off than consuming its own
autarky production: free trade expands the feasible set of both. -/
theorem gains_from_trade {a₁ a₂ b₁ b₂ qA₁ qA₂ qB₁ qB₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hca : a₁ * b₂ < a₂ * b₁) (hA₁ : 0 ≤ qA₁) (hA₂ : 0 < qA₂) (hB₁ : 0 < qB₁) (hB₂ : 0 ≤ qB₂)
    (uA uB : ℝ → ℝ → ℝ) (huA : ∀ x, StrictMono (uA x)) (huB : ∀ x, StrictMono (uB x)) :
    ∃ pA₁ pA₂ pB₁ pB₂ cA₁ cA₂ cB₁ cB₂ : ℝ, 0 ≤ pA₁ ∧ 0 ≤ pA₂ ∧ 0 ≤ pB₁ ∧ 0 ≤ pB₂ ∧
      a₁ * pA₁ + a₂ * pA₂ = a₁ * qA₁ + a₂ * qA₂ ∧ b₁ * pB₁ + b₂ * pB₂ = b₁ * qB₁ + b₂ * qB₂ ∧
      cA₁ + cB₁ = pA₁ + pB₁ ∧ cA₂ + cB₂ = pA₂ + pB₂ ∧
      uA qA₁ qA₂ < uA cA₁ cA₂ ∧ uB qB₁ qB₂ < uB cB₁ cB₂ := by
  obtain ⟨pA₁, pA₂, pB₁, pB₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    ricardo ha₁ ha₂ hb₁ hb₂ hca hA₁ hA₂ hB₁ hB₂
  set δ := (pA₂ + pB₂) - (qA₂ + qB₂) with hδ
  have hδ0 : 0 < δ := by linarith
  refine ⟨pA₁, pA₂, pB₁, pB₂, qA₁, qA₂ + δ / 2, qB₁, qB₂ + δ / 2, h1, h2, h3, h4, h5, h6, by linarith,
    by linarith, huA qA₁ (by linarith), huB qB₁ (by linarith)⟩

/-- Total surplus in a small importing polity facing the world price `pw`, with domestic demand `α - p` and domestic
supply `p`, under a tariff `t` (domestic price `pw + t`): consumers' surplus, producers' surplus and the tariff
revenue on imports. -/
noncomputable def tariffSurplus (α pw t : ℝ) : ℝ :=
  (α - (pw + t)) ^ 2 / 2 + (pw + t) ^ 2 / 2 + t * ((α - (pw + t)) - (pw + t))

/-- **A tariff destroys surplus** (the deadweight loss). Within the range where imports remain, a tariff `t` lowers
the importing polity's total surplus by exactly `t²`, revenue counted: whatever a tariff gives some, it takes more from
others. -/
theorem tariff_loss (α pw t : ℝ) : tariffSurplus α pw t = tariffSurplus α pw 0 - t ^ 2 := by
  unfold tariffSurplus
  ring

/-- **Compensation turns a gain in the total into a gain for everyone.** If, in a finite nonempty group, a policy's
total exceeds the total under the restriction, giving each member its welfare under the restriction plus an equal share
of the gain (lump-sum transfers within the group) adds up to the policy's total and leaves every member strictly
better off. -/
theorem compensation {α : Type*} {G : Finset α} (hG : G.Nonempty) (wR : α → ℝ) {SF : ℝ}
    (h : ∑ b ∈ G, wR b < SF) :
    ∑ b ∈ G, (wR b + (SF - ∑ c ∈ G, wR c) / G.card) = SF ∧
      ∀ b ∈ G, wR b < wR b + (SF - ∑ c ∈ G, wR c) / G.card := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  refine ⟨?_, fun b _ => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · have : 0 < (SF - ∑ c ∈ G, wR c) / G.card := div_pos (by linarith) hc
    linarith

section TradeVeil

variable {W : World} {C : Contract W}

/-- **Premise (free trade with compensation).** `lR` restricts trade (autarky or a tariff); `SF s` is what free trade
gives the group `G` in all, in the state `s`, more than the restriction gives it (`ricardo`, `tariff_loss`); `lC` is
free trade with compensation: every member of `G` gets its welfare under the restriction plus an equal share of the
gain (the redistribution of starting endowments, an adopted premise, makes such lump-sum transfers available). Beings
outside `G` are not affected. -/
structure TradeLaws (C : Contract W) (G : Finset W.Being) (lR lC : C.Law) (SF : C.State → ℝ) : Prop where
  gain : ∀ s, ∑ b ∈ G, C.welfare lR s b < SF s
  comp : ∀ s b, b ∈ G → C.welfare lC s b = C.welfare lR s b + (SF s - ∑ c ∈ G, C.welfare lR s c) / G.card
  outside : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lR s b

/-- Free trade with compensation hands out exactly free trade's total: the compensation is feasible. -/
theorem TradeLaws.total {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ} (h : TradeLaws C G lR lC SF)
    (hG : G.Nonempty) (s : C.State) : ∑ b ∈ G, C.welfare lC s b = SF s := by
  rw [Finset.sum_congr rfl fun b hb => h.comp s b hb]
  exact (compensation hG (C.welfare lR s) (h.gain s)).1

/-- **Free trade with compensation is better for some being and worse for none than autarky or a tariff** (every
chooser). -/
theorem TradeLaws.paretoBetter {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ}
    (h : TradeLaws C G lR lC SF) (hG : G.Nonempty) (hst : Nonempty C.State) : C.ParetoBetter lC lR := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.comp s b hb]
      exact ((compensation hG (C.welfare lR s) (h.gain s)).2 b hb).le
    · rw [h.outside s b hb]
  · obtain ⟨b, hb⟩ := hG
    obtain ⟨s⟩ := hst
    exact ⟨s, b, by rw [h.comp s b hb]; exact (compensation ⟨b, hb⟩ (C.welfare lR s) (h.gain s)).2 b hb⟩

/-- **The veil rejects autarky and tariffs** (every chooser) whenever free trade with compensation is feasible. -/
theorem TradeLaws.not_justified {G : Finset W.Being} {lR lC : C.Law} {SF : C.State → ℝ}
    (h : TradeLaws C G lR lC SF) (hG : G.Nonempty) (hst : Nonempty C.State) (hC : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  fun hj => hj.2 lC hC (superior_of_paretoBetter (h.paretoBetter hG hst))

/-- **Without compensation, free trade is not unanimous.** If the restriction gives every being in every state at
least `t`, and free trade without compensation leaves some being in some state below `t` (a loser of trade), then
free trade is not superior to the restriction: the cautious chooser `min (·, t)` objects. Compensation is what makes
the veil's verdict unanimous. -/
theorem uncompensated_not_superior {lR lF : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lR s b)
    (hlow : ∃ s b, C.welfare lF s b < t) : ¬ C.Superior lF lR :=
  not_superior_of_floor hfl hlow

end TradeVeil

/-! ## 4. (d) Migration -/

section Migration

variable {W : World} {C : Contract W}

/-- How the derived P7 judges a lift that never makes its holder worse off: as the lift itself. -/
theorem judged_eq_of_le (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (h : ∀ s, C.welfare l s b ≤ C.welfare l' s b) : judged C compt l l' b = C.welfare l' := by
  funext s c
  unfold judged
  split_ifs with hc
  · rw [hc.1]
    exact max_eq_left (h s)
  · rfl

/-- The derived P7 judges a lift that harms no other being as no worse than the curtailment, for anyone. -/
theorem welfare_le_judged (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c)
    (hself : ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare l' s b) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ judged C compt l l' b s c := by
  unfold judged
  split_ifs with hc
  · rw [hc.1]
    exact le_max_right _ _
  · by_cases hcb : c = b
    · subst hcb
      exact hself s fun h => hc ⟨rfl, h⟩
    · exact hothers s c hcb

/-- **A presumption of free movement** (every chooser). Let `l` curtail the liberty `x` (to move: to leave, to
enter, to settle) of the being `b`, and let the lift (`l` with `b` free to move, all else kept) be feasible. If the
lift leaves every other being (the receiving polity's members, the sending polity's, everyone) no worse off in every
state, and `b` better off in some state (and no worse off where it cannot judge its own good), the restriction
breaks P7 in its derived form: it protects no one, so it is rejected. -/
theorem restriction_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l := by
  intro h
  refine h b x hx hf (superiorP_of_le (welfare_le_judged L.competent hothers hself) ?_)
  obtain ⟨s, hs⟩ := hgain
  refine ⟨s, b, ?_⟩
  unfold judged
  split_ifs with hc
  · exact lt_of_lt_of_le hs (le_max_left _ _)
  · exact hs

/-- **Under the derived P7, a restriction on movement that stands protects someone** (every chooser). If `l`
satisfies P7 in its derived form and restricts `b`'s movement, while the lift would make `b` better off in some state
and no worse off where it cannot judge its own good, then the lift makes some other being worse off in some state. -/
theorem ExAnteFreedom.protects (L : Liberties C) {l : C.Law} (hP7 : C.ExAnteFreedom L.competent L.lift l)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ∃ s c, c ≠ b ∧ C.welfare (L.lift l b x) s c < C.welfare l s c := by
  by_contra hno
  refine restriction_rejected L hx hf (fun s c hc => ?_) hself hgain hP7
  by_contra hlt
  exact hno ⟨s, c, hc, not_le.1 hlt⟩

/-- **From the veil: a justified law restricts movement only to protect others** (every chooser). If `l` is
justified, `l'` frees `b` to move and is feasible, `b` is never worse off for being free (it can always stay:
sovereignty), and better off in some state, then some other being is worse off under `l'` in some state. -/
theorem Justified.restriction_protects {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible) {b : W.Being}
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c := by
  by_contra hno
  refine not_justified_of_better hf (fun s c => ?_) ?_ hl
  · by_cases hc : c = b
    · subst hc
      exact hself s
    · by_contra hlt
      exact hno ⟨s, c, hc, not_le.1 hlt⟩
  · obtain ⟨s, hs⟩ := hgain
    exact ⟨s, b, hs⟩

open Classical in
/-- **The ex ante weighing for movement** (utilitarian choosers). Over any horizon that includes the mover `b`, the
utilitarian value of freeing `b` to move, less that of the restriction, is the mover's expected gain at its standing
less the expected losses of all other beings (members of the receiving polity and of the sending one alike) at
theirs. (The core's `weighing_identity` is the general form, for the lift judged with the holder's floor and with the
others' gains and losses kept apart; this is the direct difference, which it gives when the floor does not bind.) -/
theorem migration_weighing (l l' : C.Law) (b : W.Being) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T id l' - C.value T id l = C.chance b * (C.expWelfare l' b - C.expWelfare l b) -
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [value_id_eq, value_id_eq, ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT),
    ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT)]
  have : ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) =
      ∑ c ∈ (W.upto T).erase b, C.chance c * C.expWelfare l c -
        ∑ c ∈ (W.upto T).erase b, C.chance c * C.expWelfare l' c := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this]
  ring

open Classical in
/-- **The migration condition** (utilitarian choosers; the weak form of the weighing, `WeighedFreedom`, the weak
freedom step; the strict form is `migration_passes_strict_iff`). If the mover is never worse off for being free
to move, the restriction passes the weak ex ante weighing over a horizon exactly when the expected protection of
others, at their standing, is at least the mover's expected gain, at its standing. -/
theorem migration_passes_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    valueP C T id (judged C compt l l' b) ≤ C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) ≤
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [judged_eq_of_le compt hsov]
  have h := migration_weighing l l' b hT
  change C.value T id l' ≤ C.value T id l ↔ _
  constructor <;> intro h' <;> linarith

open Classical in
/-- **The migration condition, strict form** (utilitarian choosers; the freedom step, `WeighedFreedomStrict`:
in doubt, freedom). If the mover is never worse off for being free to move, the restriction passes the strict ex ante
weighing over a horizon exactly when the expected protection of others, at their standing, strictly exceeds the
mover's expected gain, at its standing: a tie goes to free movement. -/
theorem migration_passes_strict_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    valueP C T id (judged C compt l l' b) < C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
  rw [judged_eq_of_le compt hsov]
  have h := migration_weighing l l' b hT
  change C.value T id l' < C.value T id l ↔ _
  constructor <;> intro h' <;> linarith

open Classical in
/-- **The weak weighing lets a restriction on movement stand only where protection outweighs the gain** (the adopted
utilitarian weighing, weak form). If `l` passes the weak ex ante weighing (`WeighedFreedom`) and restricts
`b`'s movement, whose lift is feasible and never makes `b` worse off, then over every long enough horizon the mover's
expected gain at its standing is at most the expected protection of the others at theirs. -/
theorem WeighedFreedom.movement (L : Liberties C) {l : C.Law} (h : WeighedFreedom C L.competent L.lift l)
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (L.lift l b x) b - C.expWelfare l b) ≤
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) :=
  ((h b x hx hf).and (Filter.eventually_ge_atTop (W.gen b))).mono fun _ hT =>
    (migration_passes_iff L.competent hsov hT.2).1 hT.1

open Classical in
/-- **The strict weighing lets a restriction on movement stand only where protection strictly outweighs the gain**
(the freedom step, `WeighedFreedomStrict`: in doubt, freedom). If `l` passes the strict ex ante weighing and
restricts `b`'s movement, whose lift is feasible and never makes `b` worse off, then over every long enough horizon the
mover's expected gain at its standing is strictly less than the expected protection of the others at theirs. -/
theorem WeighedFreedomStrict.movement (L : Liberties C) {l : C.Law}
    (h : WeighedFreedomStrict C L.competent L.lift l) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (L.lift l b x) b - C.expWelfare l b) <
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) :=
  ((h b x hx hf).and (Filter.eventually_ge_atTop (W.gen b))).mono fun _ hT =>
    (migration_passes_strict_iff L.competent hsov hT.2).1 hT.1

open Classical in
/-- **Every law the cascade admits restricts movement only where protection outweighs the gain**, provided some law
left by step 1 (`cascadeSuffering`: the justified laws that protect from suffering ex ante, or all justified laws if
none does) passes the freedom step's strict weighing (the step then binds; `cascade_freedom`). The conclusion is the
weak migration condition (at most); `cascade_movement_strict` gives the strict one. -/
theorem cascade_movement (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law}
    (hl : l ∈ Cascade C I t) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) ≤
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c) :=
  WeighedFreedom.movement I.toLiberties (cascade_freedom hex hl).weighed hx hf hsov

open Classical in
/-- **Every law the cascade admits restricts movement only where protection strictly outweighs the gain** (the
cascade, strict freedom step: a tie goes to free movement), provided some law left by step 1 passes the strict
weighing. Over every long enough horizon the mover's expected gain at its standing is strictly less than the others'
expected protection at theirs. -/
theorem cascade_movement_strict (I : Institutions C) {t : ℝ}
    (hex : ∃ l' ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l') {l : C.Law}
    (hl : l ∈ Cascade C I t) {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : I.lift l b x ∈ C.feasible) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (I.lift l b x) s b) :
    ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) <
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c) :=
  WeighedFreedomStrict.movement I.toLiberties (cascade_freedom hex hl) hx hf hsov

open Classical in
/-- **Membership of a polity adds no weight** (utilitarian choosers). Among beings who weigh the same as the mover
(individuals, `Contract.chance_eq_of_human`), the condition is a head count: the restriction stands exactly when the
mover's expected gain is at most the sum of the others' expected losses. -/
theorem migration_persons {b : W.Being} {T : ℕ} (gain : ℝ) (loss : W.Being → ℝ)
    (hc : ∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) :
    C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔
      gain ≤ ∑ c ∈ (W.upto T).erase b, loss c := by
  have e : ∑ c ∈ (W.upto T).erase b, C.chance c * loss c = C.chance b * ∑ c ∈ (W.upto T).erase b, loss c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc' => by rw [hc c hc']
  rw [e]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h (C.chance_pos b)
  · intro h
    exact mul_le_mul_of_nonneg_left h (C.chance_pos b).le

open Classical in
/-- **The risk of bad actors gives no ground to restrict movers more than residents** (G2). Whatever turns only on
whether the mover is a bad actor has the same expectation as what turns in the same way on whether a resident actor
is: a restriction justified by the risk of bad actors alone would restrict residents equally. -/
theorem mover_risk_same {m r : W.Being} (hm : W.actor m) (hr : W.actor r) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s m then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s r then A else B) :=
  same_chance hm hr A B

end Migration

/-! ## 5. (e) War and peace, collective security -/

/-- **War is negative-sum, so a bargain both sides prefer exists** (Fearon). Two polities contest a good worth 1; A
wins a war with chance `p`; the war costs A `cA` and B `cB`. Every settlement giving A between `p - cA` and `p + cB`
(side payments allowed) gives both strictly more than their expected payoff from war. -/
theorem bargaining_range {p cA cB x : ℝ} (hx1 : p - cA < x) (hx2 : x < p + cB) :
    p - cA < x ∧ (1 - p) - cB < 1 - x :=
  ⟨hx1, by linarith⟩

/-- The bargaining range is nonempty whenever war destroys something (`cA + cB > 0`). -/
theorem bargaining_range_nonempty {p cA cB : ℝ} (h : 0 < cA + cB) : ∃ x, p - cA < x ∧ x < p + cB :=
  ⟨p + (cB - cA) / 2, by linarith, by linarith⟩

/-- The expected gain to a polity's government from attacking: it takes `g` (what it seizes, plus, for a bad
government, its malice) unless the other polities defend the victim, which they do with chance `π` (the credibility
of the guarantee), in which case it loses `k`. -/
def attackGain (π g k : ℝ) : ℝ := (1 - π) * g - π * k

/-- An attack does not pay exactly when `g ≤ π (g + k)`. -/
theorem deterred_iff (π g k : ℝ) : attackGain π g k ≤ 0 ↔ g ≤ π * (g + k) := by
  unfold attackGain
  constructor <;> intro h <;> linarith

/-- **Deterrence needs credibility**: with `g + k > 0`, an attack does not pay exactly when the chance of defence is
at least `g / (g + k)`. -/
theorem deterred_iff_threshold {π g k : ℝ} (hgk : 0 < g + k) : attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π := by
  rw [deterred_iff, div_le_iff₀ hgk]

/-- A more credible guarantee deters whatever a less credible one deters. -/
theorem deterred_mono {π π' g k : ℝ} (hgk : 0 ≤ g + k) (hπ : π ≤ π') (hd : attackGain π g k ≤ 0) :
    attackGain π' g k ≤ 0 := by
  rw [deterred_iff] at hd ⊢
  nlinarith

/-- A guarantee that deters a government seeking `g` deters every government seeking less (for `π ≤ 1`). -/
theorem deterred_of_le {π g g' k : ℝ} (hπ : π ≤ 1) (hg : g' ≤ g) (hd : attackGain π g k ≤ 0) :
    attackGain π g' k ≤ 0 := by
  unfold attackGain at hd ⊢
  nlinarith

/-- **Credible collective security deters every government, bad or good** (G, I). By G nobody can tell ex ante which
governments are bad, so a guarantee must deter the worst: if every government's gain from attacking, malice included,
is at most `M` in every state, and the guarantee deters a government seeking `M`, then no attack pays for any
government in any state, and (I) no self-interested government attacks. -/
theorem deters_all {ι σ : Type*} {g : ι → σ → ℝ} {M π k : ℝ} (hM : ∀ i s, g i s ≤ M) (hπ : π ≤ 1)
    (hd : attackGain π M k ≤ 0) (i : ι) (s : σ) : attackGain π (g i s) k ≤ 0 :=
  deterred_of_le hπ (hM i s) hd

/-- **An incredible guarantee deters nothing**: below the threshold, attacking pays. -/
theorem undeterred {π g k : ℝ} (hgk : 0 < g + k) (hπ : π < g / (g + k)) : 0 < attackGain π g k := by
  by_contra h
  exact absurd ((deterred_iff_threshold hgk).1 (not_lt.1 h)) (not_le.2 hπ)

section WarVeil

variable {W : World} {C : Contract W}

/-- **Premise (war and settlement).** `lW` lets a conflict be fought; `lP` settles it peacefully with the same
transfer and no destruction: each being gets under the war what it gets under the settlement less what the war
destroys of its welfare (`d ≥ 0`), and the war destroys something somewhere. A bad government's gain from harming the
other side (its malice) is part of its payoff, not of its welfare, and the veil does not count it. -/
structure War (C : Contract W) (lW lP : C.Law) (d : C.State → W.Being → ℝ) : Prop where
  destroys : ∀ s b, C.welfare lW s b = C.welfare lP s b - d s b
  nonneg : ∀ s b, 0 ≤ d s b
  somewhere : ∃ s b, 0 < d s b

/-- **Peace is better for some and worse for none than war** (every chooser). -/
theorem War.paretoBetter {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d) :
    C.ParetoBetter lP lW := by
  refine ⟨fun s b => by rw [h.destroys]; linarith [h.nonneg s b], ?_⟩
  obtain ⟨s, b, hd⟩ := h.somewhere
  exact ⟨s, b, by rw [h.destroys]; linarith⟩

/-- **The veil rejects war whenever the settlement is feasible** (every chooser). -/
theorem War.not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  fun hj => hj.2 lP hP (superior_of_paretoBetter h.paretoBetter)

/-- **Premise (collective security).** Without the arrangement (`lN`) a being `b` lives at `w b`, or at `w b - V b`
if its polity is attacked; under it (`lS`) aggression is deterred (`deters_all`) and each being pays the
arrangement's cost `c b` in every state, with `0 ≤ c b ≤ V b`, and no more than its expected loss from aggression
(`fair`). -/
structure Security (C : Contract W) (lN lS : C.Law) (w V c : W.Being → ℝ) : Prop where
  cost_nonneg : ∀ b, 0 ≤ c b
  cost_le : ∀ b, c b ≤ V b
  without : ∀ s b, C.welfare lN s b = w b ∨ C.welfare lN s b = w b - V b
  deterred : ∀ s b, C.welfare lS s b = w b - c b
  fair : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b)

/-- **Every being, by every chooser's lights, can expect at least as much with collective security.** A sure cost no
greater than the expected loss is preferred to the risk of aggression by every increasing concave chooser (the loss
takes two values: the worst spread, `two_point`). -/
theorem Security.expect_le {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (b : W.Being) : Contract.expect C φ lN b ≤ Contract.expect C φ lS b := by
  unfold Contract.expect
  have hV : w b - V b ≤ w b := by linarith [h.cost_nonneg b, h.cost_le b]
  refine two_point (X := fun s => C.welfare lS s b) (Y := fun s => C.welfare lN s b)
    (fun s _ => (C.prob_pos s).le) hφ hV (fun s _ => h.without s b) (fun s _ => ?_) ?_
  · show w b - V b ≤ C.welfare lS s b ∧ C.welfare lS s b ≤ w b
    rw [h.deterred]
    constructor <;> linarith [h.cost_nonneg b, h.cost_le b]
  · calc ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b) := h.fair b
      _ = ∑ s ∈ C.states, C.prob s * C.welfare lS s b :=
          Finset.sum_congr rfl fun s _ => by rw [h.deterred]

/-- **The veil prefers collective security** (every chooser): every chooser weakly prefers paying the arrangement's
cost to bearing the risk of aggression. -/
theorem Security.prefers {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) :
    C.Prefers lS lN :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

/-- **Collective security is superior** (every chooser weakly, the utilitarian strictly) when for some being the
expected loss from aggression exceeds the cost. -/
theorem Security.superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN := by
  refine superior_of_expect (fun _ hφ b => h.expect_le hφ b) ?_
  · obtain ⟨b, hb⟩ := hstrict
    refine ⟨b, ?_⟩
    unfold Contract.expect
    calc ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) < ∑ s ∈ C.states, C.prob s * (w b - c b) := hb
      _ = ∑ s ∈ C.states, C.prob s * id (C.welfare lS s b) :=
          Finset.sum_congr rfl fun s _ => by rw [h.deterred]; rfl

/-- **Caps on concentrated force bind polities' governments** (restated from `Lex.Concentration` and
`Lex.Catastrophe`). A polity's government is a legal entity, a holder of power like any other; a law that caps the
force domain at `κ force` (for force, the cautious cap) caps every government's share of force. -/
theorem force_cap_governments {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (e : W.Entity) : C.power l s .force (.inr e) ≤ κ .force :=
  h s .force (.inr e)

end WarVeil

/-! ## 6. (f) Colonies and cyberspace -/

/-- **Mars is 3 to 22 light-minutes away.** The one-way light delay between Earth and Mars, at their closest
(54.6 million km) and farthest (401 million km), lies between 180 and 1340 seconds: `Subsidiarity.mars_delay` (the one
shared delay function, distance over `Subsidiarity.lightSpeed`) at the two distances. -/
theorem mars_light_delay :
    (180 : ℝ) < 54600000000 / 299792458 ∧ (401000000000 : ℝ) / 299792458 < 1340 :=
  ⟨(Subsidiarity.mars_delay (d := 54600000000) (by norm_num) (by norm_num)).1,
    (Subsidiarity.mars_delay (d := 401000000000) (by norm_num) (by norm_num)).2⟩

section Colonies

variable {W : World} {C : Contract W}

/-- **Premise (light delay).** `delay p q` is the time a signal takes from place `p` to place `q`; `site t` is
where the task `t` arises; `response t` is how fast it must be answered. A level can do a task only if its seat
hears of it in time. -/
structure LightDelay (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : Prop where
  can_delay : ∀ j t, V.can j t → delay (V.seat j) (site t) ≤ response t

/-- **One delay function**: with the light delay of `Lex.Subsidiarity` (distance over
`Subsidiarity.lightSpeed`), this module's premise `LightDelay` is Subsidiarity's premise D (`Subsidiarity.Delay`), the
levels' seats and abilities being the institutions'. -/
theorem lightDelay_iff_delay (V : Levels C) {dist : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} :
    LightDelay C V (fun p q => dist p q / Subsidiarity.lightSpeed) site response ↔
      Subsidiarity.Delay C V.can V.seat site response dist :=
  ⟨fun h => ⟨h.can_delay⟩, fun h => ⟨h.in_time⟩⟩

/-- A task is fast when no place other than its site can hear of it in time (for a colony on Mars: any task that
must be answered within three minutes, `mars_light_delay`). -/
def Fast (delay : Place → Place → ℝ) (site : C.Task → Place) (response : C.Task → ℝ) (t : C.Task) : Prop :=
  ∀ p, p ≠ site t → response t < delay p (site t)

/-- **Colonies decide their fast tasks themselves** (P4 in its derived form). Under a subsidiary law, a fast task
goes to a level seated where the task arises: in the colony. -/
theorem colony_decides (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : LightDelay C V delay site response) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} (hfast : Fast delay site response t) : V.seat (C.assigned l t) = site t := by
  by_contra hne
  have h1 := hD.can_delay _ t (hP4 t).1.2.1
  exact absurd h1 (not_le.2 (hfast _ hne))

/-- **Premise U (from `Lex.Subsidiarity`, restated).** A feasible law that leaves a task with a level that cannot do
it is beaten by some feasible law. -/
structure UnableBeaten (C : Contract W) (V : Levels C) : Prop where
  beaten : ∀ l t, l ∈ C.feasible → ¬ V.can (C.assigned l t) t → ∃ l' ∈ C.feasible, C.Superior l' l

/-- **From the veil: colonies decide their fast tasks themselves** (every chooser). Under light delay and premise U,
every justified law assigns a fast task to a level seated where it arises. -/
theorem Justified.decides_at_site (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : LightDelay C V delay site response) (hU : UnableBeaten C V) {l : C.Law}
    (hl : C.Justified l) {t : C.Task} (hfast : Fast delay site response t) :
    V.seat (C.assigned l t) = site t := by
  have hcan : V.can (C.assigned l t) t := by
    by_contra hc
    obtain ⟨l', hl', hs⟩ := hU.beaten l t hl.1 hc
    exact hl.2 l' hl' hs
  by_contra hne
  exact absurd (hD.can_delay _ t hcan) (not_le.2 (hfast _ hne))

/-- **A place's environment is its own** (E2). If two laws (in two states) start from the same environment at a place
and take the same from it in every generation, the place's environment is the same under both in every generation,
whatever they do elsewhere: Earth's use does not reach a colony's environment, nor a colony's Earth's. -/
theorem env_own {l l' : C.Law} {s s' : C.State} {p : Place} (h0 : C.env l s p 0 = C.env l' s' p 0)
    (huse : ∀ n, C.use l s p n = C.use l' s' p n) (n : ℕ) : C.env l s p n = C.env l' s' p n := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [C.env_step, C.env_step, ih, huse n]

/-- **A being's welfare depends on its own place's environment** (E1): with the same share and suffering, a being
fares the same under two laws that leave its place's environment, in its generation, the same. -/
theorem welfare_congr_place {l l' : C.Law} {s s' : C.State} {b : W.Being}
    (hsh : C.share l s b = C.share l' s' b) (hsu : C.suffering l s b = C.suffering l' s' b)
    (henv : C.env l s (W.place b) (W.gen b) = C.env l' s' (W.place b) (W.gen b)) :
    C.welfare l s b = C.welfare l' s' b := by
  rw [C.welfare_eq, C.welfare_eq, hsh, hsu, henv]

/-- **A colony's environment is a task for the colony** (E1, E2). A colonist with the same share and suffering under
two laws that take the same from its colony in every generation (and start from the same environment there) fares
the same under both, whatever they take from Earth: Earth's environmental policy does not affect it. -/
theorem colonist_unaffected {l l' : C.Law} {s s' : C.State} {b : W.Being}
    (hsh : C.share l s b = C.share l' s' b) (hsu : C.suffering l s b = C.suffering l' s' b)
    (h0 : C.env l s (W.place b) 0 = C.env l' s' (W.place b) 0)
    (huse : ∀ n, C.use l s (W.place b) n = C.use l' s' (W.place b) n) :
    C.welfare l s b = C.welfare l' s' b :=
  welfare_congr_place hsh hsu (env_own h0 huse _)

/-- **Cyberspace has a place: its hardware's** (W5). A being of the present generation is on Earth whatever its
substrate; for a purely cyber being, its place is where its hardware is. -/
theorem cyber_on_earth_now (b : W.Being) (h0 : W.gen b = 0) : W.place b = .earth :=
  W.earth_now b h0

/-- **Premise (territorial jurisdiction).** Each level reaches exactly the beings whose body or hardware is in its
territory. -/
structure Territorial (C : Contract W) (terr : C.Level → Set Place) : Prop where
  scope_eq : ∀ j b, b ∈ C.scope j ↔ W.place b ∈ terr j

/-- **Cyberspace jurisdiction follows the hardware** (substrate is no ground). Under territorial jurisdiction, a
being falls under exactly the levels that any other being at its place falls under: a cyber being under those of its
hardware's place, as a being in a body there. -/
theorem Territorial.same_place {terr : C.Level → Set Place} (h : Territorial C terr) {b b' : W.Being}
    (hp : W.place b = W.place b') (j : C.Level) : b ∈ C.scope j ↔ b' ∈ C.scope j := by
  rw [h.scope_eq, h.scope_eq, hp]

/-- **A cyber being's fast tasks are decided where its hardware is** (P4 in its derived form, light delay). A fast
task that arises at a being's place (its hardware's, for a cyber being) goes to a level seated there. -/
theorem decided_at_hardware (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place}
    {response : C.Task → ℝ} (hD : LightDelay C V delay site response) {l : C.Law}
    (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task} {b : W.Being} (hsite : site t = W.place b)
    (hfast : Fast delay site response t) : V.seat (C.assigned l t) = W.place b :=
  (colony_decides V hD hP4 hfast).trans hsite

end Colonies

/-! ## 7. Models: every axiom of `Lex.Axioms` holds in each

One world of four beings: 0 an individual of polity A, 1 an individual of polity B, 2 an AI of polity B living
purely in cyberspace on hardware on Earth (all present generation, on Earth), 3 an individual of the next generation
in a colony (on Mars, say). The two legal entities are the polities' governments. Two states: in state 0 the beings
0 and 2 are bad actors, in state 1 the beings 1 and 3. Three levels: 0 the colony's (seated there, reaching the
colonist), 1 Earth's (the planetary level for Earth, reaching beings 0–2), 2 the interplanetary level (reaching all);
two tasks: 0 a fast task arising in the colony, 1 Earth's climate (affecting beings 0–2). Each model is a `Contract`
over this world given by a welfare table (welfare is resources less suffering), as in `Lex.Freedom`'s small worlds. -/

namespace Models

/-- The four beings. -/
abbrev B4 := Fin 4

/-- Kinds: three individuals and an AI. -/
def kind4 : B4 → Kind := ![.human, .human, .ai, .human]

/-- Substrates: the AI lives purely in cyberspace. -/
def substrate4 : B4 → Substrate := ![.body, .body, .cyber, .body]

/-- Places: the colonist is in a colony; the AI's hardware is on Earth. -/
def place4 : B4 → Place := ![.earth, .earth, .earth, .colony 0]

/-- Generations: the colonist is of the next generation. -/
def gen4 : B4 → ℕ := ![0, 0, 0, 1]

/-- The world of the models. -/
abbrev world4 : World where
  Being := B4
  Entity := Fin 2
  kind := kind4
  substrate := substrate4
  place := place4
  gen := gen4
  sentient _ := True
  party _ := True
  actor _ := True
  members e := if e = 0 then {0} else {1, 2}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B4
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind4, substrate4, Kind.Lives]
  entity_backed := fun e => by
    fin_cases e
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind4]
  earth_now := fun b hb => by fin_cases b <;> simp_all [gen4, place4]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- Bad actors: beings 0 and 2 in state 0, beings 1 and 3 in state 1. -/
def bad4 (s : Fin 2) (b : B4) : Prop := (s = 0 ∧ (b = 0 ∨ b = 2)) ∨ (s = 1 ∧ (b = 1 ∨ b = 3))

/-- Who is bad is decidable in the model. -/
instance (s : Fin 2) (b : B4) : Decidable (bad4 s b) := by unfold bad4; infer_instance

/-- The levels' scopes: the colony's, Earth's, the interplanetary level's. -/
def scope4 : Fin 3 → Set B4 := ![{3}, {0, 1, 2}, Set.univ]

/-- The tasks' affected beings: the colony's fast task, Earth's climate. -/
def affected4 : Fin 2 → Set B4 := ![{3}, {0, 1, 2}]

/-- The contract of a model with laws `L`, feasible laws `feas`, welfare table `w`, liberties `fr` and the levels
`asg` it assigns the two tasks to. Every being has chance (and standing) 1; the two states are equally likely. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → Fin 2 → B4 → ℝ) (fr : L → B4 → Unit → Prop)
    (asg : L → Fin 2 → Fin 3) : Contract world4 where
  Law := L
  feasible := feas
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad4
  bad_actor := fun _ _ _ => trivial
  some_bad := by decide
  some_good := by decide
  bad_possible := by decide
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [bad4]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    have : (world4.finite_lineage L).toFinset = {L} := by ext; simp
    rw [this, Finset.sum_singleton]
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp_all [kind4]
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : B4, max (w l s c) 0
  use l s _ _ := ∑ c : B4, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => (h trivial).elim
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun _ _ _ _ g _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by norm_num
  holds _ _ _ := True
  free := fr
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible := fun _ m _ _ => m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Fin 3
  Task := Fin 2
  smaller j k := j ≠ 2 ∧ k = 2
  scope := scope4
  affected := affected4
  able j t := affected4 t ⊆ scope4 j
  assigned := asg
  smaller_scope := fun j k h => by rw [h.2]; simp [scope4]
  smaller_irrefl := fun _ h => h.1 h.2
  able_scope := fun _ _ h => h

/-- Over every horizon from 1 on, the veil reaches all four beings. -/
theorem upto4 {T : ℕ} (hT : 1 ≤ T) : world4.upto T = Finset.univ := by
  ext b
  refine ⟨fun _ => Finset.mem_univ b, fun _ => world4.mem_upto.2 ?_⟩
  fin_cases b <;> simp [gen4]
  omega

/-! ### (a) The one veil -/

/-- **(a) in the model.** The two individuals of different polities (0 of A, 1 of B) and the colonist (3, of the
next generation, in a colony) have the same chance behind the veil, derived from the axioms
(`Contract.chance_eq_of_human`), for every contract over this world. -/
theorem birthplace_model (C : Contract world4) : C.chance 0 = C.chance 1 ∧ C.chance 0 = C.chance 3 :=
  ⟨chance_eq_of_human rfl rfl, chance_eq_of_human rfl rfl⟩

/-! ### (b) Climate -/

/-- The model's climate economy: polity A (index 0) with one member, polity B (index 1) with two; every member
values a unit of anyone's abatement at 1, and a polity's abatement `a` costs each member `a² / 2`. -/
noncomputable def E2 : Economy (Fin 2) where
  n := ![1, 2]
  β := ![1, 1]
  κ := ![1, 1]
  n_pos := by intro i; fin_cases i <;> norm_num
  β_nonneg := by intro i; fin_cases i <;> norm_num
  κ_pos := by intro i; fin_cases i <;> norm_num

/-- The beings' polities in the climate economy; the colonist is outside it (its environment is its own). -/
def pol4 : B4 → Option (Fin 2) := ![some 0, some 1, some 1, none]

/-- Welfare under the three climate laws: 0 no treaty, 1 an unenforced treaty, 2 a treaty enforced by Earth's
planetary level, with its transfers. -/
noncomputable def wClimate (l : Fin 3) (_ : Fin 2) (b : B4) : ℝ :=
  match pol4 b with
  | some i => if l = 2 then E2.U E2.aE i + E2.τ i else E2.U E2.aN i
  | none => 1

/-- The climate contract, with the feasible laws `feas`. -/
noncomputable abbrev climC (feas : Set (Fin 3)) : Contract world4 :=
  mk (Fin 3) feas wClimate (fun _ _ _ => True) (fun _ _ => 1)

/-- Some polity's abatement benefits others in the model. -/
theorem E2_spill : ∃ i, E2.n i * E2.β i < E2.B :=
  ⟨0, by norm_num [E2, Economy.B, Fin.sum_univ_two]⟩

/-- The climate laws of the model meet the premise `ClimateLaws` (with no treaty as `lN`, the enforced treaty as
`lT`), whatever laws are feasible. -/
theorem climate_laws (feas : Set (Fin 3)) : ClimateLaws (climC feas) E2 pol4 0 2 where
  nash := fun s b i h => by show wClimate 0 s b = _; simp [wClimate, h]
  treaty := fun s b i h => by show wClimate 2 s b = _; simp [wClimate, h]
  outside := fun s b h => by show wClimate 2 s b = wClimate 0 s b; simp [wClimate, h]

/-- The unenforced treaty of the model meets the premise `Unenforced`: each government's abatement is the Nash level,
a best reply to anything (`nash_dominant`). -/
theorem climate_unenforced (feas : Set (Fin 3)) : Unenforced (climC feas) E2 pol4 0 1 E2.aN where
  best := fun i R x => E2.nash_dominant i R x
  welfare := fun s b i h => by show wClimate 1 s b = _; simp [wClimate, h]
  outside := fun s b h => by show wClimate 1 s b = wClimate 0 s b; simp [wClimate, h]

/-- **(b) is consistent.** In the climate model with all three laws feasible, the premises `ClimateLaws` and
`Unenforced` hold; the enforced treaty is justified, and neither no treaty nor an unenforced treaty is. -/
theorem climate_consistent :
    ClimateLaws (climC Set.univ) E2 pol4 0 2 ∧ Unenforced (climC Set.univ) E2 pol4 0 1 E2.aN ∧
      (climC Set.univ).Justified 2 ∧ ¬ (climC Set.univ).Justified 0 ∧ ¬ (climC Set.univ).Justified 1 := by
  have hb : ∃ b i, pol4 b = some i := ⟨0, 0, rfl⟩
  have hst : Nonempty (climC Set.univ).State := ⟨(0 : Fin 2)⟩
  have hp := (climate_laws Set.univ).paretoBetter E2_spill hb hst
  refine ⟨climate_laws _, climate_unenforced _, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    (climate_laws _).not_justified E2_spill hb hst (Set.mem_univ _),
    (climate_unenforced _).not_justified (climate_laws _) E2_spill hb hst (Set.mem_univ _)⟩
  refine not_superior_of_le fun s b => ?_
  fin_cases l'
  · exact hp.1 s b
  · show (climC Set.univ).welfare 1 s b ≤ _
    rw [(climate_unenforced Set.univ).same_as_nash (climate_laws Set.univ) s b]
    exact hp.1 s b
  · exact le_rfl

/-- **The treaty's transfers are needed.** Without them, moving to the efficient profile makes a member of polity A
(which bears a large share of the abatement for a small share of the benefit) worse off than under no treaty:
efficient abatement alone is not better for every being, and the cautious chooser can object. -/
theorem transfers_needed : E2.U E2.aE 0 < E2.U E2.aN 0 := by
  norm_num [E2, Economy.U, Economy.aE, Economy.aN, Economy.B, Fin.sum_univ_two]

/-- **The enforced treaty is needed** (`ClimateLaws.not_justified` needs it feasible). If only no treaty and an
unenforced treaty are feasible, both are justified: by I they give the same, and under-abatement stands. -/
theorem climate_needs_enforcement :
    (climC {0, 1}).Justified 0 ∧ (climC {0, 1}).Justified 1 := by
  have he : ∀ l : Fin 3, l ∈ ({0, 1} : Set (Fin 3)) → ∀ s b,
      (climC {0, 1}).welfare l s b = (climC {0, 1}).welfare 0 s b := by
    intro l hl s b
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact (climate_unenforced {0, 1}).same_as_nash (climate_laws {0, 1}) s b
  refine ⟨⟨Or.inl rfl, fun l' hl' => not_superior_of_le fun s b => (he l' hl' s b).le⟩,
    ⟨Or.inr rfl, fun l' hl' => not_superior_of_le fun s b => ?_⟩⟩
  rw [he l' hl' s b, he 1 (Or.inr rfl) s b]

/-! ### (c) Trade -/

/-- Welfare under a tariff (`false`: 1 for everyone) and under free trade with compensation (`true`: the three beings
on Earth share free trade's total 4, a gain of 1, equally; the colonist is outside the trade). -/
noncomputable def wTrade (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = true ∧ b ≠ 3 then 4 / 3 else 1

/-- The trade contract. -/
noncomputable abbrev tradeC : Contract world4 := mk Bool Set.univ wTrade (fun _ _ _ => True) (fun _ _ => 1)

/-- **(c) is consistent.** In the trade model, `TradeLaws` holds for the group of the three beings on Earth; free
trade with compensation is justified and the tariff is not. -/
theorem trade_consistent :
    TradeLaws tradeC {0, 1, 2} false true (fun _ => 4) ∧ tradeC.Justified true ∧ ¬ tradeC.Justified false := by
  have hT : TradeLaws tradeC {0, 1, 2} false true (fun _ => 4) := by
    refine ⟨fun s => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show ∑ b ∈ ({0, 1, 2} : Finset B4), wTrade false s b < 4
      simp [wTrade]
      norm_num
    · show wTrade true s b = wTrade false s b + (4 - ∑ c ∈ ({0, 1, 2} : Finset B4), wTrade false s c) / 3
      have hb3 : b ≠ 3 := by
        intro h; subst h; simp at hb
      simp [wTrade, hb3]
      norm_num
    · show wTrade true s b = wTrade false s b
      have hb3 : b = 3 := by fin_cases b <;> simp_all
      simp [wTrade, hb3]
  refine ⟨hT, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => ?_⟩,
    hT.not_justified ⟨0, by simp⟩ ⟨(0 : Fin 2)⟩ (Set.mem_univ _)⟩
  show wTrade l' s b ≤ wTrade true s b
  by_cases hb : b = 3
  · simp [wTrade, hb]
  · cases l' <;> norm_num [wTrade, hb]

/-- Welfare under a tariff (`false`: 1 for everyone) and free trade without compensation (`true`: the Earth's total
rises from 3 to 4, but being 0 gains 2 while beings 1 and 2 each lose a half). -/
noncomputable def wTradeU (l : Bool) (_ : Fin 2) (b : B4) : ℝ :=
  if l = true then (if b = 0 then 3 else if b = 3 then 1 else 1 / 2) else 1

/-- The contract with free trade only uncompensated. -/
noncomputable abbrev tradeUC : Contract world4 := mk Bool Set.univ wTradeU (fun _ _ _ => True) (fun _ _ => 1)

/-- **Compensation is needed.** If free trade is feasible only without compensation, the tariff and free trade are
both justified, although free trade raises the total: the cautious chooser objects to free trade (its losers fall
below the tariff's floor), the utilitarian to the tariff. -/
theorem trade_needs_compensation : tradeUC.Justified false ∧ tradeUC.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := 1) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (1 : ℝ) ≤ wTradeU false s b
        norm_num [wTradeU]
      · show wTradeU true 0 1 < 1
        norm_num [wTradeU]
  · cases l'
    · intro hs
      obtain ⟨T, hT⟩ := ((hs.1.apply id chooser_id).and (Filter.eventually_ge_atTop 1)).exists
      have h1 := hT.1
      unfold Contract.value at h1
      rw [upto4 hT.2] at h1
      change (∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wTradeU true s b)) ≤
        ∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wTradeU false s b) at h1
      norm_num [wTradeU, Fin.sum_univ_two, Fin.sum_univ_four] at h1
    · exact superior_irrefl _

/-! ### (d) Migration -/

/-- The migration contract for a welfare table `w`: laws `false` (being 0 may not move) and `true` (free movement). -/
noncomputable abbrev migC (w : Bool → Fin 2 → B4 → ℝ) : Contract world4 :=
  mk Bool Set.univ w (fun l b _ => l = true ∨ b ≠ 0) (fun _ _ => 1)

/-- The migration model's liberties: the lift of any curtailment is free movement; every being can judge its own
good. -/
def migLib (w : Bool → Fin 2 → B4 → ℝ) : Liberties (migC w) where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent _ _ := True

/-- Free movement gains the mover (0) 1 and costs nobody anything. -/
def wFree (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = true ∧ b = 0 then 2 else 1

/-- Free movement gains the mover 1 and costs each member of the receiving polity (1 and 2) 1. -/
def wCostly (l : Bool) (_ : Fin 2) (b : B4) : ℝ :=
  if l = true then (if b = 0 then 2 else if b = 3 then 1 else 0) else 1

/-- **(d) is consistent; the presumption of free movement at work.** Where moving protects no one, the restriction
breaks the derived P7, is not justified, and free movement is justified. -/
theorem migration_consistent :
    ¬ (migC wFree).ExAnteFreedom (migLib wFree).competent (migLib wFree).lift false ∧
      (migC wFree).Justified true ∧ ¬ (migC wFree).Justified false := by
  have hle : ∀ (l : Bool) s b, (migC wFree).welfare l s b ≤ (migC wFree).welfare true s b := by
    intro l s b
    show wFree l s b ≤ wFree true s b
    by_cases hb : b = 0
    · cases l <;> norm_num [wFree, hb]
    · norm_num [wFree, hb]
  refine ⟨restriction_rejected (migLib wFree) (b := 0) (x := ()) (by simp) (Set.mem_univ _)
      (fun s c _ => hle false s c) (fun s h => absurd trivial h)
      ⟨0, show wFree false 0 0 < wFree true 0 0 by norm_num [wFree]⟩,
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le (hle l')⟩,
    not_justified_of_better (Set.mem_univ true) (hle false) ⟨0, 0, by norm_num [wFree]⟩⟩

/-- **The premise "others no worse off" is needed.** Where free movement costs the receiving polity's members more
than it gains the mover (gain 1, losses 1 + 1), the restriction is justified, satisfies the derived P7, and passes
the utilitarian weighing: a restriction stands where the protection of others outweighs the mover's gain. -/
theorem migration_needs_protection :
    (migC wCostly).Justified false ∧
      (migC wCostly).ExAnteFreedom (migLib wCostly).competent (migLib wCostly).lift false ∧
      ¬ (migC wCostly).free false 0 () := by
  have hfl : ∀ s b, (1 : ℝ) ≤ (migC wCostly).welfare false s b := fun s b => by
    show (1 : ℝ) ≤ wCostly false s b
    simp [wCostly]
  have hlow : ∃ s b, (migC wCostly).welfare true s b < 1 := ⟨0, 1, by norm_num [wCostly]⟩
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, fun b x hx _ => ?_, by simp⟩
  · cases l'
    · exact superior_irrefl _
    · exact not_superior_of_floor hfl hlow
  · have hb : b = 0 := by
      by_contra h
      exact hx (Or.inr h)
    subst hb
    have hsov : ∀ s, (migC wCostly).welfare false s 0 ≤ (migC wCostly).welfare true s 0 := fun s => by
      show wCostly false s 0 ≤ wCostly true s 0
      norm_num [wCostly]
    rw [show (migLib wCostly).lift false 0 x = true from rfl,
      judged_eq_of_le (migLib wCostly).competent hsov]
    exact not_superior_of_floor hfl hlow

/-! ### (e) Collective security -/

/-- Welfare without (`false`) and with (`true`) collective security costing `cost` per being on Earth. Without it,
in state 0 polity A's (bad) government attacks polity B (beings 1 and 2 fall from 4 to 0), and in state 1 polity B's
attacks polity A (being 0 falls to 0). The colonist is outside both. -/
def wSec (cost : ℝ) (l : Bool) (s : Fin 2) (b : B4) : ℝ :=
  if b = 3 then 4 else if l = true then 4 - cost else
    if (s = 0 ∧ (b = 1 ∨ b = 2)) ∨ (s = 1 ∧ b = 0) then 0 else 4

/-- The loss from aggression: 4 for a being on Earth, nothing for the colonist. -/
def V4 (b : B4) : ℝ := if b = 3 then 0 else 4

/-- The cost of the arrangement: `cost` for a being on Earth, nothing for the colonist. -/
def c4 (cost : ℝ) (b : B4) : ℝ := if b = 3 then 0 else cost

/-- The security contract. -/
noncomputable abbrev secC (cost : ℝ) : Contract world4 :=
  mk Bool Set.univ (wSec cost) (fun _ _ _ => True) (fun _ _ => 1)

/-- **(e) is consistent.** With a cost of 1 per being on Earth (each being's expected loss is 2), `Security` holds,
collective security is justified, and its absence is not. -/
theorem security_consistent :
    Security (secC 1) false true (fun _ => 4) V4 (c4 1) ∧ (secC 1).Justified true ∧
      ¬ (secC 1).Justified false := by
  have hS : Security (secC 1) false true (fun _ => 4) V4 (c4 1) := by
    refine ⟨fun b => ?_, fun b => ?_, fun s b => ?_, fun s b => ?_, fun b => ?_⟩
    · show (0 : ℝ) ≤ c4 1 b
      fin_cases b <;> norm_num [c4]
    · show c4 1 b ≤ V4 b
      fin_cases b <;> norm_num [c4, V4]
    · show wSec 1 false s b = 4 ∨ wSec 1 false s b = 4 - V4 b
      fin_cases s <;> fin_cases b <;> norm_num [wSec, V4]
    · show wSec 1 true s b = 4 - c4 1 b
      fin_cases b <;> norm_num [wSec, c4]
    · show ∑ s : Fin 2, 1 * wSec 1 false s b ≤ ∑ s : Fin 2, 1 * (4 - c4 1 b)
      fin_cases b <;> norm_num [wSec, c4, Fin.sum_univ_two]
  refine ⟨hS, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 true (Set.mem_univ _) (hS.superior
    ⟨0, ?_⟩)⟩
  · cases l'
    · refine not_superior_of_floor (t := 3) (fun s b => ?_) ⟨0, 1, by norm_num [wSec]⟩
      show (3 : ℝ) ≤ wSec 1 true s b
      by_cases hb : b = 3 <;> norm_num [wSec, hb]
    · exact superior_irrefl _
  · show ∑ s : Fin 2, 1 * wSec 1 false s 0 < ∑ s : Fin 2, 1 * (4 - c4 1 0)
    norm_num [wSec, c4, Fin.sum_univ_two]

/-- **The premise that the cost is fair is needed.** With a cost of 3 per being on Earth, above each being's expected
loss of 2, the utilitarian chooser prefers no arrangement: the veil's preference for collective security needs its
cost to be no more than the expected loss it averts. -/
theorem security_needs_fair : ¬ (secC 3).Prefers true false := by
  intro h
  obtain ⟨T, hT⟩ := ((h.apply id chooser_id).and (Filter.eventually_ge_atTop 1)).exists
  have h1 := hT.1
  unfold Contract.value at h1
  rw [upto4 hT.2] at h1
  change (∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wSec 3 false s b)) ≤
    ∑ s : Fin 2, ∑ b : Fin 4, (1 : ℝ) * 1 * id (wSec 3 true s b) at h1
  norm_num [wSec, Fin.sum_univ_two, Fin.sum_univ_four] at h1

/-- Welfare under war (`false`: each being on Earth loses 1 to destruction) and under the settlement (`true`). -/
def wWar (l : Bool) (_ : Fin 2) (b : B4) : ℝ := if l = false ∧ b ≠ 3 then 1 else 2

/-- The war contract. -/
noncomputable abbrev warC : Contract world4 := mk Bool Set.univ wWar (fun _ _ _ => True) (fun _ _ => 1)

/-- The destruction of war. -/
def dWar (_ : Fin 2) (b : B4) : ℝ := if b = 3 then 0 else 1

/-- **War is consistent as a premise**: in the war model, `War` holds, the settlement is justified and war is not. -/
theorem war_consistent : War warC false true dWar ∧ warC.Justified true ∧ ¬ warC.Justified false := by
  have hW : War warC false true dWar := by
    refine ⟨fun s b => ?_, fun s b => ?_, ⟨0, 0, by norm_num [dWar]⟩⟩
    · show wWar false s b = wWar true s b - dWar s b
      by_cases hb : b = 3 <;> norm_num [wWar, dWar, hb]
    · show (0 : ℝ) ≤ dWar s b
      by_cases hb : b = 3 <;> norm_num [dWar, hb]
  refine ⟨hW, ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => ?_⟩, hW.not_justified (Set.mem_univ _)⟩
  show wWar l' s b ≤ wWar true s b
  by_cases hb : b = 3
  · simp [wWar, hb]
  · cases l' <;> norm_num [wWar, hb]

/-! ### (f) Colonies and cyberspace -/

/-- Where the three levels sit: the colony's in the colony, Earth's and the interplanetary level on Earth. -/
def seat4 : Fin 3 → Place := ![.colony 0, .earth, .earth]

/-- Where the two tasks arise. -/
def site4 : Fin 2 → Place := ![.colony 0, .earth]

/-- How fast each task must be answered, in seconds: the colony's task within a minute. -/
def resp4 : Fin 2 → ℝ := ![60, 1000000]

/-- Signal delay in seconds: none within a place, 1000 between places (Mars is 182 to 1338 s away). -/
def delay4 (p q : Place) : ℝ := if p = q then 0 else 1000

/-- Welfare under a law, which assigns each task to a level: the colonist fares well only if the colony's fast task
is decided in the colony; everyone else fares the same. -/
def wColony (l : Fin 2 → Fin 3) (_ : Fin 2) (b : B4) : ℝ := if b = 3 ∧ l 0 ≠ 0 then 0 else 1

/-- The colony contract: a law is an assignment of the tasks to levels. -/
noncomputable abbrev colonyC (feas : Set (Fin 2 → Fin 3)) : Contract world4 :=
  mk (Fin 2 → Fin 3) feas wColony (fun _ _ _ => True) (fun l => l)

/-- The colony model's levels: a level can do a task only if its seat hears of it in time. -/
def colonyLevels (feas : Set (Fin 2 → Fin 3)) : Levels (colonyC feas) where
  move l t j := Function.update l t j
  move_assigned l t j := by simp
  can j t := delay4 (seat4 j) (site4 t) ≤ resp4 t
  seat := seat4

/-- The colony's task is fast; Earth's climate is not. -/
theorem fast_colony (feas : Set (Fin 2 → Fin 3)) :
    Fast (C := colonyC feas) delay4 site4 resp4 0 := by
  intro p hp
  show resp4 0 < delay4 p (site4 0)
  norm_num [delay4, hp, resp4]

/-- **(f) is consistent.** In the colony model, light delay and premise U hold, the law that leaves the colony's fast
task to the colony is justified, and it seats the decision in the colony (`Justified.decides_at_site`). The levels
are territorial, and the cyber being (2) falls under exactly the levels of the individuals on Earth. -/
theorem colony_consistent :
    LightDelay (colonyC Set.univ) (colonyLevels Set.univ) delay4 site4 resp4 ∧
      UnableBeaten (colonyC Set.univ) (colonyLevels Set.univ) ∧ (colonyC Set.univ).Justified ![0, 1] ∧
      (colonyLevels Set.univ).seat ((colonyC Set.univ).assigned ![0, 1] 0) = site4 0 ∧
      Territorial (colonyC Set.univ) ![{.colony 0}, {.earth}, Set.univ] ∧
      ∀ j, (2 : B4) ∈ (colonyC Set.univ).scope j ↔ (0 : B4) ∈ (colonyC Set.univ).scope j := by
  have hD : LightDelay (colonyC Set.univ) (colonyLevels Set.univ) delay4 site4 resp4 := ⟨fun _ _ h => h⟩
  have hU : UnableBeaten (colonyC Set.univ) (colonyLevels Set.univ) := by
    refine ⟨fun l t _ hcan => ?_⟩
    have ht : t = 0 := by
      by_contra ht
      have : t = 1 := by fin_cases t <;> simp_all
      subst this
      apply hcan
      show delay4 (seat4 (l 1)) (site4 1) ≤ resp4 1
      unfold delay4
      split_ifs <;> norm_num [resp4]
    subst ht
    have hl0 : l 0 ≠ 0 := by
      intro h0
      apply hcan
      show delay4 (seat4 (l 0)) (site4 0) ≤ resp4 0
      rw [h0]
      norm_num [delay4, seat4, site4, resp4]
    refine ⟨Function.update l 0 0, Set.mem_univ _, superior_of_paretoBetter ⟨fun s b => ?_, 0, 3, ?_⟩⟩
    · show wColony l s b ≤ wColony (Function.update l 0 0) s b
      unfold wColony
      split_ifs <;> simp_all
    · show wColony l 0 3 < wColony (Function.update l 0 0) 0 3
      simp [wColony, hl0]
  have hJ : (colonyC Set.univ).Justified ![0, 1] :=
    ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
      show wColony l' s b ≤ wColony ![0, 1] s b
      unfold wColony
      split_ifs <;> simp_all⟩
  have hTerr : Territorial (colonyC Set.univ) ![{.colony 0}, {.earth}, Set.univ] := by
    refine ⟨fun j b => ?_⟩
    show b ∈ scope4 j ↔ place4 b ∈ (![{.colony 0}, {.earth}, Set.univ] : Fin 3 → Set Place) j
    fin_cases j <;> fin_cases b <;> simp [scope4, place4]
  exact ⟨hD, hU, hJ, Justified.decides_at_site _ hD hU hJ (fast_colony _), hTerr,
    fun j => hTerr.same_place (b := (2 : B4)) (b' := 0) rfl j⟩

/-- **Planet-wide spillovers go to the planet's level, and no higher** (P4 in the core's form, in the model). The law
that gives the colony its fast task and Earth's level Earth's climate is subsidiary; the law that hands Earth's
climate to the interplanetary level is not, since Earth's level is able to handle it and is smaller. -/
theorem subsidiary_model :
    (colonyC Set.univ).Subsidiary ![0, 1] ∧ ¬ (colonyC Set.univ).Subsidiary ![0, 2] := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · fin_cases t
    · refine ⟨?_, fun j hj => absurd hj.2 (by decide)⟩
      show affected4 0 ⊆ scope4 0
      simp [affected4, scope4]
    · refine ⟨?_, fun j hj => absurd hj.2 (by decide)⟩
      show affected4 1 ⊆ scope4 1
      simp [affected4, scope4]
  · refine not_above_able h (t := 1) (j := 1) ?_ ⟨by decide, rfl⟩
    show affected4 1 ⊆ scope4 1
    simp [affected4, scope4]

/-- **Premise U is needed.** If only the law that runs the colony's fast task from Earth is feasible, it is justified,
light delay holds and the task is fast, yet the decision sits on Earth: without U the veil alone does not move it to
the colony. Hence U fails there. -/
theorem colony_needs_unable :
    (colonyC {![1, 1]}).Justified ![1, 1] ∧
      (colonyLevels {![1, 1]}).seat ((colonyC {![1, 1]}).assigned ![1, 1] 0) ≠ site4 0 ∧
      ¬ UnableBeaten (colonyC {![1, 1]}) (colonyLevels {![1, 1]}) := by
  have hJ : (colonyC {![1, 1]}).Justified ![1, 1] := justified_of_feasible_eq_singleton rfl
  have hne : (colonyLevels {![1, 1]}).seat ((colonyC {![1, 1]}).assigned ![1, 1] 0) ≠ site4 0 := by
    show seat4 (![1, 1] 0) ≠ site4 0
    simp [seat4, site4]
  exact ⟨hJ, hne, fun hU => hne (Justified.decides_at_site _ ⟨fun _ _ h => h⟩ hU hJ (fast_colony _))⟩

end Models

end Lex.International

/-! ## Moved here: a rule that spares, the round trip -/

namespace Lex.International

open Finset
variable {W : World} {C : Contract W}

/-- **Premise `War` is the core's rule that spares** (`Contract.Spares`, from `Lex.WarLaw`): the destruction of war is
the harm the settlement spares. -/
theorem War.toSpares {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : War C lW lP d) : Contract.Spares C lW lP d :=
  ⟨h.destroys, h.nonneg, h.somewhere⟩

/-- The core's premise S (`Contract.Spares`) is premise `War` (war against settlement) read inside a war: the destruction is the
harm the rule spares. -/
theorem _root_.Lex.Contract.Spares.toWar {l l' : C.Law} {d : C.State → W.Being → ℝ} (h : Contract.Spares C l l' d) : International.War C l l' d :=
  ⟨h.less, h.nonneg, h.somewhere⟩

/-- **Premise (the round trip; from `Lex.Space`).** Beside `LightDelay` (one way). A level can decide a matter only if its decision can come back to the matter's site in
time: the signal from the site to the level's seat and the answer back take no longer than the matter allows. -/
structure RoundTrip (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : Prop where
  can_rt : ∀ j t, V.can j t → delay (site t) (V.seat j) + delay (V.seat j) (site t) ≤ response t

/-! ## The freedom step for a lift that harms no one; a sure loss (from `Lex.Polities`, `Lex.Defence`) -/

section CoreV7

variable {W : World} {C : Contract W}

open Contract in
/-- **The cascade's freedom step rejects a curtailment whose lift harms no one** (step 2, strict: a tie goes to
freedom; from `Lex.Polities`, generalizing `restriction_rejected`). If lifting the curtailment of `b`'s liberty `x` is feasible, leaves every other being no worse off, and
leaves `b` no worse off wherever `b` cannot judge its own good, the curtailing law fails the strict ex ante weighing:
the lift, judged with `b`'s floor, is worth at least as much to the utilitarian over every horizon. Three readings:
a ban on a further membership where votes and benefits follow residence; a restriction on leaving where taxes and
benefits are set at a level containing both places; a restriction on a colonist's return to Earth at its own cost. -/
theorem ban_fails_freedom_step (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible) (hu : Unharmed C l (L.lift l b x) b)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) :
    ¬ WeighedFreedomStrict C L.competent L.lift l := by
  intro h
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  have hle : C.value T id l ≤ valueP C T id (judged C L.competent l (L.lift l b x) b) := by
    unfold Contract.value valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (welfare_le_judged L.competent hu hself s c) (weight_pos s c).le
  linarith

/-- **Premise (a sure loss against a lottery of losses; from `Lex.Defence`'s `Draft`).** `International.Security`
without its `cost_nonneg` (`Security.toSureLoss`). Read in `Lex.Defence` as a draft against a paid force: under the
draft `lD` a being `b` lives at `w b`, or at `w b - V b` in
the states in which it is drafted (`V b ≥ 0` its cost of serving, unpaid); under the paid force `lP` it bears a sure
`c b` (the tax less any rent it earns as a volunteer), `c b ≤ V b`, and no more than its expected loss under the draft
(`fair`, the content of `oi_each`). -/
structure SureLoss (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ) : Prop where
  drafted : ∀ s b, C.welfare lD s b = w b ∨ C.welfare lD s b = w b - V b
  V_nonneg : ∀ b, 0 ≤ V b
  paid : ∀ s b, C.welfare lP s b = w b - c b
  cost_le : ∀ b, c b ≤ V b
  fair : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b)

/-- **Every being, by every chooser's lights, can expect at least as much under the paid force.** A sure loss no
greater than the expected loss of the draft lottery is preferred by every increasing concave chooser (`two_point`);
a being that gains on balance (a volunteer with `c b ≤ 0`) is better off in every state. -/
theorem SureLoss.expect_le {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (b : W.Being) : Contract.expect C φ lD b ≤ Contract.expect C φ lP b := by
  unfold Contract.expect
  rcases le_or_gt (c b) 0 with hc | hc
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
    rw [h.paid]
    rcases h.drafted s b with e | e <;> rw [e] <;> linarith [h.V_nonneg b]
  · have hV : w b - V b ≤ w b := by linarith [h.V_nonneg b]
    refine Contract.two_point (X := fun s => C.welfare lP s b) (Y := fun s => C.welfare lD s b)
      (fun s _ => (C.prob_pos s).le) hφ hV (fun s _ => h.drafted s b) (fun s _ => ?_) ?_
    · show w b - V b ≤ C.welfare lP s b ∧ C.welfare lP s b ≤ w b
      rw [h.paid]
      constructor <;> linarith [h.cost_le b]
    · calc ∑ s ∈ C.states, C.prob s * C.welfare lD s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b) := h.fair b
        _ = ∑ s ∈ C.states, C.prob s * C.welfare lP s b :=
            Finset.sum_congr rfl fun s _ => by rw [h.paid]

/-- **The veil prefers the paid force** (every chooser). -/
theorem SureLoss.prefers {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c) : C.Prefers lP lD :=
  Contract.prefers_of_expect fun _ hφ b => h.expect_le hφ b

/-- **The paid force is superior** (every chooser weakly, the utilitarian strictly) where some being's expected loss
under the draft exceeds its sure loss under the paid force. -/
theorem SureLoss.superior {lD lP : C.Law} {w V c : W.Being → ℝ} (h : SureLoss C lD lP w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lP lD := by
  refine Contract.superior_of_expect (fun _ hφ b => h.expect_le hφ b) ?_
  obtain ⟨b, hb⟩ := hstrict
  refine ⟨b, ?_⟩
  unfold Contract.expect
  calc ∑ s ∈ C.states, C.prob s * id (C.welfare lD s b) < ∑ s ∈ C.states, C.prob s * (w b - c b) := hb
    _ = ∑ s ∈ C.states, C.prob s * id (C.welfare lP s b) :=
        Finset.sum_congr rfl fun s _ => by rw [h.paid]; rfl

/-- **Collective security is a sure loss against a lottery of losses** (used by `Lex.Defence`): `SureLoss` is
`Security` without its `cost_nonneg`. -/
theorem Security.toSureLoss {lN lS : C.Law} {w V c : W.Being → ℝ} (h : Security C lN lS w V c) :
    SureLoss C lN lS w V c :=
  ⟨h.without, fun b => (h.cost_nonneg b).trans (h.cost_le b), h.deterred, h.cost_le, h.fair⟩

end CoreV7

end Lex.International
