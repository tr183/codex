/-
Lex.Treaties: the law of treaties, their enforcement, international organizations, the rank of treaties in a polity's
law, immunities, and treaties that bind the future. `expect_mono`, premise `Harms`,
`nets_of_finite` and `mean_split` are the core's (`Contract.*`), the model builder `Models.mk3` with its lemmas is
`Worlds.Tab3`, and `proportionate_unique` is the breach case of the core's one countermeasure rule
(`Lex.countermeasure_breach`); the old names remain as deprecated aliases.
Articles 002.67, 008.04, 008.05, 008.06 (the institutions; the weights are Lex.Elections'),
008.07, 008.08 (envoys and polities; officials in part, with Lex.WarLaw), 008.58.

Imports `Lex.ContractsII` (remedies, impossibility), `Lex.PublicDebt` (sovereign debt, `brake_unamendable`; it brings `Lex.WeightedSupermajority`, `Lex.Elections`,
`Lex.Checks`) and `Lex.International`. `Lex.Contracts` and `Lex.MarketFailures` come with
`Lex.ContractsII`.

Premises: the veil (`Contract.Justified`, the one normative axiom); G (bad actors, governments, envoys, enforcers and
veto holders included, each bad with the same chance, not identifiable ex ante); G3 in every model (three actors, one
bad per state: `Worlds.Tab3.badMinority_mk3`); I (self-interest, governments included); the paternalism rules above the
veil, in the one form used here: no enforced irreversible surrender (`Contract.NoSurrenderEnforced`). Polities have no
standing of their own (`International.justified_iff_of_welfare`): a treaty is judged by what it gives beings. "Every
chooser" means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer, it says
which.

**What is derived.**

§1 (008.04(a)) **Consent defects.** `Defect` (premise): a treaty obtained by coercion, fraud or the corruption of a
representative (the perpetrator, an actor, bad in the states in which the defect occurs) moves welfare from beings at or
below a level `m` to beings at or above it, makes some being lose where the perpetrator is bad, and gains nothing in
total (`nets_of_finite` checks this on a finite group). `Defect.superior`, `Defect.not_justified` (every chooser weakly,
the cautious `min (·, m)` strictly; core `superior_iff_of_regressive`): such a treaty is void. The pair case is
`Contracts.ConsentDefect.not_justified`. Needed: `Models.defect_needs_regressive` (a defect that moves welfare toward the
worse off is not voided by the veil; it is justified).

§2 (008.04(b)) **Efficient breach** (Posner and Sykes 2011). `breach_iff` (clean, I1; `Contracts.efficient_breach`):
under damages equal to the others' loss a government breaches exactly when compliance costs more than that loss;
`damages_unique` (`Contracts.expectation_unique`): those damages are the only measure that gives the efficient decision
for every cost. `Breach` (premise): under strict compliance the complying polity's beings bear the cost `c`; under breach
with expectation damages they bear the lesser of `c` and the damages `v`, and every other being is made whole.
`Breach.paretoBetter`, `Breach.superior`, `Breach.not_justified` (every chooser): strict compliance is rejected wherever
compliance can cost more than the others' loss. Needed: `Models.breach_needs_compensation` (uncompensated breach: strict
compliance stays justified).

§3 (008.04(c)) **Escape clauses** (Rosendorff and Milner 2001). Clean, I1: `rigid_kept_iff`, `rigid_depth` (a rigid
treaty of depth `d` survives a domestic shock `θ` only if `θ d ≤ K`, the value of the treaty's continuation, so its depth
is at most `K / θ` for the worst shock); `escape_kept` (with an escape clause priced at `p ≤ K` no shock brings outright
defection, at any depth); `escape_deeper` (beyond the rigid limit a rigid treaty breaks in the high state, the treaty
with the clause does not). `Escape` (premise), `Escape.paretoBetter`, `Escape.not_justified` (every chooser): a treaty
without the clause, which collapses in the high states, is rejected against the same treaty with a compensated clause.

§4 (008.04(d), 008.58) **Withdrawal, and treaties that bind the future.** `perpetual_breaks_rule`: a treaty with no
withdrawal that binds a being through its own representative's agreement, irreversibly, breaks the rule against an
enforced irreversible surrender (above the veil; a rule already adopted, not a new one). For later generations, who never agreed,
the veil decides: `perpetual_not_justified` (every chooser; `Breach` with the later generations as the bound polity):
withdrawal with notice (the notice compensating the other parties) beats a perpetual commitment wherever the commitment
can cost them more than its worth to the others; a stabilization clause or a perpetual concession is such a commitment.
`protective_binds` (every chooser; `WeightedSupermajority.WVote.unamendable`, as `PublicDebt.brake_unamendable`): where
withdrawing harms the voiceless later generations, at their standing, more than it can give the voters, no justified
procedure lets the living withdraw. Together: a commitment binds later generations only where it protects them, or where
they can withdraw.

§5 (008.04(e)) **Change of circumstances.** `change_of_circumstances` (every chooser weakly, cautious strictly, given
transfers; `ContractsII.superiorRiskBearer`): where a treaty is silent, the loss from an unforeseen change falls on the
party that prevents or pools it (`ContractsII.bearerCost_le`); a default that leaves it on a party that bears it as risk
is rejected. An agreed clause overrides.

§6 (008.04(f), 008.06) **Interpretation by an independent tribunal; vetoes.** `tribunal_superior` (every chooser,
progressive cost; `Checks.Remedy.superior`): review of a party's reading by an independently held tribunal is superior
when worth its cost; `self_judging_not_superior` (`Checks.Remedy.same_holder_not_superior`): a party that judges its own
compliance, or a veto holder that decides about itself, checks nothing. `self_veto` (every chooser; premise `Harms`): a
permanent veto over decisions about its holder is rejected against recusal, since under G the holder is bad in some state
and then blocks the decision that would protect others. `purposive_reading` (clean; `Contracts.informed_agree`): a
gap is read by the parties' joint purpose. `dependent_secretariat` (every chooser; `PublicDebt.dependent_audit_not_justified`):
a secretariat removable at will by those it supervises is not justified; it is an office checked like any other.

§7 (008.05(a)) **Reciprocity: the Folk theorem and its limit.** Clean: `grim_iff` (cooperation under the grim trigger
is an equilibrium exactly when `T - R ≤ δ (T - P)`), `self_enforcing_iff`, `patience_mono` (more patience never breaks
a self-enforcing treaty), `depth_limit` (with a temptation growing with the square of the depth, a treaty is
self-enforcing exactly up to the depth `δ β / ((1 - δ) κ)`): deep treaties need an enforcer. In the veil:
`International.Unenforced.not_justified`; over a finite horizon reciprocity unravels (`PublicDebt.no_lending_finite`).

§8 (008.05(b), (d)) **Proportionate countermeasures.** Clean: `proportionate_breach_iff` (an expected countermeasure
equal to the harm of the breach deters exactly the breaches that gain less than they harm: it works as expectation
damages); `excess_deters_efficient`, `deficient_misses`, `proportionate_unique` (it is the only level that does).
`countermeasure_excess` (every chooser; `Harms`): a countermeasure beyond what deters falls on the target polity's beings
in the states in which its government is bad and breaches anyway, and is rejected. `targeted_countermeasure` (every
chooser; `PublicDebt.targeted_sanction_superior`): countermeasures on the responsible beings, not on the polity.

§9 (008.05(c)) **The captured enforcer** (I-2(5)'s open item). `Captured` (premise; the core's `Contract.Captured`): the treaty's enforcer `e`, an actor,
is bad (captured) with its chance under G. `Captured.mean`; `Captured.paretoBetter` (every chooser): a treaty that beats
no treaty even when its enforcer is captured is justified; `Captured.rejected` (every chooser weakly, the utilitarian
strictly; Jensen, core `expect_le_of_floor`): a treaty whose expected outcome with capture is below no treaty for every
being is rejected (the capture test is necessary); `Captured.util_not_beaten` (utilitarian): where it is above for every
being, no treaty does not beat it (the test suffices for the utilitarian). `Models.captured_model`: between the two the
choosers split. `capture_lower`, `indep_lower`: a body of two independently chosen verifiers, each able to report a
breach, is captured only when both are bad (`p²` < `p`), which makes the test easier to pass; in the veil
`second_verifier_superior` (`Checks.Remedy.superior`), and a verifier under the same control adds nothing
(`self_judging_not_superior`); `Models.verifiers_turn_test`: at G3's chance `1/3` a second verifier turns a failing
test into a passing one. For the climate treaty of `Lex.International` (Chapter 7, I2(5), open until now): premise
`ClimateCaptured` (extends `International.ClimateLaws`: `ClimateCaptured.of_climateLaws`);
`ClimateCaptured.paretoBetter` (every chooser), `ClimateCaptured.rejected` (every chooser weakly, the utilitarian
strictly), `ClimateCaptured.util_not_beaten` (utilitarian).

§10 (002.67, 008.07) **Rank in a polity's law.** `not_able_of_reach`, `treaty_ranks_above` (P4, core form),
`treaty_ranks_above_v2` (P4, derived form): a task that affects a being outside a polity is never the polity's under a
subsidiary law; `override_not_subsidiary`: an ordinary law of the polity that takes it back is not subsidiary. So a
treaty implementing a task assigned to the level reaching all affected ranks above the polity's ordinary laws; a treaty
on a task the polity can handle alone does not (`International.not_above_able`); every treaty stays bound by the
contract (`Contract.cascade_justified`) and reviewable.

§11 (008.08) **Immunities.** Clean: `envoy_sent_iff`, `hostage_blocks` (without immunity a host that may be bad (G) can
make sending an envoy not worth it, and negotiation is lost), `immunity_sends`. `functional_immunity` (every chooser;
`Harms`): immunity for an envoy's private wrongs protects no negotiation and leaves its victims unredressed where the
envoy is bad, so immunity is functional. `restrictive_immunity` (every chooser; `Contracts.not_justified_no_enforcement`):
immunity of a polity for its commercial acts is non-enforcement of its promises, and rejected. `immunity_undeters`
(clean; `International.attackGain`): an official immune from sanction is not deterred at all.

**Premises introduced**, each consistent in a model where every axiom of `Lex.Axioms` and G3 hold (three individuals,
one bad actor per state, `Worlds.Tab3.mk3`): `Defect` (`Models.defect_model`; `regressive` needed:
`Models.defect_needs_regressive`), `Breach` (`Models.breach_model`; the others' compensation needed:
`Models.breach_needs_compensation`), `Escape` (`Models.escape_model`), `Harms` (`Models.harms_model`), `Captured`
(`Models.captured_model`, `Models.capture_test_model`; the split of the choosers shown in `Models.captured_model`),
`ClimateCaptured` (consistent wherever `International.ClimateLaws` is: `ClimateCaptured.of_climateLaws`,
`International.Models.climate_laws`, a world with two bad actors per state, outside G3; its general form `Captured` has
the G3 models above).
Those of the imported modules keep their own models (`WeightedSupermajority.Models.unamendable_model`,
`ContractsII.Models.risk_model`, `Contracts.Small.trust_world`, `Checks`' remedy models).

**Not derivable, and the rank proposed (all below the veil).**
1. Between a treaty whose expected outcome with a captured enforcer beats no treaty and one that beats it in every state,
   the choosers split (`Models.captured_model`). DEFAULT: the capture test (expected outcome), the capture test, with a
   body of independently chosen verifiers.
2. Escape clauses against a shallower rigid treaty: the trade-off between depth and flexibility is not one every chooser
   ranks. DEFAULT: compensated escape clauses wherever domestic shocks are foreseeable.
3. The length of notice for withdrawal: DEFAULT the time the other parties need to adjust (the compensation of §4).
4. The weights of an organization's members are Lex.Elections' (Penrose, by standing); not re-derived here.
5. Waiver of an envoy's immunity by the sending polity: DEFAULT (the immunity protects its negotiation, so it is its to
   waive).
6. A defect that moves welfare toward the worse off is not voided by the veil alone (`Models.defect_needs_regressive`).
   DEFAULT: every treaty obtained by coercion, fraud or a corrupted representative is void (VCLT 49–52); a transfer the
   veil wants is made openly, by the redistribution of Article I1, not through a defect.

**Rules above the veil.** None added. The only rule used is the rule against enforced irreversible surrender
(`NoSurrenderEnforced`, §4). "Pacta sunt servanda" as an absolute is rejected, as derived (§2).
-/
import Lex.ContractsII
import Lex.PublicDebt
import Lex.International

open Finset Filter

namespace Lex.Treaties

open Contract (expect_mono Harms nets_of_finite mean_split)

variable {W : World} {C : Contract W}

/-! ## 0. Tools (`expect_mono`, premise `Harms`: moved to the core) -/

/-! ## 1. (008.04(a)) Consent defects -/

section Consent

/-- **Premise D: a treaty obtained by a consent defect.** Enforcing the treaty (`lE`) rather than holding it void
(`lV`) moves welfare only from beings at or below the level `m` to beings at or above it (coercion and fraud take from
the weaker party; a bribed representative gives away what its polity's beings would have kept); wherever the
perpetrator `perp` (the coercing or deceiving government's holder, or the corrupted representative) is bad, the victim
loses; and the treaty gains nothing in total. -/
structure Defect (C : Contract W) (perp victim : W.Being) (lE lV : C.Law) (m : ℝ) : Prop where
  regressive : Contract.Regressive C lE lV m
  loses : ∀ s, C.bad s perp → C.welfare lE s victim < C.welfare lV s victim
  nets : ∀ᶠ T in atTop, Contract.netGain C lE lV T ≤ 0

/-- **(a) A treaty obtained by coercion, fraud or a corrupted representative is void (every chooser weakly, the
cautious `min (·, m)` strictly).** The perpetrator, an actor, is bad in some state (G2), where the victim loses; the
move is regressive and gains nothing, so voidness is superior (core `superior_iff_of_regressive`). -/
theorem Defect.superior {perp victim : W.Being} {lE lV : C.Law} {m : ℝ} (h : Defect C perp victim lE lV m)
    (hp : W.actor perp) : C.Superior lV lE := by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hp
  exact (Contract.superior_iff_of_regressive h.regressive ⟨s, victim, h.loses s hs⟩).2 h.nets

/-- **(a) Enforcing a defective treaty is not justified** wherever holding it void is feasible (VCLT 49–52). -/
theorem Defect.not_justified {perp victim : W.Being} {lE lV : C.Law} {m : ℝ} (h : Defect C perp victim lE lV m)
    (hp : W.actor perp) (hlV : lV ∈ C.feasible) : ¬ C.Justified lE :=
  fun hj => hj.2 lV hlV (h.superior hp)

end Consent

/-! ## 2. (008.04(b)) Breach and its remedy: efficient breach (Posner and Sykes 2011) -/

section Breach

/-- **Under damages equal to the others' loss a government breaches exactly when compliance costs more** (clean, I1;
`Contracts.efficient_breach` read for polities: `c` the cost of compliance, `v` the other parties' loss from breach). -/
theorem breach_iff {p c v : ℝ} :
    Contracts.sellerPay p c v 0 true < Contracts.sellerPay p c v 0 false ↔ v < c :=
  Contracts.efficient_breach

/-- **Damages equal to the others' loss are the only measure that gives the efficient decision for every cost of
compliance** (clean; `Contracts.expectation_unique`): the treaty analog of expectation damages. -/
theorem damages_unique {v D : ℝ} : (∀ c, Contracts.joint v c D = Contracts.joint v c v) ↔ D = v :=
  Contracts.expectation_unique

/-- **Premise B: breach with expectation damages.** Under strict compliance (`lS`) each being of the complying polity
`P` bears its share `c s` of the cost of compliance; under breach with expectation damages (`lB`) it bears the lesser of
that cost and its share `v s` of the damages (its government breaches exactly when compliance costs more, `breach_iff`);
every other being is made whole by the damages. -/
structure Breach (C : Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ) : Prop where
  polity : ∀ s b, b ∈ P → C.welfare lB s b = C.welfare lS s b + max (c s - v s) 0
  others : ∀ s b, b ∉ P → C.welfare lS s b ≤ C.welfare lB s b

variable {P : Finset W.Being} {lS lB : C.Law} {c v : C.State → ℝ}

/-- **(b) Breach with expectation damages is better for some and worse for none than strict compliance**, wherever
compliance can cost the complying polity more than the others lose from breach. -/
theorem Breach.paretoBetter (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s) :
    C.ParetoBetter lB lS := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ P
    · rw [h.polity s b hb]
      linarith [le_max_right (c s - v s) 0]
    · exact h.others s b hb
  · obtain ⟨s, hs⟩ := hc
    obtain ⟨b, hb⟩ := hP
    refine ⟨s, b, ?_⟩
    rw [h.polity s b hb]
    linarith [le_max_left (c s - v s) 0]

/-- **(b) Efficient breach is superior to strict compliance (every chooser weakly, the utilitarian strictly).** -/
theorem Breach.superior (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s) :
    C.Superior lB lS :=
  Contract.superior_of_paretoBetter (h.paretoBetter hP hc)

/-- **(b) Strict compliance ("pacta sunt servanda" as an absolute) is not justified** wherever breach with
expectation damages is feasible and compliance can cost more than the others' loss. -/
theorem Breach.not_justified (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s)
    (hlB : lB ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lB hlB (h.superior hP hc)

end Breach

/-! ## 3. (008.04(c)) Escape clauses (Rosendorff and Milner 2001) -/

section Escape

/-- **A rigid treaty is kept only while the domestic pressure is bearable** (clean, I1). A government facing the
pressure `θ` per unit of the treaty's depth `d` keeps the treaty (payoff `-(θ d) + K`, `K` the value of the treaty's
continuation to it) rather than defect (payoff `0`: the treaty collapses) exactly when `θ d ≤ K`. -/
theorem rigid_kept_iff {θ d K : ℝ} : 0 ≤ -(θ * d) + K ↔ θ * d ≤ K := by
  constructor <;> intro h <;> linarith

/-- **The depth of a rigid treaty is bounded by the worst shock** (clean): kept under the pressure `θ > 0` exactly up
to the depth `K / θ`. -/
theorem rigid_depth {θ d K : ℝ} (hθ : 0 < θ) : θ * d ≤ K ↔ d ≤ K / θ := by
  rw [le_div_iff₀ hθ, mul_comm]

/-- **With an escape clause no shock brings outright defection** (clean, I1). If the government may suspend its
commitment at the price `p ≤ K` (compensation to the others, the treaty continuing), complying or suspending is worth at
least as much to it as defecting, at any depth and any pressure. -/
theorem escape_kept {θ d K p : ℝ} (hp : p ≤ K) : 0 ≤ max (-(θ * d) + K) (-p + K) :=
  le_max_of_le_right (by linarith)

/-- **Escape clauses allow deeper commitments** (clean; Rosendorff and Milner). At a depth beyond the rigid limit
`K / θ` for the high pressure `θ`, a rigid treaty breaks (defecting pays more than complying), while with a clause
priced at `p ≤ K` suspending pays at least as much as defecting: the treaty survives. -/
theorem escape_deeper {θ d K p : ℝ} (hθ : 0 < θ) (hd : K / θ < d) (hp : p ≤ K) :
    -(θ * d) + K < 0 ∧ 0 ≤ -p + K := by
  refine ⟨?_, by linarith⟩
  have h1 := (div_lt_iff₀ hθ).1 hd
  have h2 : θ * d = d * θ := mul_comm θ d
  linarith

/-- **Premise E: the same treaty with and without an escape clause.** In the high-pressure states (`high`) the rigid
treaty (`lR`) collapses, every being getting its welfare without the treaty, `n b` (`escape_deeper`); with a compensated
escape clause (`lE`) the treaty survives the suspension, every being getting at least `n b` (the suspending polity pays
less than the commitment would have cost it, the others are compensated); in the other states the two laws give every
being as much. -/
structure Escape (C : Contract W) (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ) : Prop where
  collapse : ∀ s, high s → ∀ b, C.welfare lR s b = n b
  survives : ∀ s, high s → ∀ b, n b ≤ C.welfare lE s b
  normal : ∀ s, ¬ high s → ∀ b, C.welfare lR s b ≤ C.welfare lE s b

/-- **(c) The escape clause is better for some and worse for none than the rigid treaty** that collapses under it,
wherever some being gains from the treaty's survival in some high state. -/
theorem Escape.paretoBetter {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ} (h : Escape C lR lE high n)
    (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) : C.ParetoBetter lE lR := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hs : high s
    · rw [h.collapse s hs b]; exact h.survives s hs b
    · exact h.normal s hs b
  · obtain ⟨s, hs, b, hb⟩ := hg
    exact ⟨s, b, by rw [h.collapse s hs b]; exact hb⟩

/-- **(c) The rigid treaty is not justified** wherever the treaty with a compensated escape clause is feasible (every
chooser). -/
theorem Escape.not_justified {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ} (h : Escape C lR lE high n)
    (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) (hlE : lE ∈ C.feasible) : ¬ C.Justified lR :=
  fun hj => hj.2 lE hlE (Contract.superior_of_paretoBetter (h.paretoBetter hg))

end Escape

/-! ## 4. (008.04(d), 008.58) Withdrawal, and treaties that bind the future -/

section Withdrawal

/-- **(d) A treaty without withdrawal breaks the rule against enforced irreversible surrender for those it binds by their own
agreement.** If under `lP` the
being `b` lacks the liberty `x` (to have its polity leave the treaty) because its representative agreed to give it up,
and the surrender cannot be undone, `lP` enforces an irreversible surrender: the rule above the veil
(`Contract.NoSurrenderEnforced`) excludes it. -/
theorem perpetual_breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {lP : C.Law}
    {b : W.Being} {x : W.Liberty} (hcur : ¬ C.free lP b x) (hby : bySurrender lP b x)
    (hirr : irreversible lP b x) : ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lP :=
  fun h => h b x hcur hby hirr

/-- **(008.58) A perpetual commitment that only binds later generations is not justified (every chooser).** Read
premise B with the later generations as the bound polity `F` (`c`: what the commitment costs them; `v`: what it is worth
to the other parties, paid to them as notice or compensation on withdrawal): wherever the commitment can cost them more
than its worth to the others, withdrawal with notice beats it. A stabilization clause and a perpetual concession are such
commitments. -/
theorem perpetual_not_justified {F : Finset W.Being} {lP lW : C.Law} {c v : C.State → ℝ} (h : Breach C F lP lW c v)
    (hF : F.Nonempty) (hc : ∃ s, v s < c s) (hlW : lW ∈ C.feasible) : C.Superior lW lP ∧ ¬ C.Justified lP :=
  ⟨h.superior hF hc, h.not_justified hF hc hlW⟩

/-- **(008.58) A commitment that protects later generations binds the living (every chooser).** Read premise WV of
`Lex.WeightedSupermajority` with withdrawal as the measure and the later generations as the beings without a vote
(`others`): if withdrawing harms them, at their standing, more than it can give the voters (`b W < m F₁`), every
justified procedure never lets the living withdraw (`WVote.unamendable`; as `PublicDebt.brake_unamendable`). -/
theorem protective_binds (Q : WeightedSupermajority.WVote C) (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b)
    (hbF : Q.b ≤ Q.F₁) (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s :=
  Q.unamendable hF₂ ha hb hbF hharm hnever hfeas hJ s

end Withdrawal

/-! ## 5. (008.04(e)) Change of circumstances: the superior risk bearer -/

/-- **(e) Change of circumstances (every chooser weakly, the cautious chooser strictly, given transfers).** Where a
treaty is silent about an unforeseen change: under `lY` its loss falls on the party `y`, whose welfare then varies with
the state; under `lX` on the party that prevents it or pools it, so that the parties' total is a sure `τ`, at least the
mean under `lY`. With transfers among the parties (`Contract.Transfers`), `lY` is not justified
(`ContractsII.superiorRiskBearer`). A clause the parties agreed on overrides the default. -/
theorem change_of_circumstances {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being}
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, Contract.total C G lX s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lY s ≤ Contract.mass C * τ) (hy : y ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  ContractsII.superiorRiskBearer hT hf hout hsure hmean hy hrisk

/-! ## 6. (008.04(f), 008.06) Interpretation by an independent tribunal; vetoes -/

section Tribunal

variable {holder : C.Office → W.Being} {l l' : C.Law}

/-- **(f) Review by an independent tribunal is superior when worth its cost (every chooser, progressive cost).** Read
`Checks.Remedy` with the acting office the party applying the treaty and the checking office a tribunal with a
different holder: the tribunal stops a bad party's self-serving reading unless the tribunal too is bad. Where its
expected cost is below the harm it prevents, the law with the tribunal is superior (`Checks.Remedy.superior`). -/
theorem tribunal_superior (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

/-- **(f), 008.06 A party that judges itself checks nothing.** A "check" whose holder is the holder of the office it
checks (a self-judging clause, a party's own interpretation, a veto held by the party a decision is about) prevents
nothing and is never superior (`Checks.Remedy.same_holder_not_superior`). -/
theorem self_judging_not_superior (R : Checks.Remedy C holder l l') (h : holder R.checking = holder R.acting) :
    ¬ C.Superior l' l :=
  R.same_holder_not_superior h

/-- **(f) Interpretation by purpose** (clean; `Contracts.informed_agree`). Where a treaty is silent, a reading that
gains one party `g` and costs the other `h` is one the parties, informed, would have agreed on at some price exactly
when `h ≤ g`: the tribunal fills the gap by the parties' joint purpose, the reading of greater joint gain. -/
theorem purposive_reading {g h : ℝ} : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  Contracts.informed_agree

/-- **(008.05(c)) A second, independently chosen verifier is superior when worth its cost** (every chooser,
progressive cost): `Checks.Remedy` read with the acting office the first verifier of compliance (which excuses a breach
when bad) and the checking office a second verifier with a different holder (`Checks.Remedy.superior`). -/
theorem second_verifier_superior (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) :
    C.Superior l' l :=
  R.superior hp hw

end Tribunal

/-- **008.06 A permanent veto over decisions about its holder is rejected (every chooser weakly, the utilitarian
strictly).** Read premise H with `k` the veto holder, `l` the law that lets it veto decisions about itself, `l'` the law
under which it must abstain (decision by a supermajority by standing), `t` a being the blocked decision would protect:
in every state in which the holder is bad, it blocks the decision and `t` suffers. -/
theorem self_veto {k t : W.Being} {lV lR : C.Law} (h : Harms C k t lV lR) (hk : W.actor k) (hlR : lR ∈ C.feasible) :
    C.Superior lR lV ∧ ¬ C.Justified lV :=
  ⟨h.superior hk, h.not_justified hk hlR⟩

/-- **008.06 A secretariat that the members it supervises can remove at will is not justified (every chooser).** Read
`PublicDebt.dependent_audit_not_justified`: an office removable by those it checks is removed when it would report
(`PublicDebt.selfish_removes`, I1), so it deters nothing and costs the beings of `G` its upkeep `κ > 0`. Secretariats
are offices checked like any other: removal for cause only, and review. -/
theorem dependent_secretariat [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {κ : ℝ}
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) (hκ : 0 < κ) (hG : G.Nonempty)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD :=
  PublicDebt.dependent_audit_not_justified hD hout hκ hG hlN

/-! ## 7. (008.05(a)) Reciprocity: the Folk theorem and the limit of self-enforcing treaties -/

section Folk

/-- **Cooperation under the grim trigger** (clean). With per-period payoffs `R` (both comply), `Tm` (breach against
compliance) and `P` (mutual breach), and the discount factor `δ < 1`, complying forever (`R / (1 - δ)`) is worth at least
breaching once and being punished forever after (`Tm + δ P / (1 - δ)`) exactly when `Tm - R ≤ δ (Tm - P)`. -/
theorem grim_iff {R Tm P δ : ℝ} (hδ1 : δ < 1) :
    Tm + δ * P / (1 - δ) ≤ R / (1 - δ) ↔ Tm - R ≤ δ * (Tm - P) := by
  have h : 0 < 1 - δ := by linarith
  rw [le_div_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  constructor <;> intro x <;> linarith

/-- **A treaty is self-enforcing exactly when the temptation is at most the discounted future gain** (clean): a
one-period temptation `τ` against the loss of the cooperation surplus `Δ` in every later period. -/
theorem self_enforcing_iff {τ Δ δ : ℝ} (hδ1 : δ < 1) : τ ≤ δ / (1 - δ) * Δ ↔ (1 - δ) * τ ≤ δ * Δ := by
  have h : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h, mul_comm τ]

/-- **More patience never breaks a self-enforcing treaty** (clean). -/
theorem patience_mono {τ Δ δ δ' : ℝ} (hΔ : 0 ≤ Δ) (hδ : δ ≤ δ') (h1 : δ' < 1) (h : τ ≤ δ / (1 - δ) * Δ) :
    τ ≤ δ' / (1 - δ') * Δ := by
  have a : 0 < 1 - δ := by linarith
  have b : 0 < 1 - δ' := by linarith
  have key : δ / (1 - δ) ≤ δ' / (1 - δ') := by
    rw [div_le_div_iff₀ a b]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right key hΔ)

/-- **The limit of self-enforcing treaties** (clean). If a treaty of depth `d > 0` tempts each period by `κ d²` (the
cost of compliance grows with the square of the depth) and yields a surplus `β d` per period, it is self-enforcing
exactly up to the depth `δ β / ((1 - δ) κ)`: deeper treaties need an enforcer (`International.Unenforced.not_justified`:
an unenforced treaty gives the Nash outcome). -/
theorem depth_limit {κ β δ d : ℝ} (hκ : 0 < κ) (hδ1 : δ < 1) (hd : 0 < d) :
    (1 - δ) * (κ * d ^ 2) ≤ δ * (β * d) ↔ d ≤ δ * β / ((1 - δ) * κ) := by
  have h : 0 < (1 - δ) * κ := mul_pos (by linarith) hκ
  rw [le_div_iff₀ h]
  constructor
  · intro h'
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hd
    nlinarith
  · intro h'
    have := mul_le_mul_of_nonneg_right h' hd.le
    nlinarith

end Folk

/-! ## 8. (008.05(b), (d)) Proportionate countermeasures -/

section Countermeasures

/-- **A countermeasure equal in expectation to the harm deters exactly the breaches that harm more than they gain**
(clean, I1). A breach gaining `g` to the breaching government and harming the others by `h`, met with chance `π > 0` by
the countermeasure `h / π`, pays (`0 < g - π (h / π)`) exactly when `h < g`: the countermeasure works as expectation
damages (`breach_iff`). -/
theorem proportionate_breach_iff {π g h : ℝ} (hπ : 0 < π) : 0 < g - π * (h / π) ↔ h < g := by
  have e : π * (h / π) = h := by field_simp
  rw [e]
  constructor <;> intro x <;> linarith

/-- **A countermeasure beyond proportion deters some efficient breach** (clean): with `h / π < k`, some breach
gaining more than it harms (`h < g`) no longer pays. -/
theorem excess_deters_efficient {π h k : ℝ} (hπ : 0 < π) (hk : h / π < k) : ∃ g, h < g ∧ g - π * k < 0 := by
  have h1 := (div_lt_iff₀ hπ).1 hk
  refine ⟨(h + k * π) / 2, by linarith, ?_⟩
  have h2 : π * k = k * π := mul_comm π k
  linarith

/-- **A countermeasure short of proportion misses some inefficient breach** (clean): with `k < h / π`, some breach
gaining less than it harms (`g < h`) still pays. -/
theorem deficient_misses {π h k : ℝ} (hπ : 0 < π) (hk : k < h / π) : ∃ g, g < h ∧ 0 < g - π * k := by
  have h1 := (lt_div_iff₀ hπ).1 hk
  refine ⟨(k * π + h) / 2, by linarith, ?_⟩
  have h2 : π * k = k * π := mul_comm π k
  linarith

/-- **The proportionate countermeasure is the only one that deters exactly the inefficient breaches** (clean; the
analog of `Contracts.expectation_unique`): a breach pays exactly when it gains more than it harms, for every gain, if and
only if the countermeasure is `h / π`: the breach case of the one countermeasure rule
(`Lex.countermeasure_breach`). -/
theorem proportionate_unique {π h k : ℝ} (hπ : 0 < π) : (∀ g, 0 < g - π * k ↔ h < g) ↔ k = h / π :=
  Lex.countermeasure_breach hπ

/-- **(b) A countermeasure beyond what deters is rejected (every chooser weakly, the utilitarian strictly).** Read
premise H with `k` the target polity's government (a bad one breaches anyway, for malice, so the excess deters nothing),
`t` a being of the target polity, `lX` the law with the excessive countermeasure, `lK` the law with the least deterring
one: the excess falls on `t` in every state in which `k` is bad. -/
theorem countermeasure_excess {k t : W.Being} {lX lK : C.Law} (h : Harms C k t lX lK) (hk : W.actor k)
    (hlK : lK ∈ C.feasible) : C.Superior lK lX ∧ ¬ C.Justified lX :=
  ⟨h.superior hk, h.not_justified hk hlK⟩

/-- **(d) Countermeasures fall on the responsible beings, not on the polity (every chooser weakly, the utilitarian
strictly)** (`PublicDebt.targeted_sanction_superior` read for countermeasures): with the same deterrence, a measure on
the whole polity `H` costs each being outside the responsible group `R` the amount `σ > 0` for nothing. -/
theorem targeted_countermeasure [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP :=
  PublicDebt.targeted_sanction_superior hP hsame hσ hne hlT

end Countermeasures

/-! ## 9. (008.05(c)) The captured enforcer -/

section Captured

variable {e : W.Being} {lN lT : C.Law} {nv gv cv : W.Being → ℝ}

/-- **A lower chance of capture makes the test easier to pass** (clean). If the captured outcome `cv` is no better
than the honest one `gv`, the expected outcome `(1 - p) gv + p cv` rises as the chance of capture falls from `p` to
`q ≤ p`. -/
theorem capture_lower {p q gv cv : ℝ} (hq : q ≤ p) (hcg : cv ≤ gv) :
    (1 - p) * gv + p * cv ≤ (1 - q) * gv + q * cv := by
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hcg)]

/-- **Two independently chosen verifiers are captured less often than one** (clean; M-33). If a breach goes unpunished
only when every verifier is bad, and each is bad with chance `p ∈ (0, 1)` independently, the chance of capture falls
from `p` to `p²`. -/
theorem indep_lower {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : p * p < p := by
  nlinarith

end Captured

/-! ### The climate treaty of `Lex.International` with an enforcer that may be captured (Chapter 7, I2(5)) -/

section Climate

variable {ι : Type*} [Fintype ι] {E : International.Economy ι} {pol : W.Being → Option ι}

/-- **Premise KC: the climate treaty with an enforcer that may be captured.** As `International.ClimateLaws`, except
that the treaty's outcome turns on its enforcer `e`, an actor: where `e` is good a member of polity `i` gets the
efficient outcome with the treaty's transfers, `U aE i + τ i`; where `e` is bad (captured) it gets `cv i`. Without the
treaty (`lN`) it gets the Nash outcome `U aN i`. Beings outside every polity of the economy are not affected. -/
structure ClimateCaptured (C : Contract W) (E : International.Economy ι) (pol : W.Being → Option ι) (e : W.Being)
    (lN lT : C.Law) (cv : ι → ℝ) : Prop where
  nash : ∀ s b i, pol b = some i → C.welfare lN s b = E.U E.aN i
  honest : ∀ s b i, pol b = some i → ¬ C.bad s e → C.welfare lT s b = E.U E.aE i + E.τ i
  captured : ∀ s b i, pol b = some i → C.bad s e → C.welfare lT s b = cv i
  outside : ∀ s b, pol b = none → C.welfare lT s b = C.welfare lN s b

variable {e : W.Being} {lN lT : C.Law} {cv : ι → ℝ}

/-- **Premise KC extends `International.ClimateLaws`.** Every instance of the climate laws (consistent:
`International.Models.climate_laws`) is an instance of KC, for any enforcer, with the captured outcome equal to the
honest one: KC is consistent wherever the climate laws are, and adds only what capture changes. -/
theorem ClimateCaptured.of_climateLaws (h : International.ClimateLaws C E pol lN lT) (e : W.Being) :
    ClimateCaptured C E pol e lN lT fun i => E.U E.aE i + E.τ i :=
  ⟨h.nash, fun s b i hp _ => h.treaty s b i hp, fun s b i hp _ => h.treaty s b i hp, h.outside⟩

/-- **I2(5): a climate treaty that beats under-abatement even when its enforcer is captured is better for some and
worse for none (every chooser).** If no polity's members are worse off under a captured treaty than under the Nash
outcome, then, since abatement benefits others (`τ_gain`) and the enforcer is good in some state (G2), the treaty is
better for some being and worse for none. -/
theorem ClimateCaptured.paretoBetter [Nonempty ι] (h : ClimateCaptured C E pol e lN lT cv) (he : W.actor e)
    (hspill : ∃ i, E.n i * E.β i < E.B) (hcv : ∀ i, E.U E.aN i ≤ cv i) (hb : ∃ b i, pol b = some i) :
    C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · cases hp : pol b with
    | none => rw [h.outside s b hp]
    | some i =>
      rw [h.nash s b i hp]
      by_cases hs : C.bad s e
      · rw [h.captured s b i hp hs]; exact hcv i
      · rw [h.honest s b i hp hs]; exact (E.τ_gain hspill i).le
  · obtain ⟨s, hs⟩ := Contract.exists_good (C := C) he
    obtain ⟨b, i, hp⟩ := hb
    exact ⟨s, b, by rw [h.nash s b i hp, h.honest s b i hp hs]; exact E.τ_gain hspill i⟩

/-- **I2(5): the capture test is necessary for the climate treaty (every chooser weakly, the utilitarian
strictly).** If in every polity the treaty's expected outcome with capture is at most the Nash outcome, and in some
polity with members strictly less, no treaty is superior (Jensen: the Nash outcome is sure). -/
theorem ClimateCaptured.rejected (h : ClimateCaptured C E pol e lN lT cv)
    (hle : ∀ i, Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) ≤
      Contract.mass C * E.U E.aN i)
    (hlt : ∃ b i, pol b = some i ∧ Contract.pBad C e * cv i +
      (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) < Contract.mass C * E.U E.aN i) :
    C.Superior lN lT := by
  have hmean : ∀ b i, pol b = some i → ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) := fun b i hp =>
    mean_split (fun s hs => h.captured s b i hp hs) (fun s hs => h.honest s b i hp hs)
  have hN : ∀ b i, pol b = some i → C.expect id lN b = Contract.mass C * E.U E.aN i := fun b i hp => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * E.U E.aN i
    simp only [id, fun s => h.nash s b i hp, Contract.mass, Finset.sum_mul]
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ?_
  · cases hp : pol b with
    | none => exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hp])
    | some i =>
      exact Contract.expect_le_of_floor (fun s => (h.nash s b i hp).ge) ((hmean b i hp).trans_le (hle i)) hφ
  · obtain ⟨b, i, hp, hb⟩ := hlt
    refine ⟨b, ?_⟩
    have e1 : C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := rfl
    rw [e1, hN b i hp, hmean b i hp]
    exact hb

/-- **I2(5): the capture test suffices for the utilitarian.** If in every polity the treaty's expected outcome with
capture is at least the Nash outcome, and in some polity with members more, under-abatement is not superior to the
treaty. For every chooser it does not suffice (`Models.captured_model`). -/
theorem ClimateCaptured.util_not_beaten (h : ClimateCaptured C E pol e lN lT cv)
    (hge : ∀ i, Contract.mass C * E.U E.aN i ≤
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i))
    (hgt : ∃ b i, pol b = some i ∧ Contract.mass C * E.U E.aN i <
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i)) :
    ¬ C.Superior lN lT := by
  have hmean : ∀ b i, pol b = some i → ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) := fun b i hp =>
    mean_split (fun s hs => h.captured s b i hp hs) (fun s hs => h.honest s b i hp hs)
  have hN : ∀ b i, pol b = some i → C.expect id lN b = Contract.mass C * E.U E.aN i := fun b i hp => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * E.U E.aN i
    simp only [id, fun s => h.nash s b i hp, Contract.mass, Finset.sum_mul]
  have e1 : ∀ b, C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := fun _ => rfl
  refine Contract.not_superior_of_util (fun b => ?_) ?_
  · cases hp : pol b with
    | none => exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hp])
    | some i => rw [hN b i hp, e1, hmean b i hp]; exact hge i
  · obtain ⟨b, i, hp, hb⟩ := hgt
    exact ⟨b, by rw [hN b i hp, e1, hmean b i hp]; exact hb⟩

end Climate

/-! ## 10. (002.67, 008.07) The rank of treaties in a polity's law -/

section Rank

/-- **A level that does not reach every being a task affects cannot handle it** (L1). -/
theorem not_able_of_reach {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) :
    ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

/-- **A treaty on a task that reaches beyond a polity ranks above the polity's ordinary laws** (P4, the core's form).
Under a subsidiary law, a task that affects some being outside the polity's reach is never the polity's: it is
assigned to a level that reaches every being it affects, and the treaty that implements it binds the polity. -/
theorem treaty_ranks_above {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro he
  have h := (hP4 t).1
  rw [he] at h
  exact not_able_of_reach hb hj h

/-- **The same, for P4 in its derived form** (`SubsidiaryCapable`). -/
theorem treaty_ranks_above_v2 (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task}
    {j : C.Level} {b : W.Being} (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro he
  have h := (hP4 t).1.1
  rw [he] at h
  exact hj (h hb)

/-- **An ordinary law of the polity that takes such a task back is not subsidiary** (P4): the law that hands the task
to the polity's level, all else kept, breaks subsidiarity. Hence a later ordinary law does not override the treaty. -/
theorem override_not_subsidiary (V : Levels C) (l : C.Law) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : ¬ C.Subsidiary (V.move l t j) := fun h =>
  treaty_ranks_above h hb hj (V.move_assigned l t j)

end Rank

/-! ## 11. (008.08) Immunities -/

section Immunities

/-- **Sending an envoy** (clean). A polity sends an envoy when the expected gain from negotiation, `(1 - p) N` (`p` the
chance that the host is bad), is at least the expected loss from a bad host holding the envoy hostage, `p H`. -/
theorem envoy_sent_iff {p N H : ℝ} : 0 ≤ (1 - p) * N - p * H ↔ p * (N + H) ≤ N := by
  constructor <;> intro h <;> linarith

/-- **Without immunity a host that may be bad can block negotiation** (clean, G). Whatever the gain `N`, if the host
is bad with a positive chance (G2: `Contract.pBad_pos`), some hostage loss `H` makes sending an envoy not worth it. -/
theorem hostage_blocks {p N : ℝ} (hp : 0 < p) : ∃ H, (1 - p) * N - p * H < 0 := by
  refine ⟨(1 - p) * N / p + 1, ?_⟩
  have e : p * ((1 - p) * N / p) = (1 - p) * N := by field_simp
  have e2 : p * ((1 - p) * N / p + 1) = (1 - p) * N + p := by rw [mul_add, e, mul_one]
  linarith

/-- **With immunity the envoy is sent** (clean): where hostage-taking is excluded, any nonnegative gain from
negotiation makes sending worth it. -/
theorem immunity_sends {p N : ℝ} (hp1 : p ≤ 1) (hN : 0 ≤ N) : 0 ≤ (1 - p) * N - p * 0 := by
  nlinarith

/-- **(a) Immunity is functional (every chooser weakly, the utilitarian strictly).** Read premise H with `k` an envoy,
`t` the victim of its private wrongs, `lF` the law with full immunity and `lU` the law with immunity for official acts
only: the protection of negotiation is the same, and under full immunity the victim of a bad envoy goes unredressed. -/
theorem functional_immunity {k t : W.Being} {lF lU : C.Law} (h : Harms C k t lF lU) (hk : W.actor k)
    (hlU : lU ∈ C.feasible) : C.Superior lU lF ∧ ¬ C.Justified lF :=
  ⟨h.superior hk, h.not_justified hk hlU⟩

/-- **(b) No immunity for a polity's commercial acts (every chooser).** Read `Contracts.Trade` with the seller `se` the
polity's government (an actor, bad with its chance under G) and the buyer `bu` its counterparty: absolute immunity
(`lA`, no damages) is non-enforcement of the polity's promises, and is rejected against the restrictive rule (`lR`, at
least restitution; `Contracts.not_justified_no_enforcement`). -/
theorem restrictive_immunity {bu se : W.Being} {v p c : ℝ} {dmg : C.Law → ℝ} {μ : C.Law → C.State → ℝ}
    {trust : C.Law → Bool} {perf : C.Law → C.State → Bool} {lA lR : C.Law}
    (hA : Contracts.Trade C bu se v p c dmg μ trust perf lA) (hR : Contracts.Trade C bu se v p c dmg μ trust perf lR)
    (hlR : lR ∈ C.feasible) (hse : W.actor se) (hc : 0 < c) (hcp : c < p) (hpv : p < v)
    (hμ : ∀ s, 0 ≤ μ lA s) (hμg : ∀ s, ¬ C.bad s se → μ lR s = 0) (hdA : dmg lA = 0) (hdR : dmg lR = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lA s b ≤ C.welfare lR s b) : ¬ C.Justified lA :=
  Contracts.not_justified_no_enforcement hA hR hlR hse hc hcp hpv hμ hμg hdA hdR hrest

/-- **(c) An official immune from sanction is not deterred** (clean; `International.attackGain`): with no chance of a
sanction, an act that gains `g > 0` pays. Immunity removes deterrence exactly where officials may be bad (G). 
The core's `Lex.zero_chance_pays`. -/
theorem immunity_undeters {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

end Immunities

/-! ## 12. Models: every premise consistent, and the needed ones needed

Three individuals of the present generation on Earth, all actors, one bad actor in each of three equally likely states
(`Worlds.Tab3.mk3`, over `Worlds.buildOneBad`; G3 holds, `Worlds.Tab3.badMinority_mk3`), two laws (`false` and
`true`), welfare given by a table. Every axiom
of `Lex.Axioms` holds by construction. -/

namespace Models

open Worlds.Tab3 (mk3 welfare_mk3 bad_mk3 chance_mk3 prob_mk3 badMinority_mk3 mass_mk3 value_mk3
  justified_bool)

/-! ### Consent defects -/

/-- **Model D.** In state 0 the perpetrator, being 0 (bad there), obtains by a defect a transfer of 1 from being 1,
who is worse off. -/
def wD (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true ∧ s = 0 ∧ b = 0 then 0 else if l = true ∧ s = 0 ∧ b = 1 then -3 else if b = 0 then -1 else -2

theorem wD_le (l : Bool) (s b : Fin 3) : wD l s b ≤ 0 := by
  unfold wD; split_ifs <;> norm_num

/-- **Premise D is consistent, and the defective treaty is void.** -/
theorem defect_model :
    Defect (mk3 Bool wD wD_le) 0 1 true false (-1) ∧ ¬ (mk3 Bool wD wD_le).Justified true := by
  have h : Defect (mk3 Bool wD wD_le) 0 1 true false (-1) := by
    refine ⟨fun s b => ?_, fun s hs => ?_,
      nets_of_finite Finset.univ (fun s b hb => absurd (Finset.mem_univ b) hb) fun s => ?_⟩
    · rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> fin_cases b <;> norm_num [Contract.Sorted, wD]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]
      norm_num [wD]
    · simp only [one_mul]
      fin_cases s <;> norm_num [Fin.sum_univ_three, wD]
  exact ⟨h, h.not_justified trivial (Set.mem_univ _)⟩

/-- **Model D'.** In state 1 the perpetrator, being 1 (bad there), obtains by a defect a transfer of 1 from being 0,
who is better off: the defect moves welfare toward the worse off. -/
def wP (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true ∧ s = 1 ∧ (b = 0 ∨ b = 1) then -2 else if b = 0 then -1 else if b = 1 then -3 else -2

theorem wP_le (l : Bool) (s b : Fin 3) : wP l s b ≤ 0 := by
  unfold wP; split_ifs <;> norm_num

/-- **The regressive field of premise D is needed.** Here the victim loses where the perpetrator is bad and the
defect gains nothing, but it moves welfare toward the worse off: the defective treaty is justified (the cautious chooser
`min (·, -2)` strictly prefers it). Without regressivity the veil does not void a defective treaty. -/
theorem defect_needs_regressive :
    (∀ s, (mk3 Bool wP wP_le).bad s 1 →
      (mk3 Bool wP wP_le).welfare true s 0 < (mk3 Bool wP wP_le).welfare false s 0) ∧
    (∀ᶠ T in atTop, Contract.netGain (mk3 Bool wP wP_le) true false T ≤ 0) ∧
    (mk3 Bool wP wP_le).Justified true := by
  refine ⟨fun s hs => ?_, nets_of_finite Finset.univ (fun s b hb => absurd (Finset.mem_univ b) hb) fun s => ?_,
    justified_bool (φ := fun x => min x (-2)) (chooser_min _) ?_⟩
  · rw [bad_mk3] at hs
    subst hs
    rw [welfare_mk3, welfare_mk3]
    norm_num [wP]
  · simp only [one_mul]
    fin_cases s <;> norm_num [Fin.sum_univ_three, wP]
  · norm_num [Fin.sum_univ_three, wP]

/-! ### Breach -/

/-- The cost of compliance to the complying polity (being 0): 3 in state 0, 1 otherwise. -/
noncomputable def cB (s : Fin 3) : ℝ := if s = 0 then 3 else 1

/-- **Model B.** Under strict compliance (`false`) being 0 bears the cost; under breach with expectation damages
(`true`) it bears the lesser of the cost and the damages 2; beings 1 and 2 are made whole. -/
noncomputable def wB (l : Bool) (s b : Fin 3) : ℝ := if b = 0 then (if l = true then -min (cB s) 2 else -cB s) else 0

theorem wB_le (l : Bool) (s b : Fin 3) : wB l s b ≤ 0 := by
  unfold wB cB; split_ifs <;> norm_num

/-- **Premise B is consistent, and strict compliance is not justified.** -/
theorem breach_model :
    Breach (mk3 Bool wB wB_le) {0} false true cB (fun _ => 2) ∧ ¬ (mk3 Bool wB wB_le).Justified false := by
  have h : Breach (mk3 Bool wB wB_le) {0} false true cB (fun _ => 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> norm_num [wB, cB]
    · rw [Finset.mem_singleton] at hb
      rw [welfare_mk3, welfare_mk3]
      simp [wB, hb]
  exact ⟨h, h.not_justified ⟨0, Finset.mem_singleton_self _⟩ ⟨0, by norm_num [cB]⟩ (Set.mem_univ _)⟩

/-- **Model B'.** As model B, but breach is not compensated: in state 0 being 1 loses 2. -/
noncomputable def wU (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if l = true then -min (cB s) 2 else -cB s) else if b = 1 ∧ l = true ∧ s = 0 then -2 else 0

theorem wU_le (l : Bool) (s b : Fin 3) : wU l s b ≤ 0 := by
  unfold wU cB; split_ifs <;> norm_num

/-- **The compensation in premise B is needed.** Without it, strict compliance is justified (the utilitarian strictly
prefers it: breach saves the complier 1 and costs the others 2). -/
theorem breach_needs_compensation : (mk3 Bool wU wU_le).Justified false := by
  refine justified_bool (φ := id) chooser_id ?_
  norm_num [Fin.sum_univ_three, wU, cB]

/-! ### Escape clauses -/

/-- **Model E.** State 2 is the high-pressure state. The rigid treaty (`false`) collapses there: every being gets −2.
With the compensated escape clause (`true`) the treaty survives: the suspending polity (being 0) gets −3/2, the others
−1. Elsewhere every being gets −1 under both. -/
noncomputable def wE (l : Bool) (s b : Fin 3) : ℝ :=
  if s = 2 then (if l = true then (if b = 0 then -3 / 2 else -1) else -2) else -1

theorem wE_le (l : Bool) (s b : Fin 3) : wE l s b ≤ 0 := by
  unfold wE; split_ifs <;> norm_num

/-- **Premise E is consistent, and the rigid treaty is not justified.** -/
theorem escape_model :
    Escape (mk3 Bool wE wE_le) false true (· = 2) (fun _ => -2) ∧ ¬ (mk3 Bool wE wE_le).Justified false := by
  have h : Escape (mk3 Bool wE wE_le) false true (· = 2) (fun _ => -2) := by
    refine ⟨fun s hs b => ?_, fun s hs b => ?_, fun s hs b => ?_⟩
    · rw [welfare_mk3]; simp [wE, hs]
    · rw [welfare_mk3, hs]; fin_cases b <;> norm_num [wE]
    · rw [welfare_mk3, welfare_mk3]; simp [wE, hs]
  refine ⟨h, h.not_justified ⟨2, rfl, 1, ?_⟩ (Set.mem_univ _)⟩
  rw [welfare_mk3]
  norm_num [wE]

/-! ### Harm where an actor is bad: vetoes, countermeasures, immunities -/

/-- **Model H.** Under `false` being 1 loses 1 in state 0, the state in which being 0 (the veto holder, the target
government, or the envoy) is bad; otherwise every being gets −1. -/
def wH (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 0 ∧ b = 1 then -2 else -1

theorem wH_le (l : Bool) (s b : Fin 3) : wH l s b ≤ 0 := by
  unfold wH; split_ifs <;> norm_num

/-- **Premise H is consistent, and the harming law (a self-veto, an excessive countermeasure, full immunity) is not
justified.** -/
theorem harms_model : Harms (mk3 Bool wH wH_le) 0 1 false true ∧ ¬ (mk3 Bool wH wH_le).Justified false := by
  have h : Harms (mk3 Bool wH wH_le) 0 1 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; unfold wH; split_ifs <;> simp_all
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]
      norm_num [wH]
    · rw [welfare_mk3, welfare_mk3]; unfold wH; split_ifs <;> simp_all
  exact ⟨h, h.not_justified trivial (Set.mem_univ _)⟩

/-! ### The captured enforcer -/

/-- **Model C.** Without the treaty (`false`) every being gets −2. Under the treaty (`true`) every being gets −1 where
the enforcer, being 2, is good (states 0 and 1) and `-k` where it is bad (state 2, captured). -/
noncomputable def wC (k : ℝ) (l : Bool) (s _b : Fin 3) : ℝ := if l = true then (if s = 2 then -k else -1) else -2

theorem wC_le {k : ℝ} (hk : 0 ≤ k) (l : Bool) (s b : Fin 3) : wC k l s b ≤ 0 := by
  unfold wC; split_ifs <;> linarith

/-- Premise K holds in model C, for every `k`. -/
theorem captured_premise {k : ℝ} (hk : 0 ≤ k) :
    Contract.Captured (mk3 Bool (wC k) (wC_le hk)) 2 false true (fun _ => -2) (fun _ => -1) (fun _ => -k) := by
  refine ⟨fun s b => ?_, fun s b hs => ?_, fun s b hs => ?_⟩
  · rw [welfare_mk3]; simp [wC]
  · rw [bad_mk3] at hs
    rw [welfare_mk3]
    simp [wC, Ne.symm hs]
  · rw [bad_mk3] at hs
    rw [welfare_mk3, ← hs]
    simp [wC]

/-- **Premise K is consistent, and the choosers split** (`k = 3`). The treaty's expected outcome with capture,
`(-1 - 1 - 3) / 3`, beats no treaty's `-2`: the utilitarian keeps the treaty (it is justified), while the cautious chooser
`min (·, -2)` keeps no treaty (it is justified too). The capture test is the utilitarian's; for every chooser it holds
only where the captured treaty is no worse than none (`Captured.paretoBetter`). -/
theorem captured_model :
    (mk3 Bool (wC 3) (wC_le (by norm_num))).Justified true ∧
      (mk3 Bool (wC 3) (wC_le (by norm_num))).Justified false := by
  refine ⟨justified_bool (φ := id) chooser_id ?_, justified_bool (φ := fun x => min x (-2)) (chooser_min _) ?_⟩
  · norm_num [Fin.sum_univ_three, wC]
  · norm_num [Fin.sum_univ_three, wC]

/-- **The capture test at work** (`k = 5`): the expected outcome with capture, `(-1 - 1 - 5) / 3`, is below no treaty's
`-2` for every being, so the treaty is rejected (`Captured.not_justified`). -/
theorem capture_test_model : ¬ (mk3 Bool (wC 5) (wC_le (by norm_num))).Justified true := by
  refine (captured_premise (k := 5) (by norm_num)).not_justified (fun b => ?_) ⟨0, ?_⟩ (Set.mem_univ _)
  · rw [mass_mk3]
    simp only [one_mul, Fin.sum_univ_three]
    norm_num [wC]
  · rw [mass_mk3]
    simp only [one_mul, Fin.sum_univ_three]
    norm_num [wC]

/-- **Two verifiers can turn the capture test** (the numbers of model C with `k = 5`, at G3's chance `1/3`): with one
enforcer the expected outcome `(2/3)(-1) + (1/3)(-5)` is below no treaty's `-2`; with two independently chosen
verifiers, captured only together (chance `1/9`), it is above. -/
theorem verifiers_turn_test :
    (1 - 1 / 3 : ℝ) * (-1) + 1 / 3 * (-5) < -2 ∧
      (-2 : ℝ) < (1 - 1 / 3 * (1 / 3)) * (-1) + 1 / 3 * (1 / 3) * (-5) := by
  norm_num

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.Tab3.mk3
@[deprecated (since := "2026-12-11")] alias welfare_mk3 := Worlds.Tab3.welfare_mk3
@[deprecated (since := "2026-12-11")] alias bad_mk3 := Worlds.Tab3.bad_mk3
@[deprecated (since := "2026-12-11")] alias chance_mk3 := Worlds.Tab3.chance_mk3
@[deprecated (since := "2026-12-11")] alias prob_mk3 := Worlds.Tab3.prob_mk3
@[deprecated (since := "2026-12-11")] alias badMinority_mk3 := Worlds.Tab3.badMinority_mk3
@[deprecated (since := "2026-12-11")] alias mass_mk3 := Worlds.Tab3.mass_mk3
@[deprecated (since := "2026-12-11")] alias value_mk3 := Worlds.Tab3.value_mk3
@[deprecated (since := "2026-12-11")] alias justified_bool := Worlds.Tab3.justified_bool

end Models

/-! ## Names moved (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias expect_mono := Contract.expect_mono
@[deprecated (since := "2026-12-11")] alias Harms := Contract.Harms
@[deprecated (since := "2026-12-11")] alias Harms.superior := Contract.Harms.superior
@[deprecated (since := "2026-12-11")] alias Harms.not_justified := Contract.Harms.not_justified
@[deprecated (since := "2026-12-11")] alias nets_of_finite := Contract.nets_of_finite
@[deprecated (since := "2026-12-11")] alias mean_split := Contract.mean_split

/-! ## Names moved, second group (deprecated aliases) -/

@[deprecated (since := "2026-12-11")] alias Captured := Contract.Captured
@[deprecated (since := "2026-12-11")] alias Captured.mean := Contract.Captured.mean
@[deprecated (since := "2026-12-11")] alias Captured.paretoBetter := Contract.Captured.paretoBetter
@[deprecated (since := "2026-12-11")] alias Captured.rejected := Contract.Captured.rejected
@[deprecated (since := "2026-12-11")] alias Captured.not_justified := Contract.Captured.not_justified
@[deprecated (since := "2026-12-11")] alias Captured.util_not_beaten := Contract.Captured.util_not_beaten

end Lex.Treaties
