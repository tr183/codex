/-
Lex.Derived: the headline results in one place.

The umbrella of the Lex package: the core (`Lex.Axioms`, `Lex.Model`, `Lex.Worlds`) and every module of the code's
chapters. It imports every module of the package but `Lex.Joint` (which imports it), directly or through the core, so
it also shows that their names live together without clashing. Nothing here is
new mathematics: every theorem cites the module theorem that proves it, and says in its docstring under which premises
and for which choosers it holds. Chapter headlines are cited as aliases (one theorem each, with a docstring).

1. **The principles, derived.** For each of the code's principles in the form the derivations support, the theorem that every
   justified law satisfies it under its premises, and all at once: version 2 (`justified_principlesV2`, premises
   `PremisesV2`) and version 3 (`justified_principlesV3`, premises `PremisesV3`: P3 read with common control, P5's
   triage local to the justified law, E4's one Earth read per generation, so that a dolphin can share the world with a
   person; jointly consistent with bite in `Lex.Joint`). Every chooser, except where a docstring says otherwise.
2. **The order of decision**. The paternalism rules rank above the veil (no hard paternalism over beings
   with capacity; no enforced IRREVERSIBLE surrender of liberty); the veil chooses within them; then the cascade below
   the veil: step 1 protection from suffering (unweighted by standing), step 2 freedom (the strict ex ante weighing: in
   doubt, freedom), step 3 checks by holders under different control, step 4 equal rights, step 5 the sustainability
   floor, step 6 majority weighted by standing among those affected at the smallest able level. It always leaves a
   choice, stays within the rules where they can be met, and never overrides the veil (`order_of_decision`,
   `cascade_six_steps`). The cascade picks a deterring rule, never "never convict" (`never_convict_not_in_cascade`).
3. **Markets.** Regulation limited to market failures; the pre-birth insurance; the one transfers premise.
4. **The cap rule on concentrated power.**
5. **The chapters' headline laws**: constitution (votes, supermajorities, accountability, representation, speech,
   international order, catastrophe), courts, civil law (contracts, torts, property, intellectual property,
   corporations), criminal law, markets and finance (bottlenecks; verification against prohibition for recurring
   irreversible hazards over generations, `Lex.LongRun`), tax.
6. **The list of priority rules** (section 8): the order of decision with a LIST of priority rules (the paternalism
   rules, then the rule against torture, which binds only where its derivation fails: `order_of_decision_rules`); the
   victims' fund inside the contract; collective offices; step 6 as a head count; certainty equivalents and full
   insurance as one argument; banded moves.
7. **The first group of chapter modules and Lex.Simplicity** (section 9): one headline theorem per module (lineages, evidence, the criminal
   general part, family, insolvency, the three-actor repair, organs, insurance, personal rights, criminal procedure,
   litigation, sanctions, simplicity), and the repairs and open items they close (section 10).
8. **The three priority rules** (section 11): the order of decision with all three of the priority rules (the
   paternalism rules, the rule against torture, the rule against killing an innocent to save others;
   `order_of_decision_rules` in section 8 states it), each binding only where its derivation fails; the
   open class of kinds; the one hidden-ability premise; the shared tools.
9. **The second group** (section 12): one headline theorem per module (animals, the special part, defences, elections,
   employment, cost–benefit analysis, double distortion, standing, social insurance, contracts II, policing, public
   debt, tax bases).
10. **Shared premises, I** (section 13): one premise for harm in bad hands; rules against standards under G,
   derogation and the order with further rules (no derogation); countermeasures by one rule; one waste
   structure; the `OrderL` forms of discharge and of the ban on what protects no one; the G3 forms of the two-actor
   models (Lex.ThreeActorsII).
11. **The third group** (section 14): one headline theorem per module (antitrust, human rights, AI governance,
   cyberspace, space, treaties, administration, peace, the law of war, property II, health, torts II).
12. **Shared premises, II, and the fourth group** (sections 15 and 16): allocations and sortings, the regressive
   transfer, the Pareto tools, lineages under the veil, premise C, court reforms in rates, the lot panel; two headline
   theorems per module.
13. **Shared premises, III, and the fifth group** (sections 17 to 19): the premise shapes `Saving`,
   `Costlier`, `Burns`, `OperatesAs` and `ExitCap`, the loss form of the surplus step, comparing errors and spreading a
   loss for every chooser, selection, individual assessment, one Mathews test and review graded by exit, the reform gap
   form and the two-law band (section 17); one or two headline theorems per module of the group (section 18); and
   chapter 3's three readings, proved (section 19: grandfathering is not first possession, Article V167 limits claims
   and not the registered right, the damages multiplier is the civil measure only where no criminal sanction reaches).
14. **Lex.BenchmarkGaps** (section 20): one headline for each question that a comparison with existing legal systems
   raised and the derivations had not asked: apportionment by fault (V57), the even bench with a status-quo tie (K11), unanimity as a
   standard of proof (K11, K36), debts from negligent harm in insolvency (V149, V151), the oral hearing (K82).
15. **Lex.BenchmarkGapsII** (section 21): one headline for each question that a comparison with the law-and-economics
   literature raised: IP terms for unlike polities (I67), a standard of proof that changes who applies (I84), targeted
   sanctions and lending (I11), a subsidy to bequests (X8).
-/
import Lex.Existence
import Lex.Environment
import Lex.EqualRights
import Lex.Freedom
import Lex.Checks
import Lex.Proportionality
import Lex.Concentration
import Lex.Markets
import Lex.Subsidiarity
import Lex.Suffering
import Lex.MarketFailures
import Lex.DueProcess
import Lex.Majority
import Lex.Arrow
import Lex.Supermajority
import Lex.Accountability
import Lex.Representation
import Lex.Catastrophe
import Lex.Courts
import Lex.Torts
import Lex.Speech
import Lex.Contracts
import Lex.IP
import Lex.Corporations
import Lex.Criminal
import Lex.WeightedVoting
import Lex.Property
import Lex.Tax
import Lex.Finance
import Lex.International
import Lex.Bottlenecks
import Lex.LongRun
import Lex.WeightedSupermajority
import Lex.Simplicity
import Lex.Lineages
import Lex.Evidence
import Lex.CriminalGeneral
import Lex.Family
import Lex.Insolvency
import Lex.ThreeActors
import Lex.Organs
import Lex.Insurance
import Lex.PersonalRights
import Lex.CriminalProcedure
import Lex.Litigation
import Lex.Sanctions
import Lex.Animals
import Lex.SpecialPart
import Lex.Defences
import Lex.Elections
import Lex.Employment
import Lex.CostBenefit
import Lex.DoubleDistortion
import Lex.Standing
import Lex.SocialInsurance
import Lex.ContractsII
import Lex.Policing
import Lex.PublicDebt
import Lex.TaxBases
import Lex.Worlds
import Lex.Model
import Lex.Antitrust
import Lex.HumanRights
import Lex.AIGovernance
import Lex.Cyberspace
import Lex.Space
import Lex.Treaties
import Lex.Administration
import Lex.Peace
import Lex.WarLaw
import Lex.PropertyII
import Lex.Health
import Lex.TortsII
import Lex.ThreeActorsII
import Lex.Securities
import Lex.Polities
import Lex.Adjudication
import Lex.Obligations
import Lex.TaxAdmin
import Lex.TradeII
import Lex.TaxInternational
import Lex.GlobalGoods
import Lex.IPII
import Lex.CorporationsII
import Lex.ConflictOfLaws
import Lex.Succession
import Lex.Transitions
import Lex.Utilities
import Lex.Defence
import Lex.Education
import Lex.Population
import Lex.BasicIncome
import Lex.Interpretation
import Lex.CommercialFinance
import Lex.Regulation
import Lex.Profession
import Lex.FederalCourts
import Lex.EqualityII
import Lex.Remedies
import Lex.Intermediaries
import Lex.CorporationsIII
import Lex.SecuritiesII
import Lex.NationalSecurity
import Lex.Immigration
import Lex.Transport
import Lex.Rectification
import Lex.Associations
import Lex.OrgansII
import Lex.Resources
import Lex.TaxFinance
import Lex.CulturalProperty
import Lex.EducationII
import Lex.BenchmarkGaps
import Lex.BenchmarkGapsII

namespace Lex.Derived

variable {W : World} {C : Contract W}

/-! ## 1. The principles in their derived forms -/

/-- **P1, equal rights among the alike** (`Lex.EqualRights.equalRightsAmong`; every chooser). Under the premise that
every right is non-rival and worth having, or rival with any two capable beings that are alike (the same standing per
being and the same power under `l`) interchangeable and the right decisive between them (`PremiseAmong`), a justified
law gives such beings the same rights. Kind, substrate, place and generation never enter. For an indivisible good the
equal right is a right to a fair draw (`Lex.EqualRights.Worlds.Indivisible.justifiedWithin_lot`). -/
theorem p1_equalRights {l : C.Law} (h : C.Justified l) (hp : EqualRights.PremiseAmong C (C.Alike l)) :
    C.EqualRightsAmong (C.Alike l) l :=
  EqualRights.equalRightsAmong h hp

/-- **P2, proportionality in the form the veil supports** (`Lex.Proportionality.proportionateV_of_justified`; every
chooser). Under premise M (removing a measure in force changes someone's welfare), every measure of a justified law is
suitable, necessary and not rejected by the contract. -/
theorem p2_proportionality {l : C.Law} (h : C.Justified l) (hp : Proportionality.MeasuresMatter C) :
    C.ProportionateV l :=
  Proportionality.proportionateV_of_justified h hp

/-- **P3, checks and balances with a different holder for each check** (`Lex.Checks.justified_checkedH`; every
chooser). Under the premise of checks and balances (holders are actors; wherever a law lacks a check by a different
holder, or a concurrence of two holders for a coercive act, one is feasible, worth its cost and progressive in its
cost), a justified law checks every office by an office with another holder, needs two holders for every coercive act,
and concentrates no domain's power too much. -/
theorem p3_checks {l : C.Law} (I : Institutions C) (h : C.Justified l) (hp : Checks.CheckPremiseH C I.holder) :
    C.CheckedH I.holder l :=
  Checks.justified_checkedH h hp

/-- **P4, subsidiarity with "able" read as `Capable`** (`Lex.Subsidiarity.Justified.subsidiaryCapable`; every
chooser). Under premise R (a task can be handed to any level that can do it, the rest unchanged), H (handing a task
down to a smaller capable level makes some chooser strictly better off) and U (leaving a task with an incapable level
is beaten), a justified law gives every task to a capable level and to no level with a smaller capable one. -/
theorem p4_subsidiarity {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hR : Subsidiarity.Reassign C I.move I.can) (hH : Subsidiarity.DevolutionC C I.move I.can)
    (hU : Subsidiarity.UnableC C I.move I.can) : C.SubsidiaryCapable I.move I.can l :=
  Subsidiarity.Justified.subsidiaryCapable h hR hH hU

/-- **P5, the weak form, with no premise** (`Lex.Suffering.justified_weakProtects`; every chooser). A justified law
causes no suffering that a feasible law could spare at no being's cost. -/
theorem p5_weak {l : C.Law} (h : C.Justified l) : Suffering.WeakProtects C l :=
  Suffering.justified_weakProtects h

/-- **P5, the qualified form ex ante, in a triage among equals** (`Lex.Suffering.protectsExAnte_of_triage`; every
chooser). Where suffering is all a law changes, does not depend on the state, falls on one being at a time, on beings
of equal chance, and outweighs every difference in other goods (`Triage`), a justified law makes a being suffer only
with its consent, for its own greater good, or to spare others at least equal expected suffering. P5 does
not rank above the veil: this and `p5_maximin` are where it holds. Standing does not
discount suffering: the comparisons are unweighted by chance. -/
theorem p5_triage {l : C.Law} (h : C.Justified l) (hp : Suffering.Triage C) : C.ProtectsExAnte l :=
  Suffering.protectsExAnte_of_triage h hp

/-- **P5 for maximin choosers** (`Lex.Suffering.maxFloor_protectsExAnte`; maximin choosers only). A law that keeps
the worst-off position as high as any feasible law (`MaxFloor`, what maximin choosers pick) protects ex ante where
whoever suffers more is worse off (`SufferingFirst`), every feasible law has a worst-off position, and suffering does
not depend on the state. -/
theorem p5_maximin {l : C.Law} (h : Suffering.MaxFloor C l) (hsf : Suffering.SufferingFirst C)
    (hfa : Suffering.FloorAttained C) (hst : Suffering.Stateless C) : C.ProtectsExAnte l :=
  Suffering.maxFloor_protectsExAnte h hsf hfa hst

/-- **P6, efficiency, with no premise** (`Contract.Justified.efficient`, in the core; every chooser). -/
theorem p6_efficiency {l : C.Law} (h : C.Justified l) : C.Efficient l :=
  h.efficient

/-- **P7, freedom as an ex ante weighing** (`Lex.Freedom.exAnteFreedom_of_justified`; every chooser). Under
sovereignty (a being that can judge its own good is never worse off, in a state where it can, for having a liberty),
every curtailment in a justified law survives the weighing: lifting it, with the holder's own losses from its use not
counted where it has capacity, is not superior. -/
theorem p7_freedom {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hS : Freedom.Sovereign C I.competent I.lift) : C.ExAnteFreedom I.competent I.lift l :=
  Freedom.exAnteFreedom_of_justified hS h

/-- **E4 for good** (`Lex.Environment.justified_protectsEnvForGood`; every chooser). In a world with one being per
generation on Earth, where the present environment `e0` is a given fact (`PresentEnv`), the environment matters enough
there (the margin `a (ρ - 1) + c` is positive), and some feasible law guarantees every generation the sustainable
welfare `t`: a justified law never runs Earth's environment down for good below its present state. -/
theorem e4_environment {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.Justified l) (hE : Environment.OneEarth C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (hSf : lS ∈ C.feasible)
    (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood hE hP.present hM hSf hS h

/-- **The premises of version 2**, bundled: under them a justified law `l` satisfies every principle in its derived
form (`justified_principlesV2`). Each is a premise about the world, introduced, shown needed and shown consistent in
its module. -/
structure PremisesV2 (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  /-- P1: rights non-rival, or rival between interchangeable beings alike in standing and power. -/
  equal_rights : EqualRights.PremiseAmong C (C.Alike l)
  /-- P2: measures matter. -/
  measures_matter : Proportionality.MeasuresMatter C
  /-- P3: checks by a different holder are worth their cost and progressive. -/
  checks : Checks.CheckPremiseH C I.holder
  /-- P4: reassignment, devolution gains and the cost of inability. -/
  reassign : Subsidiarity.Reassign C I.move I.can
  devolution : Subsidiarity.DevolutionC C I.move I.can
  unable : Subsidiarity.UnableC C I.move I.can
  /-- P5: a triage among equals. -/
  triage : Suffering.Triage C
  /-- P7: sovereignty. -/
  sovereign : Freedom.Sovereign C I.competent I.lift
  /-- E4: one being per generation on Earth. -/
  one_earth : Environment.OneEarth C
  /-- E4: the present environment is a given fact, it matters enough there, and the sustainable welfare is
  attainable. -/
  environment : ∃ e0 t a c ρ, PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧
    ∃ lS ∈ C.feasible, C.Floor t lS

/-- **The principles derived from the veil, version 2.** Under the premises of version 2, every law the contract under
the veil does not reject satisfies every principle in the form the derivations support: P1 among the alike, P2 with
"not rejected", P3 with checks by a different holder, P4 with "able" read as `Capable`, P5 ex ante, P6, P7 as the ex
ante weighing, and E4 for good. Every chooser. Each clause is one of the theorems above. -/
theorem justified_principlesV2 {l : C.Law} (I : Institutions C) (h : C.Justified l) (hp : PremisesV2 C I l) :
    PrinciplesV2 C I l := by
  obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := hp.environment
  exact
    { equal_rights := p1_equalRights h hp.equal_rights
      proportionality := p2_proportionality h hp.measures_matter
      checks_and_balances := p3_checks I h hp.checks
      subsidiarity := p4_subsidiarity I h hp.reassign hp.devolution hp.unable
      protection_from_suffering := p5_triage h hp.triage
      efficiency := p6_efficiency h
      freedom := p7_freedom I h hp.sovereign
      environment := e4_environment h hp.one_earth hP hM hSf hS }

/-! ### Version 3: P3 with common control, P5's triage local, E4 per generation -/

/-- **P3 with common control** (`Lex.Checks.justified_checkedC`; every chooser). Under the premise of checks and
balances read with common control (wherever a law lacks a check by a holder under different control, or a concurrence
of two such holders for a coercive act, one is feasible, worth its cost and progressive), a justified law checks every
office by a holder under different control (not a copy of the same lineage, not under the same controller), needs two
such holders for every coercive act, and concentrates no domain's power too much, by holder or by controller:
holders under common control count as one. -/
theorem p3_checksC {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hp : Checks.CheckPremiseC C I.holder I.toControl) : C.CheckedC I.holder I.toControl l :=
  Checks.justified_checkedC h hp

/-- **P5 ex ante under a triage local to the justified law** (`Lex.Suffering.protectsExAnte_of_triageAt`; every
chooser). The triage is asked only of the justified law and the feasible laws that would spare one of its beings some
suffering (`Suffering.TriageAt`), so laws that differ in other goods (checks, environmental laws) are free. -/
theorem p5_triageAt {l : C.Law} (h : C.Justified l) (hp : Suffering.TriageAt C l) : C.ProtectsExAnte l :=
  Suffering.protectsExAnte_of_triageAt h hp

/-- **E4 for good, with one Earth read per generation** (`Lex.Environment.justified_protectsEnvForGood_gen`; every
chooser). Every generation weighs the same behind the veil (a representative being: `Environment.OneEarthGen`), so
animals of lower standing may live beside persons; with the present environment a given fact, the environment
mattering enough, and a feasible law guaranteeing the sustainable welfare, a justified law never runs Earth's
environment down for good. -/
theorem e4_environment_gen {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.Justified l) (hE : Environment.OneEarthGen C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (hSf : lS ∈ C.feasible)
    (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood_gen hE hP.present hM hSf hS h

/-- **The premises of version 3**, bundled: those of version 2, with P3's read with common control
(`Checks.CheckPremiseC`), P5's triage local to the law (`Suffering.TriageAt`), and E4's one Earth per generation
(`Environment.OneEarthGen`). These are the reformulations `Lex.Joint` asked for: under them P3 and E4 keep their bite
in a joint model, and an animal can share the world with a person (`Lex.Joint.premisesV3_consistent`). -/
structure PremisesV3 (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  /-- P1: rights non-rival, or rival between interchangeable beings alike in standing and power. -/
  equal_rights : EqualRights.PremiseAmong C (C.Alike l)
  /-- P2: measures matter. -/
  measures_matter : Proportionality.MeasuresMatter C
  /-- P3: checks by holders under different control are worth their cost and progressive. -/
  checks : Checks.CheckPremiseC C I.holder I.toControl
  /-- P4: reassignment, devolution gains and the cost of inability. -/
  reassign : Subsidiarity.Reassign C I.move I.can
  devolution : Subsidiarity.DevolutionC C I.move I.can
  unable : Subsidiarity.UnableC C I.move I.can
  /-- P5: a triage among equals, at the law. -/
  triage : Suffering.TriageAt C l
  /-- P7: sovereignty. -/
  sovereign : Freedom.Sovereign C I.competent I.lift
  /-- E4: one Earth, every generation weighing the same. -/
  one_earth : Environment.OneEarthGen C
  /-- E4: the present environment is a given fact, it matters enough there, and the sustainable welfare is
  attainable. -/
  environment : ∃ e0 t a c ρ, PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧
    ∃ lS ∈ C.feasible, C.Floor t lS

/-- **The principles derived from the veil, version 3.** Under the premises of version 3, every law the contract under
the veil does not reject satisfies every principle in the form of version 3 (`PrinciplesV3`): P1 among the alike, P2 with
"not rejected", P3 with checks by holders under different control, P4 with "able" read as `Capable`, P5 ex ante, P6,
P7 as the ex ante weighing, and E4 for good. Every chooser. Each clause is one of the theorems above. -/
theorem justified_principlesV3 {l : C.Law} (I : Institutions C) (h : C.Justified l) (hp : PremisesV3 C I l) :
    PrinciplesV3 C I l := by
  obtain ⟨e0, t, a, c, ρ, hP, hM, lS, hSf, hS⟩ := hp.environment
  exact
    { equal_rights := p1_equalRights h hp.equal_rights
      proportionality := p2_proportionality h hp.measures_matter
      checks_and_balances := p3_checksC I h hp.checks
      subsidiarity := p4_subsidiarity I h hp.reassign hp.devolution hp.unable
      protection_from_suffering := p5_triageAt h hp.triage
      efficiency := p6_efficiency h
      freedom := p7_freedom I h hp.sovereign
      environment := e4_environment_gen h hp.one_earth hP hM hSf hS }

/-- **Version 3 is consistent, with bad actors a minority** (`Lex.Model.consistent_v3`): some world, contract and
institutions have bad actors a minority (G3) and a justified law satisfying every principle in the form of version 3. -/
alias consistent_v3 := Model.consistent_v3

/-! ## 2. Priority rules -/

/-- **The paternalism rules, above the veil, always leave a choice.** The rules (`Contract.PaternalismRules`): no
hard paternalism over beings with capacity (`ExAnteFreedomStrict`: a curtailment of a competent being's liberty stands
only if some chooser strictly prefers it to the lift) and no enforced IRREVERSIBLE surrender of liberty
(`Contract.NoSurrenderEnforced`: a reversible commitment may be enforced). If the feasible set is
finite and some feasible law curtails nothing, the contract has a law justified within both rules: the law that
curtails nothing meets them, and the core's existence theorem does the rest. -/
theorem paternalism_rules_exist (I : Institutions C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (hfin : C.feasible.Finite) (hfree : ∃ l ∈ C.feasible, ∀ b x, C.free l b x) :
    ∃ l, C.JustifiedWithin (C.PaternalismRules I.toLiberties bySurrender irreversible) l := by
  obtain ⟨l₀, h₀, hall⟩ := hfree
  exact Contract.exists_justifiedWithin_of_finite _ hfin
    ⟨l₀, Contract.mem_paternalismRules_of_free I.toLiberties hall, h₀⟩

/-- **The cascade below the veil always leaves a choice** (`Contract.cascade_nonempty`). With finitely many feasible
laws, at least one, the admissible set that the cascade (protection from suffering, freedom by the strict ex
ante weighing, checks by holders under different control, equal rights among the alike, the sustainability floor)
hands to the legislature is nonempty. -/
theorem cascade_nonempty (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.Cascade I t).Nonempty :=
  Contract.cascade_nonempty I t hfin hne

/-- **The cascade never overrides the veil** (`Contract.cascade_justified`): every law it admits is justified. -/
theorem cascade_justified {I : Institutions C} {t : ℝ} {l : C.Law} (h : l ∈ C.Cascade I t) : C.Justified l :=
  Contract.cascade_justified h

/-- **The cascade's floor step protects Earth's environment** (`Contract.cascade_floor`,
`Lex.Environment.protectsEnv_of_floor`). In a world with one being per generation on Earth, where the present
environment is a given fact and matters enough there, with `a > 0`: if some law left after the first three steps keeps
every generation at or above the sustainable welfare `t`, every law the cascade admits protects Earth's environment in
the strong sense (E4: never below its present state). Every chooser. -/
theorem cascade_protectsEnv {I : Institutions C} {e0 t a c ρ : ℝ} (hE : Environment.OneEarth C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (ha : 0 < a)
    (hfloor : ∃ l ∈ Contract.cascadeRights C I, C.Floor t l) {l : C.Law} (hl : l ∈ C.Cascade I t) :
    C.ProtectsEnv l :=
  Environment.protectsEnv_of_floor hE hP.present hM ha (Contract.cascade_floor hfloor hl)

/-- **The tie-break toward freedom always exists** (`Lex.Freedom.exists_freestJustified`): with finitely many laws,
if some law is justified, some justified law has no freer justified law. (Not the cascade's freedom step, which is the
ex ante weighing.) -/
theorem freestJustified_exists [Finite C.Law] (h : ∃ l, C.Justified l) : ∃ l, C.FreestJustified l :=
  Freedom.exists_freestJustified h

/-! ### The composed order of decision -/

/-- **The order of decision always leaves a choice, stays within the paternalism rules where they can be met, and its last step
picks from what the cascade leaves** (`Contract.order_nonempty`, `Contract.order_justifiedWithin`,
`Contract.order_justified_of_none`, `Contract.decision_subset`, `Contract.decision_nonempty`). The paternalism rules
first; the veil within them; steps 1–5; step 6, majority weighted by standing among the voters affected, at the level
`j` that decides the task. With finitely many feasible laws, at least one: the laws step 6 keeps are a nonempty part of
what steps 1–5 leave; each is justified within the paternalism rules where some feasible law meets them, and justified by the veil
alone otherwise. -/
theorem order_of_decision (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (task : C.Task) (j : C.Level) (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.Decision I t bySurrender irreversible task j E).Nonempty ∧
      C.Decision I t bySurrender irreversible task j E ⊆ C.Order I t bySurrender irreversible ∧
      ∀ l ∈ C.Order I t bySurrender irreversible,
        ((C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty →
          C.JustifiedWithin (C.PaternalismRules I.toLiberties bySurrender irreversible) l) ∧
        (¬ (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty → C.Justified l) :=
  ⟨Contract.decision_nonempty I t bySurrender irreversible task j E hfin hne,
    Contract.decision_subset I t bySurrender irreversible task j E,
    fun _ hl => ⟨Contract.order_justifiedWithin hl, Contract.order_justified_of_none hl⟩⟩

/-- **The six steps of the cascade bind when they can** (`Contract.stepFloor_suffering`,
`Contract.stepFloor_freedom`, `Contract.filterOr_of_exists`, `Contract.stepFloor_floor`): of any base set `S` (the
laws the veil justifies, or the laws justified within the paternalism rules), if some law of `S` protects from suffering ex ante
(step 1, unweighted by standing), every law steps 1–5 keep does; if some law left by step 1 passes the strict freedom
weighing (step 2, in doubt freedom), every kept law does; if some law left by step 4 keeps every generation at or
above `t` (step 5), every kept law does; and every kept law is in `S`. Step 6 (`Contract.Decision`) then picks the
weighted Condorcet winner among them when there is one (`Contract.decision_eq_of_winner`). -/
theorem cascade_six_steps {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law}
    (hl : l ∈ Contract.stepFloor C I t S) :
    l ∈ S ∧ ((∃ l' ∈ S, C.ProtectsExAnte l') → C.ProtectsExAnte l) ∧
      ((∃ l' ∈ Contract.stepSuffering C S, C.WeighedFreedomStrict I.competent I.lift l') →
        C.WeighedFreedomStrict I.competent I.lift l) ∧
      ((∃ l' ∈ Contract.stepRights C I S, C.Floor t l') → C.Floor t l) :=
  ⟨Contract.stepFloor_subset I t S hl, fun h => Contract.stepFloor_suffering h hl,
    fun h => Contract.stepFloor_freedom h hl, fun h => Contract.stepFloor_floor h hl⟩

/-- **Step 6 picks the weighted Condorcet winner** (`Contract.decision_eq_of_winner`): if an admitted law beats every
other admitted law by a positive margin of standing among the voters affected, step 6 keeps it alone. -/
alias decision_eq_of_winner := Contract.decision_eq_of_winner

/-- **The cascade picks a deterring rule, never "never convict"** (`Lex.Criminal.DeterCase.never_not_justified`,
`Contract.cascade_justified`). Where conviction deters (`Deters`), the harm prevented is severe (`HarmSevere`) and the
rule pays for itself (`Pays`), the law that never convicts is not justified, so neither the cascade nor any step of it
admits it, whatever the residual choice. Every chooser. -/
theorem never_convict_not_in_cascade {R : Type} (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r)
    (hs : D.HarmSevere) (hp : D.Pays r) (I : Institutions C) (t : ℝ) : D.law D.never ∉ C.Cascade I t :=
  fun h => D.never_not_justified hd hs hp (Contract.cascade_justified h)

/-- **Bad actors a minority needs three actors** (`BadMinority.not_two`): with only two actors, G1 makes one of them
bad in each state, so G3 fails. The two-person models of the modules stay true and do not use G3. -/
alias badMinority_not_two := BadMinority.not_two

/-! ## 3. Markets: regulation limited to market failures -/

/-- **Regulation limited to market failures** (a free market economy with regulation limited to market failures;
`Lex.Markets.Justified.marketAfterRedistribution`, `Lex.Contract.Regulation.needs_failure`; every chooser).
Two halves, one chain.
- Under premises M1–M4 (no externalities, scarcity, nonsatiation, richness), convex and continuous preferences, and an
  allocation positive in every good, a justified law is, in every state, a free market after a redistribution of the
  starting endowments: a competitive equilibrium from endowments with the same totals. The redistribution corrects a
  market failure, the missing insurance before birth (behind the veil nobody can insure against the endowment they
  will be born with: `prebirth_insurance`).
- Every other regulation is justified only where a market fails: if the regulator is an actor (so by G it is bad
  with a positive chance), a captured regulation does strictly worse than the best attainable outcome `S*`, and no
  regulation does better, then a justified regulation needs the market's outcome `m` to fall short of `S*`. -/
theorem regulation_limited_to_market_failures [Fintype W.Being] [Nonempty W.Being] {G : Type} [Fintype G]
    {E : C.State → Markets.Economy W.Being G} {alloc : C.Law → C.State → W.Being → G → ℝ} {l : C.Law}
    (h : C.Justified l) (h1 : Markets.OwnBundle C E alloc) (h2 : Markets.Scarce C E alloc)
    (h3 : Markets.Nonsatiated C E) (h4 : Markets.Rich C E alloc) (hc : ∀ s b, Markets.ConvexPrefs ((E s).u b))
    (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y}) (hint : ∀ s b g, 0 < alloc l s b g)
    {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (hR : Contract.Regulation C Gr lf lr base m y) (hJ : C.Justified lr) (hlf : lf ∈ C.feasible)
    (hG : Gr.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar)
    (hcap : ∀ s, C.bad s r → y s < Sstar) :
    Markets.MarketAfterRedistribution C E alloc l ∧ m < Sstar :=
  ⟨Markets.Justified.marketAfterRedistribution h h1 h2 h3 h4 hc hcont hint,
    hR.needs_failure hJ hlf hG hr hle hcap⟩

/-- **The missing pre-birth insurance** (`Lex.MarketFailures.equalize_superior`; every chooser, a maximin-type chooser
strictly). A law that equalizes, in every state, the chance-weighted mean welfare of a group whose welfare differs, at
no cost to anyone outside it, is superior to the unequal law: the insurance against one's starting position that no
market can sell before birth. -/
theorem prebirth_insurance {Gr : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ Gr → C.welfare le s b = MarketFailures.mean C Gr lu s)
    (hout : ∀ s b, b ∉ Gr → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ Gr, C.welfare lu s b ≠ MarketFailures.mean C Gr lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

/-! ## 4. The cap rule on concentrated power -/

/-- The domains where a bad holder's harm is irreversible or catastrophic, which take the cautious end of the
justified range: armed and police force, and computation. -/
def Cautious (d : Domain) : Prop := d = .force ∨ d = .computational

/-- **The cap rule**. Among the caps the veil does not reject (`Lex.Concentration.CapLaws`, one
domain `K.d`), the rule picks `x`: in the force and computational domains the cautious end, the most deconcentrated
justified cap (at or below every justified cap); in the other domains the least restrictive justified cap (at or above
every justified cap), which is the cascade's freedom step applied to caps. Either way `x` is justified. -/
def CapRule {E : Concentration.Exposure C} (K : Concentration.CapLaws E) (x : ℝ) : Prop :=
  x ∈ K.grid ∧ C.Justified (K.law x) ∧
    (Cautious K.d → ∀ y ∈ K.grid, C.Justified (K.law y) → x ≤ y) ∧
    (¬ Cautious K.d → ∀ y ∈ K.grid, C.Justified (K.law y) → y ≤ x)

/-- **The cap rule is consistent with the veil: it always picks a justified cap.** Under the premises of
`Lex.Concentration.CapLaws.maximinCap_justified` (harm never negative, welfare in the bad state falling strictly as the
cap rises, a bad holder with positive chance, and the cap laws the only feasible laws), some cap meets the rule: the
most deconcentrated cap in a cautious domain (it is justified there), and the greatest justified cap elsewhere. -/
theorem capRule_exists {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ))
    (hp : 0 < E.p) (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) : ∃ x, CapRule K x := by
  classical
  have hm := Finset.min'_mem K.grid K.grid_nonempty
  have hmJ := K.maximinCap_justified hD hL hp only
  by_cases hc : Cautious K.d
  · exact ⟨_, hm, hmJ, fun _ y hy _ => Finset.min'_le K.grid y hy, fun h => absurd hc h⟩
  · set J := K.grid.filter fun y => C.Justified (K.law y)
    have hJne : J.Nonempty := ⟨_, Finset.mem_filter.2 ⟨hm, hmJ⟩⟩
    obtain ⟨hxg, hxJ⟩ := Finset.mem_filter.1 (J.max'_mem hJne)
    exact ⟨J.max' hJne, hxg, hxJ, fun h => absurd h hc,
      fun _ y hy hyJ => J.le_max' y (Finset.mem_filter.2 ⟨hy, hyJ⟩)⟩

/-- **Both ends of the justified range are justified** (`Lex.Concentration.CapLaws.maximinCap_justified`,
`Lex.Concentration.CapLaws.isGreatest_justified`). Under premise S (gains of scale do not fall as the cap rises, harm is
never negative), welfare in the bad state falling strictly as the cap rises, a chance `p` of a bad holder strictly
between 0 and 1, the cap laws the only feasible laws, and a unique utilitarian optimum: the most deconcentrated cap
(the maximin cap, the cautious end) is justified, and the veil's cap (the utilitarian cap, the least restrictive end)
is the greatest justified cap. So the cap rule never picks a cap the veil rejects, in any domain. -/
theorem capRule_ends_justified {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hP : Concentration.ScaleAndHarm K)
    (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : Concentration.lowCap (Concentration.capValue id E.p K.gain K.harm) K.grid K.grid_nonempty =
      K.utilCap) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) ∧
      IsGreatest {x | x ∈ K.grid ∧ C.Justified (K.law x)} K.utilCap :=
  ⟨K.maximinCap_justified hP.harm_nonneg hL hp only, K.isGreatest_justified hP hp hp1 only huniq⟩

/-- **The cap rule in a domain that is not cautious is the veil's cap**, under the premises of
`capRule_ends_justified`: the utilitarian cap is the greatest justified cap, so it meets the rule. -/
theorem capRule_utilCap {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hP : Concentration.ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : Concentration.lowCap (Concentration.capValue id E.p K.gain K.harm) K.grid K.grid_nonempty =
      K.utilCap)
    (hnc : ¬ Cautious K.d) : CapRule K K.utilCap := by
  obtain ⟨⟨hu, huJ⟩, hmax⟩ := K.isGreatest_justified hP hp hp1 only huniq
  exact ⟨hu, huJ, fun h => absurd h hnc, fun _ y hy hyJ => hmax ⟨hy, hyJ⟩⟩

/-- **The cap rule in a cautious domain is the maximin cap**, under the premises of `capRule_exists`. -/
theorem capRule_cautious {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ))
    (hp : 0 < E.p) (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) (hc : Cautious K.d) :
    CapRule K (K.grid.min' K.grid_nonempty) :=
  ⟨Finset.min'_mem K.grid K.grid_nonempty, K.maximinCap_justified hD hL hp only,
    fun _ y hy _ => Finset.min'_le K.grid y hy, fun h => absurd hc h⟩

/-! ## 5. Laws -/

/-- **No punishment without prior law** (`Lex.DueProcess.nulla_poena`; every chooser). If incentives act only through
the rules announced in advance (the institutions' `Announcements`, which `Sanctions` extends) and a sanction is a cost
to the sanctioned and nothing else, a justified law imposes no sanction beyond what its announced rules prescribe. -/
theorem nulla_poena {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} (h : C.Justified l) : ∀ s b, S.sanction l s b ≤ S.prescribed l s b :=
  DueProcess.nulla_poena hA hC h

/-! ## 6. The one transfers premise -/

/-- **The four transfer premises of the modules are one** (`Contract.Transfers.tu`, `Contract.Transfers.shareable`,
`Contract.Transfers.redistributable`): where every feasible law can be combined with every budget-balanced scheme of
lump-sum transfers within `G`, `Lex.MarketFailures`' TU, `Lex.IP`'s `Shareable` (with a state) and `Lex.Property`'s
`Redistributable` (for every feasible law) hold; `Lex.Contracts`' `Compensable` holds for every pair
(`Contract.Transfers.compensable`). -/
theorem transfers_unify {G : Finset W.Being} (h : C.Transfers G) [Nonempty C.State] :
    C.TU G ∧ C.Shareable G ∧ ∀ l ∈ C.feasible, C.Redistributable G l :=
  ⟨h.tu, h.shareable, fun _ hl => h.redistributable hl⟩

/-! ## 7. The chapters' headline laws

Each is the module theorem, cited by name (an alias), with its premises and choosers as the module states them. -/

/-! ### Constitution: votes -/

/-- May's theorem (`Lex.Majority.may`). -/
alias const_may := Majority.may
/-- Weighted majority characterized by counting standing (`Lex.Majority.weighted_may`). -/
alias const_weighted_may := Majority.weighted_may
/-- Rae–Taylor behind the veil: every chooser weakly prefers majority weighted by standing (`Lex.Majority.core_veil_majority`). -/
alias const_veil_majority := Majority.core_veil_majority
/-- Arrow's theorem (`Lex.Arrow.arrow`). -/
alias const_arrow := Arrow.arrow
/-- Black's median voter theorem (`Lex.Arrow.black`). -/
alias const_black := Arrow.black
/-- Gibbard–Satterthwaite (`Lex.Arrow.gibbard_satterthwaite`). -/
alias const_gibbard_satterthwaite := Arrow.gibbard_satterthwaite
/-- No rule is Pareto, IIA and standing-respecting (`Lex.WeightedVoting.weighted_impossibility`). -/
alias const_weighted_impossibility := WeightedVoting.weighted_impossibility
/-- Weighted majority never cycles on single-peaked profiles (`Lex.WeightedVoting.wmaj_trans_sp`). -/
alias const_weighted_single_peaked := WeightedVoting.wmaj_trans_sp
/-- The weighted median is the unique Condorcet winner (`Lex.WeightedVoting.weighted_black`). -/
alias const_weighted_black := WeightedVoting.weighted_black

/-! ### Constitution: supermajorities -/

/-- The optimal quota with equal standing (`Lex.Supermajority.optimal_iff`). -/
alias const_optimal_quota := Supermajority.optimal_iff
/-- Entrenchment with equal standing (`Lex.Supermajority.QuotaVote.entrenchment`). -/
alias const_entrenchment := Supermajority.QuotaVote.entrenchment
/-- The upper band with weights: a quota law is justified iff it passes only strictly above `a/(a+b)` of the standing
cast and always at unanimity (`Lex.WeightedSupermajority.WVote.justified_iff`). -/
alias const_weighted_band := WeightedSupermajority.WVote.justified_iff
/-- Entrenchment with weights (`Lex.WeightedSupermajority.WVote.entrenchment_iff`). -/
alias const_weighted_entrenchment := WeightedSupermajority.WVote.entrenchment_iff
/-- Unamendable provisions with weights (`Lex.WeightedSupermajority.WVote.unamendable`). -/
alias const_unamendable := WeightedSupermajority.WVote.unamendable
/-- The duty to act with weights (`Lex.WeightedSupermajority.WVote.duty_to_act`). -/
alias const_duty_to_act := WeightedSupermajority.WVote.duty_to_act
/-- The status quo is a label (`Lex.WeightedSupermajority.cost_relabel`). -/
alias const_status_quo_label := WeightedSupermajority.cost_relabel

/-! ### Constitution: accountability, representation, catastrophe, speech, the international order -/

/-- Term limits (`Lex.Accountability.limit_iff`). -/
alias const_term_limits := Accountability.limit_iff
/-- Emergency powers lapse at the optimal sunset (`Lex.Accountability.sunset_optimal`). -/
alias const_sunset := Accountability.sunset_optimal
/-- The voiceless and the electorate: the veil rejects taking from the voiceless exactly when the loss, at their
weight, is at least the gain (`Lex.Representation.TwoGroup.superior_iff`). -/
alias const_voiceless := Representation.TwoGroup.superior_iff
/-- Cautious caps for recurring irreversible hazards (`Lex.Catastrophe.CatLaws.justified_iff`). -/
alias const_catastrophe_caps := Catastrophe.CatLaws.justified_iff
/-- Blackwell: censorship as a garbling harms decision-makers (`Lex.Speech.blackwell`). -/
alias const_blackwell := Speech.blackwell
/-- A justified law suppresses speech only to protect specific directly harmed beings (`Lex.Speech.speech_boundary`). -/
alias const_speech_boundary := Speech.speech_boundary
/-- Privacy: control of one's information (`Lex.Speech.privacy_superior`). -/
alias const_privacy := Speech.privacy_superior
/-- One veil over birthplace: borders do not change the veil's verdict (`Lex.International.veil_ignores_borders`). -/
alias intl_one_veil := International.veil_ignores_borders
/-- Trade with compensation (`Lex.International.TradeLaws.not_justified`). -/
alias intl_trade := International.TradeLaws.not_justified
/-- Global public goods: unenforced treaties are not justified (`Lex.International.ClimateLaws.not_justified`). -/
alias intl_climate := International.ClimateLaws.not_justified
/-- Collective security: war is not justified (`Lex.International.War.not_justified`). -/
alias intl_war := International.War.not_justified
/-- Colonies decide at the site (`Lex.International.Justified.decides_at_site`). -/
alias intl_colonies := International.Justified.decides_at_site

/-! ### Courts -/

/-- A court reform is preferred iff its expected cost is at most the expected harm it prevents
(`Lex.Courts.Reform.prefers_iff`). -/
alias courts_reform := Courts.Reform.prefers_iff
/-- Judicial independence: insulation is superior (`Lex.Courts.insulation_superior`). -/
alias courts_independence := Courts.insulation_superior
/-- Counsel funded from general revenue (`Lex.Courts.progressive_needed`). -/
alias courts_legal_aid := Courts.progressive_needed
/-- Layers of review and bench sizes: `n` rungs justified iff `n ≥ min(k, K)` (`Lex.Courts.Ladder.justified_iff`). -/
alias courts_ladder := Courts.Ladder.justified_iff

/-! ### Civil law -/

/-- Enforcing promises beats non-enforcement (`Lex.Contracts.not_justified_no_enforcement`). -/
alias civil_enforcement := Contracts.not_justified_no_enforcement
/-- Efficient breach under expectation damages (`Lex.Contracts.efficient_breach`). -/
alias civil_efficient_breach := Contracts.efficient_breach
/-- Fraud and duress make contracts voidable (`Lex.Contracts.ConsentDefect.not_justified`). -/
alias civil_consent := Contracts.ConsentDefect.not_justified
/-- No compelled personal service (`Lex.Contracts.Surrender.not_justified`). -/
alias civil_no_compelled_service := Contracts.Surrender.not_justified
/-- The Hand rule (`Lex.Torts.hand_rule`). -/
alias civil_hand_rule := Torts.hand_rule
/-- Controller strict liability with insurance for AIs and robots (`Lex.Torts.controller_superior`). -/
alias civil_controller_liability := Torts.controller_superior
/-- Commons: quotas beat open access (`Lex.Property.quotas_superior`). -/
alias civil_commons := Property.quotas_superior
/-- Trusteeship of exhaustible resources across generations (`Lex.Property.trusteeship_superior`). -/
alias civil_trusteeship := Property.trusteeship_superior
/-- Takings with compensation (`Lex.Property.compensation_superior`). -/
alias civil_takings := Property.compensation_superior
/-- Intellectual property: a term too short to induce creation is rejected (`Lex.IP.OneWork.insufficient_not_justified`). -/
alias civil_ip_term := IP.OneWork.insufficient_not_justified
/-- Harmless non-rival uses are free (`Lex.IP.HarmlessUse.not_justified`). -/
alias civil_ip_fair_use := IP.HarmlessUse.not_justified
/-- AI-made works judged by need, not kind (`Lex.IP.PolicyFamily.justified_kind_blind`). -/
alias civil_ip_kind_blind := IP.PolicyFamily.justified_kind_blind
/-- No tort shield (`Lex.Corporations.tortShield_not_justified`). -/
alias civil_no_tort_shield := Corporations.tortShield_not_justified
/-- Entities have no standing of their own (`Lex.Corporations.entityRight_rejected`). -/
alias civil_no_entity_standing := Corporations.entityRight_rejected
/-- Entities under common control count as one (`Lex.Corporations.BadHands.commonControl_justified_iff`). -/
alias civil_common_control := Corporations.BadHands.commonControl_justified_iff

/-! ### Criminal law -/

/-- With deterrence, a conviction rule is superior to never convicting (`Lex.Criminal.DeterCase.superior`). -/
alias crim_deterrence := Criminal.DeterCase.superior
/-- Never convicting is not justified (`Lex.Criminal.DeterCase.never_not_justified`). -/
alias crim_never_convict := Criminal.DeterCase.never_not_justified

/-! ### Markets, finance and dangerous capabilities -/

/-- Deposit insurance (`Lex.Finance.deposits_insure`). -/
alias fin_deposit_insurance := Finance.deposits_insure
/-- With a guarantee, the self-interested depositor waits (`Lex.Finance.selfish_waits_guaranteed`). -/
alias fin_no_run := Finance.selfish_waits_guaranteed
/-- A guarantee alone is not justified (`Lex.Finance.guarantee_alone_not_justified`). -/
alias fin_guarantee_alone := Finance.guarantee_alone_not_justified
/-- The package: guarantee with capital requirements (`Lex.Finance.package`). -/
alias fin_package := Finance.package
/-- Systemic risk: too concentrated (`Lex.Finance.Systemic.too_concentrated`). -/
alias fin_systemic := Finance.Systemic.too_concentrated
/-- Money: the monetary rule (`Lex.Finance.Monetary.superior`). -/
alias fin_money := Finance.Monetary.superior
/-- Dangerous capabilities: the boundary between ex ante control and liability (`Lex.Bottlenecks.boundary`). -/
alias bott_boundary := Bottlenecks.boundary
/-- Control beats liability over the long run (`Lex.Bottlenecks.control_superior_longrun`). -/
alias bott_control_longrun := Bottlenecks.control_superior_longrun
/-- Control at bottlenecks (`Lex.Bottlenecks.bottleneck_superior`). -/
alias bott_bottleneck := Bottlenecks.bottleneck_superior
/-- Independent verifiers (`Lex.Bottlenecks.verifier_superior`). -/
alias bott_verifier := Bottlenecks.verifier_superior
/-- Prohibition fails the cascade (`Lex.Bottlenecks.prohibition_out_of_cascade`). -/
alias bott_prohibition := Bottlenecks.prohibition_out_of_cascade
/-- The capability rule, kind-blind (`Lex.Bottlenecks.capability_rule_superior`). -/
alias bott_capability_rule := Bottlenecks.capability_rule_superior

/-! ### Recurring irreversible hazards: verification against prohibition over generations (`Lex.LongRun`)

Article M34(4) and the Note to Article M31. Verification gives `g = v - c` before a catastrophe and `w = v - H` after
one; prohibition gives `z = v - V`. `q n` is the chance that a position of generation `n` lives after a catastrophe. -/

/-- Leaks that do not die out (`q n → 1`), a continuing future and a catastrophe worse than prohibition (`H > V`):
prohibition is superior to verification, for every chooser (`Lex.LongRun.prohibition_superior`). -/
alias longrun_prohibition_superior := LongRun.prohibition_superior
/-- Then verification is not justified wherever prohibition is feasible, for every chooser
(`Lex.LongRun.verification_not_justified`). -/
alias longrun_verification_not_justified := LongRun.verification_not_justified
/-- The threshold for an irreversible hazard with `q n → Q` in a continuing future: if `V < (1 - Q) c + Q H`,
prohibition is superior (every chooser); if `(1 - Q) c + Q H < V`, it is not, and the utilitarian prefers
verification (`Lex.LongRun.threshold`). -/
alias longrun_threshold := LongRun.threshold
/-- Exactly: the chance of ever having a catastrophe tends to one iff for every value `V > 0` and every harm `H > V`
every chooser comes to prefer prohibition (`Lex.LongRun.recurs_iff`). -/
alias longrun_recurs_iff := LongRun.recurs_iff
/-- At the level of leaks: under independent leaks below one, `∑ ε n = ∞` iff every chooser comes to prefer
prohibition for every harm worse than the capability's loss (`Lex.LongRun.leaks_threshold_iff`). -/
alias longrun_leaks_threshold_iff := LongRun.leaks_threshold_iff
/-- With the two laws on offer, verification is justified when its leaks (any dependence) are summable and
`(1 - E) c + E H < V` with `E = ∑ ε n` (`Lex.LongRun.justified_of_summable`; the utilitarian blocks prohibition). -/
alias longrun_justified_of_summable := LongRun.justified_of_summable
/-- With leaks that die out and `(1 - Q) c + Q H < V`, the cascade (steps 1–5) keeps verification, not
prohibition, whenever some law left by step 1 passes the strict freedom step (`Lex.LongRun.prohibition_out_of_cascade`;
utilitarian weighing, as the freedom step is). -/
alias longrun_prohibition_out_of_cascade := LongRun.prohibition_out_of_cascade
/-- The strict form: at a tie, `(1 - Q) c + Q H = V`, the cascade's strict freedom step still keeps verification, not
prohibition ("in doubt, freedom"; `Lex.LongRun.prohibition_out_of_cascade_of_le`). -/
alias longrun_prohibition_out_of_cascade_of_le := LongRun.prohibition_out_of_cascade_of_le

/-! ### Tax -/

/-- A distorting mix of bases is not justified (`Lex.Tax.distorting_mix_not_justified`). -/
alias tax_base_order := Tax.distorting_mix_not_justified
/-- No distortion of the highest type (`Lex.Tax.highest_type_undistorted`; no zero top rate is derived). -/
alias tax_highest_type := Tax.highest_type_undistorted
/-- A consumption tax beats a capital-income tax (`Lex.Tax.consumption_tax_better`). -/
alias tax_consumption := Tax.consumption_tax_better
/-- Atkinson–Stiglitz (`Lex.Tax.atkinson_stiglitz`). -/
alias tax_atkinson_stiglitz := Tax.atkinson_stiglitz
/-- Tax competition: coordination beats the race to the bottom (`Lex.Tax.coordinated_beats_race`). -/
alias tax_coordination := Tax.coordinated_beats_race

/-! ### The later choices at work in the modules -/

/-- Bad actors a minority (G3) makes a majority of judges more reliable than one (`Lex.Majority.jury_strictMono_of_badMinority`). -/
alias g3_jury := Majority.jury_strictMono_of_badMinority
/-- Bench sizes under G3 (`Lex.Courts.bench_size_of_badMinority`). -/
alias g3_bench := Courts.bench_size_of_badMinority
/-- Review by panels helps under G3 (`Lex.Courts.panel_review_helps_of_badMinority`). -/
alias g3_panels := Courts.panel_review_helps_of_badMinority
/-- The jury identity of the courts chapter, discharged from `Lex.Majority` (`Lex.Courts.juryLaw_jury`). -/
alias courts_jury_identity := Courts.juryLaw_jury
/-- Arrow with weights, unconditional: no rule is Pareto, IIA and standing-respecting with three alternatives
(`Lex.WeightedVoting.weighted_impossibility_three`, `ArrowHolds` discharged by `Lex.Arrow.arrow`). -/
alias const_weighted_impossibility_three := WeightedVoting.weighted_impossibility_three
/-- Disapproval is not harm: conduct that costs others only disapproval is self-regarding
(`Lex.Criminal.selfRegarding_of_disapproval`). -/
alias crim_disapproval := Criminal.selfRegarding_of_disapproval
/-- A reversible commitment (exit with damages) meets the rule against irreversible surrender; an irreversible surrender breaks it
(`Lex.Contracts.Surrender.reversible_ok`). -/
alias civil_reversible_ok := Contracts.Surrender.reversible_ok
/-- Under the cascade's strict freedom step, speech is restricted only where the protection strictly exceeds the bar
(`Lex.Speech.cascade_censor_bar_strict`). -/
alias const_speech_cascade := Speech.cascade_censor_bar_strict
/-- Under the cascade's strict freedom step, movement is restricted only where protection strictly exceeds the
mover's gain: a tie goes to free movement (`Lex.International.cascade_movement_strict`). -/
alias intl_movement_cascade := International.cascade_movement_strict
/-- The responsive part of bequests is taxed at no more than one half (`Lex.Tax.responsive_rate_le_half`). -/
alias tax_responsive_half := Tax.responsive_rate_le_half
/-- Copies under common control are bad together, which is why checks count them as one
(`Lex.Corporations.LineageControl.same_bad`). -/
alias civil_common_control_bad := Corporations.LineageControl.same_bad


/-! ## 8. The order of decision with a list of priority rules, and the shared tools -/

/-- **The order of decision with three priority rules** (`Contract.OrderL`, `Contract.DecisionL`, `Contract.TRules`). The priority rules
in rank order (the paternalism rules, the rule against torture, the rule against killing an innocent to
save others), the veil within what they leave, steps 1–5 of the cascade, and step 6, majority weighted
by standing among the voters affected at the level `j`.
- With finitely many feasible laws, at least one, step 6 keeps a nonempty part of what steps 1–5 leave.
- Where some feasible law meets all three rules, every admitted law meets them and is justified within them (no
  feasible law meeting them all is superior to it).
- Where the veil already derives both bans (every law the paternalism rules leave that permits torture is beaten by one
  they leave that does not, as `Lex.PersonalRights` derives above the torture bound; and every law the first two rules
  leave that kills an innocent is beaten by one they leave that does not, as `Lex.Defences` derives above the abuse
  bound), the order is the one-rule order (`Contract.Order`): the two rules bind only where their derivations fail. -/
theorem order_of_decision_rules (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop) (task : C.Task)
    (j : C.Level) (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.DecisionL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) task j E).Nonempty ∧
      C.DecisionL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) task j E ⊆
        C.OrderL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) ∧
      ((∃ l' ∈ C.feasible, l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
          ¬ kills l') →
        ∀ l ∈ C.OrderL I t (C.TRules I.toLiberties bySurrender irreversible permits kills),
          l ∈ C.PaternalismRules I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧ ¬ kills l ∧
            C.JustifiedWithin {l | ∀ R ∈ C.TRules I.toLiberties bySurrender irreversible permits kills, l ∈ R} l) ∧
      ((∀ l ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], permits l →
          ∃ l' ∈ C.ruleBase [C.PaternalismRules I.toLiberties bySurrender irreversible], ¬ permits l' ∧
            C.Superior l' l) →
        (∀ l ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), kills l →
          ∃ l' ∈ C.ruleBase (C.TRulesV4 I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧
            C.Superior l' l) →
        C.OrderL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) =
          C.Order I t bySurrender irreversible) := by
  refine ⟨Contract.decisionL_nonempty I t _ task j E hfin hne, Contract.decisionL_subset I t _ task j E,
    fun hex l hl => ⟨(Contract.orderL_tRules_mem hl hex).1, (Contract.orderL_tRules_mem hl hex).2.1,
      (Contract.orderL_tRules_mem hl hex).2.2, ?_⟩,
    Contract.orderL_tRules_eq_order I t bySurrender irreversible permits kills⟩
  obtain ⟨l', hl', h1, h2, h3⟩ := hex
  refine Contract.orderL_justifiedWithin hl ⟨l', hl', fun R hR => ?_⟩
  simp only [Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

/-- **The order with the paternalism rules alone (`Contract.Order`) is the one-rule case** of the order with a list of priority rules (`Contract.orderL_single`). -/
alias order_one_rule := Contract.orderL_single
/-- **A rule the veil already derives changes nothing** in the order of decision (`Contract.orderL_append_of_dominated`). -/
alias order_rule_dominated := Contract.orderL_append_of_dominated
/-- **Article 61 with a list of rules**: a law Pareto-worse than a feasible law meeting every rule is never admitted,
whatever majority adopts it (`Contract.not_mem_orderL_of_better`). -/
alias void_whatever_majority := Contract.not_mem_orderL_of_better
/-- **The order of decision in the core's model**, with all three priority rules, admits exactly the good law
(`Lex.Model.orderL_eq`). -/
alias model_orderL := Model.orderL_eq

/-- **The victims' fund inside the contract** (`Lex.Fund`): whatever the split of a fine between victim
and fund, the taxpayers' total levy is the harm less the fine (`Fund.levy_eq_of_split`). -/
alias fund_levy_eq := Fund.levy_eq_of_split
/-- **The split changes no being's welfare** (inside the veil; `Fund.welfare_eq_of_split`): an accounting
DEFAULT. -/
alias fund_split_neutral := Fund.welfare_eq_of_split
/-- **Collective offices** (`Lex.Bodies`): one holder is a body of one, and with single holders checks by bodies under
separate control are the checks with common control (`Bodies.checkedBodies_ofHolders_iff`). -/
alias bodies_checks := Bodies.checkedBodies_ofHolders_iff
/-- **Recusal inside a body never raises its chance of error** (`Bodies.errChance_recuse_le`). -/
alias bodies_recusal := Bodies.errChance_recuse_le
/-- **Step 6 is a head count among voters of equal standing**: integer utilities ordering the laws as expected welfare
does give a head-count majority exactly when the standing-weighted margin is positive (`Contract.beats_iff_margin_pos`). -/
alias step5_head_count := Contract.beats_iff_margin_pos
/-- **A certainty equivalent behind the veil** (Jensen with `superior_of_expect`; `Contract.superior_of_certain`). -/
alias certainty_equivalent := Contract.superior_of_certain
/-- **Full insurance is superior for every chooser** (`Contract.superior_of_fullInsurance`, the core form of
`Lex.Torts.full_insurance_superior`). -/
alias full_insurance := Contract.superior_of_fullInsurance
/-- **Insurance at one's own fair price is a stop-loss cut** (`Contract.Fair.toCut`): `Fair`, `Cut` and full insurance
are one argument. -/
alias fair_is_cut := Contract.Fair.toCut
/-- **A regressive move is banded at one level** (`Contract.regressive_iff_banded`); every chooser follows the
utilitarian on a banded move (`Contract.superior_of_banded`). -/
alias regressive_banded := Contract.regressive_iff_banded
/-- **Deep losses decide for every chooser** (`Contract.superior_of_banded`). -/
alias banded_superior := Contract.superior_of_banded
/-- **The smallest able level exists** where "smaller" is well founded (`Contract.exists_decides`). -/
alias smallest_able_level := Contract.exists_decides
/-- **A life event keeps a lineage's standing** across worlds with a common unit (`Lex.LifeEvent.keeps_standing`). -/
alias life_event_keeps_standing := LifeEvent.keeps_standing
/-- **G3 from one bad actor per state**, for every contract with at least three actors (`BadMinority.of_unique`). -/
alias g3_of_unique := BadMinority.of_unique
/-- **Waste is rejected given transfers** (every chooser; `Contract.Waste.not_justified`). -/
alias waste_rejected := Contract.Waste.not_justified
/-- **A pool someone needs is superior** (every chooser weakly, the cautious strictly; `Contract.Pool.superior`). -/
alias pool_superior := Contract.Pool.superior
/-- **Harm in bad hands is rejected** (every chooser; `Contract.HarmInBadHands.not_justified`). -/
alias harm_in_bad_hands := Contract.HarmInBadHands.not_justified
/-- **Same conduct, heavier sanctions: not justified** (every chooser; `Contract.Ledger.not_justified_of_same_conduct`). -/
alias same_conduct_heavier_sanction := Contract.Ledger.not_justified_of_same_conduct

/-! ## 9. The first group of modules and Lex.Simplicity: the chapters' new headline laws

One headline theorem per module, cited by alias; each holds under the premises its module states. -/

/-- **Lex.Lineages: no being with standing is property** (Const. Art. 14; every chooser). Under premise H (harm in bad
hands, `Contract.HarmInBadHands`), a law that lets a being with standing be owned is not justified: a bad owner harms
the owned being, and a contract it can leave gives the owner all the veil counts (`Lex.Lineages.ownership_rejected`). -/
alias lineages_no_property := Lineages.ownership_rejected

/-- **Lex.Evidence: the civil standard of proof is the preponderance of the evidence** (every chooser). With symmetric
stakes a civil rule is justified exactly when it agrees with the preponderance rule on all evidence that is not a tie
(`Lex.Evidence.CivilTrial.justified_iff_prep`). -/
alias evidence_preponderance := Evidence.CivilTrial.justified_iff_prep

/-- **Lex.CriminalGeneral: no analogy to the actor's detriment** (every chooser; announced rules and sanctions that
only cost). A justified law never sanctions conduct its announced rules do not cover (`Lex.CriminalGeneral.no_analogy`;
GG 103(2), StGB 1, CP 111-3). -/
alias crimgen_no_analogy := CriminalGeneral.no_analogy

/-- **Lex.Family: child support up to the parent's means** (every chooser weakly, a cautious chooser strictly; the
utilitarian is indifferent to a pure transfer). Behind the veil one may be the child: support that never takes the
parent below where the unsupported child was is superior to none (`Lex.Family.child_support`). -/
alias family_child_support := Family.child_support

/-- **Lex.Family, unions: barring a union that harms no one outside it, beyond disapproval, is not justified,
whatever the partners' kinds, sexes or number** (every chooser; `Contract.Harmless.not_justified`, moved to the core
from Lex.Family). -/
alias family_union_bar := Contract.Harmless.not_justified

/-- **Lex.Insolvency: the creditors' bargain** (every chooser weakly, a cautious chooser strictly). Individual
enforcement against an insolvent debtor is not justified where a collective proceeding with a stay is feasible and a
race can leave some creditor below its pro-rata share (`Lex.Insolvency.Race.not_justified`). -/
alias insolvency_stay := Insolvency.Race.not_justified

/-- **Lex.ThreeActors: the bench size from G3 alone** (every chooser). In the G3 bench model a judge's competence is
its chance of being good, `2/3`, and the bench of three is justified, the single judge not
(`Lex.ThreeActors.Courts3.model_bench_G3`). -/
alias three_bench_G3 := ThreeActors.Courts3.model_bench_G3

/-- **Lex.Organs: immunity for votes and speech, and only for them** (every chooser weakly, the
utilitarian strictly). The law with immunity for votes only is superior both to no immunity and to immunity from the
criminal law (`Lex.Organs.votes_only`). -/
alias organs_votes_only := Organs.votes_only

/-- **Lex.Organs, second chambers** (utilitarian): a veto over ordinary laws with equal stakes and any
delay is never superior to doing without it (`Lex.Checks.Chamber.equal_stakes_not_superior`, moved to Lex.Checks). -/
alias organs_second_chamber := Checks.Chamber.equal_stakes_not_superior

/-- **Lex.Organs, step 6**: weighted pairwise majority with voters weighted by their chances is a positive
standing-weighted margin (`Lex.Organs.wmaj_iff_margin`). -/
alias organs_wmaj_margin := Organs.wmaj_iff_margin

/-- **Lex.Insurance: the mandatory community-rated basic policy** (every chooser weakly, a cautious
chooser strictly, the utilitarian indifferent at the fair level). It pools the rated law: superior, and the law
without it not justified (`Lex.Insurance.mandate_superior`). -/
alias insurance_mandate := Insurance.mandate_superior

/-- **Lex.PersonalRights: "never torture" above the torture bound** (every chooser, deep losses). If the
officials' chance of being bad exceeds `tortureBound`, the rule "never" is superior to the standard
(`Lex.PersonalRights.torture_rule_superior`). -/
alias personal_torture := PersonalRights.torture_rule_superior

/-- **Lex.PersonalRights: the torture rule in the order of decision** (every chooser). Where the ban is
derived, the order with the version-4 list of two rules (`Contract.TRulesV4`) is the one-rule order: the absolute rule binds only where
the derivation fails (`Lex.PersonalRights.torture_rule_order`). -/
alias personal_torture_order := PersonalRights.torture_rule_order

/-- **Lex.CriminalProcedure: one trial** (every chooser, under `Severe`). Retrial until conviction is not
justified wherever the record "acquitted, then convicted" has a posterior below `t*`
(`Lex.CriminalProcedure.retry_not_justified`). -/
alias crimproc_one_trial := CriminalProcedure.retry_not_justified

/-- **Lex.Litigation: fees that leave suits mismatched are rejected** (every chooser, given transfers). A filing fee
that leads some case of positive weight to be decided against its social value is not justified where the corrective
fee is feasible (`Lex.Litigation.suit_fee_not_justified`). -/
alias litigation_fees := Litigation.suit_fee_not_justified

/-- **Lex.Sanctions: irreversible sanctions abolished** (every chooser weakly, the utilitarian
strictly). Under the risk of wrongful conviction a reversible sanction of equal deterrence is superior to an
irreversible one (`Lex.Sanctions.ErrorSanction.superior`). -/
alias sanctions_reversible := Sanctions.ErrorSanction.superior

/-- **Lex.Sanctions: the split of fines is an accounting rule, inside the veil** (every chooser). With the
victims' fund in the contract (`Lex.Fund`), two laws that differ only in the split are justified together
(`Lex.Sanctions.split_justified_iff`). -/
alias sanctions_fund_split := Sanctions.split_justified_iff

/-- **Lex.Simplicity: unnecessary complexity is never justified** (every chooser; no premise; a corollary of P6)
(`Lex.Simplicity.unnecessary_complexity_never_justified`). -/
alias simplicity_unnecessary := Simplicity.unnecessary_complexity_never_justified

/-! ## 10. Repairs and open items closed -/

/-- **Three actors, G3: the market failures of Model A** (every chooser): with one bad being per state among three,
laissez-faire under the externality is not justified, as in the two-state model it supersedes
(`Lex.MarketFailures.Models.modelA3_laissezFaire_not_justified`). -/
alias g3_market_failure := MarketFailures.Models.modelA3_laissezFaire_not_justified

/-- **Three actors, G3: the veil chooses the least sanction that deters** (Lex.Proportionality, Part B with three
persons; `Lex.Proportionality.Setting.veil_chooses_least3`). -/
alias g3_least_sanction := Proportionality.Setting.veil_chooses_least3

/-- **Three actors, G3: elections need a standard someone will meet** (Lex.Accountability, model A4 with three
individuals): where the incentive condition fails, appointment for life is superior to elections for every chooser,
and elections are not justified (`Lex.Accountability.A4_elect_not_justified3`). -/
alias g3_elections := Accountability.A4_elect_not_justified3

/-- **The checked veto with fallible review** (every chooser, exact): the reviewed veto beats
unbounded majority exactly when the expected losses it leaves, weighted, are at most the loss majority imposes
(`Lex.Representation.reviewed_vs_majority`). -/
alias review_fallible_veto := Representation.reviewed_vs_majority

/-- **E4 for good with the tangent read per generation** (every chooser): persons and animals may
share a generation and the environment may regrow at its present state
(`Lex.Environment.justified_protectsEnvForGood_genM`). -/
alias e4_environment_genM := Environment.justified_protectsEnvForGood_genM

/-- **A life event keeps standing** without a normalization hypothesis (Lex.Lineages with the core's `LifeEvent`;
`Lex.Lineages.fork_keeps_standing_of_event`). -/
alias lineages_fork_event := Lineages.fork_keeps_standing_of_event

/-- **An emancipated copy: common control for checks, its own controller for liability**
(`Lex.Lineages.emancipated_same_not_owner`, with the core's `Control.SameOwner`). -/
alias lineages_emancipated := Lineages.emancipated_same_not_owner

/-- **One shared light delay**: International's light delay is Subsidiarity's `Delay`
(`Lex.International.lightDelay_iff_delay`). -/
alias intl_light_delay := International.lightDelay_iff_delay

/-! ## 11. Three rules above the veil, the open class of kinds, and shared tools -/

/-- **The rule against killing an innocent binds only where its derivation fails**: where every law the
paternalism and torture rules leave that kills an innocent to save others is beaten by one they leave that does not,
the order with all three rules is the order with the first two (`Contract.orderL_tRules_eq_v4`). -/
alias order_sacrifice_dominated := Contract.orderL_tRules_eq_v4

/-- **Both rules beside the paternalism rules bind only where their derivations fail**: the order with all three
rules is then the one-rule order (`Contract.orderL_tRules_eq_order`). -/
alias order_three_rules_dominated := Contract.orderL_tRules_eq_order

/-- **All three rules bind when they can** (`Contract.orderL_tRules_mem`). -/
alias order_three_rules_bind := Contract.orderL_tRules_mem

/-- **The open class of kinds is conservative** : over a core contract, the open form's
veil justifies exactly the laws the core's veil justifies (`OpenVeil.justified_ofContract`). -/
alias open_kinds_conservative := OpenVeil.justified_ofContract

/-- **The rule by kind for the listed kinds**: in an open world an animal of the listed kind has less
standing than an individual (`OpenWorld.listed_animal_lower`); individuals, AIs and merged beings are equal
(`OpenWorld.listed_persons_equal`). -/
alias open_listed_animal_lower := OpenWorld.listed_animal_lower

/-- **A kind outside the listed kinds holds standing by capacity class** (`OpenWorld.unlisted_by_class`). -/
alias open_unlisted_by_class := OpenWorld.unlisted_by_class

/-- **The one hidden-ability argument** (every chooser): under the hidden-ability premise, a law whose allocation an
admissible allocation improves for some type and worsens for none is not justified (`HiddenAbility.not_justified`). -/
alias hidden_ability := HiddenAbility.not_justified

/-- **Step 1 is lexical over goods for an animal** (every weighting): a law an animal could be relieved
of never passes the cascade (`Contract.Relieves.not_mem_cascade`, moved to the core from Lex.Animals). -/
alias relief_step0 := Contract.Relieves.not_mem_cascade

/-- **A shift within a pair is rejected** (every chooser weakly, the utilitarian strictly; `Contract.PairShift.superior`,
moved to the core from Lex.Defences). -/
alias pair_shift := Contract.PairShift.superior

/-- **A curtailment that harms another when lifted stands under the rule against hard paternalism** (`Contract.stands_of_harm`, from
Lex.ContractsII; `mandate_stands` is the case of another being). -/
alias curtailment_stands := Contract.stands_of_harm

/-- **The cascade's freedom step implies the rule against hard paternalism** (`Contract.exAnteFreedomStrict_of_weighed`,
from Lex.SocialInsurance). -/
alias freedom_step_rule := Contract.exAnteFreedomStrict_of_weighed

/-- **A loss repeated in infinitely many later generations outweighs any finite gain** (the utilitarian; no discount by
date; `Contract.netGain_eventually_neg`, from Lex.SocialInsurance). -/
alias later_losses_outweigh := Contract.netGain_eventually_neg

/-- **The only exact standing rules are the veil's own weights** (`Contract.exact_iff_proportional`, from
Lex.Standing). -/
alias standing_exact := Contract.exact_iff_proportional

/-- **Where only animals can lose, the adopted weighting decides** (`Weighting.weighting_decides`, from Lex.Standing). -/
alias weighting_decides := Weighting.weighting_decides

/-- **The veil keeps the larger surplus and shares it by transfers** (every chooser;
`Contract.Transfers.not_justified_of_surplus`, from Lex.Employment). -/
alias surplus_shared := Contract.Transfers.not_justified_of_surplus

/-- **No rate beyond the revenue peak** (Const. Art. 131(1) as a core theorem; every chooser;
`Contract.Justified.not_past_peak`, from Lex.TaxBases). -/
alias rate_not_past_peak := Contract.Justified.not_past_peak

/-- **The quasi-option value is never negative** (one for Lex.CostBenefit and Lex.Animals; `Lex.qov_nonneg`). -/
alias quasi_option_value := qov_nonneg

/-- **The cheaper default between two parties is chosen, given transfers** (every chooser;
`Contract.JointCost.not_justified`, from Lex.ContractsII). -/
alias joint_cost_default := Contract.JointCost.not_justified

/-- **The utilitarian's ledger of a shift between two groups** (`Contract.Shift.netGain_eq`, from Lex.PublicDebt). -/
alias shift_ledger := Contract.Shift.netGain_eq

/-! ## 12. The second group: one headline theorem per module -/

/-- **Lex.Animals: a permit for cruelty fails step 1, whatever the gain** (every weighting). If a
feasible law relieves the animal of the suffering a law permits, the permitting law does not protect ex ante
(`Lex.Animals.cruelty_fails_step0`). -/
alias animals_cruelty_step0 := Animals.cruelty_fails_step0

/-- **Lex.Animals: an animal's life at its standing** (every chooser for "⇐", exact for the utilitarian):
the sparing law is superior to a killing law exactly when the gainers' weighted gain is at most the animal's weighted
loss (`Lex.Animals.killing_weighed_at_standing`). -/
alias animals_life_at_standing := Animals.killing_weighed_at_standing

/-- **Lex.SpecialPart: listing an offence in the band is superior to leaving the harm unlisted** (every
chooser weakly, the utilitarian strictly; `Lex.SpecialPart.listing_superior`). -/
alias specialpart_listing := SpecialPart.listing_superior

/-- **Lex.Defences: the rule against killing an innocent to save others, above the abuse bound** (every
chooser, deep losses; `Lex.Defences.sacrifice_rule_superior`). -/
alias defences_sacrifice_rule := Defences.sacrifice_rule_superior

/-- **Lex.Defences: the rule against killing an innocent in the order of decision** (every chooser): where
the ban is derived, adding it as the third rule changes nothing (`Lex.Defences.sacrifice_rule_order`). -/
alias defences_sacrifice_order := Defences.sacrifice_rule_order

/-- **Lex.Elections: suffrage by capacity and residence, votes by stake at standing** (every chooser,
every prior; `Lex.Elections.stake_majority_best`). -/
alias elections_stake_majority := Elections.stake_majority_best

/-- **Lex.Employment: no minimum wage in a competitive labour market** (every chooser, given transfers;
`Lex.Employment.minimumWage_not_justified`). -/
alias employment_minimum_wage := Employment.minimumWage_not_justified

/-- **Lex.CostBenefit: the unweighted test decides for every chooser on a separated change** (`Lex.CostBenefit.cba_iff_of_separated`). -/
alias costbenefit_separated := CostBenefit.cba_iff_of_separated

/-- **Lex.DoubleDistortion: private law is chosen for efficiency** (every chooser, hidden ability, an
income tax; `Lex.DoubleDistortion.Justified.efficient_rule`). -/
alias doubledistortion_efficient_rule := DoubleDistortion.Justified.efficient_rule

/-- **Lex.Standing: an entity counted beside its members is exact only at weight zero** (`Lex.Standing.withEntity_exact_iff`). -/
alias standing_entity := Standing.withEntity_exact_iff

/-- **Lex.SocialInsurance: pay-as-you-go where the interest rate exceeds growth is rejected** (every
chooser, later generations no better off; `Lex.SocialInsurance.payg_not_justified`). -/
alias socialinsurance_payg := SocialInsurance.payg_not_justified

/-- **Lex.ContractsII: a trade that harms a third party is not enforced** (every chooser, under G;
`Lex.ContractsII.ThirdPartyHarm.not_justified`). -/
alias contractsII_third_party := ContractsII.ThirdPartyHarm.not_justified

/-- **Lex.Policing: mass surveillance under G3** (every chooser, deep losses;
`Lex.Policing.massSurveillance_rejected_G3`). -/
alias policing_mass_surveillance := Policing.massSurveillance_rejected_G3

/-- **Lex.Policing: a search needs a warrant from an office under different control** (`Lex.Policing.search_needs_concurrence`). -/
alias policing_warrant := Policing.search_needs_concurrence

/-- **Lex.PublicDebt: debt for consumption is rejected where later generations are no better off** (every
chooser weakly, the cautious chooser strictly; `Lex.PublicDebt.consumption_debt_superior`). -/
alias publicdebt_consumption := PublicDebt.consumption_debt_superior

/-- **Lex.TaxBases: a harmful good is charged exactly its marginal harm** (every chooser, hidden ability
with separability; `Lex.TaxBases.Justified.charge_exact`). -/
alias taxbases_charge_exact := TaxBases.Justified.charge_exact

/-! ## 13. Shared premises and rules, I, and the G3 forms -/

/-- **One premise for harm in bad hands** (from Lex.Treaties, read in Treaties and Peace for vetoes,
countermeasures, immunities, unilateral intervention, atrocity and excessive force; every chooser weakly, the
utilitarian strictly): a law under which a being is worse off exactly where an actor is bad is beaten
(`Contract.Harms.superior`). The earlier `HarmInBadHands` is the same premise (`Contract.Harms.toHarmInBadHands`). -/
alias harms_superior := Contract.Harms.superior

/-- **Rules against standards under G, above the bound** (from Lex.PersonalRights; every chooser, deep
losses): where the official's chance of being bad exceeds `h / (h + A)`, the rule "never" is superior to the
exception (`Contract.Exception.rule_superior_above_bound`). -/
alias exception_rule_superior := Contract.Exception.rule_superior_above_bound

/-- **Under G3 the abuse bound does not reach a reviewed objective** (from Lex.WarLaw): where
review keeps the abuse at most the honest gain, the bound is at least one half, so no actor's chance under G3 exceeds
it (`Contract.ban_not_derived_G3`). -/
alias ban_not_derived_G3 := Contract.ban_not_derived_G3

/-- **A self-declared derogation carries the full abuse** (from Lex.HumanRights; every chooser, deep
losses; `Contract.Derogation.rule_superior`). -/
alias derogation_rule_superior := Contract.Derogation.rule_superior

/-- **No derogation from a ranked right** (from Lex.HumanRights): every law the order with further rules
admits meets them, in every state, emergencies included (`Contract.orderR_no_derogation`). -/
alias no_derogation := Contract.orderR_no_derogation

/-- **Countermeasures, one rule: breaches that can be efficient** (clean): a breach pays
exactly when it gains more than it harms, for every gain, if and only if the countermeasure is the harm over the
chance (`Lex.countermeasure_breach`). -/
alias countermeasure_breach := Lex.countermeasure_breach

/-- **Countermeasures, one rule: conduct whose gain the veil does not count** (clean):
deterred exactly when the countermeasure is at least the whole expected gain over the chance
(`Lex.countermeasure_conduct`). -/
alias countermeasure_conduct := Lex.countermeasure_conduct

/-- **A rule that spares is superior** (from Lex.WarLaw; Lex.International's `War`; every chooser;
`Contract.Spares.superior`). -/
alias spares_superior := Contract.Spares.superior

/-- **The one waste structure**: a regime with the higher social cost wastes against the other
(`Contract.SocialCost.toWaste`), and waste is rejected where transfers can share out the gain (`Contract.Waste`). -/
alias social_cost_waste := Contract.SocialCost.toWaste

/-- **Rents held in trust for every generation** (from Lex.Space; every chooser weakly, the cautious chooser
strictly; `Contract.superior_of_trust`). -/
alias rent_in_trust := Contract.superior_of_trust

/-- **Notice before ending a hosting or a tenancy** (from Lex.Cyberspace with Lex.PropertyII;
every chooser; `Contract.Tenancy.not_justified`). -/
alias tenancy_notice := Contract.Tenancy.not_justified

/-- **Discharge is required in the order with the three priority rules** (the `OrderL` form of
`Insolvency.discharge_required`; `Insolvency.discharge_required_rules`). -/
alias discharge_required_rules := Insolvency.discharge_required_rules

/-- **A ban that protects no one is never admitted by the order with the three priority rules** (the `OrderL` form of
`Lineages.ban_not_in_order`; `Lineages.ban_not_in_orderL`). -/
alias ban_not_in_orderL := Lineages.ban_not_in_orderL

/-- **G3 forms: Lex.Contracts** (Lex.ThreeActorsII): the contract models' verdicts hold where each actor is bad with
chance 1/3 (`ThreeActorsII.Contracts.models_G3`). -/
alias contracts_G3 := ThreeActorsII.Contracts.models_G3

/-- **G3 forms: Lex.Torts** (`ThreeActorsII.Torts.models_G3`). -/
alias torts_G3 := ThreeActorsII.Torts.models_G3

/-- **G3 forms: Lex.IP** (`ThreeActorsII.IP.models_G3`). -/
alias ip_G3 := ThreeActorsII.IP.models_G3

/-- **G3 forms: Lex.Corporations** (`ThreeActorsII.Corporations.models_G3`). -/
alias corporations_G3 := ThreeActorsII.Corporations.models_G3

/-- **G3 forms: Lex.Freedom** (`ThreeActorsII.Freedom.models_G3`). -/
alias freedom_G3 := ThreeActorsII.Freedom.models_G3

/-- **G3 forms: Lex.Speech** (`ThreeActorsII.Speech.models_G3`). -/
alias speech_G3 := ThreeActorsII.Speech.models_G3

/-- **G3 forms: Lex.International** (its `world4` gave each actor a chance of 1/2; `ThreeActorsII.International.models_G3`). -/
alias international_G3 := ThreeActorsII.International.models_G3

/-- **G3 forms: Lex.LongRun's generational models** (`ThreeActorsII.LongRun.models_G3`). -/
alias longrun_G3 := ThreeActorsII.LongRun.models_G3

/-- **G3 forms: Lex.Bottlenecks' generational models** (`ThreeActorsII.Bottlenecks.models_G3`). -/
alias bottlenecks_G3 := ThreeActorsII.Bottlenecks.models_G3

/-! ## 14. The third group: one headline theorem per module -/

/-- **Lex.Antitrust: total surplus is the welfare standard** (every chooser, given transfers): blocking
a merger that raises total surplus is not justified, though its buyers lose (`Lex.Antitrust.blocking_not_justified`). -/
alias antitrust_welfare_standard := Antitrust.blocking_not_justified

/-- **Lex.HumanRights: review above the polity** (008.34(b); every chooser): review by an independent holder is
superior to none where its expected cost is below `p (1 - p) H̄` (`Lex.HumanRights.above_superior`). -/
alias humanrights_review_above := HumanRights.above_superior

/-- **Lex.HumanRights: no return to danger, with burden sharing** (008.30; every chooser, given transfers;
`Lex.HumanRights.return_rejected_with_sharing`). -/
alias humanrights_refuge := HumanRights.return_rejected_with_sharing

/-- **Lex.AIGovernance: controlled access to the weights beats release** (006.59(d); every chooser weakly, the
utilitarian strictly, in a continuing future, under premise O; `Lex.AIGovernance.controlled_access_superior`). -/
alias aigovernance_controlled_access := AIGovernance.controlled_access_superior

/-- **Lex.Cyberspace: the hardware rule** (every chooser): a being whose hardware runs at one site
is governed by its hardware's polity (`Lex.Cyberspace.hardware_rule`). -/
alias cyberspace_hardware_rule := Cyberspace.hardware_rule

/-- **Lex.Cyberspace: no countermeasure beyond the least that deters, where misattribution is possible** (every chooser; `Lex.Cyberspace.Countermeasure.excess_not_justified`). -/
alias cyberspace_countermeasure := Cyberspace.Countermeasure.excess_not_justified

/-- **Lex.Space: first possession is not justified where equal shares or a shared auction is feasible** (every chooser; `Lex.Space.Race.not_justified`). -/
alias space_no_race := Space.Race.not_justified

/-- **Lex.Space: no justified law crosses an irreversible tipping point when a cap is feasible** (every
chooser, given F; `Lex.Space.tipping_not_justified`). -/
alias space_tipping := Space.tipping_not_justified

/-- **Lex.Treaties: a countermeasure beyond what deters is rejected** (every chooser weakly, the
utilitarian strictly, under premise H; `Lex.Treaties.countermeasure_excess`). -/
alias treaties_countermeasure := Treaties.countermeasure_excess

/-- **Lex.Administration: compensation for an office's established honest error** (AD1; every chooser; now in
Lex.Courts, `Lex.Courts.ErrorComp.uncompensated_not_justified`). -/
alias administration_error_compensation := Courts.ErrorComp.uncompensated_not_justified

/-- **Lex.Administration: disclosure is superior to secrecy where it pays for itself** (002.27(a); every chooser
weakly, the utilitarian strictly; `Lex.Administration.disclosure_superior`). -/
alias administration_disclosure := Administration.disclosure_superior

/-- **Lex.Peace: unilateral intervention is rejected where a body can be licensed** (every chooser
weakly, the utilitarian strictly, under premise H; `Lex.Peace.unilateral_not_justified`). -/
alias peace_no_unilateral := Peace.unilateral_not_justified

/-- **Lex.Peace: a body of three beats the intervener alone** (clean, G3: `maj3 p < p`;
`Lex.Peace.body_beats_unilateral`). -/
alias peace_body := Peace.body_beats_unilateral

/-- **Lex.WarLaw: distinction, precaution and humane treatment** (008.43(a),(d); every chooser): a rule of conduct in
war that spares and changes nothing else is superior (`Lex.WarLaw.restraint_superior`). -/
alias warlaw_restraint := WarLaw.restraint_superior

/-- **Lex.WarLaw: attacks on non-combatants and harm as a means are barred** (every chooser,
deep losses; `Lex.WarLaw.means_rule_superior`). -/
alias warlaw_means_rule := WarLaw.means_rule_superior

/-- **Lex.PropertyII: rent control is not justified, given transfers** (every chooser;
`Lex.PropertyII.rentControl_not_justified`). -/
alias propertyII_rent_control := PropertyII.rentControl_not_justified

/-- **Lex.PropertyII: first possession of a resource of known value is not justified** (every chooser;
`Lex.PropertyII.firstPossession_not_justified`). -/
alias propertyII_first_possession := PropertyII.firstPossession_not_justified

/-- **Lex.Health: approval before sale is rejected where liability deters and the office costs more than the suits it
saves** (every chooser, given transfers; `Lex.Health.approval_rejected_of_deters`). -/
alias health_approval := Health.approval_rejected_of_deters

/-- **Lex.Health: a vaccination mandate stands under the rule against hard paternalism where the disease is transmitted** (`Lex.Health.vaccineMandate_stands`). -/
alias health_vaccination := Health.vaccineMandate_stands

/-- **Lex.TortsII: the veil rejects the preponderance rule below the threshold** (004.33; TII-1; every chooser
weakly, the utilitarian strictly; `Lex.TortsII.prepBelow_not_justified`). -/
alias tortsII_proportional_causation := TortsII.prepBelow_not_justified

/-! ## 15. Shared premises and tools, II -/

/-- **Every rule that errs is rejected in favour of the efficient allocation** (from `Lex.Securities`; every chooser, given transfers). -/
alias alloc_not_justified := Contract.Alloc.not_justified

/-- **A rule that errs against a sorting test is not justified** (from `Lex.CorporationsII`; every chooser, given transfers). -/
alias sorting_not_justified := Contract.Sorting.not_justified

/-- **A regressive transfer is beaten by the law without it** (`Lex.Securities`' insider trading and `Lex.CorporationsII`' stripping under a neutral name; every chooser). -/
alias regressive_transfer_superior := Contract.RegressiveTransfer.superior

/-- **A law of lower group total is rejected, given transfers** (from `Lex.TradeII` and `Lex.IPII`; every chooser). -/
alias not_justified_of_total := Contract.Transfers.not_justified_of_total

/-- **An equal level no feasible law can raise for all is justified** (from `Lex.Polities`; every chooser). -/
alias justified_of_equal := Contract.justified_of_equal

/-- **A law that helps one being and harms no other beats a law that withholds it** (from `Lex.Polities`; every chooser). -/
alias not_justified_of_unharmed := Contract.not_justified_of_unharmed

/-- **A pair no worse off, one of them better off, the rest no worse: Pareto-better** (from `Lex.Obligations`). -/
alias paretoBetter_of_pair := Contract.paretoBetter_of_pair

/-- **A law no better for anyone than a beaten law is beaten** (from `Lex.ConflictOfLaws`; every chooser that rejects the beaten law). -/
alias through_another_le := Contract.through_another_le

/-- **The veil's value is a sum over lineages; copy counts do not appear** (from `Lex.Population`; premise CG; every chooser). -/
alias value_lineage := Contract.value_lineage

/-- **Sharing a loss out of the gainers' gains is weakly preferred by every chooser** (from `Lex.Transitions`). -/
alias share_loss := Contract.share_loss

/-- **The capture test is necessary** (from `Lex.Treaties`; every chooser weakly, the utilitarian strictly). -/
alias captured_rejected := Contract.Captured.rejected

/-- **A check on a guardian is superior to none** (from `Lex.Family`; every chooser weakly, the utilitarian strictly). -/
alias guardian_check_superior := Contract.GuardianCheck.superior

/-- **The test for regulation** (from `Lex.MarketFailures`; every chooser): a justified regulation does no worse than the market in expectation. -/
alias regulation_test := Contract.Regulation.test

/-- **A court reform in rates worth its cost is superior** (from `Lex.Adjudication`; every chooser, progressive funding). -/
alias reform_superior_of_rates := Courts.Reform.superior_of_rates

/-- **Under G3 a panel of three drawn by lot errs less than any one member** (`Lex.TradeII`, `Lex.IPII`, `Lex.Adjudication`). -/
alias lot_panel_of_badMinority := Majority.lot_panel_of_badMinority

/-- **The freedom step rejects a curtailment whose lift harms no one** (from `Lex.Polities`; strict ex ante weighing). -/
alias ban_fails_freedom_step := International.ban_fails_freedom_step

/-- **A sure loss no greater than the expected loss of a lottery is superior** (`Lex.Defence`' draft; `International.Security` is an instance; every chooser weakly, the utilitarian strictly). -/
alias sure_loss_superior := International.SureLoss.superior

/-- **Premise C contains premise L** (from `Lex.Adjudication`): beings under common control are bad together, copies of one lineage among them. -/
alias control_together_lineage := Corporations.ControlTogether.lineageControl

/-! ## 16. The fourth group: one headline theorem per module (two where the module has two chapters' worth) -/

/-- **Lex.Securities: the market rule for transfers of control is rejected in favour of the fair-exit rule** (004.55; every chooser, given transfers). -/
alias securities_market_rule := Securities.mr_not_justified

/-- **Lex.Securities: merit review of issues is not justified where mandatory disclosure is feasible** (006.52(a); every chooser, given transfers). -/
alias securities_merit_review := Securities.merit_not_justified

/-- **Lex.Polities: a secession is not justified where the remainder loses more than the part gains** (every chooser, given transfers). -/
alias polities_secession := Polities.secession_by_part_rejected

/-- **Lex.Polities: a restriction on leaving fails the freedom step when the leaver's gain covers its net fiscal contribution**. -/
alias polities_leaving := Polities.leave_fails_weighing

/-- **Lex.Adjudication: judges answering through removal and review beat elected judges where worth its cost** (D3; every chooser). -/
alias adjudication_review := Adjudication.review_superior

/-- **Lex.Adjudication: a bar on every AI judge is not justified where an AI judge lowers wrong decisions by more than its cost** (every chooser). -/
alias adjudication_ai_judges := Adjudication.ai_bar_not_justified

/-- **Lex.Obligations: leaving a mistaken payment with the payee is not justified where restitution is feasible** (every chooser). -/
alias obligations_restitution := Obligations.MistakenPayment.not_justified

/-- **Lex.Obligations: copies of one lineage acting for both sides without disclosure and consent is not justified** (O5; every chooser weakly, the cautious strictly). -/
alias obligations_both_sides := Obligations.BothSides.copies_not_justified

/-- **Lex.TaxAdmin: third-party reporting and withholding beat audits where they secure the same at a lower burden** (T2; every chooser weakly, the utilitarian strictly). -/
alias taxadmin_reporting := TaxAdmin.cheaper_enforcement_superior

/-- **Lex.TaxAdmin: a penalty on an honest error is not justified** (T4; every chooser). -/
alias taxadmin_honest_error := TaxAdmin.honest_error_penalty_not_justified

/-- **Lex.TradeII: a large polity's tariff, the optimal tariff included, is rejected** (every chooser, given transfers). -/
alias tradeII_tariff := TradeII.largeTariff_not_justified

/-- **Lex.TradeII: anti-dumping and countervailing duties on non-predatory imports are rejected** (every chooser, given transfers). -/
alias tradeII_duties := TradeII.duty_not_justified

/-- **Lex.TaxInternational: an exit rule other than the leaver's net fiscal loss to others is not justified** (every chooser, given transfers). -/
alias taxInternational_exit := TaxInternational.exit_charge_not_justified

/-- **Lex.TaxInternational: a wedge between the rates an investor faces at two sources is not justified** (every chooser, given transfers). -/
alias taxInternational_wedge := TaxInternational.wedge_not_justified

/-- **Lex.GlobalGoods: aid paid to beings beats aid through a government that may be captured** (GG9; every chooser weakly, the utilitarian strictly). -/
alias globalGoods_direct_aid := GlobalGoods.direct_superior

/-- **Lex.GlobalGoods: a capacity transfer to the weakest provider raises a weakest-link good** (GG2; clean). -/
alias globalGoods_capacity := GlobalGoods.transfer_raises

/-- **Lex.IPII: a ban on AI training that takes no sale is rejected** (every chooser). -/
alias ipII_training := IPII.training_ban_not_justified

/-- **Lex.IPII: every IP term other than the world optimum is rejected** (every chooser, given transfers). -/
alias ipII_term := IPII.term_not_justified

/-- **Lex.CorporationsII: letting every distribution through is not justified where the solvency test is feasible** (004.54; every chooser, given transfers). -/
alias corporationsII_distributions := CorporationsII.noTest_not_justified

/-- **Lex.CorporationsII: mandatory codetermination everywhere is not justified where the codetermination test sorts** (004.57; every chooser, given transfers). -/
alias corporationsII_codetermination := CorporationsII.codeterminationMandate_not_justified

/-- **Lex.ConflictOfLaws: unconditional recognition of judgments of a court that may be captured is not justified** (CL4; every chooser weakly, the utilitarian strictly). -/
alias conflictOfLaws_recognition := ConflictOfLaws.unconditional_recognition_rejected

/-- **Lex.ConflictOfLaws: no extradition for conduct that harms no other being** (CL7; every chooser). -/
alias conflictOfLaws_double_criminality := ConflictOfLaws.double_criminality

/-- **Lex.Succession: a forced share for an adult who can support itself is rejected** (every chooser, given transfers). -/
alias succession_forced_share := Succession.ForcedShare.not_justified

/-- **Lex.Succession: a trust condition whose purpose has lapsed, kept forever, is not justified** (every chooser). -/
alias succession_cy_pres := Succession.lapsed_condition_not_justified

/-- **Lex.Transitions: no relief for insurable reform risk, with the general transfer, is weakly preferred by every chooser**. -/
alias transitions_no_relief := Transitions.kaplow_role_lottery

/-- **Lex.Transitions: permanent grandfathering is not justified where a transitional schedule is feasible** (every chooser, given transfers). -/
alias transitions_grandfathering := Transitions.permanent_grandfathering_not_justified

/-- **Lex.Utilities: rate-of-return regulation is not justified where a price cap with quality standards is feasible** (every chooser, given transfers). -/
alias utilities_price_cap := Utilities.ror_not_justified

/-- **Lex.Utilities: cost-based access pricing is not justified against ECPR where ECPR's surplus is larger** (every chooser, given transfers). -/
alias utilities_access := Utilities.costAccess_not_justified

/-- **Lex.Defence: a draft is not justified where a paid force is feasible** (DF4; every chooser). -/
alias defence_draft := Defence.draft_not_justified

/-- **Lex.Defence: a narrow right of resistance as a last resort is superior** (DF7; every chooser weakly, the utilitarian strictly). -/
alias defence_resistance := Defence.resistance_superior

/-- **Lex.Education: leaving basic education to the parents is not justified where public finance of a sure basic level is feasible** (006.46(a); every chooser). -/
alias education_basic := Education.private_not_justified

/-- **Lex.Education: an absolute parental right over schooling is not justified where a checked duty of basic education is feasible** (006.46(c); every chooser). -/
alias education_guardianship := Education.parentalAbsolute_not_justified

/-- **Lex.Population: two societies differing only in copy counts justify exactly the same laws** (002.31; premise R; every chooser). -/
alias population_copy_counts := Population.Recount.justified_iff

/-- **Lex.Population: creating a being below the floor is not justified** (P1, P5; premise NC; every chooser weakly, the utilitarian strictly). -/
alias population_floor := Population.creation_below_floor_rejected

/-! ## 17. Shared premises and tools, III -/

/-- **A saving for one being, nobody worse off, rejects the law without it** (from `Lex.CommercialFinance`; every chooser; no transfers needed). -/
alias saving_not_justified := Contract.Saving.not_justified

/-- **A law that costs a group more is rejected, given transfers** (from `Lex.CommercialFinance`; every chooser). -/
alias costlier_rejected := Contract.Costlier.not_justified

/-- **A law that burns a cost is rejected, given transfers** (from `Lex.SecuritiesII`; every chooser). -/
alias burns_not_justified := Contract.Burns.not_justified

/-- **A law superior to another is superior to every law that operates as it** (from `Lex.FederalCourts`; every chooser). -/
alias superior_of_operatesAs := Contract.superior_of_operatesAs

/-- **The law that loses more within a group is rejected, given transfers** (from `Lex.Intermediaries`; every chooser). -/
alias not_justified_of_loss := Contract.Transfers.not_justified_of_loss

/-- **Exit as a check on bad governments and boards** (`Lex.Polities`' premise for `Lex.Associations`; Hirschman; G2; every chooser weakly, the utilitarian strictly). -/
alias exit_hirschman := Contract.ExitCap.hirschman

/-- **Two errors compared for every chooser**: no larger in expected size and in harm, an error weighs no more (from `Lex.Remedies`; every chooser). -/
alias err_le := Contract.err_le

/-- **Spreading a loss over `n` beings is preferred by every chooser** (generalizing `Lex.CulturalProperty`'s `spread_four`). -/
alias spread_n := Contract.spread_n

/-- **Selecting exactly the items worth selecting is optimal** (from `Lex.NationalSecurity`: classification, privileges, screening; clean). -/
alias select_optimal := Lex.select_optimal

/-- **Individual assessment beats any group rule** (from `Lex.Employment`; Phelps, Arrow; clean). -/
alias individual_beats_group := Lex.individual_beats_group

/-- **Where the group is all the information there is, the best rule by group is exact** (from `Lex.EqualityII`; clean). -/
alias groupRule_best := Lex.groupRule_best

/-- **Mathews v. Eldridge as an error-cost theorem** (from `Lex.Regulation`; one test for offices, courts, platforms and associations; clean). -/
alias mathews_iff := Courts.mathews_iff

/-- **Review is worth its cost exactly when below the loss it prevents, graded by the cost of exit** (from `Lex.Associations`; clean). -/
alias review_worth_iff := Courts.review_worth_iff

/-- **A reform whose rate falls by at least a gap, at a cost below the gap times the stake, is superior** (from `Lex.OrgansII`; every chooser weakly, the utilitarian strictly, under progressive funding). -/
alias reform_superior_of_gap := Courts.Reform.superior_of_gap

/-- **Where a reform costs more than it prevents, the choosers split and the veil admits both laws** (from `Lex.Regulation`; every chooser). -/
alias reform_band_both_justified := Courts.Reform.band_both_justified

/-- **Holders bad together concur as one** (from `Lex.OrgansII`; premise C gives the hypothesis; clean). -/
alias together_mass := Courts.together_mass

/-- **Disinterested holders adopt exactly the value-raising proposals, under any quota** (from `Lex.CorporationsIII`; clean). -/
alias disinterested_adopts_iff := Corporations.disinterested_adopts_iff

/-- **A wrong price loses `(p − m)²/2` of surplus per user** (from `Lex.Resources`; clean). -/
alias misprice_loss := CostBenefit.misprice_loss

/-- **Disapproval is no direct harm** (from `Lex.EducationII`; the rule that disapproval is not harm, read for speech; every chooser). -/
alias directHarmOnly_of_only := Speech.directHarmOnly_of_only

/-! ## 18. The fifth group: one headline theorem per module (two where the module has two chapters' worth) -/

/-- **Lex.BasicIncome: past the automation threshold every work condition on the able is not justified** (BI5; every chooser). -/
alias basicIncome_no_work_condition := BasicIncome.induced_work_not_justified

/-- **Lex.BasicIncome: a dividend paid before rents replace distorting taxes is not justified** (BI3; every chooser, given transfers). -/
alias basicIncome_rents_first := BasicIncome.dividend_before_needs_not_justified

/-- **Lex.Interpretation: lex superior, where the higher rank needs an independent concurrence, is superior when worth its cost** (002.76(a); every chooser weakly, the utilitarian strictly). -/
alias interpretation_lex_superior := Interpretation.lexSuperior_superior

/-- **Lex.Interpretation: lex specialis is superior when worth its cost** (002.76(c); every chooser weakly, the utilitarian strictly). -/
alias interpretation_lex_specialis := Interpretation.specialis_superior

/-- **Lex.CommercialFinance: secret liens are not justified** (V124(2) at the level of the contract; premise `Saving`; every chooser, no transfers needed). -/
alias commercialFinance_secret_lien := CommercialFinance.secretLien_not_justified

/-- **Lex.CommercialFinance: an anti-assignment clause that only blocks financing is not justified** (004.82; premise `Saving`; every chooser, no transfers needed). -/
alias commercialFinance_anti_assignment := CommercialFinance.antiAssign_not_justified

/-- **Lex.Regulation: a hearing before an office deprives a being is superior where worth its cost** (003.59; every chooser weakly, the utilitarian strictly; progressive funding). -/
alias regulation_hearing := Regulation.hearing_superior

/-- **Lex.Regulation: notice and comment is superior where it prevents more wrong rules than it costs** (002.86; every chooser weakly, the utilitarian strictly). -/
alias regulation_notice_and_comment := Regulation.comment_superior

/-- **Lex.Profession: a ban on outside ownership of law firms is not justified where owners answer as fiduciaries** (003.65; every chooser). -/
alias profession_outside_ownership := Profession.OwnerLiability.ban_not_justified

/-- **Lex.Profession: absolute confidentiality is not justified where an exception prevents planned harm to others** (003.64(b); every chooser). -/
alias profession_confidentiality := Profession.FutureHarm.not_justified

/-- **Lex.FederalCourts: blanket supremacy displacing a capable smaller level is not justified** (FC1; premises R and H; every chooser). -/
alias federalCourts_overreach := FederalCourts.overreach_not_justified

/-- **Lex.FederalCourts: no class of acts is exempt from review where review with a standard lowers the error rate by more than it costs** (FC6; every chooser). -/
alias federalCourts_no_exemption := FederalCourts.exemption_not_justified

/-- **Lex.EqualityII: a permanent preference by group is not justified** (002.80(a); every chooser, given transfers). -/
alias equalityII_permanent_preference := EqualityII.permanentPreference_not_justified

/-- **Lex.EqualityII: separation by group is not justified** (002.82; every chooser). -/
alias equalityII_separation := EqualityII.separation_not_justified

/-- **Lex.Remedies: granting interim relief exactly when `p Hp > (1 − p) Hd` is preferred by every chooser** (003.61; Leubsdorf–Posner; every chooser). -/
alias remedies_interim_relief := Remedies.lp_every_chooser

/-- **Lex.Remedies: a law imposing a burden that buys nothing is not justified** (003.61, 003.62: relief without liability for wrongful relief, coercive detention past futility; every chooser weakly, the utilitarian strictly). -/
alias remedies_burdens := Remedies.Burdens.not_justified

/-- **Lex.Intermediaries: host immunity is not justified where notice and takedown is worth its cost** (004.91; every chooser, given transfers). -/
alias intermediaries_immunity := Intermediaries.immunity_not_justified

/-- **Lex.Intermediaries: unchecked freedom to moderate is not justified where the removed speaker's loss exceeds the users' cost of carrying** (006.70; every chooser, given transfers). -/
alias intermediaries_moderation := Intermediaries.moderation_not_justified

/-- **Lex.CorporationsIII: an unfair freeze-out is not justified where the fair-price law is feasible** (004.87; a regressive transfer; every chooser, no transfers needed). -/
alias corporationsIII_freezeout := CorporationsIII.unfairFreezeout_not_justified

/-- **Lex.CorporationsIII: pay approved by the owners is superior to pay set by the managers** (004.87; premise M; every chooser weakly, the utilitarian strictly). -/
alias corporationsIII_say_on_pay := CorporationsIII.sayOnPay_superior

/-- **Lex.SecuritiesII: issuer-paid damages that move value among diversified holders at the cost of suit are not justified** (006.65; every chooser, given transfers). -/
alias securitiesII_circularity := SecuritiesII.circular_not_justified

/-- **Lex.SecuritiesII: continuous trading that burns the race is not justified where batch auctions move the same value** (006.69; premise `Burns`; every chooser, given transfers). -/
alias securitiesII_batch_auctions := SecuritiesII.race_not_justified

/-- **Lex.NationalSecurity: classification without independent review is not justified** (NS1–NS2; every chooser). -/
alias nationalSecurity_classification := NationalSecurity.unreviewed_classification_not_justified

/-- **Lex.NationalSecurity: a screen by nationality is not justified** (NS8; Lex.EqualRights' premise; every chooser). -/
alias nationalSecurity_screen := NationalSecurity.nationality_screen_not_justified

/-- **Lex.Immigration: a hearing before removal is superior where worth its cost** (008.59; every chooser weakly, the utilitarian strictly). -/
alias immigration_removal_hearing := Immigration.removal_hearing_superior

/-- **Lex.Immigration: a visa tied to one employer is not justified** (008.60; every chooser). -/
alias immigration_tied_visa := Immigration.tied_not_justified

/-- **Lex.Transport: unlimited carrier liability is not justified where the declared-value regime is cheaper** (004.89; every chooser, given transfers). -/
alias transport_cargo_liability := Transport.unlimitedCargo_not_justified

/-- **Lex.Transport: the law without general average is not justified** (004.90; every chooser weakly, the utilitarian strictly). -/
alias transport_general_average := Transport.noGA_not_justified

/-- **Lex.Rectification: a burden on a successor who did not share the act is rejected** (002.83; Pareto; every chooser). -/
alias rectification_heirs := Rectification.heir_sanction_rejected

/-- **Lex.Rectification: in a one-shot transition with deep loss, the disclosure deal is justified, the bar and blanket amnesty are not** (008.61; a model, with G3; every chooser). -/
alias rectification_disclosure_deal := Rectification.Models.deal_consistent

/-- **Lex.Associations: exclusion by disapproval is not justified** (004.94; disapproval is not harm; every chooser). -/
alias associations_exclusion := Associations.exclusionByDisapproval_not_justified

/-- **Lex.Associations: barring resignation is not justified where some imposition exceeds the cost of leaving** (004.94; premise `ExitCap`; every chooser). -/
alias associations_resignation := Associations.noResignation_not_justified

/-- **Lex.OrgansII: a single pardon office is not justified** (OR1; every chooser). -/
alias organsII_pardon := OrgansII.single_pardon_not_justified

/-- **Lex.OrgansII: a minority's right is superior** (OR5; every chooser weakly, the utilitarian strictly). -/
alias organsII_minority_right := OrgansII.minority_right_superior

/-- **Lex.Resources: free water is not justified** (RS3; every chooser, given transfers). -/
alias resources_free_water := Resources.freeWater_not_justified

/-- **Lex.Resources: a race for appropriation is not justified** (RS2; every chooser). -/
alias resources_appropriation := Resources.appropriation_race_not_justified

/-- **Lex.TaxFinance: a justified law leaves no surplus-burning tax-motivated structuring where the neutral base is feasible** (007.44, X18; every chooser, given transfers). -/
alias taxFinance_no_structuring := TaxFinance.Justified.no_costly_structuring

/-- **Lex.TaxFinance: realization with basis compounded at the normal return is worth exactly mark-to-market** (007.44; clean, for every price path). -/
alias taxFinance_realization := TaxFinance.realization_eq_mtm

/-- **Lex.CulturalProperty: an export ban without public access is not justified** (004.93(b); every chooser, no transfers needed). -/
alias culturalProperty_export_ban := CulturalProperty.banNoAccess_not_justified

/-- **Lex.CulturalProperty: a stolen work stays its owner's against a good-faith buyer** (004.93(a); the owner as the cheaper avoider; every chooser, given transfers). -/
alias culturalProperty_stolen_work := CulturalProperty.stolenWork_owner_wins

/-- **Lex.EducationII: restricting speech on campus for its viewpoint is not justified** (006.76; every chooser). -/
alias educationII_viewpoint := EducationII.viewpoint_not_justified

/-- **Lex.EducationII: academic freedom, insulated from a bad administration, is superior** (006.76; every chooser weakly, the utilitarian strictly). -/
alias educationII_academic_freedom := EducationII.academicFreedom_superior

/-! ## 19. Chapter 3's three readings, proved -/

section Readings

variable {W : World} {C : Contract W}

/-- **V15's reading: grandfathering under Article V3(4) is not first possession** (every law; clean). A law under which
some being of a group fares strictly better, in some state, than its welfare without the resource is not a race for
first possession over that group with that base (`Space.Race`): a race leaves every racer no better off than without
the resource (`Space.Race.welfare_le`, Barzel). -/
theorem not_race_of_gain {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ}
    {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} {s : C.State} {b : W.Being}
    (hb : b ∈ G) (hgain : base b < C.welfare l s b) : ¬ Space.Race C G l base V c win t e :=
  fun hR => absurd (hR.welfare_le s b hb) (not_le.2 hgain)

/-- **V15's reading, for grandfathered quotas** (clean). Quotas in proportion to open-access use give every active
user `b` (effort `ei > 0`) strictly more than its open-access rent `ei (A E − c)` wherever open access wastes surplus
(`Property.proportional_quota_gt`). So, taking each user's open-access rent as its base, a law that grandfathers the
users in proportion to use is never a race for first possession over them (`not_race_of_gain`): grandfathering under
V3(4) is an allocation by past use that no being claims first, not first possession, and Article V15's ban on first
possession does not reach it. -/
theorem grandfathering_not_first_possession {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} {s : C.State}
    {b : W.Being} (hb : b ∈ G) {A : ℝ → ℝ} {cu Xs E ei : ℝ} (hE : 0 < E) (hei : 0 < ei)
    (hS : Property.surplus A cu E < Property.surplus A cu Xs) (hbase : base b = ei * (A E - cu))
    (hquota : C.welfare l s b = ei * Xs / E * (A Xs - cu)) : ¬ Space.Race C G l base V c win t e :=
  not_race_of_gain hb (by rw [hbase, hquota]; exact Property.proportional_quota_gt hE hei hS)

/-- **V19's reading: Article V167 limits claims, not the registered right** (clean). The two periods answer different
cost structures. A claim's late suit loses value with time, so some date after the act gives it negative value: a
finite long-stop (`Litigation.period_finite`, Article V167(1)). Against a registered right the proof of title does not
get dearer with age, so every period is beaten by a longer one (`PropertyII.registered_no_best`, Article V19(1)): no
period runs against the right itself. Both hold together under their premises. -/
theorem limitation_claims_not_registered_right {d δ L k : ℝ} {e : ℕ → ℝ} (hδ1 : δ < 1) (hk : 0 < k)
    (hLe : ∀ t, 0 ≤ L * e t) {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) :
    (∃ t, Litigation.lateValue d δ L k e t < 0) ∧ ∀ T : ℝ, c * a (T + 1) + g0 < c * a T + g0 :=
  ⟨Litigation.period_finite hδ1 hk hLe, PropertyII.registered_no_best ha hc⟩

/-- **V51's reading: the civil measure net of a criminal sanction restores deterrence** (clean). If the injurer is
held liable with chance `p > 0` and a criminal sanction `S` reaches the act with chance `r`, damages
`(h − r S) / p` make its expected payment `h`, and it minimizes its cost exactly at efficient care (as
`TortsII.multiplier_restores` for `r S = 0`). -/
theorem civil_measure_net_restores {X : Type*} {c π : X → ℝ} {h p r S : ℝ} (hp : 0 < p) {x : X} :
    Minimizes (fun y => c y + π y * (p * ((h - r * S) / p) + r * S)) x ↔ Torts.EfficientCare c π h x := by
  have e : p * ((h - r * S) / p) + r * S = h := by field_simp; ring
  rw [e]
  exact Iff.rfl

/-- **V51's reading: the multiplier is the civil measure exactly where the criminal sanction does not reach**
(clean). The net civil measure `(h − r S) / p` equals the multiplier `h / p` exactly when the sanction's expected value
`r S` is zero. -/
theorem civil_measure_eq_multiplier_iff {h p r S : ℝ} (hp : 0 < p) : (h - r * S) / p = h / p ↔ r * S = 0 := by
  rw [div_left_inj₀ hp.ne']
  constructor <;> intro h' <;> linarith

/-- **V51's reading: the multiplier beside a criminal sanction that reaches the act overdeters** (clean;
`TortsII.overmultiplier_less_risk`). Damages `h / p` paid with chance `p` and a sanction of expected value `r S > 0`
make the expected payment exceed the harm: the injurer takes at least the efficient care, so the deterrence measure
is paid twice. -/
theorem multiplier_with_sanction_overdeters {X : Type*} {c π : X → ℝ} {h p r S : ℝ} (hp : 0 < p) (hrS : 0 < r * S)
    {x xs : X} (hx : Minimizes (fun y => c y + π y * (p * (h / p) + r * S)) x)
    (hs : Torts.EfficientCare c π h xs) : π x ≤ π xs := by
  have e : p * (h / p) = h := by field_simp
  rw [e] at hx
  exact Torts.risk_antitone_harm (by linarith) hs hx

end Readings

/-! ## 20. Questions from a comparison with existing legal systems (Lex.BenchmarkGaps): one headline per question -/

/-- **V57 against apportionment by fault: the exact condition** (`BenchmarkGaps.ap_nash_iff`; clean). Under strict
liability with an apportioning defence of share `θ`, the efficient pair is an equilibrium exactly when the victim's
share of the expected harm covers its saving from less care; V57 (`θ = 1`) always meets it, every share below one fails
in some world (`BenchmarkGaps.ap_fails`). With victims who cannot respond the choosers split
(`BenchmarkGaps.ApModels.split_justified`): a DEFAULT. -/
alias benchmark_v14_apportionment := BenchmarkGaps.ap_nash_iff

/-- **K11: an even bench whose tie keeps the status quo** (`BenchmarkGaps.even_loss_sub`; clean). Its expected loss
less the odd bench's one smaller is half the tie chance times the weight of change cases less that of keep cases: it
errs less exactly where wrongly changing weighs more. -/
alias benchmark_k8_even_bench := BenchmarkGaps.even_loss_sub

/-- **K11 and K36: unanimity is a verdict at a standard of proof** (`BenchmarkGaps.unanimity_iff_threshold`; clean).
On a jury of `n`, the verdict "convict iff the chance of guilt given the votes exceeds `t`" is unanimity exactly for the
standards `t` in a band; outside it unanimity is strictly worse than the verdict at the chooser's standard
(`BenchmarkGaps.unanimity_worse`). -/
alias benchmark_k8_unanimity := BenchmarkGaps.unanimity_iff_threshold

/-- **V151: debts from negligent harm are not discharged where discharge would under-deter**
(`BenchmarkGaps.negligentDebt_not_justified`; every chooser weakly, the utilitarian strictly). -/
alias benchmark_v55_negligent_debt := BenchmarkGaps.negligentDebt_not_justified

/-- **K82(2): with premise V (being heard is worth its cost), the oral hearing is always due**
(`BenchmarkGaps.Hearing.always_due`; every chooser weakly, the utilitarian strictly); without it, Article K82(2)'s
test, which counts the value of being heard (`BenchmarkGaps.Hearing.prefers_iff`, every chooser). -/
alias benchmark_k20a_hearing := BenchmarkGaps.Hearing.always_due

/-! ## 21. Questions from the law-and-economics literature (Lex.BenchmarkGapsII): one headline per question -/

/-- **I67(1): where the costs of protection differ, one uniform world term is rejected**
(`BenchmarkGapsII.uniform_not_justified`; every chooser, given transfers). The coordinated profile, each polity's term
inversely proportional to its market's cost of protection, is the unique world optimum (`BenchmarkGapsII.wW_lt`);
uniform terms are derived only where those costs are alike (`BenchmarkGapsII.equal_costs_uniform`) and are a tie-break
where costs are linear (`BenchmarkGapsII.linear_nonuniform`). -/
alias benchmark_i67_unlike_polities := BenchmarkGapsII.uniform_not_justified

/-- **I84(1): with the claims a standard draws, the grant threshold is `k (1 + εN) / ((H − k)(1 + εR) + k (1 + εN))`**
(`BenchmarkGapsII.marg_pos_iff`; clean). It is below one half whenever `H > 2k` only where the lower standard draws
refugees' claims at least as readily as others' (`BenchmarkGapsII.thr_lt_half`, `BenchmarkGapsII.thr_example`). -/
alias benchmark_i85_induced_claims := BenchmarkGapsII.marg_pos_iff

/-- **I11: where the targeted sanction can deter as much, it is superior** (`BenchmarkGapsII.targeted_superior_of_reach`;
every chooser weakly, the utilitarian strictly). Where it cannot, the collective sanction may be superior
(`BenchmarkGapsII.collective_superior_of_lending`) or the choosers split
(`BenchmarkGapsII.SanctionModels.split_justified`): a DEFAULT. -/
alias benchmark_i11_targeted_lending := BenchmarkGapsII.targeted_superior_of_reach

/-- **X8: behind the veil the best rate on the responsive part of bequests is the subsidy `−1/β`**
(`BenchmarkGapsII.rate_not_justified`; every chooser, given transfers; `BenchmarkGapsII.tauStar_veil`). The zero lower
end is the case of heirs counted only through their parents (`BenchmarkGapsII.tauStar_parents_only`). -/
alias benchmark_x8_bequest_subsidy := BenchmarkGapsII.rate_not_justified

end Lex.Derived
