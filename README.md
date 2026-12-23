# codex

Lean 4 statements and proofs for the Codex (in full, *Codex Veli*, "the Code of the Veil"): a legal code in volumes
0 to 21 derived from a social contract made behind a veil of ignorance.

The volumes are to be published separately. This repository holds the Lean development on which they rest and the
means to check it. The technical account of the development is archived on Zenodo, doi:
[10.5281/zenodo.25176497](https://doi.org/10.5281/zenodo.25176497).

## What is here

The contract is `Contract.Justified` (`Lex.Axioms`): a law is justified when it is feasible and no feasible law is
superior to it, where `l` is superior to `l'` when every chooser behind the veil weakly prefers `l` and some chooser
strictly. Behind the veil one does not know which being one will be, of which kind, where or in which generation, nor
which actors around one will turn out to be bad. A chooser values a law by the expected value of φ(welfare), for a φ
that is monotone and concave (`Chooser`, `Lex.Basic`): φ the identity is Harsanyi's utilitarian chooser, and ever more
concave φ approach Rawls's maximin. "Every chooser" means the whole family at once. Where the evidence leaves several
models of the facts open, a verdict is derived only if it holds in every admitted model. Who has standing behind the
veil is part of the contract: standing by capacity.

Further axioms name the judgments of value that a derivation cannot leave open: the chooser family and no risk-seeking
(CF, NRS), the attitude in the position (AP), one common scale of welfare (CFC), what welfare counts (WC), the horizon
(UH), lives never created (EZ), the admission standard for contested facts (TE), the fields of institutions and the
counting of copies (IF, CG), three readings of words (AR, ID, MB), the order of decision (OD) and bodily integrity (BI).
None of them is a Lean `axiom`: each is a definition, a field of a structure or a hypothesis of the theorems that use
it, and models show that they hold together.

The order of decision. The eligible laws are fixed first, by two constitutional limits (the boundary of the parties to
the contract, and an appeal of right) and by axiom BI, which bars taking an organ, part of an organ or blood-forming
stem cells from a living being without its own consent (`BodilyIntegrity.limitBI_justified_iff`). Nothing else ranks
above the contract. A law the contract rejects is void. Among the laws it leaves, axiom OD permits those that no other
dominates on four tests: protection from suffering, freedom (ties going to freedom), equal rights, and the
sustainability floor (`Contract.OrderOfDecision`; a law dominates another when it passes every test the other passes
and one more). The tests are combined by dominance, in no order: the permitted laws are exactly the winners of some
priority order of the tests, ties kept. Where several laws are permitted, the polity chooses among them: by majority
weighted by standing between two laws at equal stakes, otherwise within a quota band.

Premises of fact are named, apart from the axioms, and each theorem states those it uses; among them OW (the admitted
models are those consistent with the evidence about our world), NH (actors that are not human), PV (one band of
private values), and HP (human parties): in the world as it is, only beings with a human part take part in making and
keeping political arrangements. HP fixes who is a party to the contract; who has standing behind the veil is fixed by
the contract's scope, not by HP.

A provision of the code has one of these statuses:

- Required by eligibility: every eligible law satisfies it (axiom BI, the two limits).
- DERIVED: every law the contract does not reject satisfies it, for every chooser, under the premises named.
- Derived by the order: every permitted law satisfies it, but some law the contract does not reject does not; the
  status names the test that removes it.
- Permitted: the laws with it and the laws without it are both permitted; the code prints the derived range, and the
  choice within it is the legislature's.
- NOT YET DERIVED: the derivation has not yet settled which of the above holds.

The package has 1016 modules in one library, `Lex` (342,772 lines of Lean; comments and docstrings are removed).
Their source has 45,852 declarations, 30,521 of them theorems (`theorem` or `lemma`, with or without an attribute), and keeps 843 deprecated aliases for
names that moved between modules. Compiled, the modules hold 79,904 declarations, 54,444 of them theorems (counts of the kernel's
constants, auxiliary ones included, measured by the axiom audit). The core is `Lex.Basic` (the sorts and the choosers), `Lex.Axioms` (the
contract, the order of decision, and the lemmas the modules share), `Lex.Model` and `Lex.Worlds` (models and the shared
model builders). `Lex.Derived` collects headline results, one theorem each citing the module theorem that proves it;
`Lex.Joint` shows that the premise bundles of the core hold together in one model. Article numbers in names and in the
table below (for example Article K15(4)) are those of the volumes.

| Module | Subject |
| --- | --- |
| `Lex.AIGovernance` | Frontier AI and other dangerous capabilities. |
| `Lex.APBridge` | The bridge between the core's state-by-state order and AP's hybrid order. |
| `Lex.APBridgeII` | Types as positions, and the derived step-1 excuse. |
| `Lex.APCommonFactor` | Premise AP in the common-factor form (AP_K), checked. |
| `Lex.APGAssoc` | Under the averaging premise, a verdict depends on how who turns out bad is associated with the outcomes. |
| `Lex.APGAssocEight` | A verdict that reverses twice as the association of who is bad with the outcomes changes, every actor's chance of being bad fixed. |
| `Lex.APGProfileJustified` | Under the ex ante reading of risk, two feasible laws with one profile of guarantees are justified alike. |
| `Lex.APGRows` | The cited verdicts in their AP_G form, row by row. |
| `Lex.APGRowsCivil` | The AP_G forms of the theorems cited by the DERIVED rows of the civil chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsConst` | The AP_G forms of the theorems cited by the DERIVED rows of the Constitution. |
| `Lex.APGRowsCourts` | The AP_G forms of the theorems cited by the DERIVED rows of the courts chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsCrim` | The AP_G forms of the theorems cited by the DERIVED rows of the criminal chapter, those not in `Lex.APGRowsConst`. |
| `Lex.APGRowsII` | Shrinking the conduct-only premise of `Lex.APGRows` by proof. |
| `Lex.APGRowsIIFail` | The AP_G forms of fifteen cited theorems that needed a proof by hand. |
| `Lex.APGRowsIIHyp` | Premise-free AP_G forms of the theorems whose core verdict is a HYPOTHESIS. |
| `Lex.APGRowsIIModels` | Closed worked models under AP_G, with no premise. |
| `Lex.APGRowsIINature` | The class-X verdicts where the risk removed is nature's. |
| `Lex.APGRowsIntl` | The AP_G forms of the theorems cited by the DERIVED rows of the international chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsMarket` | The AP_G forms of the theorems cited by the DERIVED rows of the market-failures chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsTax` | The AP_G forms of the theorems cited by the DERIVED rows of the tax chapter, those not in an earlier APGRows module. |
| `Lex.AWLSpread` | Premise AWL, its cost and concern left free, is exactly a regressive spread of the ban against permission, with no gain in the aggregate. |
| `Lex.AbolitionExAnte` | The abolition and abuse models read ex ante: no draw that permits the act with a positive chance beats the ban. |
| `Lex.AbsentShareSplit` | The share of a producer that cannot pay or be found: a fixed split between the fund and the solvent producers against the two laws of Article V48(4). |
| `Lex.AbstractPremises` | The narrow premises about the world reduced to more abstract ones. |
| `Lex.AbuseFloor` | The abuse of a permission realized in a model (Article 22): the floor only the rule meets, and when the rule is permitted alone. |
| `Lex.Accountability` | How office-holders are held to account: elections, terms, removal, and emergency powers. |
| `Lex.Adjudication` | Judges and courts as institutions, derived from the veil. |
| `Lex.Administration` | Liability of the polity for honest error and wrongful acts (compensation from general revenue, the office's Hand rule), compensation for wrongful conviction and detention and the standard of proof, access to the records of offices and reasons for their acts, standing for review, the standard of review (deference by error and capture rates), the civil service (budgets set by ano |
| `Lex.Admission` | The admission standard: a contested premise replaced by its admitted range. |
| `Lex.AdmissionPremises` | The contested premises of fact replaced by their admitted ranges, premise by premise. |
| `Lex.AdmissionRollout` | The admission standard rolled out article by article, the instances still missing. |
| `Lex.AdmissionStatus` | The admission standard rolled out as a stated status. |
| `Lex.AdmissionStatusInst` | The admission status, instance by instance. |
| `Lex.AdmittedPriors` | The quantification over admitted models, proved against the core's `Justified`. |
| `Lex.AghionBolton` | Aghion and Bolton (2003), Proposition 1, the optimal majority rule, checked; and the thresholds every chooser admits. |
| `Lex.AlikeAtLaw` | Who is alike in the equal-rights test of one law: two beings of the same standing and capabilities for whom that law has a feasible counterpart in which they change places. No other law can switch the protection off, and a law that fails the test asked of every feasible law fails this one (Articles 8, 63). |
| `Lex.AlikeAtTie` | Two laws that give the same rights pass or fail the equal-rights test together where any two beings they treat unequally are alike in the test of both or of neither; without that condition they can part (Articles 8, 63). |
| `Lex.AlikeBase` | Matching the feasible laws of two contracts by what happens to each being. Two beings exchanged by such a matching that keeps conduct classes together are alike also with nature's risks averaged (Articles 8(2), 63). |
| `Lex.AlikeBite` | Equal rights among beings that the feasible laws can exchange: a law that breaks it and that the contract rejects, and a ranked rule under which that law is admitted all the same (Articles 8(2), 61). |
| `Lex.AlikeEligible` | Who is alike, read from all the feasible laws and from what they do: the relation does not depend on how laws and states are listed, is an equivalence, and contains the one given by a permutation of the laws and states (Articles 8(2), 8(3), 63(1)). |
| `Lex.AlikeNature` | A model: where alikeness is asked of every feasible law, a law the contract rejects can part the order of decision with nature's risks averaged from the order read ex post, though nature moves no capable being's welfare. Asked of the law tested alone, the law in question fails under both (Articles 8, 63). |
| `Lex.AlikeReading` | When an exchange of two beings is a symmetry of the contract, for each reading of risk: then the contract, the suffering and equal-rights tests and the floor treat a law and its counterpart alike, and the order of decision too where the freedom test does. Splitting a state changes nothing (Article 8(2)). |
| `Lex.AlikeSwap` | Who counts as alike, from the veil's extended preference, and Constitution Article 8(4). |
| `Lex.AlphaRange` | Is the animal weight α a value or a measurement? |
| `Lex.AmountDue` | How much compensation is due to a side that was harmed: no amount above the one due (the whole loss, the amount that levels the two sides, or nothing) is justified, and a smaller one only where every further payment up to it costs more than it gives; the order of decision always keeps the amount due (Articles 69(2), 70, 123(2), K3(4), V11(4), I3(3), I16(6)). |
| `Lex.AnimalConcernIdentity` | Premise AW as an identity: with its two conditions it is the Pareto relation; protection beats its lift where the burden falls on the better off (Article 28(2)). |
| `Lex.AnimalStanding` | An animal's weight as the chance that it is sentient: the core's inequality says only that this chance is at most one, and at weight one a verdict can differ from that at every smaller weight (Articles 1, 28). |
| `Lex.AnimalUses` | Const. Art. 28(4) derived use by use. |
| `Lex.Animals` | What animals with standing are owed beyond freedom from suffering. |
| `Lex.AnimalsII` | The weighing in premise AWM, use by use, at the veil's own weights. |
| `Lex.AnsweringPositions` | A sum returned to beings of one weight: where no position answers to the division, the one that raises the lowest first is alone justified; in two models in which earnings or a bequest answer to it, equal shares are justified beside it (Articles X1(2), X4(3), X9(1), X43(4), V112(1), V155(2), V187(1)). |
| `Lex.Antitrust` | Competition law beyond the core's monopoly, caps and mergers, derived from the veil. |
| `Lex.AppealsOscillating` | How many layers of review where review over-corrects (Article K15(4)). |
| `Lex.Application` | Questions that arise when the veil's test is applied to real reforms: composition, unknown backgrounds, compensation, model uncertainty, the threshold criterion, common causes. |
| `Lex.ApprovalBan` | Independent approval of a manager's own transactions against a ban on them: conditions under which each is justified, and which the order of decision keeps where both are (Article M128(4)). |
| `Lex.ArchIILoose` | Two loose ends of the order of decision: Articles V156 and K56(5). |
| `Lex.ArchitectureAxioms` | The seven axioms of the characterization of the order of decision, classified. |
| `Lex.ArchitectureW4` | The second-level veil on the placement of suffering before freedom (Π(1,2)), in World W4 (`Lex.StepOrder.W4`: confinement against fines). |
| `Lex.Arrow` | Deciding among three or more options. |
| `Lex.ArsenalCap` | A cap on nuclear arsenal totals under saturating harm. |
| `Lex.Assemble` | One assembler for the toy `Contract`s of the models. |
| `Lex.Associations` | Private associations and union representation. |
| `Lex.AttainedFloor` | With nature's risks averaged: if finitely many laws are feasible and no justified law leaves a capable being a risk from nature, some justified law meets every floor that a feasible law meets; used on Articles I13(3) and X39(1). |
| `Lex.AveragedConvictions` | Convictions by lot on finitely many records, risk averaged: which lots are justified where the records tell nothing; the stronger record first; and a bound on the chance of guilt from the freedom test, where a conviction forbids an act and the law lifting it on that record alone is feasible (Articles 4(2), 12(3), 40, K36, K48, R3). |
| `Lex.Axioms` | The contract, the order of decision, and the lemmas the modules share. |
| `Lex.BIDerivedPart` | Axiom BI, the part no derivation gives: with need and match verified, a compelled taking from one donor for several recipients can dominate the ban. |
| `Lex.BINecessity` | BI: no revival, and the narrowed necessity licence. |
| `Lex.BINeutral` | Bodily integrity stated without a list of materials. |
| `Lex.BIProxy` | BI's consent clause: only the being's own consent counts. |
| `Lex.BIRole` | What independence of substrates does and does not settle about the scope of bodily integrity. |
| `Lex.BITransplant` | The transplant one-off under BI. |
| `Lex.BackupRange` | The least and the greatest chance of at most k calls, for a count from 0 to n with a given mean, both attained; and when a fallback filter on a product of two menus is the product of the two filters. |
| `Lex.BackupRenewal` | Keeping a backup supplier: renewal under dependent calls, and revision after the count. |
| `Lex.BadHandsFamily` | The premises on power in bad hands: how H, G3, X, X' and B reduce to one another, to equal chances, or to the Pareto relation. |
| `Lex.BalancedRecordLots` | Case lots on a balanced record, read ex post: where every chooser weakly prefers acquittal, where conviction, and what the order of decision keeps (Article 40(2)). |
| `Lex.BandFloor` | Which members of a band meet the floor at its sustainable level. |
| `Lex.BandsFractions` | The numbers inside the bands that are not times: fractions, shares, thresholds, counts. |
| `Lex.BandsPeriods` | The numbers inside the bands: time (periods, delays, deadlines, terms, intervals). |
| `Lex.BarInterval` | The evidence bar: the exact interval of bars at which a verdict holds, and two finite checks. |
| `Lex.Basic` | The sorts and the choosers. |
| `Lex.BasicIncome` | Does the code need a basic income? |
| `Lex.BeforeReliance` | Before reliance: a later choice between schedules for a revocable concession, the information that reaches it, and adaptive search. |
| `Lex.BenchmarkGaps` | Questions that a comparison with national law found the derivations had never asked. |
| `Lex.BenchmarkGapsII` | Four questions found by comparing the code with the law-and-economics literature. |
| `Lex.BequestFinite` | The bequest economy of Article X8(2)–(3) with finitely many families, each giver counting its heir's share of its own tax. |
| `Lex.BequestJoint` | One altruistic bequest economy for the whole range of Article X8(2)–(3). |
| `Lex.BodilyIntegrity` | BI, the bodily-integrity limit on the feasible laws. |
| `Lex.BottleneckGuard` | The guard at a chokepoint, and the bottleneck models under the hybrid order. |
| `Lex.Bottlenecks` | Control of dangerous capabilities at bottlenecks. |
| `Lex.BoundedRedistributable` | Premise R (the redistribution of starting endowments for one law) bounded by what the eligible laws can give. |
| `Lex.BoundedRedistributableAudit` | The axioms of the bounded premise R, its model and its twins. |
| `Lex.BoundedRedistributableModel` | The bounded premise R beside every premise of the core, for a group of two, where the core's premise R fails. |
| `Lex.BoundedTransfers` | The transfers premise bounded by what the eligible laws can give (`Contract.BoundedTransfers`). |
| `Lex.BoundedTransfersAudit` | The axioms of the bounded transfers premise, its model and every bounded twin. |
| `Lex.BoundedTransfersModel` | Transfers within reach are consistent with every premise of the core. |
| `Lex.BranchCopies` | Selective copying: the scope of the copy results. |
| `Lex.Bridges` | General bridges from a chooser's optimum, a family of laws and the order of decision to the veil's verdict, and fixed welfare shifts from unequal starting levels. |
| `Lex.BurdenDraw` | The burden of proof allocated by a fair lot per case: the exact set of justified lots (Article K48). |
| `Lex.BurdenStart` | The burden of proof placed on the cheaper prover when that party starts below the other: the exact band in which some chooser prefers it (Article K48(1)). |
| `Lex.BurdensFunds` | The burden of proof with unequal costs of proof, and the fine with a full-compensation fund, for every chooser. |
| `Lex.CDNBan` | The routes that could close the open region of compelled living donation. |
| `Lex.CDNOpen` | Compelled living donation against the best alternative supply regime. |
| `Lex.CDNSC` | The seller's loss s against the compelled donor's loss c, organ by organ. |
| `Lex.CGDerive` | Axiom CG: idle on every pair of laws that differ for finitely many beings; at every horizon it says that a lineage weighs exactly its standing. |
| `Lex.CapAtEqualMean` | The cap on power: of two shares of equal expected value the one with the smaller gain of scale is superior, and the contract's cap is the least share the utilitarian finds optimal, where a larger share has no smaller gain or no smaller harm; aggregates held evenly by copies (Articles 72(3), V102(2), M9(2)). |
| `Lex.Capacity` | Recurring capacity: the nested fixed point of service. |
| `Lex.CareErrors` | Contributory negligence against apportionment by fault when care can fail. |
| `Lex.CareErrorsShips` | The split of a collision loss between two ships at fault, with care errors. |
| `Lex.CareInsured` | Contributory negligence and collision as regimes with an insured class (Articles V57, V191). |
| `Lex.CareResponse` | The measured care response, read into the tort–no-fault breakpoint. |
| `Lex.CascadeEqualityModel` | The order of decision run on remedial measures without transfers. |
| `Lex.CascadeFourModels` | The cascade run on four split models. |
| `Lex.CascadeMerger` | The cascade run in the merger model without transfers. |
| `Lex.CascadeOrder` | The order of the cascade (Const. Art. 63): which swaps change a verdict, and what the veil says. |
| `Lex.CascadePlain` | The tests of the cascade in plain models (no liberty curtailed, every right held, the same checks). |
| `Lex.CascadeRemedies` | The cascade run in cited models: remedial measures, separation, mergers, the anti-avoidance rule. |
| `Lex.CascadeSplitsI` | The cascade run on split models (I). |
| `Lex.CascadeSplitsII` | The tests of the cascade in cited split models (II). |
| `Lex.CascadeSplitsIII` | The cascade run on cited splits (III). |
| `Lex.CascadeSplitsIV` | The tests of the cascade in cited split models (IV). |
| `Lex.CascadeSplitsIb` | The cascade run on split models (I, continued). |
| `Lex.CascadeSplitsV` | The cascade run on cited splits (V). |
| `Lex.CascadeSplitsVII` | The cascade run on four further split models. |
| `Lex.CascadeSpread` | The spread model of `CounterMarket` (Article M55(2)) under the cascade. |
| `Lex.CaseAnswers` | Ten files: the worst guarantee a permitted procedure leaves and when a procedure survives the contract; procurement, leniency, liability routes, delay, a finder's reward, panels. |
| `Lex.CaseLot` | A lot for each case and one draw for all: what the contract can tell apart. |
| `Lex.CaseLotExPost` | A lot between two fixed orders, read ex post: a mixture of their values, so a lot strictly between is never superior to both (Article V64). |
| `Lex.CaseLotTests` | Case lots and one draw for all, test by test. |
| `Lex.CaseLotTestsAudit` | Axiom audit of `Lex.CaseLotTests`. |
| `Lex.Catastrophe` | Irreversible harm across generations, and where the veil then puts the cap on force and computation. |
| `Lex.Characterization` | A characterization of the order of decision. |
| `Lex.CharacterizationCore` | The characterization applied to the core's order of decision. |
| `Lex.ChargeBelowHarm` | A charge below the harm, raised to it: the gains and losses, and the cost of public funds at which the change stops passing (Article M12(3)). |
| `Lex.CheckChances` | A check whose cost falls on those it protects, with independent chances of failure: the choosers split. |
| `Lex.CheckFunding` | Who pays for a check is part of the law. |
| `Lex.CheckFundingAPG` | Who pays for a check, under AP_G. |
| `Lex.CheckJoint` | A check whose cost falls on those it protects, at any joint chance that the two failures coincide. |
| `Lex.Checks` | Checks and balances, clauses (a) and (b) of P3, derived from the veil. |
| `Lex.ChecksOrder` | Checks by bodies, the order of checks and caps, assignment by lot against an assigning official, the checks and suffering steps on benches and layers of review, and the level of review above a polity. |
| `Lex.ChecksPerModel` | The deletion of the checks step, model by model. |
| `Lex.ChoiceConsistency` | Choice consistency of the order of decision. |
| `Lex.ChoiceConsistencyModels` | Choice consistency: the counterexamples, in worlds meeting every axiom. |
| `Lex.ChoicesSettled` | Where the choosers split: the two steps that settle it, with a world for each outcome; a sure cost against a chance of harm; several clearing houses; the exposure cap; a hearing on request; a period set in ignorance. |
| `Lex.ChooserBreadth` | The breadth of the chooser family does work, and unanimity needs a complete list of attitudes. |
| `Lex.ChooserFacts` | The general facts about choosers, once. |
| `Lex.CivilExactConditions` | Court error both ways, the royalty band of a compulsory licence, fraud at the boundary, a cap on a user's loss and its care, a cut under a common shock, discharge of a tort debt that deters nothing. |
| `Lex.CivilGaps` | Open points of the civil chapter: piercing, the sorting rule, the commons, caps on hours. |
| `Lex.CivilGapsII` | Open points of the civil chapter: easy rescue, exceptions, exclusions, priority, creditors, whistleblowers, lockouts, common control, lineage estates, forks after an act. |
| `Lex.CivilItems` | Items of the civil and criminal chapters that needed a proof. |
| `Lex.ClaimReadings` | Four readings a record can get wrong: impossible completions, "only", a bound off its graphs, and descent. |
| `Lex.Clauses.Civil` | Clauses checked against theorems: Chapter 3, Civil. |
| `Lex.Clauses.Civil_1` | Clauses checked against theorems: Chapter 3, Civil, Articles V1 to V14. |
| `Lex.Clauses.Civil_10` | Clauses checked against theorems: Chapter 3, Civil, Articles V78 to V118, remaining paragraphs. |
| `Lex.Clauses.Civil_11` | Clauses checked against theorems: Chapter 3, Civil, Articles V119 to V159, the remainder. |
| `Lex.Clauses.Civil_12` | Clauses checked against theorems: Chapter 3, Civil, Articles V160 to V200, remaining paragraphs. |
| `Lex.Clauses.Civil_2` | Clauses checked against theorems: Chapter 3, Civil, Articles V15 to V26. |
| `Lex.Clauses.Civil_3` | Clauses checked against theorems: Chapter 3, Civil, V21(2) and Articles V27 to V36. |
| `Lex.Clauses.Civil_4` | Clauses checked against theorems: Chapter 3, Civil, Articles V37 to V77. |
| `Lex.Clauses.Civil_5` | Clauses checked against theorems: Chapter 3, Civil, Articles V78 to V118. |
| `Lex.Clauses.Civil_6` | Clauses checked against theorems: Chapter 3, Civil, Articles V119 to V159. |
| `Lex.Clauses.Civil_7` | Clauses checked against theorems: Chapter 3, Civil, Articles V160 to V200. |
| `Lex.Clauses.Civil_8` | Clauses checked against theorems: Chapter 3, Civil, Articles V1 to V46, the remaining paragraphs. |
| `Lex.Clauses.Civil_9` | Clauses checked against theorems: Chapter 3, Civil, Articles V47 to V77, the remaining specs. |
| `Lex.Clauses.Const` | Clauses checked against theorems: Chapter 1, the Constitution. |
| `Lex.Clauses.Const_1` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 1–18. |
| `Lex.Clauses.Const_2` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 21–42. |
| `Lex.Clauses.Const_20` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 103–125. |
| `Lex.Clauses.Const_21` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 126–146. |
| `Lex.Clauses.Const_3` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 51–67. |
| `Lex.Clauses.Const_4` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 74–102. |
| `Lex.Clauses.Const_5` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 72–102, second pass. |
| `Lex.Clauses.Courts` | Clauses checked against theorems: Chapter 2, Courts. |
| `Lex.Clauses.Courts_1` | Clauses checked against theorems: Chapter 2, Courts, part 1. |
| `Lex.Clauses.Courts_2` | Clauses checked against theorems: Chapter 2, Courts, part 2. |
| `Lex.Clauses.Courts_3` | Clauses checked against theorems: Chapter 2, Courts, part 3. |
| `Lex.Clauses.Courts_4` | Clauses checked against theorems: Chapter 2, Courts, part 4. |
| `Lex.Clauses.Courts_5` | Clauses checked against theorems: Chapter 2, Courts, part 5. |
| `Lex.Clauses.Courts_6` | Clauses checked against theorems: Chapter 2, Courts, part 6. |
| `Lex.Clauses.Criminal` | Clauses checked against theorems: Chapter 4, Criminal. |
| `Lex.Clauses.Criminal_1` | Clauses checked against theorems: Chapter 4, Criminal, part 1 (Parts I and II: R1, R7, R14, R2, R3). |
| `Lex.Clauses.Criminal_2` | Clauses checked against theorems: Chapter 4, Criminal, part 2 (Part III, R8 to R13). |
| `Lex.Clauses.Criminal_3` | Clauses checked against theorems: Chapter 4, Criminal, part 3 (Part III, R25 to R27). |
| `Lex.Clauses.Criminal_4` | Clauses checked against theorems: Chapter 4, Criminal, part 4 (Part III, R28 to R36). |
| `Lex.Clauses.Criminal_5` | Clauses checked against theorems: Chapter 4, Criminal, part 5 (Part IV, sanctions: R4, R15, R19, R21). |
| `Lex.Clauses.Criminal_6` | Clauses checked against theorems: Chapter 4, Criminal, part 6 (Parts V and VI: R5, R6, R55). |
| `Lex.Clauses.Criminal_7` | Clauses checked against theorems: Chapter 4, Criminal, part 7 (Parts VII and VIII: R38, R42, R54). |
| `Lex.Clauses.Criminal_8` | Clauses checked against theorems: Chapter 4, Criminal, part 8 (the paragraphs left by parts 1 to 7: R10(2), R13(4), R4(4), R15(2), R16, R17, R18, R19, R20, R23(4)). |
| `Lex.Clauses.Criminal_9` | Clauses checked against theorems: Chapter 4, Criminal, part 9 (R29(1), R30(1), R43(2), R54(4), (6), R55(4)). |
| `Lex.Clauses.Intl` | Clauses checked against theorems: Chapter 7, International. |
| `Lex.Clauses.Intl_1` | Clauses checked against theorems: Chapter 7, International, Part I. |
| `Lex.Clauses.Intl_2` | Clauses checked against theorems: Chapter 7, International, Part II (a): I2, I3. |
| `Lex.Clauses.Intl_20` | Clauses checked against theorems: Chapter 7, International, Part V. |
| `Lex.Clauses.Intl_21` | Clauses checked against theorems: Chapter 7, International, Part VI. |
| `Lex.Clauses.Intl_22` | Clauses checked against theorems: Chapter 7, International, Part VII. |
| `Lex.Clauses.Intl_23` | Clauses checked against theorems: Chapter 7, International, Part VIII. |
| `Lex.Clauses.Intl_24` | Clauses checked against theorems: Chapter 7, International, Part IX. |
| `Lex.Clauses.Intl_3` | Clauses checked against theorems: Chapter 7, International, Part II (b): I63 to I68. |
| `Lex.Clauses.Intl_4` | Clauses checked against theorems: Chapter 7, International, Part II (c): I89, I8, I90, I9, I11, I12, I14, I15, I70, I72. |
| `Lex.Clauses.Intl_5` | Clauses checked against theorems: Chapter 7, International, Part III, Movement. |
| `Lex.Clauses.Intl_6` | Clauses checked against theorems: Chapter 7, International, Part IV, Peace. |
| `Lex.Clauses.Market` | Clauses checked against theorems: Chapter 5, Market failures. |
| `Lex.Clauses.Market_1` | Clauses checked against theorems: Chapter 5, Market failures, part 1. |
| `Lex.Clauses.Market_10` | Clauses checked against theorems: Chapter 5, Market failures, part 10. |
| `Lex.Clauses.Market_2` | Clauses checked against theorems: Chapter 5, Market failures, part 2. |
| `Lex.Clauses.Market_20` | Clauses checked against theorems: Chapter 5, Market failures, part 20. |
| `Lex.Clauses.Market_21` | Clauses checked against theorems: Chapter 5, Market failures, part 21. |
| `Lex.Clauses.Market_22` | Clauses checked against theorems: Chapter 5, Market failures, part 22. |
| `Lex.Clauses.Market_3` | Clauses checked against theorems: Chapter 5, Market failures, part 3. |
| `Lex.Clauses.Market_4` | Clauses checked against theorems: Chapter 5, Market failures, part 4. |
| `Lex.Clauses.Market_40` | Clauses checked against theorems: Chapter 5, Market failures, part 40. |
| `Lex.Clauses.Market_41` | Clauses checked against theorems: Chapter 5, Market failures, part 41. |
| `Lex.Clauses.Market_42` | Clauses checked against theorems: Chapter 5, Market failures, part 42. |
| `Lex.Clauses.Market_43` | Clauses checked against theorems: Chapter 5, Market failures, part 43. |
| `Lex.Clauses.Market_44` | Clauses checked against theorems: Chapter 5, Market failures, part 44. |
| `Lex.Clauses.Market_5` | Clauses checked against theorems: Chapter 5, Market failures, part 5. |
| `Lex.Clauses.Market_6` | Clauses checked against theorems: Chapter 5, Market failures, part 6. |
| `Lex.Clauses.Market_7` | Clauses checked against theorems: Chapter 5, Market failures, part 7. |
| `Lex.Clauses.Market_8` | Clauses checked against theorems: Chapter 5, Market failures, part 8. |
| `Lex.Clauses.Market_9` | Clauses checked against theorems: Chapter 5, Market failures, part 9. |
| `Lex.Clauses.Qual.Annex_02a` | Annex (volume 13), the constitution: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_02b` | Annex (volume 13), the constitution: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_03` | Annex (volume 13), courts and procedure: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_04a` | Annex (volume 13), civil law: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_04b` | Annex (volume 13), civil law: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_05` | Annex (volume 13), criminal law: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_06a` | Annex (volume 13), laws against market failures: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_06b` | Annex (volume 13), laws against market failures: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_07` | Annex (volume 13), tax law: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_08` | Annex (volume 13), international and interplanetary law: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_S` | Annex (volume 13), laws the choosers split on: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Civil_1` | Qualitative clauses: Chapter 3, Civil, Articles V193 to V200 (associations). |
| `Lex.Clauses.Qual.Civil_2` | Qualitative clauses: Chapter 3, Civil, Articles V188 to V192 (maritime law). |
| `Lex.Clauses.Qual.Civil_3` | Qualitative clauses: Chapter 3, Civil, Articles V182 to V187 (succession). |
| `Lex.Clauses.Qual.Civil_4` | Qualitative clauses: Chapter 3, Civil, V185(4) and V186(1) for other creditors. |
| `Lex.Clauses.Qual.Civil_5` | Qualitative clauses: Chapter 3, Civil, Articles V176 to V181 (work). |
| `Lex.Clauses.Qual.Civil_6` | Qualitative clauses: Chapter 3, Civil, Articles V168 to V175 (particular contracts). |
| `Lex.Clauses.Qual.Civil_7` | Qualitative clauses: Chapter 3, Civil, Articles V154 to V157 (unions). |
| `Lex.Clauses.Qual.Const_1` | Qualitative clauses checked against theorems: Chapter 1, Part I (Articles 1–7). |
| `Lex.Clauses.Qual.Const_10` | Qualitative clauses checked against theorems: Chapter 1, Articles 18–20. |
| `Lex.Clauses.Qual.Const_11` | Qualitative clauses checked against theorems: Chapter 1, Articles 21–23. |
| `Lex.Clauses.Qual.Const_12` | Qualitative clauses checked against theorems: Chapter 1, Articles 24–26. |
| `Lex.Clauses.Qual.Const_14` | Qualitative clauses checked against theorems: Chapter 1, Articles 27–31. |
| `Lex.Clauses.Qual.Const_15` | Qualitative clauses checked against theorems: Chapter 1, Articles 33–39. |
| `Lex.Clauses.Qual.Const_16` | Qualitative clauses checked against theorems: Chapter 1, Articles 40–41. |
| `Lex.Clauses.Qual.Const_17` | Qualitative clauses checked against theorems: Chapter 1, Articles 42–45. |
| `Lex.Clauses.Qual.Const_18` | Qualitative clauses checked against theorems: Chapter 1, Articles 46–50. |
| `Lex.Clauses.Qual.Const_19` | Qualitative clauses checked against theorems: Chapter 1, Articles 51–60. |
| `Lex.Clauses.Qual.Const_2` | Qualitative clauses checked against theorems: Chapter 1, Articles 8–9. |
| `Lex.Clauses.Qual.Const_3` | Qualitative clauses checked against theorems: Chapter 1, Articles 10–12. |
| `Lex.Clauses.Qual.Const_30` | Qualitative clauses checked against theorems: Chapter 1, Articles 61–62. |
| `Lex.Clauses.Qual.Const_31` | Qualitative clauses checked against theorems: Chapter 1, Article 64. |
| `Lex.Clauses.Qual.Const_32` | Qualitative clauses checked against theorems: Chapter 1, Articles 65–69. |
| `Lex.Clauses.Qual.Const_33` | Qualitative clauses checked against theorems: Chapter 1, Articles 70–79. |
| `Lex.Clauses.Qual.Const_34` | Qualitative clauses checked against theorems: Chapter 1, Articles 80–90. |
| `Lex.Clauses.Qual.Const_35` | Qualitative clauses checked against theorems: Chapter 1, Articles 91–102. |
| `Lex.Clauses.Qual.Const_4` | Qualitative clauses checked against theorems: Chapter 1, Article 13. |
| `Lex.Clauses.Qual.Const_5` | Qualitative clauses checked against theorems: Chapter 1, Articles 14–15. |
| `Lex.Clauses.Qual.Const_50` | Qualitative clauses checked against theorems: Chapter 1, Articles 103–110. |
| `Lex.Clauses.Qual.Const_51` | Qualitative clauses checked against theorems: Chapter 1, Articles 111–118. |
| `Lex.Clauses.Qual.Const_52` | Qualitative clauses checked against theorems: Chapter 1, Articles 119–125. |
| `Lex.Clauses.Qual.Const_53` | Qualitative clauses checked against theorems: Chapter 1, Articles 126–136. |
| `Lex.Clauses.Qual.Const_54` | Qualitative clauses checked against theorems: Chapter 1, Part IX, Articles 137–146. |
| `Lex.Clauses.Qual.Const_6` | Qualitative clauses checked against theorems: Chapter 1, Articles 16–17. |
| `Lex.Clauses.Qual.Courts_1` | Qualitative clause specifications, Chapter 2 (Courts), part 1: Articles K2 to K5. |
| `Lex.Clauses.Qual.Courts_2` | Qualitative clause specifications, Chapter 2 (Courts), part 2: Articles K6 to K10. |
| `Lex.Clauses.Qual.Courts_20` | Qualitative clause specifications, Chapter 2 (Courts), part 20: Articles K56 to K60. |
| `Lex.Clauses.Qual.Courts_21` | Qualitative clause specifications, Chapter 2 (Courts), part 21: Articles K61 to K65. |
| `Lex.Clauses.Qual.Courts_22` | Qualitative clause specifications, Chapter 2 (Courts), part 22: Articles K66 to K69. |
| `Lex.Clauses.Qual.Courts_23` | Qualitative clause specifications, Chapter 2 (Courts), part 23: Articles K70 to K74. |
| `Lex.Clauses.Qual.Courts_24` | Qualitative clause specifications, Chapter 2 (Courts), part 24: Articles K75 to K78. |
| `Lex.Clauses.Qual.Courts_25` | Qualitative clause specifications, Chapter 2 (Courts), part 25: Articles K80 to K86. |
| `Lex.Clauses.Qual.Courts_3` | Qualitative clause specifications, Chapter 2 (Courts), part 3: Articles K11 to K20. |
| `Lex.Clauses.Qual.Courts_4` | Qualitative clause specifications, Chapter 2 (Courts), part 4: Articles K21 to K29. |
| `Lex.Clauses.Qual.Courts_5` | Qualitative clause specifications, Chapter 2 (Courts), part 5: Articles K30 to K35, the profession. |
| `Lex.Clauses.Qual.Courts_6` | Qualitative clause specifications, Chapter 2 (Courts), part 6: Articles K36 to K39. |
| `Lex.Clauses.Qual.Courts_7` | Qualitative clause specifications, Chapter 2 (Courts), part 7: Articles K40 to K45. |
| `Lex.Clauses.Qual.Courts_8` | Qualitative clause specifications, Chapter 2 (Courts), part 8: Articles K47 to K52, evidence. |
| `Lex.Clauses.Qual.Courts_9` | Qualitative clause specifications, Chapter 2 (Courts), part 9: Articles K53 to K55. |
| `Lex.Clauses.Qual.Criminal_1` | Qualitative clause specs: Chapter 4, Criminal, part 1 (Parts I to III: R1 to R36). |
| `Lex.Clauses.Qual.Criminal_2` | Qualitative clause specs: Chapter 4, Criminal, part 2 (Part IV: sanctions, R16 to R22). |
| `Lex.Clauses.Qual.Criminal_3` | Qualitative clause specs: Chapter 4, Criminal, part 3 (Parts V to VIII: R5, R55, R54, R38 to R53). |
| `Lex.Clauses.Qual.FeaturesAnnex` | Features for the annex's clause specifications. |
| `Lex.Clauses.Qual.FeaturesCivil` | Features for the qualitative clause specs of Chapter 3, Civil. |
| `Lex.Clauses.Qual.FeaturesConst` | Features for the qualitative clauses of Chapter 1, the Constitution. |
| `Lex.Clauses.Qual.FeaturesConst3` | Features for the qualitative clauses of Chapter 1, Articles 61–102. |
| `Lex.Clauses.Qual.FeaturesConst4` | Features for the qualitative clauses of Chapter 1, Articles 103–146. |
| `Lex.Clauses.Qual.FeaturesCourts` | Qualitative clause specifications, Chapter 2 (Courts): shared feature predicates. |
| `Lex.Clauses.Qual.FeaturesCriminal` | Qualitative clause specs: the shared features (Chapter 4, Criminal). |
| `Lex.Clauses.Qual.FeaturesMarket` | Qualitative clause specs, Chapter 5 (Market failures): shared features. |
| `Lex.Clauses.Qual.FeaturesTax` | Qualitative clause specifications: shared predicates for Chapter 6, Tax. |
| `Lex.Clauses.Qual.Intl_1` | Qualitative clauses checked against theorems: Chapter 7, International, Parts I and II (to I68). |
| `Lex.Clauses.Qual.Intl_10` | Qualitative clauses checked against theorems: Chapter 7, International, Part V. |
| `Lex.Clauses.Qual.Intl_11` | Qualitative clauses checked against theorems: Chapter 7, International, Part VI. |
| `Lex.Clauses.Qual.Intl_12` | Qualitative clauses checked against theorems: Chapter 7, International, Part VII. |
| `Lex.Clauses.Qual.Intl_13` | Qualitative clauses checked against theorems: Chapter 7, International, Part VIII. |
| `Lex.Clauses.Qual.Intl_14` | Qualitative clauses checked against theorems: Chapter 7, International, Part IX. |
| `Lex.Clauses.Qual.Intl_2` | Qualitative clauses checked against theorems: Chapter 7, International, Part II from I8. |
| `Lex.Clauses.Qual.Intl_3` | Qualitative clauses checked against theorems: Chapter 7, International, Part III. |
| `Lex.Clauses.Qual.Intl_4` | Qualitative clauses checked against theorems: Chapter 7, International, Part IV. |
| `Lex.Clauses.Qual.Market_1` | Qualitative clause specs: Chapter 5, Market failures, part 1. |
| `Lex.Clauses.Qual.Market_10` | Qualitative clause specs: Chapter 5, Market failures, part 10. |
| `Lex.Clauses.Qual.Market_11` | Qualitative clause specs: Chapter 5, Market failures, part 11. |
| `Lex.Clauses.Qual.Market_12` | Qualitative clause specs: Chapter 5, Market failures, part 12. |
| `Lex.Clauses.Qual.Market_14` | Qualitative clause specs: Chapter 5, Market failures, part 14. |
| `Lex.Clauses.Qual.Market_15` | Qualitative clause specs: Chapter 5, Market failures, part 15. |
| `Lex.Clauses.Qual.Market_16` | Qualitative clause specs: Chapter 5, Market failures, part 16. |
| `Lex.Clauses.Qual.Market_17` | Qualitative clause specs: Chapter 5, Market failures, part 17. |
| `Lex.Clauses.Qual.Market_18` | Qualitative clause specs: Chapter 5, Market failures, part 18. |
| `Lex.Clauses.Qual.Market_19` | Qualitative clause specs: Chapter 5, Market failures, part 19. |
| `Lex.Clauses.Qual.Market_2` | Qualitative clause specs: Chapter 5, Market failures, part 2. |
| `Lex.Clauses.Qual.Market_20` | Qualitative clause specs: Chapter 5, Market failures, part 20. |
| `Lex.Clauses.Qual.Market_21` | Qualitative clause specs: Chapter 5, Market failures, part 21. |
| `Lex.Clauses.Qual.Market_22` | Qualitative clause specs: Chapter 5, Market failures, Part XI, Health. |
| `Lex.Clauses.Qual.Market_23` | Qualitative clause specs: Chapter 5, Market failures, Parts XI–XII: pandemic powers, education. |
| `Lex.Clauses.Qual.Market_24` | Qualitative clause specs: Chapter 5, Market failures, Part XII: places of learning. |
| `Lex.Clauses.Qual.Market_25` | Qualitative clause specs: Chapter 5, Market failures, Part XIII: energy, agriculture, public lands. |
| `Lex.Clauses.Qual.Market_3` | Qualitative clause specs: Chapter 5, Market failures, part 3. |
| `Lex.Clauses.Qual.Market_4` | Qualitative clause specs: Chapter 5, Market failures, part 4. |
| `Lex.Clauses.Qual.Market_5` | Qualitative clause specs: Chapter 5, Market failures, part 5. |
| `Lex.Clauses.Qual.Market_6` | Qualitative clause specs: Chapter 5, Market failures, part 6. |
| `Lex.Clauses.Qual.Market_7` | Qualitative clause specs: Chapter 5, Market failures, part 7. |
| `Lex.Clauses.Qual.Tax_1` | Qualitative clauses checked against theorems: Chapter 6, Tax, part 1. |
| `Lex.Clauses.Qual.Tax_2` | Qualitative clauses checked against theorems: Chapter 6, Tax, part 2. |
| `Lex.Clauses.Qual.Tax_3` | Qualitative clauses checked against theorems: Chapter 6, Tax, part 3. |
| `Lex.Clauses.Qual.Tax_4` | Qualitative clauses checked against theorems: Chapter 6, Tax, part 4. |
| `Lex.Clauses.Tax` | Clauses checked against theorems: Chapter 6, Tax. |
| `Lex.Clauses.Tax_1` | Clauses checked against theorems: Chapter 6, Tax, part 1. |
| `Lex.Clauses.Tax_2` | Clauses checked against theorems: Chapter 6, Tax, part 2. |
| `Lex.Clauses.Tax_3` | Clauses checked against theorems: Chapter 6, Tax, part 3. |
| `Lex.Clauses.Tax_4` | Clauses checked against theorems: Chapter 6, Tax, part 4. |
| `Lex.CleanLifts` | Verdicts lifted from their models to the contract. |
| `Lex.CodexRate` | The Codex's own combined marginal rate, and where it places λ. |
| `Lex.CoinFreedom` | A public coin and the freedom test: where laws of the same provisions leave the same welfare, a coin between two such laws moves nothing; and a law that draws between two laws of the same provisions passes the freedom test if each of the two does. |
| `Lex.CoinRange` | The bar, the deal and the coins between them: the exact range over a continuum of chances. |
| `Lex.CommercialFinance` | Secured transactions, mortgages, receivables, payments and the bankruptcy interface. |
| `Lex.Commitment` | Commitments that protect a guarantee against every future menu. |
| `Lex.CommitmentFamily` | A family in which every addition is needed: the arithmetic for every k. |
| `Lex.CommonOrder` | When averaging risk from nature keeps a state-by-state verdict. |
| `Lex.CommonOrderMix` | Under one common order, every mixture of laws is decided by a linear test. |
| `Lex.CommonOrderNec` | The common order is necessary as well as sufficient, for beings of equal standing. |
| `Lex.CommonSource` | A common source behind two checks: the procurement exception, moving control, copying and inspection. |
| `Lex.CompelledDonation` | Compelled living donation judged as a standing regime under the hybrid order. |
| `Lex.Composition` | Composition of articles: a frame rule for the veil, and where it fails. |
| `Lex.Concentration` | Where the veil puts the cap on concentrated power. |
| `Lex.ConcessionAssurance` | A revocable concession: compensation, evidence from two registers, a shared treasury and a later assembly. |
| `Lex.ConfinementLots` | Confining one who refuses a fine, by a draw of any chance whose risk is averaged: the draws the contract leaves, and those the order of decision keeps where nobody suffers (Article M99(5)). |
| `Lex.ConflictGraph` | The finest independent division is given by the minimal conflicts, and tied tasks need not compose. |
| `Lex.ConflictOfLaws` | Which polity's law governs a case that touches several, which polity's courts hear it, when one polity gives effect to another's judgments, how a child taken across a border is returned, which polity may prosecute, and when a being is handed to another polity's courts. |
| `Lex.CongruenceTests` | Test values of a law that uses several actions, from those of its actions. |
| `Lex.CongruenceTestsAudit` | Axiom audit of `Lex.CongruenceTests`. |
| `Lex.ConsentDerived` | Can the consent clause of step 1 be derived? |
| `Lex.ConstCapacity` | C16: the functional test of capacity is the hypothesis set of Article 13(1)'s derivation. |
| `Lex.ConstCreation` | C8: does premise SEC cover compelled creation? (`cc_of_sec`). |
| `Lex.ConstDraw` | C29: the endpoint draw between tied medians, and no chance for a median that is nobody's peak. |
| `Lex.ConstFamiliesII` | Constitution: models for the remaining rows. |
| `Lex.ConstGaps` | Open points of the constitution: animal protection over the menu, panels, the reviewed trustee, the declassifier under G3. |
| `Lex.ConstGapsII` | Open points of the constitution: regulation curtailing a protected being, both laws justified on a wider menu, terms, limits and sunsets through the cascade. |
| `Lex.ConstGapsIII` | Open points of the constitution: renewal of emergency powers at a cost, derogation with an independent declarer, the in-work credit. |
| `Lex.ConstLeave` | C26: restricted or closed leave to appeal is dominated by the threshold rule. |
| `Lex.ConstLevy` | C6: a fine on a trigger is beaten by the charge on the same trigger (Article 4(1)). |
| `Lex.ConstPremises` | Four premises of the constitutional chapter made theorems of the veil. |
| `Lex.ConstQuota` | C36: the quota for a permanent question when entrenched rules lapse (premise HZ). |
| `Lex.ConstRangesPairs` | Ranges of justified laws, pairs whose suffering crosses, and four record models. |
| `Lex.ConstRegimes` | C17 and C21(a): two regime models (ending the life of a being without capacity; consent given to a power-holder). |
| `Lex.ConstSwitch` | C12: which step of the order of decision keeps the switch, at every dread intensity. |
| `Lex.ContinuumExistence` | Justified laws on a compact menu of laws with continuous welfare. |
| `Lex.Contracts` | Contract law (the civil-law chapter). |
| `Lex.ContractsII` | The rest of the law of contract. |
| `Lex.ConvictionLots` | Conviction by lot on balanced evidence (Article K48(5)): which lots the contract leaves, and that the order of decision keeps acquittal. |
| `Lex.CopiesCovering` | When a lineage can carry several residential elections at once by making copies. |
| `Lex.CopiesMaximin` | The maximin earnings schedule when the lower earners are copies. |
| `Lex.CopiesPair` | The veil's verdict on a pair of beings of unequal chances, as copies of lineages of unequal size: fraud, transfers, liability, divisions, pools. |
| `Lex.CopyShares` | Which copies answer: the sanction divided between the doer and a copy that diverged before the act. |
| `Lex.CopyWeightForced` | The share 1/k is the only weight per copy under which copying changes no verdict. |
| `Lex.CoreAPG` | The contract's verdict with AP_G built in. |
| `Lex.CoreAPGBridge` | The core's AP_G verdict (`Lex.CoreAPG`) is the AP_G of `Lex.APCommonFactor`, so every AP_G row proved is a statement about the core. |
| `Lex.CoreAPGCases` | Neither verdict implies the other. |
| `Lex.CoreAPGGap` | The gap transfer for every kind of core verdict. |
| `Lex.CoreAPGPorts` | The pair engine of `Lex.CoreAPG` applied to rows that rested on premise CO. |
| `Lex.CoreConsistency` | Three places where the core is brought into line with the adopted architecture. |
| `Lex.CoreExtElections` | Two extensions of Lex.Elections. |
| `Lex.CoreExtJoint` | One model of humans alone carrying premises CG and R, merged beings as actors, G3 and premise AW at once. |
| `Lex.CoreExtPopulation` | The core extended by law-dependent existence: the onset of standing with variable populations (Const. Arts. 5(6), 18, 19). |
| `Lex.CoreExtSilence` | How levels read each other's silence: a higher level's silence against a decision to leave a field free (Const. Art. 115(3)). |
| `Lex.CoreExtSites` | A grain of place finer than the core's: polities on one planet told apart below `World.place` (Const. Art. 121). |
| `Lex.CoreExtWeights` | Two extensions of the core that concern weights. |
| `Lex.CoreExtensions` | The extensions of the core, each conservative over it. |
| `Lex.CoreInstances` | The core's general lemmas instantiated where the Codex read them without a theorem of their own. |
| `Lex.CoreOD` | Axiom OD in force: the order of decision under AP_G. |
| `Lex.Corporations` | Legal entities and corporations, the civil-law chapter. |
| `Lex.CorporationsII` | Partnerships; distributions and fraudulent transfers; non-profits and cooperatives; entities with no beings behind them; owners beyond the residual and codetermination. |
| `Lex.CorporationsIII` | Directors' duty of care and the business judgment rule; voting, proxy contests and derivative suits; controlling shareholders, freeze-outs and executive pay; competition among polities' corporate laws. |
| `Lex.CorrelatedBenches` | The size of a bench whose judges' errors are dependent (Article K11(5)). |
| `Lex.CostBenefit` | The cost–benefit method, derived from the veil. |
| `Lex.CostlyDraw` | A fair draw that costs something. |
| `Lex.CostlyTransfers` | The transfer results with a cost of public funds `λ ≥ 1`. |
| `Lex.CostlyTwoGroup` | Costly transfers between two equal groups: the permitted range in every case. |
| `Lex.CostlyTwoGroupOrder` | The order of decision on the costly two-group menu. |
| `Lex.CounterCivil` | Counterexamples to readings of the civil chapter (Articles V23(1), V28(2), V36(1), V38(1), V158(2)). |
| `Lex.CounterConst` | Counterexamples to the reach of derived articles of the constitution (Const. Arts. 8(3), 12(2), 23(1), 42(1), 51, 92(1), 131(1)). |
| `Lex.CounterCourts` | Counterexamples to the reach of three articles of the courts chapter (Articles K36(7), K40(3), K47(1)). |
| `Lex.CounterCriminal` | Counterexamples to the reach of two articles of the criminal chapter (Articles R25(1), R27(1)). |
| `Lex.CounterIntl` | Counterexamples to the reach of two international rules (Articles I3(2), I4(5)). |
| `Lex.CounterMarket` | Counterexamples to the reach of derived paragraphs of the market chapter (Articles M4(2), M6, M12, M45(2), M55(2), M96(1)). |
| `Lex.CounterTax` | Counterexamples to the reach of three tax rules (Articles X2(1), X2(2), X4(1)). |
| `Lex.Courts` | The court system and procedures, derived from the veil. |
| `Lex.CourtsChain` | Appeal chains whose levels differ (full review, review of the cases appealed, a summary level), their costs, and the veil's choice among them. |
| `Lex.CourtsGaps` | Open points of the courts chapter: measures on uncertain evidence, overruling, incapacitation, collateral review, settlement offers, arbitral review, challenges, published votes, choice of fact-finder. |
| `Lex.CourtsItems` | Items of the courts chapter that needed a proof. |
| `Lex.CourtsRiskReadings` | How the courts' results read risk, ties, benches and the decisive event. |
| `Lex.CoverageVertex` | A verdict for a whole region of laws proved from its corners; the sign test of the exact search. |
| `Lex.CrimPairs` | Pairs of criminal-law rules under the order of decision. |
| `Lex.Criminal` | The criminal-law chapter, derived from the veil. |
| `Lex.CriminalGaps` | Open points of the criminal chapter: exceptions with deep losses, fines to victims and funds, entity fines, penal labour, solicitation. |
| `Lex.CriminalGeneral` | The general part of criminal law, derived from the veil. |
| `Lex.CriminalLevels` | Exact conditions for a duty to retreat, the review of a detention, the fine net of compensation, and shared costs and gains. A defense that bars harmless resistance is not kept beside the same defense leaving it free, where the freer law passes the freedom test and the beings given unequal rights are alike in the test of both laws or of neither (Articles R4(6), R6, R16(2), R18(3), R25(4), R26(1), 67(2), V115(3), V123(2), I19(1)). |
| `Lex.CriminalProcedure` | Criminal procedure, derived from the veil. |
| `Lex.CriticalLevelZ` | What the veil over possible beings says about the critical level z. |
| `Lex.CrossingDeprivation` | Laws that each deprive someone more than the other: the order of decision, case by case. |
| `Lex.CrossingLottery` | Two laws that each deprive someone more: step 1 by the lottery comparison. |
| `Lex.CulturalProperty` | Restitution of stolen and looted cultural property (good-faith purchase, limitation, the discovery rule), export bans and national treasures against purchase options, moral rights in works of art, resale royalties (droit de suite). |
| `Lex.CurbFreerPasses` | A curtailment against its lift: wherever the lift passes the suffering test it is kept alone, except where only the curtailment meets the floor (Article I17(5)). |
| `Lex.Cyberspace` | Where beings that live in cyberspace are governed, what they own, how their hosting, security, taxes, data, moves and copies are ruled, and how polities act against offences and operations across their borders. |
| `Lex.DeepSplitOrder` | Laws that split the choosers over the deepest loss (Article 24(6)) under the order of decision: when both are kept and when one alone. |
| `Lex.Defence` | Armed forces under civilian control, deployment by concurrence, national consent and the pooled force, conscription as a tax in kind, conscientious objection, strikes in the armed forces, and resistance as a last resort. |
| `Lex.Defences` | Justifications and excuses, derived from the veil. |
| `Lex.DegradingTransfer` | Premise DM stated, and I49, I78, I37 proved under it. |
| `Lex.DelegationService` | Sharing interchangeable work between two offices that may lose their messages. |
| `Lex.Derived` | The headline results in one place. |
| `Lex.DerivedCivil` | Civil law: defaults derived over their families. |
| `Lex.DerivedCivilII` | Civil law: defaults derived over their families, continued. |
| `Lex.DerivedConstCourts` | Choices of the constitution and the courts chapter that a proof can settle. |
| `Lex.DerivedRMXI` | Choices removed by proof: criminal law, market failures, international law (I). |
| `Lex.DerivedRMXII` | Choices removed by proof: tax, market failures, international law (II). |
| `Lex.DerivedResidues` | Residues of stipulated choices that a proof removes. |
| `Lex.DeterrenceMargin` | When a least sufficient fine exists, the margin it needs under uncertainty, when a schedule displaces offenders to worse acts, and the price of a corrupt concurrence. |
| `Lex.Disclosure` | How much a remedy must reveal: the disclosure theorem. |
| `Lex.DisclosureBar` | A bar on disclosing what one knows of another curtails the discloser: when it passes the freedom test, and what the order of decision keeps; an office's disclosure; the secrecy of tax returns (Articles 45(5), 49, V106(1), X41(4)). |
| `Lex.DisclosureBoundedTransfers` | Disclosure priced at the chance the discloser faces, and four results restated under transfers within reach. |
| `Lex.Discover` | Discovering where an article fails: survivor sets and claim kinds. |
| `Lex.DiscoverDemo` | Two synthetic demonstrations of a discovered failure. |
| `Lex.DiscoveryGuards` | Guards for the exact search: an isolated admitted point, bounds that test nothing, ties at the least sufficient reduction, and counts. |
| `Lex.Division` | When separately permitted choices compose: the finest independent division. |
| `Lex.DoubleDistortion` | Redistribute through the tax system, not through legal rules (Kaplow and Shavell 1994), and where the veil agrees or differs. |
| `Lex.DrawAudit` | What a draw decides: independent case lots, the defense at its threshold, a measure not in force, contracts with one or two states, splits. |
| `Lex.DrawBandOrder` | The order of decision in the band of a measure on uncertain evidence. |
| `Lex.DrawOrder` | The order of decision on a range of fair draws. |
| `Lex.DrawRanges` | Permitted ranges of fair draws between two laws. |
| `Lex.DrawStatewise` | Draws between laws and statewise dominance. |
| `Lex.DreadSym` | Dread on both sides. |
| `Lex.DueProcess` | The rule of law and criminal procedure, derived from the veil. |
| `Lex.Durability` | Durability of a guarantee against future alternatives: the treatment example. |
| `Lex.DurabilityFounding` | Durability at founding: plans over the futures that new laws may bring. |
| `Lex.ECWeak` | Premise EC weakened to the actors each result names: independent checks, a second chamber, renewal, separation of powers. |
| `Lex.Education` | Education. |
| `Lex.EducationII` | Rights within schools and universities (Article 006.76). |
| `Lex.Elections` | The vote, representation and its finance. |
| `Lex.EmergencyPair` | A power used on uncertain evidence against withholding it: when either has the superior lottery of suffering, the threshold with weights, and which the order of decision keeps (Articles I16(4), I17(6), K25(1), K68, K70, R11(3), R12(1), R17(1), R19(4), R25(6)). |
| `Lex.Employment` | Labour law. |
| `Lex.Environment` | When the contract under the veil protects Earth's environment. |
| `Lex.EpsMeasure` | Measuring ε: from the share of wrongful convictions to the deterrence factor. |
| `Lex.EqualLevels` | The costly two-group menu, groups of any two sizes, where the two equalizing levels are equal or the restriction fails the freedom test: the laws the order of decision keeps (Chapter 5). |
| `Lex.EqualRights` | P1 (equal rights) derived from the contract under the veil. |
| `Lex.EqualRightsAPG` | The free fair draw under AP_G. |
| `Lex.EqualityII` | Remedial and affirmative measures, indirect discrimination, accommodation, legal sex and sex-separated settings. |
| `Lex.EqualizeBound` | The equal split of the largest total is justified; a model for the double distortion's headline. |
| `Lex.EvenDivision` | A holding divided among any number of copies: every chooser weakly prefers the even division, where the harm is convex and every set of copies of one size is as likely as any other to be the bad one; without that last condition it fails for three copies (Articles V102(4), M9(3)). |
| `Lex.EveryLot` | Model contracts in which every chance of conviction on every record is a feasible law, so that theorems of `Lex.AveragedConvictions` speak of laws that exist; the risk of record and lot is entered at its mean, not derived. |
| `Lex.Evidence` | The law of evidence, derived from the veil. |
| `Lex.EvidenceBreakpoint` | The admission standard as a dial, and each verdict's breakpoint. |
| `Lex.EvidencePurchase` | When the office buys evidence: selective upgrades, an early reservation, a late draw and a supplier who may arrive. |
| `Lex.Existence` | The order of the veil, the existence of justified laws, and the independence of six of the code's principles from the veil. |
| `Lex.ExportRenewal` | The charge on exports in a general linear market (Article X33(2)(a)), and the renewal of emergency powers when concurrence has a cost (Const. Art. 102(4)). |
| `Lex.FVKappa` | The full-value (FV) award multiple re-derived under the adapting reference point, replacing the static `κ̄ · market value` of `Lex.AbstractPremises`. |
| `Lex.Family` | The family. |
| `Lex.FederalCourts` | Levels of government in conflict, and courts of several levels, derived from the veil. |
| `Lex.Finance` | Financial stability (laws against market failures). |
| `Lex.FiniteLots` | Two laws compared at finitely many positions: the contract's comparison is that of two finite tables, and the capped choosers decide it; where the higher a position stands the less it gains, a law with no smaller mean is superior unless the lotteries are the same. |
| `Lex.FiscalFixedPoint` | The fiscal fixed point: existence for divisible marginal programmes, and the threshold counterexample. |
| `Lex.FloorCases` | The floor in the cases of Articles 16(1), 19(2), 19(4) and 127(3): which end it keeps, bystanders, plans, the precision of a lottery. |
| `Lex.FloorModels` | One floor for every admitted model: the veil over models fixes the floor's scope. |
| `Lex.FloorScope` | The scope of the floor: who sets the level, which contract keeps a passer, plans across futures. |
| `Lex.FloorStartBands` | Draws where one side starts lower: only the floor separates the draws left (Articles K2 and K36(1)). |
| `Lex.ForceDefence` | Force in defence, three questions the code left open. |
| `Lex.FoundationAxioms` | Three stipulations derived from weaker, general axioms. |
| `Lex.FoundationAxioms2` | Three more assumptions behind the contract derived. |
| `Lex.FoundationsGaps` | Exit, risk-sharing between units and a costly rotation: what moves the veil between levels of government, and when equal rights by rotation are derived. |
| `Lex.FoundationsThree` | Three stipulations about the veil's form, judged by derivation. |
| `Lex.FourLimits` | One society with courts in which all four domain limits hold together with the core's premises and the ranked rules; what each limit excludes, and what the choosers would say of it. |
| `Lex.Freedom` | P7 (freedom) restated as an ex ante weighing and derived from the veil; paternalism as the code settles it. |
| `Lex.FreedomRowCases` | A restriction against its lift, rights alike: the lift alone, except where the suffering test favors the restriction and the choosers split. |
| `Lex.FundedAlternatives` | Funded alternatives: case lots, a settlement for Article I13(3), a fee for Article X29(3), shared licenses. |
| `Lex.GaarBand` | The general anti-avoidance rule: the band where both laws survive the contract, and what the order keeps there. |
| `Lex.GaarPlans` | Article X39(1): what each task needs, with the suffering order derived. |
| `Lex.General.Cascade` | One step of the cascade, and contracts with two laws. |
| `Lex.General.CostlyCover` | The costly-transfer verdicts, settled by one cover theorem. |
| `Lex.General.Shared` | Lemmas that several modules proved for themselves. |
| `Lex.General.Thresholds` | Threshold results, once: general theorems for the `*_iff` families. |
| `Lex.GeneralII` | General theorems II: the tests behind the toy-model verdicts. |
| `Lex.GeneralTheorems` | One theorem for many proofs. |
| `Lex.GlobalGoods` | Global public goods and their institutions. |
| `Lex.GradedCascade` | The graded cascade: absolute grades make the order of decision choice-consistent. |
| `Lex.GradedCascadeModels` | The graded cascade on the choice-consistency witnesses (M1, CE1, CE2, CE3, X3). |
| `Lex.GroupLift` | Laws that bind several beings: when such a law passes or fails the freedom test, which frees one being at a time, though the law freeing all of them does better or worse (Article 63). |
| `Lex.GroupLiftMarkets` | The freedom test for regulation, supervision, a ban on home instruction, a merger block and a minimum wage, each binding several beings, freed one at a time (Article 132; Articles M8, M24, M65, M117). |
| `Lex.Guarantees` | Guarantees under the order of decision: four levels and the coverage theorem. |
| `Lex.HPTwin` | The limit to human parties changes no verdict where every law it excludes has a twin with the same welfare that it keeps (Article 1(6) of the constitution). |
| `Lex.HabitatFrom` | The floor protects the environment of a habitat settled later from the first generation on in which beings that depend on it live there (Articles 28, 127). |
| `Lex.Hardness` | How hard it is to check a guarantee against future entry: the finite gadgets. |
| `Lex.HardnessDraws` | The three-position hardness reduction with every case draw over the laws of a menu in hand: the failing futures are those of the pure laws, so detection and commitment within a budget encode the same formulas. |
| `Lex.HardnessReduction` | The three-position hardness reduction for every formula in disjunctive form, for pure laws: some future menu fails exactly where an assignment makes the formula false, and a commitment within the budget exists exactly where some values of the first variables make it true for all values of the others. |
| `Lex.Health` | Health law derived from the veil. |
| `Lex.HearingBurden` | When every chooser weakly prefers a hearing, the parties' risks averaged; and the burden of persuasion on a justifying defense above its bound: when conviction is superior, when neither law is, and what the order of decision keeps (Articles 40(2), K48(5), K77(1)). |
| `Lex.HigherMinimum` | Of two laws the one with the higher minimum is never rejected for the other, and the order of decision keeps it at every floor where neither curtails a liberty and the two tie on the equal-rights test; and when the other is kept beside it (Articles X6(4), X15(3), X48(2), X49(3)). |
| `Lex.HouseholdEarnings` | Two abilities that a household's other earnings tell apart, not gamed: a tax schedule that uses them is superior to every individual one, so no individual schedule is justified where it is feasible (Article X12(1), (2)). |
| `Lex.HumanOnlyVeil` | The human-only veil against the inclusive veil. |
| `Lex.HumanRights` | The constitution's rights for every being in every polity; review above the polity; exhaustion of local remedies as subsidiarity; derogation in emergencies, never from the rights ranked above the contract; individual complaint; refugees (non-refoulement a fortiori from the migration weighing, exclusion by conduct only, burden sharing by tradable quotas with transfers, displacement |
| `Lex.HumaneLots` | Humane conditions as the rule (Article R17(3)) and lots under AP against Article R30(6). |
| `Lex.HumansOnly` | The Codex restricted to humans is consistent and not vacuous; without animals standing drops out of every verdict; premise AW, animal protection through human concern. |
| `Lex.HybridCharge` | The hybrid quota (a price ceiling and floor around the best price) against the pure charge, state by state: where each is ahead, and where neither is in every state (Article M13(3)). |
| `Lex.HybridRisk` | The hybrid rule for risk. |
| `Lex.IP` | Intellectual property (civil law). |
| `Lex.IPII` | Intellectual property, second part. |
| `Lex.Identify` | Identification: what the record fixes, what it leaves open, and the smallest facts that would settle it. |
| `Lex.IdentifyAudit` | Axiom audit of `Lex.Identify`. |
| `Lex.IdentifyCertificates` | Identification: finite certificates for cited claims. |
| `Lex.IdentifyCertificatesAudit` | Axiom audit of `Lex.IdentifyCertificates`. |
| `Lex.IdentifyPlans` | Identification: certificates for the investigation plans. |
| `Lex.IdentifyPlansAudit` | Axiom audit of `Lex.IdentifyPlans`. |
| `Lex.Immigration` | The procedure of admission, removal and detention, and the schemes that ration labour migration where a restriction stands. |
| `Lex.Incentive` | Whether an independent reviewer looks: payment caps, tips and checkable work. |
| `Lex.InfoGuarantee` | Information and the realised guarantee: transfers whose delivery is a risk from nature. |
| `Lex.InheritanceNotPareto` | A finite-family inheritance example on `Lex.BequestFinite`'s definitions: a rate no other rate Pareto-dominates that every chooser still rejects (Article X8(2)(d)). |
| `Lex.Inquiry` | How much must cross a case boundary: inquiries with an unreliable origin. |
| `Lex.Insolvency` | Insolvency, credit and the enforcement of judgments. |
| `Lex.Inst.ChecksIncidence` | When the contract requires a check (Const. Art. 67(2)), and what a check by a copy is (Art. 67(3)). |
| `Lex.Inst.ExplicitChances` | Premise EC (every actor equally likely to be bad) replaced by explicit chances. |
| `Lex.Inst.Horizon` | The horizon `H` in the felt loss weight `κ_eff` (premise LA with adaptation), derived from the law's duration. |
| `Lex.Inst.QuotaBand` | Step 6 between two laws whose stakes differ: the quota band, its two extreme choosers, the unrejected procedures as their Pareto set, and majority's conditions in a finite electorate. |
| `Lex.Inst.Removal` | Step 1 on a two-state removal menu (Art. 99(2)). |
| `Lex.Inst.RenewalGen` | Renewal of an emergency by the legislature (`TermsEmergencies.Renewal`) without premise EC. |
| `Lex.Inst.Restriction` | `AIGovernance.restriction_general` (Art. 45(3), annex 02.41) without premise EC. |
| `Lex.InstitutionChoice` | Choice of institutions: the timing of help in kind, a stronger provider, enactment and delivery; pass sets on any menu. |
| `Lex.Insurance` | Insurance markets and insurance law. |
| `Lex.Intermediaries` | The liability of intermediaries (hosts, platforms, search, networks) for what their users publish; the moderation of platforms and due process for their users; the allocation of radio spectrum and the non-discrimination of traffic by networks (net neutrality). |
| `Lex.International` | International (and interplanetary) law. |
| `Lex.Interpretation` | Interpretation and conflicts of norms, derived from the veil on an error-cost model of courts. |
| `Lex.IntlDecisionOrder` | International law: the order of decision where the record had left it open. |
| `Lex.IntlGaps` | Open points of the international chapter: affected beings from welfare, misattributed operations, moving hardware, indivisible stakes, border adjustments, force on a host's territory, extinction. |
| `Lex.IntlGaps2` | Open points of the international chapter: occupation, detention of prisoners on hardware, refugees' choice, abatement over generations. |
| `Lex.IntlItems` | Items of the tax and international chapters that needed a proof. |
| `Lex.Joint` | The core's premise bundles hold together in one model, with module models for what is not a statement about one contract. |
| `Lex.JointAll` | One society for as many subject modules' premise structures as can be joined, and the one that cannot (the transfers premise). |
| `Lex.JointAllBound` | The transfers premise holds for no group of two in a society that meets the core's premise E4. |
| `Lex.JointAllII` | One society for the core, the humans-only premises, bounded transfers for every finite group of the individuals transfers reach, and every premise structure `Lex.JointAll` joins. |
| `Lex.JointAllIIAudit` | The axioms of the joint society with transfers. |
| `Lex.JointAllIIBound` | Where bounded transfers cannot reach in the joint society, and why. |
| `Lex.JointAllIICore` | The core's premises in the society with transfers. |
| `Lex.JointAllIIMore` | Further premise structures joined in the society with transfers, each with bite. |
| `Lex.JointAllIISociety` | The joint society with laws that carry transfers. |
| `Lex.JointChecks` | Joint checks: what separate rates, separate charges and separate detections leave open. |
| `Lex.JointCrimeCourts` | Crime ↔ punishment ↔ courts on one model: certainty, severity and accuracy together. |
| `Lex.JointFeas` | Joint feasibility: one policy for a bundle of promises. |
| `Lex.JointInsuranceLiability` | Insurance ↔ liability on one care-and-insurance model with the choice of payer. |
| `Lex.JointSociety` | One model of a whole society in which the core, humans-only and animal-welfare premises, the domain limits and several subject premises hold together. |
| `Lex.JointTaxLabour` | Tax ↔ labour on one hours model: one effective marginal rate. |
| `Lex.JointWitness` | A joint witness for the world premises of the Codex. |
| `Lex.JointWitnessII` | The core joint model at a cost of public funds λ > 1. |
| `Lex.JointWitnessIII` | One model of the whole. |
| `Lex.JointWitnessIV` | One model of the whole, with merged copies acting. |
| `Lex.JointWitnessV` | Limits of the joint model: risk from nature, premise C/L in its intermediate case, the certified office under premise UT, the order of decision. |
| `Lex.JointWitnessVI` | The whole bundle on one model with risk from nature. |
| `Lex.JudicialQueue` | The judicial queue: what a court's record and calendar tell a later rate setter. |
| `Lex.Jurisdiction` | Jurisdiction. |
| `Lex.K13Ident` | AI judges (Article K13): what blind re-decision identifies. |
| `Lex.K56Liberty` | Does a liability rule curtail a liberty? |
| `Lex.KernelChoice` | A wider family of choosers, which also minds unequal prospects or states bad for all, gains only at exact ties and loses rejections; the version used only at ties. |
| `Lex.KillingDeepSplit` | Killing in the model of grave acts (Article 64(1)(c)): prohibition and permission under the order of decision at the floor. |
| `Lex.KillingRegime` | Killing an innocent to save more, judged as a regime (Harris's survival lottery). |
| `Lex.LambdaDerived` | The cost of public funds derived, and a witness for the implementation premise. |
| `Lex.LambdaRatios` | The gain/loss ratio of the transfer verdicts. |
| `Lex.LambdaRatiosII` | The gain/loss ratio where the model gives it as a formula. |
| `Lex.LambdaRatiosIII` | Λ ratios III: the shapes, the formula rows, X8 with costly financing, I67's importers. |
| `Lex.LambdaRatiosX8` | Article X8: the band of the bequest verdict and that of `Lex.TaxSchedules`. |
| `Lex.LambdaSize` | The size of λ from its components, and λ as a fixed point of the Codex's own tax system. |
| `Lex.LambdaTC` | Λ as transaction costs. |
| `Lex.LeakyTransfer` | Every amount of a transfer that costs more than it gives: exactly those up to the one that levels the two sides are justified; compensation for a change, and the part of a clean-up that a polluter may be left to bear (Articles 123(2), M114(2)). |
| `Lex.Leftovers` | Results left unproved or open elsewhere, proved or settled. |
| `Lex.LeniencyOrder` | The first reporter's payment: which payments of the leniency range the order of decision keeps. |
| `Lex.LevelRange` | A range of laws that raises one side and lowers the other, their weighted total rising and then falling: exactly those between the greatest total and the highest lowest level are justified; taxes on bequests, a stolen object returned, equalization between regions (Articles V24(3), X5(9), X8(2), X30(2)). |
| `Lex.LiabilityPayer` | Liability and its payer, and who answers and who pays. |
| `Lex.LifeMoments` | Life or moments: the unit of partition from AP's rationale. |
| `Lex.LiftNotUnique` | Axiom IF: two laws can both free one liberty and keep the rest, and give opposite verdicts on one curtailment, unless all else is held fixed. |
| `Lex.LineAloneFloor` | The deprivation-line example at the sustainable floor. |
| `Lex.LineAloneFloorAudit` | Axiom audit of `Lex.LineAloneFloor`. |
| `Lex.LineageCap` | Caps on the power of a lineage when its copies fail together only in part: two copies, linear and convex harm. |
| `Lex.LineageCapConvex` | Lineage caps under convex harm: a smaller aggregate the utilitarian weakly prefers is weakly preferred by every chooser. |
| `Lex.LineageCapShares` | Lineage caps under convex harm for any number of copies and any joint law of their failures. |
| `Lex.LineageCharter` | The lineage charter (Const. Art. 6(7)). |
| `Lex.LineageNotNegCorr` | Two copies that do not always fail together: a cautious chooser strictly prefers their power split, so counting them as one holder needs full correlation. |
| `Lex.Lineages` | The life events of a lineage (forking, emancipation, merging, deletion, suspension, restoration), the identity of copies for acts, self-ownership and the controller, recusal and benches, and one estate and one grant per lineage. |
| `Lex.LineagesII` | Lineages II: emancipation, lineage estates, the original that runs on, copies under a progressive tax. |
| `Lex.Litigation` | Civil litigation, derived from the veil. |
| `Lex.LongHorizon` | Superiority as eventual strictness; recurring futures decided by finitely many inequalities; a compact menu on which no law is justified. |
| `Lex.LongRun` | Verification against prohibition for a recurring irreversible hazard. |
| `Lex.LossAversion` | Loss aversion as experienced welfare: what changes. |
| `Lex.LossAversionContract` | Loss aversion in the contract: the felt contract around a status quo. |
| `Lex.LossAversionJoint` | Loss aversion in the one model. |
| `Lex.LotsProtective` | Lots between a protective law and another, the floor read on realized laws: the protective law alone (Articles I73, I74 and I76). |
| `Lex.Majority` | Deciding between two options. |
| `Lex.MarketEndsDraws` | The order of decision on two market laws and the draws between them. |
| `Lex.MarketFailures` | Market failures, their least restrictive corrections, and the test for regulation. |
| `Lex.MarketGaps` | Open points of the market chapter: the freedom step where the curtailed being is also protected, home instruction, minimum wage, mergers. |
| `Lex.MarketGapsII` | Open points of the market chapter: the equal split of the largest total, a kind rule against no control, prudence. |
| `Lex.MarketGapsIII` | Open points of the market chapter: self-preferencing by a gatekeeper, a cap's reset and capture, state aid. |
| `Lex.MarketSplitFloor` | The floor at the sustainable level in market splits. |
| `Lex.Markets` | The welfare theorems, and what the veil makes of free markets. |
| `Lex.MaximalLotteries` | Maximal lotteries for the residue of step 6. |
| `Lex.MaximalLotteriesModels` | Maximal lotteries on the choice-consistency witnesses CE3 and X3. |
| `Lex.MeasureLevels` | A measure on uncertain evidence, no draw on the menu, the target and the protected being starting at different levels: when ordering it or not ordering it is superior, and what the order of decision keeps where the choosers split (Article K2(1)). |
| `Lex.MenuModels` | The order of decision on a menu of many laws, and suffering beyond goods. |
| `Lex.MenuRemoval` | What survives when laws are taken off the menu: a justified law stays justified and, where no rejected law is revived, keeps the tests it passed; yet a law the removal did not touch can lose its permission (Articles 23, 63). |
| `Lex.MenuRobust` | A verdict that survives uncertainty about which laws are feasible. |
| `Lex.Mergers` | A merger of humans, copies included: the merged being's share of standing, and no new lineage by merger. |
| `Lex.Migrate.AntitrustW` | `Lex.Antitrust`'s transfers verdicts at cost λ. |
| `Lex.Migrate.AssociationsW` | `Lex.Associations`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.AxiomsW` | The transfer theorems of the core in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.BasicIncomeW` | `Lex.BasicIncome`'s transfers verdict at cost λ. |
| `Lex.Migrate.BenchmarkGapsIIW` | `Lex.BenchmarkGapsII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.BequestFiniteW` | `Lex.BequestFinite`'s transfer verdict at cost λ. |
| `Lex.Migrate.BequestJointW` | `Lex.BequestJoint`'s transfers verdict at cost λ. |
| `Lex.Migrate.CivilGapsIIW` | `Lex.CivilGapsII`'s transfer verdict at cost λ. |
| `Lex.Migrate.CommercialFinanceW` | `Lex.CommercialFinance`'s transfers verdicts at cost λ. |
| `Lex.Migrate.CommonB` | Shared lemmas for the transfer verdicts at the cost of public funds λ. |
| `Lex.Migrate.ContractsIIW` | `Lex.ContractsII`'s transfer verdict at cost λ. |
| `Lex.Migrate.ContractsW` | `Lex.Contracts`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.CorporationsIIIW` | `Lex.CorporationsIII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.CorporationsIIW` | `Lex.CorporationsII`'s transfers verdicts at cost λ. |
| `Lex.Migrate.CostBenefitW` | `Lex.CostBenefit`'s transfer verdicts at cost λ. |
| `Lex.Migrate.CulturalPropertyW` | `Lex.CulturalProperty`'s transfers verdicts at cost λ. |
| `Lex.Migrate.CyberspaceExclusionW` | `Cyberspace.nonrival_exclusion_rejected_of_sharesGain` in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.CyberspaceW` | `Lex.Cyberspace`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.DerivedRMXIITUW` | `Lex.DerivedRMXII`'s `TU` verdicts at cost λ. |
| `Lex.Migrate.DerivedRMXIIW` | `Lex.DerivedRMXII`'s transfer result at cost λ. |
| `Lex.Migrate.EmploymentW` | `Lex.Employment`'s transfers verdicts at cost λ. |
| `Lex.Migrate.EqualityIIW` | `Lex.EqualityII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.ExportRenewalW` | `Lex.ExportRenewal`'s transfer verdict at cost λ. |
| `Lex.Migrate.FamilyW` | `Lex.Family`'s transfers verdicts at cost λ. |
| `Lex.Migrate.HealthW` | `Lex.Health`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.HumanRightsW` | `Lex.HumanRights`' "where the gain can be shared" verdicts (`_of_sharesGain`) in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.IPIIW` | `Lex.IPII`'s transfers verdicts at cost λ. |
| `Lex.Migrate.IPW` | `Lex.IP`'s `Shareable` verdicts at cost λ. |
| `Lex.Migrate.ImmigrationW` | `Lex.Immigration`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.InsolvencyW` | `Lex.Insolvency`'s transfer verdicts at cost λ. |
| `Lex.Migrate.InsuranceW` | `Lex.Insurance`'s transfers verdicts at cost λ. |
| `Lex.Migrate.IntermediariesW` | `Lex.Intermediaries`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.LineagesW` | `Lex.Lineages`' transfers verdict at cost λ. |
| `Lex.Migrate.LitigationW` | `Lex.Litigation`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.MarketFailuresTUW` | `Lex.MarketFailures`' `TU` verdicts at cost λ. |
| `Lex.Migrate.MarketFailuresW` | `Lex.MarketFailures`' transfer verdicts at cost λ. |
| `Lex.Migrate.MarketGapsIIIW` | `Lex.MarketGapsIII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.MarketGapsIIW` | `Lex.MarketGapsII`'s transfers verdict at cost λ. |
| `Lex.Migrate.NydMxiMarketsW` | `Lex.NydMxiMarkets`' transfers verdicts at cost λ. |
| `Lex.Migrate.ObligationsW` | `Lex.Obligations`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.PolitiesSignsW` | Secession and veto at cost λ, with the class proved. |
| `Lex.Migrate.PolitiesW` | `Lex.Polities`' transfer verdicts at cost λ. |
| `Lex.Migrate.PremisesW` | The other unbounded premises at cost λ: `TU`, `Shareable`, `Redistributable`. |
| `Lex.Migrate.PropertyIIW` | `Lex.PropertyII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.PropertyW` | `Lex.Property`' "where the gain can be shared" verdicts (`_of_sharesGain`) in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.QuickWinsW` | `Lex.QuickWins`' transfer verdicts at cost λ. |
| `Lex.Migrate.ReachA` | Shared lemmas for the costless-transfers theorems at the cost of public funds λ. |
| `Lex.Migrate.ResourcesW` | `Lex.Resources`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.SecuritiesIIW` | `Lex.SecuritiesII`'s transfer verdicts at cost λ. |
| `Lex.Migrate.SecuritiesW` | `Lex.Securities`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.SocialInsuranceW` | `Lex.SocialInsurance`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.SuccessionW` | `Lex.Succession`'s transfers verdicts at cost λ. |
| `Lex.Migrate.TaxBasesW` | `Lex.TaxBases`' transfer verdicts at cost λ. |
| `Lex.Migrate.TaxFinanceW` | `Lex.TaxFinance`'s transfers verdict at cost λ. |
| `Lex.Migrate.TaxInternationalW` | `Lex.TaxInternational`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.TaxW` | `Lex.Tax`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.ToyGeneralW` | `Lex.ToyGeneral`'s transfers row at cost λ. |
| `Lex.Migrate.TradeIIW` | `Lex.TradeII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.TransitionsW` | `Lex.Transitions`' transfer verdict at cost λ. |
| `Lex.Migrate.TransportW` | `Lex.Transport`'s transfers verdicts at cost λ. |
| `Lex.Migrate.TreatiesW` | `Lex.Treaties`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.UtilitiesW` | `Lex.Utilities`' transfer verdicts at cost λ. |
| `Lex.MinCascade` | The cascade collapsed into the contract, where it can be. |
| `Lex.MinCascadeModels` | Worlds for `Lex.MinCascade`: what does not reduce. |
| `Lex.MinChoices` | Stipulated choices removed by derivation. |
| `Lex.MinChoosers` | The chooser family and the unanimity rule, put to a veil that also hides one's own attitude to risk. |
| `Lex.MinChoosersCore` | The attitude veil in the core's own terms. |
| `Lex.MinPremises` | The fewest premises: merges and derivations of the residual world premises. |
| `Lex.MinimaxRegret` | Minimax regret and the contract's rejection rule. |
| `Lex.MissingRegister` | The missing register: what lists of entries can and cannot establish; displacement, deterrence, checks by lot, a grant limit. |
| `Lex.MisuseConduct` | Misuse re-coded as conduct in the closed models of the catastrophe and long-run families. |
| `Lex.MisuseConductAI` | The AIGovernance release model with misuse re-coded as conduct. |
| `Lex.MisuseConductConc` | The concentration model with the abuse of power re-coded as the holder's conduct. |
| `Lex.MixedOddsChecks` | Conduct that changes the odds of a valid claim, and who pays for a check. |
| `Lex.Model` | A model of the axiom system. |
| `Lex.ModelCertify` | The veil's test across admitted models of the world when no probability over them is agreed (Article 140(3)). |
| `Lex.ModelFormerRules` | Step 6 with the three former priority rules, in the core's consistency model. |
| `Lex.ModelPriors` | Certified across unresolved models exactly when superior at every prior that gives each model some weight; what fails without that premise; a law beaten at every prior with no one law certified over it. |
| `Lex.MoneyCross` | Two laws that move money and curtail nothing, the choosers split: every case of the suffering test decided. |
| `Lex.MonopolyOD` | One regulated producer or many: the order of decision keeps the many producers alone at every floor (Articles 63, 72, M10). |
| `Lex.MovePair` | One side gains and one side loses: the exact condition under which every chooser weakly prefers the move, with uses for fraud and duress, liability for a risk, rescue, a controller's share and support after a union (Articles V24(3), V40, V45(3), V47(5), V88(4), V120(6), V122(2), V159(2), V179(2)). |
| `Lex.NIProjection` | Premise NI replaced by a definition. |
| `Lex.NIProjectionCases` | The decomposition of `Lex.NIProjection` applied to two verdicts of the bottleneck models under AP_G. |
| `Lex.NRSPremise` | Can NRS be a premise of fact rather than an axiom? |
| `Lex.NVLowStakes` | Premise NV as a theorem at low stakes, and from a record without a success; premise SEC at low stakes. |
| `Lex.NYDCivilContracts` | Civil chapter, contract and property: items not yet derived that needed a proof. |
| `Lex.NYDCivilG3` | Civil chapter: the premises that ask something of the states in which an actor is good, under G3. |
| `Lex.NYDCivilMixed` | Civil chapter, Articles V57 and V191: mixed collisions outside the conditions of `JointWitnessIII.Mixed.share_rule`. |
| `Lex.NYDCivilTorts` | Civil chapter, liability: items not yet derived that needed a proof. |
| `Lex.NYDConstMenu` | Four NOT YET DERIVED items of Chapter 1 that ask what survives over the whole menu and through the cascade. |
| `Lex.NYDConstPair` | The abstract pair-exchange theorems under AP_G with mixed risk. |
| `Lex.NYDConstRest` | Three NOT YET DERIVED items of Chapter 1. |
| `Lex.NYDConstUses` | The breakpoints of two animal uses under premise AWM (Const. Arts. 1(6)(b), 28(4)). |
| `Lex.NYDLimitsAnimals` | Without a domain limit: a total ban on animal use as a function of the animal weight and the measured changes per being. |
| `Lex.NYDLimitsBurden` | Without a domain limit: the burden of persuasion on a justifying defence, as a function of the further killings an acquittal invites. |
| `Lex.NamedRival` | A named rival: when a defeat in every completion of a record can be acted on. |
| `Lex.NationalSecurity` | State secrecy and classification, secrets in court and secret courts, military justice, investment screening and emergency economic powers, derived from the veil. |
| `Lex.NatureFreeOrder` | Where nature moves no capable being's welfare under any feasible law, nor its suffering under a justified one, the order of decision with nature's risks averaged equals the order read ex post; so too on a menu given in advance, where nature moves neither under its laws and none of them passes the equal-rights test under the averaged reading only. |
| `Lex.NatureRiskTies` | The order of decision run on the AP_G ties of natural-risk insurance. |
| `Lex.NetSize` | The size of the social net from the order of decision. |
| `Lex.NeverCreatedLevel` | The level of a life never created follows from what welfare counts. |
| `Lex.NoChoice.CivCrim` | No author choices left: the civil and criminal chapters. |
| `Lex.NoChoice.ConstA` | No author choices left: Constitution, Articles 1 to 28. |
| `Lex.NoChoice.ConstB` | The logic of a premise replaced by its admitted models (Const. Art. 140(7)). |
| `Lex.NoChoice.Courts` | Courts (Chapter 2): the stipulated choices left, derived or shown idle. |
| `Lex.NoChoice.Markets` | No author choices left: the Markets chapter. |
| `Lex.NoChoice.TaxIntl` | No author choices left: Tax (X) and International and space (I). |
| `Lex.NoForceTie` | Force against no force at equal stakes, where no force is the curtailing law (Article I17(6)): what the floor decides. |
| `Lex.NoLossRows` | The rows whose λ breakpoint was in form only. |
| `Lex.NoProperty` | Studies a condition on the feasible laws that this release does not adopt: that no law makes a being with standing the property of another. It states what property is, as Article 14(1) does, and proves what adding the condition would change, what it would leave and what it would cost; no other module assumes it (Articles 14(1), 23(1), 61(3), 64(1), V45(2), V114(1)). |
| `Lex.NoSplit` | Two laws on which the choosers do not split. |
| `Lex.NrsDrop` | Dropping NRS: what the veil's verdicts become when risk-seekers are admitted. |
| `Lex.NydFinal` | The last NOT YET DERIVED rows. |
| `Lex.NydKrCourts` | NOT YET DERIVED, Chapter 2 (Courts): the items that need a proof. |
| `Lex.NydKrCriminal` | NOT YET DERIVED, Chapter 4 (Criminal): the items that need a proof. |
| `Lex.NydMxiIntl` | Chapter 7, the NOT YET DERIVED rows that need a proof. |
| `Lex.NydMxiMarkets` | Chapter 5, the NOT YET DERIVED rows that need a proof. |
| `Lex.NydMxiTax` | Chapter 6, the NOT YET DERIVED rows that need a proof. |
| `Lex.NydMxiWelfare` | Chapter 5, the NOT YET DERIVED rows that need a proof, part two. |
| `Lex.NydVatCost` | The instruments that tax final consumption, compared with compliance, administration and enforcement costs (Article X14(2)). |
| `Lex.ODOrderIdle` | The order in which the four tests of axiom OD are listed changes no verdict. |
| `Lex.Obligations` | Agency, unjust enrichment, rescue. |
| `Lex.OneMenu` | One menu: the Codex chooses once, from the universe of complete legal orders. |
| `Lex.OneMenuModels` | One menu: the universe ranking on the choice-consistency witnesses. |
| `Lex.OneOffKilling` | The one-off killing as a standing permission. |
| `Lex.OneSuffering` | Which lots of a measure on uncertain evidence the order of decision keeps, according to which of the two losses, the target's or the harm averted, is suffering (Articles 8(3), 26(4), K2(1), K25). |
| `Lex.OpenReleaseRecurs` | Controlled access and prohibition superior to open release where catastrophes recur, a weaker premise than a fixed least chance in each period. |
| `Lex.OrderOnSplits` | The order of decision run on three splits. |
| `Lex.OrderWeights` | The dominance step as the winners of some positive weighting of the tests; conflict is local to a pair. |
| `Lex.OrdinalSuffering` | Comparing suffering without amounts. |
| `Lex.OrdinalSufferingWitness` | Concrete contracts for the I13 example: two completions of one record, and the settlement at its own sustainable level. |
| `Lex.Organs` | The organs of the polity. |
| `Lex.OrgansII` | Clemency and pardon; legislative inquiry. |
| `Lex.OutsiderFloor` | The sustainable level where some being is left alike by every law of a menu: a law that lowers others, but not below that being, still meets it; a dividend per being against one per lineage (Articles M57(2), X39(1), X51(1)). |
| `Lex.Ownership` | Laws under which a being is property, a paid seller included. Where some bad owner leaves that being below a level from under which neither the price nor the holding lifts anybody, the order of decision keeps such a law only beside one without ownership, and keeps none where each fails the freedom or the equal-rights test and the laws without ownership pass both. |
| `Lex.PairKept` | Two laws that tie on the equal-rights test: which of them the order of decision keeps, with uses for sanctions, relief from a measure, a measure on uncertain evidence and insurance pools (Articles 87(4), K2(1), R45(5), M39(2), M99(4)). |
| `Lex.PairModels` | The order of decision on two laws, from what the laws do. |
| `Lex.PairResults` | Two laws: a law that passes a test the other fails is kept; where each passes one the other fails, both are. |
| `Lex.PairRule` | The pair rule: two laws with crossing test results, on the menu of the two and on a larger menu. |
| `Lex.PairSpecified` | Two laws whose rights are given alike: the order of decision without "the same rights and power". |
| `Lex.Panels` | Panels drawn by lot for concurrent cases. |
| `Lex.PanelsGeneral` | Panels drawn by lot: general results. |
| `Lex.PanelsJoint` | Which joint lottery of concurrent panels the contract keeps. |
| `Lex.ParameterBounds` | Exact bounds of the derived numbers over their admitted ranges. |
| `Lex.PassingBan` | A ban that passes the freedom test and alone meets the floor, against a permission with the larger expected total and tied on rights: it is kept alone, except beside a permission whose lottery of suffering is superior. And a gain that does not cover its loss gives a law no immunity from the contract (Articles 24(5), 24(6), 64(1), 123(2), R25(5), M120). |
| `Lex.PaternalismInfo` | Hard paternalism and information: what "the adult knows more about itself" derives. |
| `Lex.PatternLots` | Lots where the losses differ with who acts badly: a lot is justified exactly where no small change of its chance is better level by level; the lots left for the search of a group and for a bar against a permission (Articles 8(3), 26(4), K25(1), R28(4)). |
| `Lex.Peace` | Non-intervention and its limits, self-defence of a polity, the causes of war and their remedies, the credibility of collective security under the caps on force, and economic sanctions. |
| `Lex.PenalOrdersChildSupport` | Penal orders carry the conviction's stigma, and child support paid by several parents. |
| `Lex.PermitOD` | The order of decision run on a split: the delegation model. |
| `Lex.PersonalRights` | Dignity as rules against standards under G; life and the integrity of body and substrate; torture; slavery and forced labour; conscience and neutrality; mental integrity; assembly and association; end of life; abuse of rights and forfeiture; the liberal paradox. |
| `Lex.PlainIndifferent` | Two laws every chooser values alike, neither curtailing, rights alike: the floor alone decides. |
| `Lex.Policing` | Search and the warrant, thresholds of suspicion for each measure, mass surveillance and the data it gathers, force by officials (necessity, recording, review), entrapment, interrogation without coercion, robots using force in policing, and strikes by the police. |
| `Lex.Polities` | The formation, size, borders and membership of polities, the right to leave, and fiscal federalism. |
| `Lex.Population` | Copy counts, the veil over variable populations, population principles, procreative and creative liberty, no creation below the floor, and abortion. |
| `Lex.PrecautionHighStart` | A measure on uncertain evidence whose beneficiary starts below the one who bears it (Article K2(1)): which draws are kept. |
| `Lex.PremiseBreakpointsII` | Premise breakpoints II. |
| `Lex.PremiseFacts` | The named premises checked against evidence. |
| `Lex.PremiseFactsII` | The named premises checked against evidence, second pass. |
| `Lex.PremiseUT` | Premise UT (unreliable torture) and the ban on torture, derived. |
| `Lex.PremisesDerived` | Proposed world premises, derived where possible. |
| `Lex.PriceLevel` | How far a price or a wage set with market power is corrected where transfers between the groups are costly: one best level, kept alone where the other tests tie and no other being stands lower; and the levels left without transfers (Articles M6(1), M65(2), V169(1)). |
| `Lex.PriceOfProof` | The price of proof: evidence that shares a source, common rules, the timing of draws, and paid records. |
| `Lex.ProcedureContract` | The contract applied to procedures (step 6). |
| `Lex.ProcedureContractCore` | The contract applied to procedures, on the core's own objects. |
| `Lex.ProcedureError` | Procedure by error cost, judged as a regime. |
| `Lex.Profession` | The duties of counsel and the regulation of legal services, AI included. |
| `Lex.Property` | Property, the commons, Coase, environmental trusteeship, takings, data. |
| `Lex.PropertyII` | Original acquisition, finders, good-faith purchase, registries, adverse possession, servitudes and the dead hand, zoning, tenancy, congestion charges. |
| `Lex.Proportionality` | P2, the principle of proportionality, and sanctions proportional to harm. |
| `Lex.PublicAppeal` | The appeal paid from public funds: the exact condition under which finality does not reject it, always met where the being wrongly decided against would stand below every payer who has paid; and what the order of decision keeps (Articles 1(6), 41(1)). |
| `Lex.PublicCoinFixity` | Fixity is a necessary condition for a public coin; agreement is sufficient only in the largest extension. |
| `Lex.PublicCoinFixityAudit` | Axiom audit of `Lex.PublicCoinFixity`. |
| `Lex.PublicCoinLaw` | A public coin that changes no provision is a law. |
| `Lex.PublicCoinLawAudit` | Axiom audit of `Lex.PublicCoinLaw`. |
| `Lex.PublicCoinLawT` | A public coin with any chance. |
| `Lex.PublicCoinLawTAudit` | Axiom audit of `Lex.PublicCoinLawT`. |
| `Lex.PublicDebt` | The budget and public debt, the audit of public accounts, seigniorage, user charges, and sovereign debt. |
| `Lex.PureMathII` | Mathematics the constitution still owed. |
| `Lex.QuickWins` | Short results for open items of the market, tax and civil chapters. |
| `Lex.QuorumBloc` | The quorum, counted from blocking by absence, and a consistent model of attendance. |
| `Lex.QuorumOperators` | A bottleneck operated by a quorum of independent operators. |
| `Lex.QuorumOverlap` | Which quorums of N operators, f of them bad, let no two conflicting uses pass and cannot be blocked: some quorum does both exactly where N is at least 3f + 1 (Article M37(1), (3)). |
| `Lex.QuorumSize` | What a higher quorum protects and what it costs: which quorums the contract keeps; a bench grows at most with the logarithm of the stake. |
| `Lex.QuotaToWVote` | The quota vote with equal standing (premise Q) is a case of the weighted vote (premise WV). |
| `Lex.RangeInteriors` | Interiors of four printed ranges (K25(1), K56(1), M114(2), I2(7)) and of the durability band (0, 2/3]: which points the order of decision keeps. |
| `Lex.RangesCivil` | Ranges and general cases for the Civil Code. |
| `Lex.RangesThreshold` | The ends of the permitted range of a threshold on the chance of guilt, in the trial-rule model. |
| `Lex.RankFree` | The contradictions the removal of the paternalism rank left open, derived without it. |
| `Lex.RankedRules` | The three ranked rules (against torture, hard paternalism and irreversible surrender, and killing an innocent as a means) derived from the veil for every chooser under named premises, with the models that mark where each derivation fails. |
| `Lex.ReadingsDerived` | Four readings once named as axioms shown to be definitions, theorems or a premise of fact. |
| `Lex.ReassignUpdate` | Premise R on reassigning a task between levels of government: two of its fields hold by definition. |
| `Lex.ReciprocalRescue` | The two forms of the reciprocity premise are one; equal chances in easy rescue follow from equal standing. |
| `Lex.ReciprocalRoles` | Reciprocal roles drawn by nature, in a full model of the axioms, and the civil articles they decide. |
| `Lex.ReciprocityBands` | Reciprocal risk from a common start gives alike starts; two exposure bands in place of one exposure relation. |
| `Lex.Recomparison` | Rejected laws as parts of case lots, and when a law may be left out of the search. |
| `Lex.Recount` | The cascade's suffering step does not count copies. |
| `Lex.RecountAPG` | Two societies that differ only in how many copies the lineages have get the same answers from the contract and the suffering test with nature's risks averaged, if conduct tells corresponding states apart alike in both and all copies of a lineage, or none, can judge their own risks. |
| `Lex.Rectification` | Rectification of past injustice, indigenous peoples, transitional justice. |
| `Lex.RecurringMenus` | A justified law on a compact menu whose laws' futures recur alike; improvements no single threshold chooser sees at every horizon. |
| `Lex.ReferencePoint` | Which reference point premise LA may use. |
| `Lex.ReferencePointTyped` | The reference-point results with κ per being. |
| `Lex.RegCivil` | Civil chapter: choices settled by derivation. |
| `Lex.RegCivilRanges` | Civil chapter: the derived ranges. |
| `Lex.RegimeDraws` | Fixed rules compared without draws between them. |
| `Lex.RegimeDraws2` | Two laws that split the choosers, compared without draws made when the law is made. |
| `Lex.RegressiveAPG` | The regressive check read ex ante in the model of two offices: the order of decision keeps the unchecked law alone. |
| `Lex.Regulation` | How offices make rules and decide on single beings, and when courts review them. |
| `Lex.RegulationMenu` | The band of Article M3 for any menu of feasible laws. |
| `Lex.ReliefKept` | A measure with relief for one who loses by it against the same measure without it, where whoever is worse off by the relief ends no lower than the one relieved and both laws pass the freedom test and tie on rights: the first is always justified and kept; and when the second is kept beside it (Article M99(4)). |
| `Lex.Remedies` | Interim relief, protection orders, coercive enforcement of non-money orders, contempt, and declaratory relief. |
| `Lex.Repair` | Repair in time: how much equipment a timely report saves. |
| `Lex.RepairGame` | Repair in time: the value of the game with permanent and movable units. |
| `Lex.Representation` | The beings who hold positions behind the veil but cannot vote. |
| `Lex.RescueRefusal` | The refusal of rescue (Civil V120(4)) as a regime. |
| `Lex.ResidenceCopies` | How far a lineage's copying can move a vote in an electorate drawn by residence. |
| `Lex.ResidueCivil` | The civil residue after step 1, derived as regimes. |
| `Lex.ResidueMarkets` | The markets residue after step 1, judged as regimes. |
| `Lex.ResidueOrder` | The order of decision after the veiled step 1: what is left to step 6. |
| `Lex.ResidueRules` | What remains of the rules ranked above the contract (Const. Art. 64) and of the domain limits (b)–(d) of Art. 1(6), judged as regimes and not as single cases. |
| `Lex.ResidueRules2` | Other mathematical approaches to two items `Lex.ResidueRules` left open. |
| `Lex.ResiduesBar` | The two residues tied to axioms: the level of the admission bar (TE) and the horizon's incompleteness (UH). |
| `Lex.ResiduesUnit` | The interpersonal unit, σ and the unit of partition. |
| `Lex.Resources` | Water rights, electricity markets and transmission, agricultural support and public lands, derived from the veil. |
| `Lex.RestrictedTrial` | Trials in which only admissible verdict rules are feasible: the prosecution's burden of persuasion re-proved over admissible rules. |
| `Lex.Restriction` | Thresholds on the guarantee: the response of the permitted set, an added test, and promises that never fall. |
| `Lex.RestrictionExamples` | Thresholds on the guarantee: the worked examples. |
| `Lex.RetreatRegion` | The duty to retreat: the exact region in which every chooser agrees, unequal starting levels, and polities read through their members (Articles R25(4), I17(5)). |
| `Lex.ReturnShares` | In what shares unneeded revenue is returned. |
| `Lex.Reversals` | One permitted set read by several claims at once: the order of decision under any list of later tests. |
| `Lex.ReversedLots` | Article 19(2) with the ranking reversed: which case lots survive the contract. |
| `Lex.ReviewChain` | Review chains: how a later stage changes an earlier benefit. |
| `Lex.ReviewGuarantee` | When a wider power of review lowers the guarantee, and what a reserve can restore. |
| `Lex.ReviewInformation` | What a decision tells the level that reviews it (Article K1(5)). |
| `Lex.Revision.Art36APG` | Const. Art. 36 (shared relief for unforeseeable losses) under AP_G. |
| `Lex.Revision.HandThreshold` | When every chooser prefers the smaller harm, for two-point losses. |
| `Lex.Revision.JointWeights` | The finite separation theorem behind the joint-weights rule. |
| `Lex.Revision.RejectionChoice` | The candidate rejection relations compared. |
| `Lex.Revision.TestPriority` | The exact theorem for the rule in force (the permitted laws are the winners of some priority order of the tests, ties kept) and the floor criterion. |
| `Lex.Revision.TestPriorityCore` | The exact architecture theorem and the floor criterion for `StepsMin.orderMin` (the laws the contract does not reject, then dominance on the four tests). |
| `Lex.Revision.Twins` | Twin laws (equal welfare for every being in every state) are beaten together or not at all, and justified together, under the rule across admitted models and under AP_G. |
| `Lex.RiskCriteria` | The contract does not depend on the expected-value form: every criterion that never falls when levels rise and never rises when pure risk is added weakly prefers one finite distribution to another exactly where every chooser does, so the justified laws are the same. |
| `Lex.RobustJudgment` | A unique judgment without a unique law: robust conclusions across the kept laws and admitted findings. |
| `Lex.Robustness` | Comparisons with a sure baseline, the limits of clean records, the largest objection and how error moves it, the scale of welfare, and ranges of weights. |
| `Lex.RosterScope` | Who is counted, and where: rosters per pair of laws, current shares, branch weights, local vote weight, seatless lists. |
| `Lex.RuleResidues` | With the deepest loss on its side a ranked ban is never beaten and only settles a split; a ranked rule set aside only in the cases in which it cannot be met; a limit on the menu is not a tie-break. |
| `Lex.RulesAbove` | How far the rules once ranked above the contract (paternalism, torture, killing an innocent) and the domain limits can be minimised. |
| `Lex.RulesPresumptions` | Rules, presumptions and forms judged as regimes. |
| `Lex.SMktSuffTop` | The costly two-group menu where only the equalizing law of the better form need pass the suffering test. |
| `Lex.SanctionCost` | A reversible sanction in place of torture, with a cost: when it is superior, and the premise under which no justified law permits torture; each condition is shown to be needed (Articles 7(5), 24, 64(1), R20). |
| `Lex.Sanctions` | The law of sanctions, derived from the veil. |
| `Lex.ScaleConstitutive` | Comparability is constitutive of the veil's cross-being verdicts. |
| `Lex.ScaleKinds` | Which comparability of welfare the veil's verdicts use, kind by kind. |
| `Lex.ScaleRanges` | The welfare scale as an admitted range, grounded in extended preferences. |
| `Lex.ScaleRobust` | The common welfare scale as a measured sensitivity. |
| `Lex.ScarceLots` | A good that cannot be divided, among claimants of equal standing to whom it is worth the same: with risk averaged the lot that levels their prospects is superior to every other; read ex post, every chooser weakly prefers giving it to the lower of two to every lot (Articles 8(4), 9(3), 106(2), M97(4), (5), M118(3)). |
| `Lex.SecDread` | Premise SEC with dread on both sides: exactly when the ban survives, and where the regime is superior. |
| `Lex.SecondGrounds` | Second grounds for the bans that rest on one fact. |
| `Lex.SecondGroundsRefusal` | Which step decides Civil V120(4), refusal of rescue, under the order of decision. |
| `Lex.Securities` | Securities markets, takeovers, run-prone non-banks and cross-border bank resolution. |
| `Lex.SecuritiesII` | Private enforcement of securities law, offerings and exemptions, auditors, funds and pension plans, derivatives and market infrastructure. |
| `Lex.SettledFamilies` | The DEFAULT families, settled by general theorems. |
| `Lex.SettledReadings` | Readings the derivation settles. |
| `Lex.SharesGain` | A local, bounded transfers premise (`Contract.SharesGain`) in place of the global, unbounded one, with a model where only the local one holds. |
| `Lex.ShiftLotOrder` | A loss shifted at a cost, by lot case by case (Articles I73(1), I74(1) and I76(3)): the lots left, and that the protective law is kept alone. |
| `Lex.ShortList` | The short list: when a smaller menu gives the same verdicts. |
| `Lex.Shortfall` | Who bears the shortfall: pooled transfers, a prepaid inquiry, and related designs. |
| `Lex.Simplicity` | Simplicity of the law, derived from the veil as a corollary of efficiency (P6). |
| `Lex.SingletonsII` | Small singletons II. |
| `Lex.SmallTable` | A contract built from a small table of welfare (five beings, three states), in which examples of many other modules are stated. |
| `Lex.SocialInsurance` | Social insurance, old-age provision and the safety net. |
| `Lex.Sources` | Independent evidence when a source may be corrupted: the separation condition. |
| `Lex.Space` | Resources, orbits, liability, planetary protection and colonies, derived from the veil. |
| `Lex.SpecialPart` | The special part of criminal law, the catalog of offences, derived from the veil. |
| `Lex.Speech` | Freedom of expression and information, and privacy, derived from the veil. |
| `Lex.SplitIdentify` | A protective ban against a freer act: where each verdict holds, and what settles it. |
| `Lex.StandardsBurdens` | Proof standards and burdens that earlier modules left open. |
| `Lex.Standing` | Who holds standing, and how much. |
| `Lex.StatusLifts` | Theorems for four statuses: a settlement releasing a third party, polities that differ, a sellers' cartel facing a monopsony, liability for insecure products. |
| `Lex.StatusLiftsCommon` | Capital at zero rates by size (Article X11(3)): welfare in a common rate, and the common rate that reaches the deprivation line. |
| `Lex.StatusProxies` | Status and proxies. |
| `Lex.Step1DefaultsA` | Step 1 settles the DEFAULTs of the Constitution, Courts and Civil chapters. |
| `Lex.Step1DefaultsB` | Step 1 settles the DEFAULTs of the criminal, markets, international and tax chapters. |
| `Lex.Step1Goods` | Step 1 and goods: what decides, where goods already enter, and the correction. |
| `Lex.Step1Products` | Step 1 over product laws, and the quorum for any number of members. |
| `Lex.Step1Residues` | Step 1: the residues and splits it settles. |
| `Lex.Step1Veiled` | Step 1 behind the veil: suffering judged as the veiled chooser's lottery. |
| `Lex.Step1VeiledVerdicts` | The step-1 verdicts on the veiled step 1. |
| `Lex.Step1VeiledVerdictsAW` | I8(3) above the band: the take is the only justified law. |
| `Lex.StepOrder` | The order of the cascade's steps 1–3, tested against the two ends of the chooser family. |
| `Lex.StepsMin` | Which parts of the order of decision are superfluous. |
| `Lex.StopLoss` | The stop-loss test: every chooser weakly prefers one law to another exactly when every cutoff chooser does, at finitely many cutoffs. |
| `Lex.StruckLift` | A reading of the freedom test that finds the lift of a curtailment from what laws do: it does not depend on how laws are entered, and agrees with the core's test where every law that does the same as a feasible law is feasible. The order of decision keeps the core's test (Articles 12(3), 63(1)). |
| `Lex.Subsidiarity` | P4 (subsidiarity) derived from the veil. |
| `Lex.Succession` | Intestacy, testamentary freedom, dependants' maintenance, formalities, trusts and fiduciaries, the dead hand (perpetuities and cy-près), spendthrift trusts, succession in lineages, beings that need not die, deletion and estates. |
| `Lex.Suffering` | Protection from pain and suffering (P5). |
| `Lex.Supermajority` | Which voting threshold a constitution should require. |
| `Lex.SupplyLimits` | Limits of four supply results: a certain bad choice, the size of relief, one bit against the count, and decoding. |
| `Lex.SureShare` | The most that a justified transfer which brings the receiver a sure share can guarantee to giver, receiver and all others (Article X29(6)). |
| `Lex.Sustainable` | The floor at the sustainable level: the highest guarantee of a law on the menu. |
| `Lex.Synthesis` | Synthesis of missing institutions: certificates that a package of new laws restores a guarantee, or fails to. |
| `Lex.TENormal` | Axiom TE on an estimate with a normal likelihood: the values admitted, against the 95 per cent interval. |
| `Lex.TRulesCut` | The ranked rules cut to the torture rule, the torture rank under premise DT, and what fixes the order of the cascade; then no ranked rules. |
| `Lex.Tax` | Tax law. |
| `Lex.TaxAdmin` | The administration of taxes, derived from the veil. |
| `Lex.TaxBases` | The design of the actual taxes. |
| `Lex.TaxFinance` | The taxation of financial instruments and of carried interest (Article 007.44). |
| `Lex.TaxGaps` | Open points of the tax chapter: the budget in real resources and copies, transfers per child, the export charge, shared taxes, amnesty and hardship, the annual tax's base. |
| `Lex.TaxGaps2` | The lower end of the inheritance rate with unequal families, without transfers. |
| `Lex.TaxInternational` | International taxation (topics 007.36, 008.28, 008.32 in part). |
| `Lex.TaxMoneyPairs` | Two money laws the contract leaves, specified: the order of decision at the sustainable floor. |
| `Lex.TaxSchedules` | Tax schedules: Articles X5, X8, X12, X53 and M64(2). |
| `Lex.TermAgeThreshold` | The judicial term, the voting age, the record threshold δ. |
| `Lex.TermsEmergencies` | Term limits, emergency powers, the renewal of emergency powers and the frequency of elections, for every chooser. |
| `Lex.ThirdHarmed` | When a ban on an agreement that harms a third is superior; damages handed back between lineages of equally many copies; a regulation of unequal effects that lowers the total and is justified all the same (Articles V45, V62(4), M2). |
| `Lex.ThirdLawJustified` | A law neither end of a range beats leaves a justified third law on a finite menu; splits of a fund, of an estate and of a route's cost. |
| `Lex.ThreeActors` | The model results that G3 excludes, restated with three actors (a repair module). |
| `Lex.ThreeActorsII` | G3 forms of the two-actor models of Contracts, Torts, IP, Corporations, Freedom, Speech, International, LongRun and Bottlenecks. |
| `Lex.ThresholdAtoms` | Justified thresholds from the evidence records: the closed form, and one record moved. |
| `Lex.ThresholdOD` | The threshold example under the order of decision. |
| `Lex.ThresholdODAudit` | Axiom audit of `Lex.ThresholdOD`. |
| `Lex.ThresholdPolicies` | A threshold rule is a policy on the evidence records. |
| `Lex.ThresholdTies` | A tie on a chooser's threshold: the no-ties hypothesis of `DueProcess.Trial.threshold_justified` cannot be dropped. |
| `Lex.TieBreaks` | The TIE-BREAK rows under the order of decision. |
| `Lex.Torts` | Liability for accidents and harm. |
| `Lex.TortsII` | The second torts module. |
| `Lex.TortureByLot` | Torture as a sanction by lot, were the premise that a reversible sanction deters as much to fail: with risk averaged, when a small lot is superior to the ban and when none is; read ex post, a lot is superior exactly where certain torture is (Articles 24(2), 64(1), 140(6), R20(2)). |
| `Lex.TortureReliability` | Torture for information: the reliability of what is extracted. |
| `Lex.TortureSanction` | What still needs the rank of Art. 64(1)(b): torture as a sanction, and consented degrading treatment. |
| `Lex.ToyGeneral` | Toy-model verdicts as instances of general theorems. |
| `Lex.TradeII` | The law of trade, standards, investment and money across borders, and the border adjustment of harm charges. |
| `Lex.TraitExchange` | Alike beings can expect the same from the feasible laws, so an informative trait can make a member and a non-member unlike in the test of a law aimed at it, and that law can pass the equal-rights test; where it curtails a liberty and its lift is feasible, the freedom test rejects it in the split region if one with the trait is bad with chance at most 1/2 (Article 8(3)). |
| `Lex.TraitOrder` | A measure aimed at a trait, or none: what the order of decision keeps where the choosers split, and when a lot over the measure beats measuring everyone for certain (Article 63). |
| `Lex.TraitThreshold` | Traits that carry information: the threshold in place of equal chance. |
| `Lex.TransferFamilies` | Two families of laws on one menu: the order of decision reduces to two laws. |
| `Lex.TransitionCost` | The cost of changing the law in force: when keeping it is superior to the change, and a case where the choosers split. |
| `Lex.Transitions` | Legal change. |
| `Lex.TransplantOneOff` | The transplant surgeon's one-off, with failing surgery and unequal stakes. |
| `Lex.Transport` | Carriage of goods and passengers, and maritime private law. |
| `Lex.Treaties` | The law of treaties, their enforcement, international organizations, the rank of treaties in a polity's law, immunities, and treaties that bind the future. |
| `Lex.TrialAveraged` | The trials of `Lex.ThresholdPolicies` and `Lex.ThresholdAtoms` with risk averaged: exactly two rules are justified in each, one of them convicting on the weaker record alone; and when the order of decision keeps never convicting, or convicting on every record, alone. |
| `Lex.TwoLawDominance` | Three verdicts between two laws tried by derivation. |
| `Lex.TwoPositions` | Two laws that put a certain cost on one or the other of two sides alike in number: the cheaper is always justified, and when the costlier is justified beside it (Articles K78, 45(5)). |
| `Lex.TwoRow` | When does step 6's majority hold between two laws? |
| `Lex.UHFiniteLevels` | Axiom UH: the uniform and the pointwise horizon give one order on two laws with finitely many welfare levels. |
| `Lex.UHRobust` | Axiom UH: the uniform horizon rejects exactly the laws rejected under both readings of the horizon. |
| `Lex.UnappealedReview` | Decisions nobody appealed: what an assessment can learn, the timing of a public draw, and charges on established errors. |
| `Lex.UnequalRisks` | Four concessions under unequal revocation chances: one rule before the facts are known. |
| `Lex.UnequalShifts` | Unequal shifts: transfers among beings of unequal chance or standing. |
| `Lex.UniformHorizon` | The uniform horizon order: one horizon for every chooser, against the earlier order in which the horizon could depend on the chooser. |
| `Lex.UnionJoinTable` | The truth table of Const. Art. 16(1): a join to a plural union over an objection. |
| `Lex.UnionMean` | A currency union (Article I66): separate currencies justified where the union loses on average, the union where it guarantees more. |
| `Lex.UnionWageOrder` | A union wage against a monopsony: the sign depends on how employment answers the wage. |
| `Lex.Unverifiable` | Premise NV (no verified necessity): UT and FB as instances. |
| `Lex.Utilities` | The regulation of network industries (electricity, gas, water, telecommunications, rail), derived from the veil. |
| `Lex.V156Gain` | V156: what gain of the partner the veil counts. |
| `Lex.VeilAnimals` | The veil's own verdict on animal-use bans, the burden of proof on a balanced record, and confiscated proceeds of crime. |
| `Lex.VeilCheck` | The veil's test as a finite check at the welfare levels that occur, for distributions and for laws; a decision procedure and the tactic `veil_decide`. |
| `Lex.VeilChoices` | Dignity apart from welfare, and incapacitation under criteria made after the act, put to the veil's test. |
| `Lex.VeilRanked` | How far the veil reaches into the ranked rules (certified torture, private rescue, a judgment of doom), and the exposure cap, confinement, retreat and the duty to create. |
| `Lex.VeilRobust` | Two stipulated parts of the axiom reduced by robustness. |
| `Lex.VerifierChecks` | Who checks the checks: permitted responses, discretion, reversal records and guarantees under copying. |
| `Lex.VertexSearch` | A finite search for the best common guarantee over every mixture of laws. |
| `Lex.VertexSearchOrder` | The order of decision over every mixture of laws. |
| `Lex.Viability` | Viability: service that must survive the work it creates, as the greatest fixed point of `Lex.Capacity`. |
| `Lex.VotesForReview` | What the third vote and the fact of division are worth to a later check, in general. |
| `Lex.VotingMath` | Voting mathematics that the Codex cited without proof. |
| `Lex.WSMkt` | The costly two-group menu with groups of unequal size: the equalizing transfer, and the one law the order of decision keeps. |
| `Lex.WageDesign` | A wage set by the regulator against both arrangements of a wage agreement. |
| `Lex.WarLaw` | The law of armed conflict (jus in bello) and international crimes, derived from the veil. |
| `Lex.WeightedSides` | Two laws that each leave two weighted sides at one level: the exact condition under which every chooser weakly prefers one, with uses for benches of three and five and the burden of proof (Articles 41(2), K16(1), K48(1), V43(4), I65(2)). |
| `Lex.WeightedSupermajority` | Supermajorities, entrenchment, unamendability and the duty to act, with votes weighted by standing. |
| `Lex.WeightedVoting` | Collective decisions with votes weighted by standing. |
| `Lex.WelfareExclusions` | The three welfare exclusions of Const. Art. 1(4), and Art. 7(3), judged as regimes. |
| `Lex.WelfareExclusionsII` | The welfare exclusions, second pass: the remainders as regimes. |
| `Lex.WhoCounts` | Who counts the calls: group counts against a filed list, false clearance, single-error detection and the price of review. |
| `Lex.WiderBan` | A ban on every participant in an act that takes several beings against the ban on one of them; and a ban on several beings that spares suffering (Articles 63, M8(6), M67(6)). |
| `Lex.WiderPayers` | Who may pay for a protection: every chooser weakly prefers it where whoever pays starts no lower than anybody protected ends and ends no lower than anybody protected starts, and it gives in all at least what it costs (Articles 11(1), V181(1), M101(2), M128(2), M130(4), M139(2) to (4)). |
| `Lex.WithheldPower` | A withheld power, a void agreement and damages curtail no liberty; the full verdict of the order of decision on two laws the freedom and rights tests treat alike (Article 12(1)). |
| `Lex.WithinRules` | The derived principles for a law justified only within the ranked rules (Article 61(3)), and the guarantees of the ranked rules (Article 64(4)). |
| `Lex.Witnesses` | Imports the five parts below: for 223 theorems that are or were headlines of `Lex.Derived`, a model in which hypotheses of the theorem hold together; four of these theorems have since been given others. |
| `Lex.WitnessesA` | Non-vacuity witnesses, first part: the principles, the cascade and the order of decision, votes and social choice, courts, civil and criminal law. |
| `Lex.WitnessesB` | Non-vacuity witnesses, second part: finance, bottlenecks, the long run, tax, courts and juries, the order of decision, the core's tools. |
| `Lex.WitnessesC` | Non-vacuity witnesses, third part. |
| `Lex.WitnessesD` | Non-vacuity witnesses, fourth part: the transfers premise and allocation, in small three-being models and in the joint model. |
| `Lex.WitnessesE` | Non-vacuity witnesses, fifth part: conflict of laws, transitions, population, the last chapters' premises, the reform and error tools, the benchmark questions. |
| `Lex.WorldHeadlines` | Twenty headline theorems as statements about one World. |
| `Lex.WorldStructure` | One structure for the world: every parameter and premise stated once. |
| `Lex.Worlds` | The shared model builders. |
| `Lex.WorstCorner` | How far a verdict on one article travels when the rest of the law moves each position within bounds. |
| `Lex.WrongfulConvictions` | The least deterring fine where those who did not offend may also be convicted. |
| `Lex.X29Cycle` | Transfers between bodies (Article X29(3)): the whole cycle on the deterministic extension. |

## Release 33 (branch v2)

Release 33 is a preview of v2, in progress, after release 32 on the same branch `v2`; `main` keeps release 19, the
release the Zenodo record cites. It has no new Lean: no module is added, changed, removed or renamed, and the git tree
of `Lex/` is that of release 32 (`7fb4ce02ac12ecaa2247fb0c78986ea6e2f0840b`). What is new is the text of the volumes,
which is not in this repository. The articles named in the table above and in the section on release 32 keep their
numbers.

In the table above 11 subjects are put more exactly: each module `Lex.Clauses.Qual.Annex_...` joins, for each entry of
volume 13, the statements of the theorems that the entry cites, and proves them from those theorems; that they say
what the entry says is read, not checked by Lean.

What follows on release 32 and on how the modules were verified holds for release 33 without change. `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` are unchanged.

## Release 32 (branch v2)

Release 32 is a preview of v2, in progress, after release 31 on the same branch `v2`; `main` keeps release 19, the
release the Zenodo record cites. It adds 54 modules to the 962 of release 31, and the source of 89 modules of release
31 is changed, for two changes in the core. No module is removed or renamed.

What changed in the core:

1. Equal rights among the alike. The equal-rights test of a law (`Contract.RightsTest`; in the order of decision
`AlikeReading.RightsTestR`) now asks who is alike in the test of that law: two beings of the same standing and the
same capabilities, for whom the law has a feasible counterpart in which they change places, each faring, suffering,
holding rights and having power as the other did, in states matched by chance (`AlikeReading.AlikeAt`). Release 31
asked for a permutation of all laws and all states (`Contract.SwapOf`), so that a law that is not feasible, a second
copy of a law, or one further law without a counterpart could switch the protection off. Read ex post, a feasible law
that fails the test of release 31 fails this one too (`AlikeEligible.rightsTestPerm_of_rightsTest`). The order of
decision now reads the test with the same reading of risk as its suffering test. `Contract.AlikeV`, alike over all the
feasible laws, is a matching of the feasible laws too; the former stepwise order (`Contract.Cascade`) and
`Derived.p1_equalRights` still read it.
2. The weight of animals. The core now asks that an animal's standing be at most an uncopied human's
(`Contract.animal_lower`); release 31 asked that it be below. A theorem about every contract now covers also those in
which the two are equal.

What this means for the theorems of release 31. Each was proved for the definitions it then used, and none was false as
stated there; but some do not hold for the new definitions without more, and are restated:

1. Narrower, by one more condition: 34 theorems. That two laws give the same rights no longer makes them pass or fail
the equal-rights test together (`AlikeAtLaw.Split.same_rights_differ`). 32 theorems that used this now ask also that
any two beings whom the laws treat unequally be alike in the test of both laws or of neither
(`AlikeReading.TiedAlike`), which holds with nothing to check where each right goes to every being capable of it or to
none (`AlikeReading.TiedAlike.of_uniform`): `CaseLot.rightsTest_of_lots`, `CaseLotTests.rightsTest_congr`,
`CongruenceTests.rights_of_uses`, `ConstRangesPairs.{curb_pair_kept, curb_pair_sustainable, division_equal_alone,
free_pair_kept, menu_all_iff, menu_at_sustainable, range_all_iff, range_at_sustainable, range_drops_lower,
range_kept_highest, range_money_above}`, `DisclosureBar.office_verdict`, `DisclosureBar.PrivateBar.{rights_tie,
verdict_of_fails, verdict_of_passes}`, `EqualLevels.Menu.{rights_tie, verdict, verdict_fails}`,
`MarketGaps.idle_bound_dropped`, `MenuModels.{menu_floor_only_of, menu_money_above, menu_twins, menu_twins_curb}`,
`PairModels.rights_iff_of_same`, `WiderBan.{kept_together, others_unchanged, same_tests, wider_kept_iff}`,
`WithheldPower.verdict_ex_post`. `NatureFreeOrder.orderOfDecision_apg_eq` now asks that no law of the menu pass the
test under the averaged reading of risk only, and `CoreOD.Ind.step4_needed_of` that its two beings be alike under the
reading of risk.
2. Weaker, "at most" in place of "less than": `OpenWorld.listed_animal_lower` and `OpenWorld.unlisted_by_class` (in
`Lex.Derived`, `open_listed_animal_lower` and `open_unlisted_by_class`) and `ByCapacity.core_animal_cap`. Three
theorems are gone, each with a successor: `EqualRights.chance_animal_lt` (now `chance_animal_le`),
`ResidueOrder.animal_chance_lt` (now `animal_chance_le`) and `Joint.oneEarth_no_animal_with_human`, by which the
premise `Environment.OneEarth` left no animal beside an uncopied human (now `Joint.oneEarth_animal_weight_eq`: the
animal then has that human's whole weight). `Joint.premisesV2_forces` is restated in the same way.
`Contract.{protectsExAnte_reweigh, relieves_reweigh}`, `HumansOnly.justified_reweigh_iff`,
`Step1Residues.{standing_start_idle, stepP5_reweigh}` have the bound as a hypothesis, now with equality allowed, and
so cover more.
3. Restated for the new test: 58 theorems that name the equal-rights test (two of them through `Contract.odLocal`) now
name it with the reading of risk (`AlikeReading.RightsTestR C A`; for risk read ex post, `A = id`, it is
`Contract.RightsTest C`), and 5 state the new relation: `Contract.{not_alikeV_of_fixed_power, not_alikeV_of_isEmpty,
not_rightsTest_of_alike}`, `PairSpecified.rightsTest_of_factor`, `PublicCoinLaw.rights_publicCoin`.
4. The same text, about the new test: 1,451 theorems and definitions of release 31 name the equal-rights test or who
is alike, or reach them through a definition such as `Contract.OrderOfDecision`. Their text is the same, and the
theorems are proved anew for what it now means.

`verification/changes_31_32.tsv` lists every declaration of 1 to 4 by name, and every other compiled declaration of
release 31 that is not in release 32 unchanged, each with its reason. A theorem of release 31 that is not in that list
is in release 32 with the same statement and proof; one listed there as `proof` has the same statement and another
proof.

The new modules, by subject (what each proves is in the table above):

1. Who is alike. `Lex.AlikeAtLaw`, `Lex.AlikeAtTie`, `Lex.AlikeBase`, `Lex.AlikeEligible`, `Lex.AlikeNature`,
`Lex.AlikeReading`: the new relation; that it does not depend on how laws and states are listed; for which exchanges
the contract and the tests treat a law and its counterpart alike; when two laws tie on the test.
2. The contract and the four tests. `Lex.AnimalStanding`, `Lex.AttainedFloor`, `Lex.CoinFreedom`, `Lex.FiniteLots`,
`Lex.HabitatFrom`, `Lex.HigherMinimum`, `Lex.MenuRemoval`, `Lex.OutsiderFloor`, `Lex.PairKept`, `Lex.PassingBan`,
`Lex.RecountAPG`, `Lex.RiskCriteria`, `Lex.StruckLift`: among them that the contract does not depend on the
expected-value form (`Lex.RiskCriteria`), that two laws which move finitely many beings are compared by two finite
tables (`Lex.FiniteLots`), and what survives when laws are taken off the menu (`Lex.MenuRemoval`).
3. Who gains, who pays. `Lex.AmountDue`, `Lex.AnsweringPositions`, `Lex.ApprovalBan`, `Lex.HouseholdEarnings`,
`Lex.LeakyTransfer`, `Lex.LevelRange`, `Lex.MovePair`, `Lex.PriceLevel`, `Lex.PublicAppeal`, `Lex.ReliefKept`,
`Lex.ScarceLots`, `Lex.SureShare`, `Lex.ThirdHarmed`, `Lex.WeightedSides`, `Lex.WiderPayers`: exact conditions for
transfers, compensation, returns, prices, relief and protections paid by others.
4. Evidence, measures and sanctions. `Lex.AveragedConvictions`, `Lex.ConfinementLots`, `Lex.CriminalLevels`,
`Lex.EmergencyPair`, `Lex.EveryLot`, `Lex.HearingBurden`, `Lex.MeasureLevels`, `Lex.OneSuffering`, `Lex.PatternLots`,
`Lex.SanctionCost`, `Lex.TortureByLot`, `Lex.TrialAveraged`: convictions and measures by lot, with risk averaged and
read ex post; what a sanction in place of torture may cost.
5. Power, copies and reductions. `Lex.BackupRange`, `Lex.CapAtEqualMean`, `Lex.EvenDivision`, `Lex.HardnessDraws`,
`Lex.HardnessReduction`, `Lex.QuorumOverlap`: the cap on power where two shares have the same expected value, the even
division among any number of copies, quorums, and the three-position hardness reduction for every formula.
6. Property in a being. `Lex.NoProperty`, `Lex.Ownership`: `Lex.Ownership` gives what the order of decision keeps on
every menu with laws under which a being is property, a paid seller included. `Lex.NoProperty` studies a condition on
the feasible laws, that no law makes a being with standing the property of another; this release does not adopt that
condition, and no other module assumes it.

The changed modules are `Lex.AlikeBite`, `Lex.Assemble`, `Lex.Axioms`, `Lex.BottleneckGuard`, `Lex.Bottlenecks`,
`Lex.BoundedTransfersModel`, `Lex.CaseLot`, `Lex.CaseLotTests`, `Lex.CheckFunding`, `Lex.Checks`,
`Lex.ChecksPerModel`, `Lex.Clauses.Qual.Annex_06a`, `Lex.Composition`, `Lex.CongruenceTests`, `Lex.ConstRangesPairs`,
`Lex.CopiesPair`, `Lex.CoreExtJoint`, `Lex.CoreOD`, `Lex.Corporations`, `Lex.CostlyDraw`, `Lex.Courts`,
`Lex.CrimPairs`, `Lex.CrossingDeprivation`, `Lex.DisclosureBar`, `Lex.Discover`, `Lex.DrawAudit`, `Lex.DueProcess`,
`Lex.Environment`, `Lex.EqualLevels`, `Lex.EqualRights`, `Lex.Existence`, `Lex.Finance`, `Lex.FloorScope`,
`Lex.FoundationAxioms2`, `Lex.Freedom`, `Lex.GroupLift`, `Lex.GroupLiftMarkets`, `Lex.Guarantees`, `Lex.HumansOnly`,
`Lex.IP`, `Lex.InfoGuarantee`, `Lex.Insolvency`, `Lex.Inst.Removal`, `Lex.Inst.Restriction`, `Lex.International`,
`Lex.IntlDecisionOrder`, `Lex.Joint`, `Lex.JointSociety`, `Lex.JointWitnessIV`, `Lex.LeniencyOrder`, `Lex.Lineages`,
`Lex.MarketFailures`, `Lex.MenuModels`, `Lex.Model`, `Lex.MonopolyOD`, `Lex.NatureFreeOrder`, `Lex.ODOrderIdle`,
`Lex.OrderOnSplits`, `Lex.OrdinalSufferingWitness`, `Lex.PairModels`, `Lex.PairResults`, `Lex.PairSpecified`,
`Lex.Polities`, `Lex.Property`, `Lex.Proportionality`, `Lex.PublicCoinLaw`, `Lex.Representation`, `Lex.ResidueOrder`,
`Lex.SettledReadings`, `Lex.SharesGain`, `Lex.ShortList`, `Lex.Simplicity`, `Lex.SmallTable`, `Lex.Space`,
`Lex.Standing`, `Lex.Step1Residues`, `Lex.StepsMin`, `Lex.Subsidiarity`, `Lex.Suffering`, `Lex.Tax`,
`Lex.ThreeActors`, `Lex.ThresholdPolicies`, `Lex.Torts`, `Lex.TraitExchange`, `Lex.WeightedVoting`, `Lex.WiderBan`,
`Lex.WithheldPower`, `Lex.Worlds` and `Lex.X29Cycle`.

The modules renamed in releases 19 to 26 keep their public names. Comments and docstrings are removed from the Lean
source, as before; each module's subject is in the table above. `lakefile.toml`, `lake-manifest.json` and
`lean-toolchain` are unchanged.

## How it was made

Every result is a theorem under named premises. Where a premise is needed, the modules usually say so with a model:
a small world, built from the shared model builders, in which the premise fails and the conclusion fails with it
(for example `Litigation.premiseM_needed`, `Sanctions.equal_deterrence_needed`). Laws the derivation rejects are stated
as theorems too (a law is not justified, or another is superior to it), and so are the places where the choosers split.

The source release 32 was cut from (the same modules with their comments) was verified by the procedure of release
19: each of its 1016 modules compiled once, on one of several Macs, with (i) a scan of the source for `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` and `set_option debug`, (ii) a compile with no error and
no `sorry`, (iii) an axiom audit of every declaration (only `propext`, `Classical.choice` and `Quot.sound` admitted) and
(iv) a kernel replay with `leanchecker`. The released files, comments removed, were then compiled on one Mac with no
error, and every compiled declaration was compared with that of the verified source: the same names, kinds, statements
and proofs, each module's copy of each declaration included. The axioms used are propext, Classical.choice, Quot.sound. The record is in
`verification/` ("Release 32").

## Verify

Lean 4.36.0 and mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842):

```
scripts/verify.sh                                   # mathlib from GitHub and its cache
MATHLIB_PATH=/path/to/mathlib4 scripts/verify.sh    # a mathlib v4.36.0 already built
```

It checks the files against `SHA256SUMS`, scans the sources, builds every module with no `sorry`, runs the axiom
audit (`audit/Audit.lean`, every declaration of every module) and its control (`audit/AuditCtl.lean`, a planted
`sorry` and axiom that must be flagged), replays every module in the kernel with `leanchecker`, and prints `VERIFIED`
only if every step passes. On one machine it took 24 minutes for release 1's 118 modules (an Apple M4 Pro, 8 threads, with
`MATHLIB_PATH`).

## Credit

The works below are those the development restates or builds on; the Lean here is our own. The choosers behind the veil
run from Harsanyi's utilitarian to Rawls's maximin (in the limit). `Lex.Arrow` proves Arrow's impossibility theorem
by Geanakoplos's pivotal voter, and `Lex.Majority` proves May's theorem (1952). By module, the works
cited, by author and year:

- `Lex.AIGovernance`: Armstrong, Bostrom and Shulman 2016.
- `Lex.Accountability`: Barro 1973; Ferejohn 1986.
- `Lex.Administration`: Hart, Shleifer and Vishny 1997; Leland 1979; Myerson 1981; Niskanen 1971; Shapiro 1986; Vickrey 1961.
- `Lex.AghionBolton`: Aghion and Bolton 2003 (P. Aghion and P. Bolton, "Incomplete Social Contracts", *Journal of the
  European Economic Association* 1 (2003) 38–67), whose Proposition 1 it checks.
- `Lex.Antitrust`: Farrell and Saloner 1985; Katz and Shapiro 1985; Motta and Polo 2003; Rasmusen, Ramseyer and Wiley 1991; Rochet and Tirole 2003; Schmalensee 1981; Segal and Whinston 2000; Spagnolo 2004; Spengler 1950; Varian 1985; Whinston 1990.
- `Lex.Arrow`: Moulin 1980.
- `Lex.Associations`: Buchanan 1965; Hirschman 1970.
- `Lex.Axioms`: Arrow 1973; Arrow and Fisher 1974; Besley and Coate 1992; Henry 1974; Nichols and Zeckhauser 1982; Phelps 1972.
- `Lex.BasicIncome`: Saez 2002.
- `Lex.BenchmarkGapsII`: Bulow and Rogoff 1989; Eaton and Gersovitz 1981; Farhi and Werning 2010; Grossman and Lai 2004; Kaplow 2012.
- `Lex.Bottlenecks`: the paper "Enforcement at Bottlenecks under a Veil of Ignorance" (2026), whose architecture it
  derives from the code's own premises.
- `Lex.CommercialFinance`: Baird and Jackson 1984; Jackson and Kronman 1979; Scott 1986.
- `Lex.ContractsII`: Aghion and Bolton 1987; Bebchuk and Shavell 1991; Goetz and Scott 1977; Hirshleifer 1971; Kronman 1978; Posner 1977; Shavell 1994.
- `Lex.CorporationsII`: Ayres and Gertner 1989; Goetz and Scott 1985; Hansmann 1980; Hansmann 1996; Hart and Zingales 2017; Jensen 1986.
- `Lex.CorporationsIII`: Bebchuk 1992; Cary 1974; Romano 1985; Winter 1977.
- `Lex.CostBenefit`: Adler 2012; Fullerton and Kinnaman 1995; Roberts and Spence 1976; Shavell 1984; Weitzman 1974.
- `Lex.CounterMarket`: Buchanan 1969.
- `Lex.Criminal`: Becker 1968; Kaplow 2011; Png 1986.
- `Lex.CriminalGeneral`: Becker 1968; Calfee and Craswell 1986; Kaplow 1992; Shavell 1985; Shavell 1990; Shavell 1993; Stigler 1970.
- `Lex.CriminalProcedure`: Grossman and Katz 1983; Landes 1973.
- `Lex.CulturalProperty`: Merryman 1986; Solow 1998.
- `Lex.Cyberspace`: Buchanan 1965; Tiebout 1956.
- `Lex.Defence`: Oi 1967.
- `Lex.Defences`: Egelhoff 1996.
- `Lex.DoubleDistortion`: Kaplow and Shavell 1994.
- `Lex.DueProcess`: Kaplow and Shavell 1989; Seidmann and Stein 2000.
- `Lex.Education`: Chapman 2006; Epple and Romano 1998; Loury 1981.
- `Lex.EducationII`: Carmichael 1988; Cullen 2003.
- `Lex.Elections`: Balinski and Young 1982; Penrose 1946; Tullock 1967.
- `Lex.Employment`: Akerlof 1976; Arrow 1973; Becker 1957; Becker 1964; Coate and Loury 1993; Epstein 1984; Grout 1984; Klein, Crawford and Alchian 1978; Landers, Rebitzer and Taylor 1996; Manning 2003; Phelps 1972; Robinson 1933; Rosen 1986; Williamson 1985.
- `Lex.Environment`: Dasgupta and Heal 1974; Solow 1974.
- `Lex.EqualityII`: Acemoglu and Angrist 2001; Coate and Loury 1993; Fryer and Loury 2005; Jolls 2000; Summers 1989.
- `Lex.Evidence`: Hay and Spier 1997; Kaplow 2012; Kaplow and Shavell 1989; Lempert 1977; Sanchirico 2001; Seidmann and Stein 2000.
- `Lex.Family`: Becker 1973; Boskin and Sheshinski 1983; Cohen 1987; Peters 1986; Weiss and Willis 1985.
- `Lex.FederalCourts`: Bebchuk 1992; Cary 1974; Romano 1985; Winter 1977.
- `Lex.Finance`: Barro and Gordon 1983; Diamond and Dybvig 1983; Kydland and Prescott 1977; Merton 1977.
- `Lex.GlobalGoods`: Barrett 1994; Gordon 1954; Hirshleifer 1983; Nordhaus 2015; Olson and Zeckhauser 1966; Sandler 2004.
- `Lex.Health`: Arrow 1963; Brito, Sheshinski and Intriligator 1991; Geoffard and Philipson 1997; Peltzman 1973.
- `Lex.IP`: Nordhaus 1969; Scotchmer 1991.
- `Lex.IPII`: Friedman, Landes and Posner 1991; Gilbert and Shapiro 1990; Green and Scotchmer 1995; Grossman and Lai 2004; Klein and Leffler 1981; Klemperer 1990; Landes and Posner 1987; Lemley and Shapiro 2007; Scotchmer 1991; Shapiro 2001.
- `Lex.Insolvency`: Aghion, Hart and Moore 1992; Bebchuk 1988; Bebchuk and Fried 1996; Jackson 1982; Jackson 1985.
- `Lex.Insurance`: Hirshleifer 1971; Miyazaki 1977; Pauly 1968; Rothschild and Stiglitz 1976; Shavell 1979; Wilson 1977.
- `Lex.Intermediaries`: Hamdani 2002; Kraakman 1986.
- `Lex.Interpretation`: Ayres and Gertner 1989; Elhauge 2008; Kaplow 1992; Landes and Posner 1975; Rodriguez and Weingast 2003.
- `Lex.Litigation`: Bebchuk 1984; Dye 1985; Gould 1973; Grossman 1981; Katz 1987; Landes 1971; Milgrom 1981; Polinsky and Che 1991; Priest and Klein 1984; Rosenberg and Shavell 1985; Shavell 1982; Shavell 1989; Spier 1994.
- `Lex.Obligations`: Landes and Posner 1978.
- `Lex.Organs`: Shepsle 1979.
- `Lex.Peace`: Fearon 1995; Powell 2006.
- `Lex.PersonalRights`: Oi 1967; Sen 1970.
- `Lex.Polities`: Alesina and Spolaore 1997; Qian and Weingast 1997.
- `Lex.Profession`: Kaplow and Shavell 1989; Leland 1979; Stigler 1971.
- `Lex.PropertyII`: Baird and Jackson 1984; Barzel 1968; Lueck 1995; Vickrey 1963.
- `Lex.Proportionality`: Stigler 1970.
- `Lex.PublicDebt`: Barro 1974; Barro 1979; Buchanan 1963; Bulow and Rogoff 1989; Diamond 1965; Krueger 2002.
- `Lex.Rectification`: Anderson and Parker 2008; Dippel 2014; Waldron 1992.
- `Lex.Regulation`: Kaplow 1992.
- `Lex.Remedies`: Leubsdorf 1978; Lichtman 2003; Priest and Klein 1984.
- `Lex.Resources`: Burness and Quirk 1979; Gardner 1987; Tullock 1975.
- `Lex.Sanctions`: Becker 1968; Becker and Stigler 1974; Kaplow and Shavell 1994; Landes and Posner 1975; Motta and Polo 2003; Polinsky and Shavell 1991; Polinsky and Shavell 1998; Spagnolo 2004.
- `Lex.Securities`: Bebchuk 1994; Easterbrook and Fischel 1981; Glosten and Milgrom 1985; Grossman 1981; Grossman and Hart 1980; Grossman and Stiglitz 1980; Leland 1992; Milgrom 1981.
- `Lex.SecuritiesII`: Bhattacharya and Pfleiderer 1985; Budish, Cramton and Shim 2015; Choi 2000; Coffee 2006; Duffie and Zhu 2011; Gabaix and Laibson 2006; Kraakman 1986; Langbein 1995; Romano 1998; Shavell 1982.
- `Lex.Simplicity`: Kaplow 1992; Kaplow 1995.
- `Lex.SocialInsurance`: Aaron 1966; Baily 1978; Breyer 1989; Buchanan 1975; Chetty 2006; Coate 1995; Diamond and Mirrlees 1971; Madrian and Shea 2001; Samuelson 1958; Summers 1989; Yaari 1965.
- `Lex.Space`: Barzel 1968; Kessler and Cour-Palais 1978; Rao, Burgess and Kaffine 2020; Vickrey 1961.
- `Lex.SpecialPart`: Basu 2011; Buccirossi and Spagnolo 2006; Posner 1985; Shavell 1985; Stigler 1970.
- `Lex.TaxAdmin`: Allingham and Sandmo 1972; Becker 1968; Kaplow 1992; Kaplow and Shavell 1994; Kleven, Kreiner and Saez 2016; Kydland and Prescott 1977; Weisbach 2002.
- `Lex.TaxBases`: Atkinson and Stiglitz 1976; Auerbach 1991; Brown 1948; Diamond and Mirrlees 1971; Guerreiro, Rebelo and Teles 2022; Harberger 1962; Keen and Mintz 2004; Kopczuk 2003; Saez 2002; Sandmo 1975; Stiglitz 1982.
- `Lex.TaxFinance`: Auerbach 1991; Constantinides 1983; Domar and Musgrave 1944; Fleischer 2008; Kaplow 1994; Schizer 2001; Shakow 1986; Weisbach 1999; Weisbach 2004.
- `Lex.TaxInternational`: Desai and Hines 2003; McLure 1980.
- `Lex.Torts`: Brown 1973; Posner and Rosenfield 1977; Shavell 1980.
- `Lex.TortsII`: Cook and Graham 1977; Friedman 1982; Kornhauser and Revesz 1989; Landes and Posner 1980; Polinsky and Shavell 1998; Shavell 1985; Sykes 1984.
- `Lex.TradeII`: Bagwell and Staiger 1999; Johnson 1953; Mundell 1961; Sykes 1991.
- `Lex.Transitions`: Kaplow 1986; Kydland and Prescott 1977.
- `Lex.Transport`: Bebchuk and Shavell 1991.
- `Lex.Treaties`: Posner and Sykes 2011; Rosendorff and Milner 2001.
- `Lex.Utilities`: Averch and Johnson 1962; Baron and Myerson 1982; Boiteux 1956; Laffont and Tirole 1993; Ramsey 1927.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).
