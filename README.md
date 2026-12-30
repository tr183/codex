# codex

Lean 4 statements and proofs for the Codex (in full, *Codex Veli*, "the Code of the Veil"): a legal code in volumes
0 to 22 derived from a social contract made behind a veil of ignorance.

The volumes are archived on Zenodo, doi: [10.5281/zenodo.25176496](https://doi.org/10.5281/zenodo.25176496); version 1
holds volumes 0 and 1, version 2 all of them. This repository holds the Lean development on which they rest and the means to check it.

## What is here

The Codex rests on the Veil:

> Imagine somebody who has the same chance of living any one of all the lives that the possible laws could bring
> about. A law falls when another possible law is at least as good for that somebody on every believable account of
> the facts, and better on one.

The contract is `Contract.Justified` (`Lex.Axioms`): a law is justified when it is feasible and no feasible law is
superior to it, where `l` is superior to `l'` when every chooser behind the veil weakly prefers `l` and some chooser
strictly. Behind the veil one does not know which being one will be, of which kind, where or in which generation, nor
which actors around one will turn out to be bad. A chooser values a law by the expected value of φ(welfare), for a φ
that is monotone and concave (`Chooser`, `Lex.Basic`): φ the identity is Harsanyi's utilitarian chooser, and ever more
concave φ approach Rawls's maximin. "Every chooser" means the whole family at once. Where the evidence leaves several
models of the facts open, a verdict is derived only if it holds in every admitted model. Who has standing behind the
veil is fixed by definition 1 ("Somebody, all the lives, and possible laws") (SBC, below): standing by capacity.

That every chooser weakly prefers a law and some chooser strictly is the same as this: counted from the worst off up,
the law has together never less, whatever share of all chances is taken from the bottom, and for some share more
(`Lex.FromTheWorstUp`).

The foundations are one page, printed before Article 1 of the Constitution: the Veil, above, and its clarifications:
conditions that every law must keep, conditions and a comparison that say which of the other laws fall, a comparison
and a rule by which each country chooses among the rest, eight definitions ("Who and what counts: somebody, all the
lives, and possible laws", "At least as good", "Believable account", "Words that the articles define", "Protections:
what our laws already protect", "Suffering, and a life cut short", "Most good" and "Burden of proof") and endnotes.
They are chosen, not proved, and each as a whole could have been chosen otherwise (volume 1, Part III.C). The notes
and the Lean files call sentences of this page by letters, and the notes call such a sentence an axiom. None of them
is a Lean `axiom`: each is a definition, a field of a structure or a hypothesis of the theorems that use it, and
models show that those of the core hold together. "Protections stay" and "Nature stays" have no letters: they say what
stays even where the rest of the page speaks against it, with the exceptions that the endnotes name, and what the code
prints to protect somebody binds once these laws are adopted. They have no Lean form as a whole, and no theorem about
the contract or the tests changes with them. Of the laws that remain, each country chooses one: where no protection is
at stake, by most good, but it decides freely how much in total it taxes, shares out and saves; otherwise freely.
Single choices, each for one question, are named in the articles that make them.

| Letters | Part of the foundations | What it says |
| --- | --- | --- |
| SBC | Somebody | who counts: every human in full, once they can feel; a being that is not human and may feel, by the chance that it does |
| CG | Somebody | a mind and all its copies share one chance and are counted together in one generation |
| WC | Somebody | what counts: only what a life feels like, with the exceptions the page names; what a wrongdoer gains by harming others does not count, nor what a free attacker loses to the force needed to stop the attack while it lasts (`Lex.AttackersLoss`) |
| EZ | All the lives | a life that begins under one law but not under another counts under that other law as feeling nothing |
| BL | No human can be owned | freedom of the body: no human can be owned, and no law lets anyone use a human's body or life for the benefit of others without that human's own free consent; stopping a danger that this human is causing, when no milder force can, is no such use (`Lex.FreedomOfTheBody`); its parts in Lean are BI (organs) and NP (property) |
| CFC | At least as good | one scale of welfare for all |
| CW | At least as good | the count from the worst off up (`Lex.FromTheWorstUp`) |
| UH | At least as good | a future without end: the comparison is asked for every long enough stretch of time |
| AP_G | At least as good | a risk from nature that a being able to judge for itself bears itself counts at its average; a risk that depends on who turns out bad does not |
| TE | Believable account | an account of the facts is believable until it makes the evidence 32 times less likely than the best account does |
| OD | Which laws fall | which laws fall: of two laws that the Veil leaves, one that passes every one of the three conditions and least suffering that the other passes, and more, makes the other fall, once this is shown; on each believable account it may fall to a different one |
| IF | Which laws fall | what a ban is compared with in the test of freedom |
| G2 | none: a question of fact | anyone may turn out bad, and nobody can tell in advance who (Constitution, Article 7(1)(d)) |
| I2 | none: a question of fact | most people follow their own interest (Constitution, Article 7(1)(e)) |
| G3 | none: a question of fact | the bad are a minority, whichever law is chosen (Constitution, Article 7(1)(d)) |
| F | none: a question of fact | humanity goes on, with many people in every generation to come (Constitution, Article 7(1)(f)) |
| HP | none: a condition | only beings with a human part take part in making and keeping political arrangements (the ground of the first of the two domain limits: Constitution, Article 1(6)(a)) |
| OW | none: a condition | the admitted models are those consistent with the evidence about our world |

Inside a module the same letters can mean something else. Names in the Lean files are fixed, and some are older than the words of the volumes: "axiom", "premise", "choice" and "limit" in a name do not say what stands in the foundations. `Lex.FoundationAxioms` and `Lex.ArchitectureAxioms` are not the foundations.

The order of decision. The laws compared are the eligible laws (Constitution, Article 1(6)). A law is eligible if it
can be made; if "No human can be owned" and "No human is used without consent" leave it (axiom BL: it shuts out owning
a human and using a human's body or life for the benefit of others without that human's own free consent,
`FreedomOfTheBody.never_used`, `FreedomOfTheBody.never_owned`); if it keeps the two domain limits (the boundary of the
parties to the contract, and an appeal of right); if it takes a protection that the code prints only as Articles 60(8)
and 72(4) allow; and if it leaves nature poorer for good only as Article 126(2) allows. Every eligible law is judged
as if a law that is not eligible could not be made, so such a law makes no other law fall. The theorems on the
contract and on the tests hold for whatever set of laws is given; which laws are eligible is a question for the code.
Of these conditions only BL is stated in Lean as a limit of its own; `Lex.FourLimits` reads the two domain limits, and
two further rules that are no limits in the Codex, as limits. A law the contract rejects is not valid, save for what
"Protections stay" and "Nature stays" keep. Among the laws it leaves, axiom OD permits those that no other dominates
on four tests: protection from suffering, freedom (ties going to freedom), equal rights, and the sustainability floor
(`Contract.OrderOfDecision`; a law dominates another when it passes every test the other passes and one more). The
tests are combined by dominance, in no order: the permitted laws are exactly the winners of some priority order of the
tests, ties kept. Where several laws are permitted, the polity chooses among them: by majority weighted by standing
between two laws at equal stakes, between two at other stakes within a quota band, among more as Article 55(1) of the
Constitution says.

Questions of fact. Nothing about the world is taken for granted (Constitution, Article 7(1); volume 1, Part III.D). A
result that rests on a fact holds where the fact is shown, and each theorem states those it uses, save what the
definition of the contract holds. Four come up throughout: whether anyone may turn out bad, and nobody can tell in
advance who (G2); whether most people follow their own interest (I2); whether the bad are a minority, whichever law is
chosen (G3); and whether humanity goes on, with many people in every generation to come (F). G3 and F are hypotheses
of the theorems that use them (G3 said once for all laws, since in Lean who is bad does not depend on the law); G2 and
I2 are conditions inside the definition of the contract, and with them that in every outcome somebody is bad and
somebody is not, so every theorem about the contract uses them. I1, that incentives act through rules known in
advance, is a condition of single results. Every other fact is a condition in the same way; among them are OW (the
admitted models are those consistent with the evidence about our world), NH (actors that are not human) and PV (one
band of private values). Condition HP (human parties) says who makes the contract, not who counts (Constitution,
Articles 1(6)(a) and 7(1)(a)): in the world as it is, only beings with a human part take part in making and keeping
political arrangements. HP fixes who is a party to the contract; who has standing behind the veil is fixed by
definition 1 ("Somebody, all the lives, and possible laws") (SBC), not by HP.

A provision of the code has one of these statuses:

- Required by eligibility: every eligible law satisfies it (axiom BL, the two domain limits, the printed protections and the rule on nature).
- DERIVED: every law the contract does not reject satisfies it, for every chooser, under the premises named.
- Derived by the order: every permitted law satisfies it, but some law the contract does not reject does not; the
  status names the test that removes it.
- Permitted: the laws with it and the laws without it are both permitted; the code prints the derived range, and the
  choice within it is the legislature's.
- NOT YET DERIVED: the derivation has not yet settled which of the above holds.

The package has 1,451 modules in one library, `Lex` (452,204 lines of Lean; comments and docstrings are removed).
Their source has 54,858 declarations, 37,697 of them theorems (`theorem` or `lemma`, with or without an attribute), and keeps 843 deprecated aliases for
names that moved between modules. Compiled, the modules hold 95,683 declarations, 66,770 of them theorems (counts of the kernel's
constants, auxiliary ones included, measured by the axiom audit). The core is `Lex.Basic` (the sorts and the choosers), `Lex.Axioms` (the
contract, the order of decision, and the lemmas the modules share), `Lex.Model` and `Lex.Worlds` (models and the shared
model builders). `Lex.Derived` collects headline results, one theorem each citing the module theorem that proves it;
`Lex.Joint` shows that the premise bundles of the core hold together in one model. Article numbers in names and in the
table below (for example Article K15(4)) are those of the volumes.

In the subjects below, "the cascade" means the tests of the order of decision applied one after another, as in earlier
releases; Article 63 now combines them by dominance, in no order. "Step 1" and "the suffering step" are the test of
suffering, "the freedom step" is the test of freedom, and "the checks step" is a former test. The letters of the
foundations and of the four questions of fact stand in the first table above; whatever else a subject calls a premise,
by letters or not, is a condition of its theorems (Constitution, Article 7(4)), not a part of the foundations. A
theorem whose name contains `Clauses` (a clause check) writes out words of a paragraph, mostly one sentence or one
number, and compares them with the rule derived for them; it says nothing about the rest of the paragraph, and the
Status in the book says where it covers only a case. The articles named beside a module `Lex.Clauses...` are those
from which its words come; the module does not check these articles as a whole. BI is the limit against taking an
organ, part of an organ or blood-forming stem cells without consent; for humans it is part of axiom BL, freedom of the
body, in the condition "No human is used without consent". For other living beings except animals the ban stands as a
printed rule (Constitution, Article 23(1)), which a new law can lower only as Article 60(8) allows; what is taken from
animals the contract judges (Article 28).

| Module | Subject |
| --- | --- |
| `Lex.AIGovernance` | Frontier AI and other dangerous capabilities. |
| `Lex.APBridge` | The bridge between the core's state-by-state order and AP's hybrid order. |
| `Lex.APBridgeII` | Types as positions, and the derived step-1 excuse. |
| `Lex.APCommonFactor` | A being's own risk averaged given a common factor (AP_K): with a factor fixed by the contract the order is consistent, and with who turns out bad as that factor it is the reading of axiom AP_G; with a factor read from the laws compared, a law better for some and worse for nobody can fail to be preferred, and no transitive order that averages a being's own risk, and no other risk, mends this. |
| `Lex.APGAssoc` | Under axiom AP_G a verdict depends on how the outcomes go together with who turns out bad, not only on each being's own chances: against one sure outcome, every chooser prefers a lottery that follows a coin, and the choosers split on the same lottery where it follows who is bad; and a sufficient test that needs no knowledge of that link. |
| `Lex.APGAssocEight` | A verdict that reverses twice as the association of who is bad with the outcomes changes, every actor's chance of being bad fixed. |
| `Lex.APGProfileJustified` | Under the ex ante reading of risk, two feasible laws with one profile of guarantees are justified alike. |
| `Lex.APGRows` | The cited verdicts in their AP_G form, row by row. |
| `Lex.APGRowsCivil` | The AP_G forms of the theorems cited by the DERIVED rows of the civil chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsConst` | The AP_G forms of the theorems cited by the DERIVED rows of the Constitution. |
| `Lex.APGRowsCourts` | The AP_G forms of the theorems cited by the DERIVED rows of the courts chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsCrim` | The AP_G forms of the theorems cited by the DERIVED rows of the criminal chapter, those not in `Lex.APGRowsConst`. |
| `Lex.APGRowsII` | Shrinking the conduct-only condition of `Lex.APGRows` by proof. |
| `Lex.APGRowsIIFail` | The AP_G forms of fifteen cited theorems that needed a proof by hand. |
| `Lex.APGRowsIIHyp` | Premise-free AP_G forms of the theorems whose core verdict is a HYPOTHESIS. |
| `Lex.APGRowsIIModels` | Closed worked models under AP_G, with no premise. |
| `Lex.APGRowsIINature` | The class-X verdicts where the risk removed is nature's. |
| `Lex.APGRowsIntl` | The AP_G forms of the theorems cited by the DERIVED rows of the international chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsMarket` | The AP_G forms of the theorems cited by the DERIVED rows of the market-failures chapter, those not in an earlier APGRows module. |
| `Lex.APGRowsTax` | The AP_G forms of the theorems cited by the DERIVED rows of the tax chapter, those not in an earlier APGRows module. |
| `Lex.AWLSpread` | Condition AWL, its cost and concern left free, is exactly a regressive spread of the ban against permission, with no gain in the aggregate. |
| `Lex.AbolitionExAnte` | The abolition and abuse models read ex ante: no draw that permits the act with a positive chance beats the ban. |
| `Lex.AboveOne` | For each cost of public money above 1 and up to 4 there is one small society in which the conditions that the theorem lists hold together, among them that anyone may turn out bad, that most follow their own interest, that the bad are a minority and that humanity goes on; that they hold in the world is not shown (Const. Article 7; volume 1, Part I.C). |
| `Lex.AbsentShareSplit` | The share of a producer that cannot pay or be found: a fixed split between the fund and the solvent producers against the two laws of Article V48(4). |
| `Lex.AbstractPremises` | The narrow conditions about the world reduced to more abstract ones. |
| `Lex.AbuseBound` | Rules against exceptions that can be abused, with exact bounds: a check by a second office paid by those it protects, a rule against an exception that bad officials can claim, and emergency powers declared by another office (Articles 102(8), K27(2), V11(3), I72(2)). |
| `Lex.AbuseDepth` | How likely the abuse of a power may be before a law without it is better: the bound by how deep the abuse goes, and the tie at which neither law is superior (Article K27(2)). |
| `Lex.AbuseFloor` | The abuse of a permission realized in a model (Article 22): the floor only the rule meets, and when the rule is permitted alone. |
| `Lex.Accountability` | How office-holders are held to account: elections, terms, removal, and emergency powers. |
| `Lex.Accounts` | One loss, one account: a late sum counted as if it had come first, several payments for one harm of which only the sum counts, a sanction taken off damages, and tax bands divided equally among copies (Articles 141(5)(b), V51(3), V63(4), X12(3), X45(1)). |
| `Lex.Adjudication` | Judges and courts as institutions, derived from the veil. |
| `Lex.Administration` | Liability of the polity for honest error and wrongful acts (compensation from general revenue, the office's Hand rule), compensation for wrongful conviction and detention and the standard of proof, access to the records of offices and reasons for their acts, standing for review, the standard of review (deference by error and capture rates), the civil service (budgets set by another office, merit and tenure against patronage), procurement by auction against discretion, certification against licensing, and public production against contracting out. |
| `Lex.Admission` | The admission standard: a contested premise or condition replaced by its admitted range. |
| `Lex.AdmissionPremises` | The contested conditions about the world replaced by their admitted ranges, one by one. |
| `Lex.AdmissionRollout` | The admission standard rolled out article by article, the instances still missing. |
| `Lex.AdmissionStatus` | The admission standard rolled out as a stated status. |
| `Lex.AdmissionStatusInst` | The admission status, instance by instance. |
| `Lex.AdmittedPriors` | The quantification over admitted models, proved against the core's `Justified`. |
| `Lex.AfterTheAttack` | Punishment after the attack, needless force, and force on somebody taken for an attacker by mistake count in full (Articles 1, R25). |
| `Lex.AghionBolton` | Aghion and Bolton (2003), Proposition 1, the optimal majority rule, checked; and the thresholds every chooser admits. |
| `Lex.AlikeAtLaw` | Who is alike in the equal-rights test of one law: two beings of the same standing and capabilities for whom that law has a feasible counterpart in which they change places. No other law can switch the protection off, and a law that fails the test asked of every feasible law fails this one (Articles 8, 63). |
| `Lex.AlikeAtTie` | Two laws that give the same rights pass or fail the equal-rights test together where any two beings they treat unequally are alike in the test of both or of neither; without that condition they can part (Articles 8, 63). |
| `Lex.AlikeBase` | Matching the feasible laws of two contracts by what happens to each being. Two beings of equal standing and capabilities, both or neither able to judge their own risks, exchanged by such a matching that keeps conduct classes together are alike also with nature's risks averaged (Articles 8(2), 63). |
| `Lex.AlikeBite` | Equal rights among beings that the feasible laws can exchange: a law that breaks it and that the contract rejects, and a ranked rule under which that law is admitted all the same (Articles 8(2), 61). |
| `Lex.AlikeEligible` | Who is alike, read from all the feasible laws and from what they do: the relation does not depend on how laws and states are listed, is an equivalence, and contains the one given by a permutation of the laws and states (Articles 8(2), 8(3), 63(1)). |
| `Lex.AlikeNature` | A model: where alikeness is asked of every feasible law, a law the contract rejects can part the order of decision with nature's risks averaged from the order read ex post, though nature moves no capable being's welfare. Asked of the law tested alone, the law in question fails under both (Articles 8, 63). |
| `Lex.AlikeReading` | When an exchange of two beings is a symmetry of the contract, for each reading of risk: then the contract, the suffering and equal-rights tests and the floor treat a law and its counterpart alike, and the order of decision too where the freedom test does. Splitting a state changes nothing (Article 8(2)). |
| `Lex.AlikeSwap` | Who counts as alike, from the veil's extended preference, and Constitution Article 8(4). |
| `Lex.AllOrNothing` | Of all losses with one mean, losing all or nothing is the worst for every chooser: one clearing house against several linked ones (Article M131(1)). |
| `Lex.AlphaRange` | Is the animal weight α a value or a measurement? |
| `Lex.AlwaysKept` | Which of two justified laws is always kept where one of them forbids an act: a law that alone passes the freedom test, and the law with the higher minimum unless it alone fails that test; and exactly when the other is kept beside it (Articles 58(2), 132(4), V194(5)). |
| `Lex.AmountDue` | How much compensation is due to a side that was harmed: no amount above the one due (the whole loss, the amount that levels the two sides, or nothing) is justified, and a smaller one only where every further payment up to it costs more than it gives; the order of decision always keeps the amount due (Articles 69(2), 70, 123(2), K3(4), V11(4), I3(3), I16(6)). |
| `Lex.AnimalConcernIdentity` | Condition AW as an identity: with its two clauses it is the Pareto relation; protection beats its lift where it relieves in all no less than it costs and the burden falls on the better off (Article 28(2)). |
| `Lex.AnimalStanding` | An animal's weight as the chance that it is sentient: the core's inequality says only that this chance is at most one, and at weight one a verdict can differ from that at every smaller weight (Articles 1, 28). |
| `Lex.AnimalUses` | Const. Art. 28(4) derived use by use. |
| `Lex.Animals` | What animals with standing are owed beyond freedom from suffering. |
| `Lex.AnimalsII` | The weighing in condition AWM, use by use, at the veil's own weights. |
| `Lex.AnsweringPositions` | A sum returned to beings of one weight: where no position answers to the division, the one that raises the lowest first is alone justified; in two models in which earnings or a bequest answer to it, equal shares are justified beside it (Articles X1(2), X4(3), X9(1), X43(4), V112(1), V155(2), V187(1)). |
| `Lex.Antitrust` | Competition law beyond the core's monopoly, caps and mergers, derived from the veil. |
| `Lex.AppealsOscillating` | How many layers of review where review over-corrects (Article K15(4)). |
| `Lex.Application` | Questions that arise when the veil's test is applied to real reforms: composition, unknown backgrounds, compensation, model uncertainty, the threshold criterion, common causes. |
| `Lex.ApprovalBan` | Independent approval of a manager's own transactions against a ban on them: conditions under which each is justified, and which the order of decision keeps where both are (Article M128(4)). |
| `Lex.ArchIILoose` | Two loose ends of the order of decision: Articles V156 and K56(5). |
| `Lex.ArchitectureAxioms` | The seven conditions, called axioms there, that characterize the order of decision in its former, stepwise form, classified; they are not the foundations of the Codex. |
| `Lex.ArchitectureW4` | That suffering should come before freedom where the two conflict, as in confinement against fines, follows from no veil over the choosers' attitudes to risk. |
| `Lex.Arrow` | Deciding among three or more options. |
| `Lex.ArsenalCap` | A cap on nuclear arsenal totals under saturating harm. |
| `Lex.Assemble` | One assembler for the toy `Contract`s of the models. |
| `Lex.Associations` | Private associations and union representation. |
| `Lex.AttackersLoss` | What a free attacker loses to the force needed to stop the attack does not count, and every other loss counts in full (Article 1). |
| `Lex.AttainedFloor` | With nature's risks averaged: if finitely many laws are feasible and no justified law leaves a capable being a risk from nature, some justified law meets every floor that a feasible law meets; used on Articles I13(3) and X39(1). |
| `Lex.AveragedConvictions` | Convictions by lot on finitely many records, risk averaged: which lots are justified where the records tell nothing; the stronger record first; and a bound on the chance of guilt from the freedom test, where a conviction forbids an act and the law lifting it on that record alone is feasible (Articles 4(2), 12(3), 40, K36, K48, R3). |
| `Lex.AveragedRelief` | When a law that relieves somebody worse off is kept, with risk read on averages, and why the floor must then be asked of each outcome. |
| `Lex.AveragedSureLevel` | A law that leaves a being one level in every state of each class of conduct: a comparison it wins with risk averaged it wins also where that being's risk is not averaged (Articles 1(2), 140(8)). |
| `Lex.AwardsForRevocation` | What is paid when a license is revoked: which awards between nothing and expectation the contract leaves (Article 37(2)). |
| `Lex.Axioms` | The contract, the order of decision, and the lemmas the modules share. |
| `Lex.AxiomsApart` | The ban on using a body, and leaving out what a wrongdoer gains by harming others and what an attacker loses to needed force, do not follow from the other conditions of the contract: a small society for each. |
| `Lex.BIDerivedPart` | Taking an organ by force, the part no derivation gives: with need and match verified, a compelled taking from one donor for several recipients can dominate the ban, so that the contract alone does not give it. |
| `Lex.BINecessity` | Bodily integrity as a limit on the laws: it brings back no rejected law where every rejected law that respects it is beaten by another that respects it, and a license to act from necessity, confined to acts the limit allows, is superior to a ban on them where every chooser gains, or at least loses nothing, by each kind of act it keeps and some chooser gains by one. |
| `Lex.BINeutral` | Bodily integrity stated without a list of materials. |
| `Lex.BIProxy` | Bodily integrity, the consent clause: only the being's own consent counts. |
| `Lex.BIRole` | What independence of substrates does and does not settle about the scope of bodily integrity. |
| `Lex.BITransplant` | The transplant one-off under the limit of bodily integrity. |
| `Lex.BackupRange` | The least and the greatest chance of at most k calls, for a count from 0 to n with a given mean, both attained; and when a fallback filter on a product of two menus is the product of the two filters. |
| `Lex.BackupRenewal` | Keeping a backup supplier: renewal under dependent calls, and revision after the count. |
| `Lex.BadHandsFamily` | Premise G3 and the conditions on power in bad hands: how H, G3, X, X' and B reduce to one another, to equal chances, or to the Pareto relation. |
| `Lex.BalancedRecordLots` | Case lots on a balanced record, read ex post: where every chooser weakly prefers acquittal, where conviction, and what the order of decision keeps (Article 40(2)). |
| `Lex.BandFloor` | Which members of a band meet the floor at its sustainable level. |
| `Lex.BandsFractions` | The numbers inside the bands that are not times: fractions, shares, thresholds, counts. |
| `Lex.BandsPeriods` | The numbers inside the bands: time (periods, delays, deadlines, terms, intervals). |
| `Lex.BarInterval` | The evidence bar: the exact interval of bars at which a verdict holds, and two finite checks. |
| `Lex.BareAccounts` | What the named accounts of gains and losses assume (surplus, allocation, joint cost, social cost, cost burned): of one law nothing; of two laws compared, how far their totals for the group differ, and for some that the difference is the same in every state; one payment fixed before the facts are known (Articles 131, X1, X5, X6). |
| `Lex.BareAcrossModels` | The ban on torture across all admitted models of the facts and in the order of decision, from levels, amounts and frequencies (Articles 24, 64, K53). |
| `Lex.BareAlike` | Equal rights: where nobody need ask who is alike, and what the derivation needs of the one law tested (Articles 16, 19, 26, 37, 44, 49, 54, 58, 63, 81, 83, 85, 91, 96, 99, 125, 130, 132, I2, I23, K15, K42, K44, K47, K56, K68, K79, M4, M24, M40 and 25 others). |
| `Lex.BareAllGain` | A schedule with a fault: where money is left over, or a part can be added that brings more, a new list gives every single being strictly more (Article X6(1)). |
| `Lex.BareAmounts` | What a rule costs and what it buys, in amounts a court can find: costs, harms, prices, days, choices among offers (Articles K34, K35, M83). |
| `Lex.BareAnnounced` | The announced rule against the secret one, where the announcement costs nobody anything and whoever refrains is no worse off without the act: every chooser weakly prefers the announced rule, and it is superior where the announcement spares anybody anything, also where the secret sanction confines the offender (Articles 33, 34, 49, 65, K26, R4). |
| `Lex.BareAnnouncedMean` | The announced rule beats the secret one with the risk of nature averaged, and what must then be asked of those who refrain (Articles 34, R4). |
| `Lex.BareAnySchedule` | Taxes on income where each being has its own ability and any level: what a schedule may not leave undone (Articles 129, 131, I3, V1, X1, X5, X6). |
| `Lex.BareAnySpared` | What some pay and others are spared, counted up to the level of those who pay: any number of beings on either side, at any levels (Articles 58(2), 66(2), 130(5), 141(5), I77(3), K67(2), M57(1), M146, V163(3), X5(8)). |
| `Lex.BareAnyStart` | Races for a resource, the creditors' stay and pools between beings that do not start alike (Articles I10, I26, I87, M121, V8, V15, V79). |
| `Lex.BareAnyTax` | Taxes on goods, inheritances and rates for any number of beings, with the two-type premises of the earlier modules as cases (Articles 129, 131, 132, V1, X1, X2, X3, X7, X15). |
| `Lex.BareAnyTwo` | Any two laws compared with no premise on what tells them apart: the exact test for every chooser by expected gains and losses, where those who pay end no lower than those who gain, and without that condition (Articles 26, 67, 68, 74, 77, 100, 103, 110, K6, K26, I39, I45). |
| `Lex.BareAtCost` | Remedies that cost somebody something: superior where the cost comes, by chances, to no more than what is spared and whoever ends lower by the remedy still ends no lower than whoever ends higher by it; at a cost above what is spared some chooser refuses (Articles V56, V80, V82). |
| `Lex.BareAtLeast` | Verdicts proved from equations (superior, not superior, weakly preferred, kept on a menu) hold with "at least" and "at most" in their place, so that a case need not fit its description exactly; a threshold, or a verdict that both of two laws are permitted, needs bounds from both sides (general; used by BareTwoBounds, BareCaseMore and others). |
| `Lex.BareAveraged` | Two laws that differ in nature's risk alone, averaged: the tie at a fair price and the verdict where somebody can expect more (general; used by BareAtCost and BarePriced). |
| `Lex.BareBailIn` | A limit on what one failure passes on, for beings that stand and lose differently, and a chain of banks with losses shared by creditors (Articles M26(1), M26(6)). |
| `Lex.BareBailout` | Bailouts at discretion against a hard budget: when the hard budget is superior, with the risks that come from nature averaged (Articles 114(2), X31). |
| `Lex.BareBallots` | Abstainers made to vote, the age of voting, quorums and tied medians, with voters who differ (Articles 52(2), 54(2), 76, 97). |
| `Lex.BareBanReplaced` | A ban beside a further law: on which grounds the order of decision drops it, and that not every chooser need prefer a finding although every chooser prefers the law it calls for, where those who lose by that law stand lower (Constitution, "Legal force"). |
| `Lex.BareBankFacts` | The amounts, which a supervisor can find, that make one course pay a banker, a depositor or a creditor more than another; and a money authority bound to its rule, judged by what each being gains and loses (Articles 132, 136, I66, M22, M23, M28, M44, M103, X27). |
| `Lex.BareBenchPairs` | An upper bound on how often a bench errs, from counted pairs of errors, with no independence asked; and when a review by that bench is sure to help (Articles 41, K11, K13). |
| `Lex.BareBetter` | One relation under many names: nobody is worse off in any state and somebody is better off in some; and who knows better (general; used by BareAmounts). |
| `Lex.BareBirths` | Births lost through a ban on ending a pregnancy, counted as Constitution, Article 18(6) says, on the premise of fact that the being inside is lost at the level of a being never created and without suffering: from which count one such ban is rejected for the permission (Articles 13, 18(6), 19, R34(1), R35(1)). |
| `Lex.BareBirthsLimit` | A pregnancy that endangers the pregnant being: what the count of births does not give, and a ban that binds many (Articles 13, 18(6), 19, R34(1), R35(1)). |
| `Lex.BareBlockedUse` | A second check that can also block a lawful use: how much blocking the harm spared outweighs (Article M33(1)). |
| `Lex.BareBodies` | Holders that are bad together, votes on a measure state by state, and copies of a lineage: the counts, with no premise (Articles 7, 60, 67, 76, I47, K6, K9, K11, K16, M9, R5, V102). |
| `Lex.BareBodyCheck` | A body with a quorum checked by another body: the chance that the first errs and the second does not, and when the check is worth its cost (Articles 67(4), M5(4)). |
| `Lex.BareBothStand` | Two laws that both stand, and the ends of a short list of laws, from figures somebody can estimate (Articles 72(6), 128, M10(2), M30(2), M30(3), M34(1), M34(3), M76). |
| `Lex.BareByClass` | Dealings undone, compared over the whole class and not case by case: the exact test (general; used by BareBySorts). |
| `Lex.BareBySorts` | What was taken is given back or paid for, compared sort by sort on facts (Articles V28, V112). |
| `Lex.BareCapsTied` | Caps of which several are equally good: the least of them is justified, and when two different laws both are (Articles 72(3), 72(6)). |
| `Lex.BareCaseFacts` | Verdicts from facts of the case: what was prevented, who bears what, who knew, who takes the money (Articles 43, 85, 87, K11, K32, K40, K79, M13, M139, R2, R4, V3, V13, V128). |
| `Lex.BareCaseMore` | Division between two, guardians, equal rights, checks and reviews without independence: smaller conditions (general; used by BareBenchPairs). |
| `Lex.BareCaseRisk` | A risk of one's own and unequal shifts of a burden: smaller conditions in the place of "nobody else is affected" (general). |
| `Lex.BareCaseUses` | Tables of several laws, freedom tests and rankings with bounds in the place of equalities (general). |
| `Lex.BareCaseValue` | What a law brings in all, for the utilitarian chooser, with figures known within bounds (general; on thresholds in side notes). |
| `Lex.BareChances` | Each actor with its own chance of being bad: who should be left uncontrolled, with no premise of equal chances (Articles 27, 111, I14, I21, I49, I53, I54, I85, M42, M70). |
| `Lex.BareChecks` | Checks on offices with no premise on them: the exact condition under which a check brings more in all than it costs, when the law without it is then rejected, a check that stops nothing, and which of two checks is better (Articles 5, 14, 26, 27, 40, 41, 49, 50, 59, 67, 68, 69, 77, 79, 89, 100, 102, 103, 104, 110, 117, 123, 126, 133, 134, 135, 144, D14, I16, I17 and 41 others). |
| `Lex.BareCivilCases` | Contracts, vehicles, prices, possession and sure losses: each premise of the earlier modules as a case of a weaker comparison (general; used by BareFacts, BareRepairs and BareDeals). |
| `Lex.BareCopies` | In a world without animals no weight changes a verdict, and no axiom on the generations of copies is needed (Article 5). |
| `Lex.BareCounting` | Counting over all generations: in a world that ends no axiom on the horizon or on copies is needed, and where one is (Articles 5(2), 18(5), 60(5), 126, 128, 134, M14, M34, M47). |
| `Lex.BareCourtCases` | The court reform, the trial and the deterring rule as cases of one comparison, from which the results of the earlier modules follow (general; used by BareGroups, BareOldCases and others). |
| `Lex.BareCourtFacts` | Verdicts from named facts: the heavier sanction that prevents nothing, the fine that changes hands, the bench of three independent judges (Articles M139, R2, R4). |
| `Lex.BareCourtMenu` | Worth its cost, exactly, for a reform of the courts paid by an even levy, and a whole menu of procedures (Article K82). |
| `Lex.BareCourtTax` | Worth its cost, exactly, for the tax that Article K3(1) prints, where whoever pays stands no lower than those protected (Articles 41, K3(1), K5, K8, K9, K21, K54, K66, K76, K77). |
| `Lex.BareCourtTaxMenu` | Which procedure of a menu is justified, with any tax laid class by class (Articles 41(2), 41(3), K11, K14, K15, K77(2)). |
| `Lex.BareCredit` | Discharge and the exempt floor where the creditor loses when the debtor defaults (Articles V149, V150). |
| `Lex.BareDeals` | Leaving an agreement, markets, deposits and rules nobody enforces, for any two laws (Articles M22, V27, V28, V35, V90, V131). |
| `Lex.BareDearerRule` | A legal rule that costs more than another, used to redistribute, against an income tax, whatever else each being has (Articles 129, 131, V1, X1, X23). |
| `Lex.BareDeathCounts` | Killing to save others: the figures of the dead need not fit the population. Where the permission saves no net lives, by what it yields, by the deaths of those who stay away from the places where it may be invoked, or because its success cannot be verified, every chooser weakly prefers the ban, whatever the figures; and the exact edge of these results (Articles 22, 27, I47, K27, R25). |
| `Lex.BareDisclosure` | A bar on a private disclosure, tested against every feasible law that allows it (Article 45). |
| `Lex.BareDoubt` | Two laws compared while the true account of the facts is unknown: what recurs in every generation decides, and the threshold of proof between two losers (Constitution, "Legal force"; Article 9(4)). |
| `Lex.BareDoubtBans` | Bans, small chances and averaged risk in the order of decision while a fact is missing: when a ban is kept, and when a further law puts it out (Constitution, "Legal force"; Article 140(4)). |
| `Lex.BareDoubtRange` | Ranges of chances, one shown mistake of the law in force, and harms that come back: when one last day covers a whole range (Constitution, "Legal force"; Article 140(3)). |
| `Lex.BareDuties` | Records, benches, checks and dated rights: exact conditions with nothing assumed beyond the comparison, and no assumption on how the votes of judges hang together (Articles 41, 144, 145, I65). |
| `Lex.BareEarth` | Later generations and the environment: one account of the law compared, with no premise on one Earth or equal weights (Articles 7, 126, M15). |
| `Lex.BareEarthAveraged` | The environment kept for later generations, where outsiders may gain and the risk from nature is averaged (Articles 28, 61, 126, 127, I2, I8, M14, M15, X3). |
| `Lex.BareEnds` | A stake between two ends, and accounts kept being by being: a risk against a measure that lessens it at a price (Article M27). |
| `Lex.BareEqualCost` | Two laws that cost the same on average: the one that keeps everybody between the two levels of the other is superior, also where the totals are equal (Articles M30, M33, M34, M35). |
| `Lex.BareErringCheck` | A check that spares wards a harm, can itself err, and is paid for by others: the exact condition under which it is superior (Articles 130(6), K4(4), M117(1), V164(1)). |
| `Lex.BareEvenBench` | An odd bench against an even one whose tie keeps things as they are: neither is superior to the other where a party entitled to have things kept would, wrongly decided against, stand below everybody else who has less under the even bench, and some chooser prefers the odd one (Article K11(1)). |
| `Lex.BareEveryLaw` | From two laws to every law: a kind of law that no contract keeps, from facts asked law by law (Articles 1, 24(1), 28, V61(3), V110(2), R51(7)). |
| `Lex.BareEvidence` | Who holds the evidence bears the doubt: exactly when a ban until the holder shows that there is no harm beats measuring at public cost, and what silence shows (Constitution, "Legal force"; Article 140(4)). |
| `Lex.BareExactLines` | Where a rule holds and where it ends: a band of values, two numbers for the test of suffering, and conditions that cannot be left out (Articles 35, 36, 39, 63, 143, 144, I17, I19, I33, I72, M95, M129, M145, X7). |
| `Lex.BareExchange` | One comparison behind the premises on who pays and who gains: a payment from some to others with a price (general; used by BareTorts, BareCivilCases and others). |
| `Lex.BareExitPair` | Leaving a union: mutual consent is not better for every chooser, from what the two have together (Articles V157(1), V157(2)). |
| `Lex.BareExplained` | Why a loss occurs in a promise, an obligation, a mistaken payment or an agency: one fact of the case each (Articles V27, V28). |
| `Lex.BareExposure` | A harm that strikes some, each at its own chance: concentration, caps, checks and liability with no premise of equal exposure (Articles 26, 45, 60, 69, 72, 73, 74, 96, 97, 100, 128, 134, I5, I21, I56, K9, K13, K28, M8, M10, M11, M24, M30, M31, M32, M33, M34, M35, M37, M76 and 8 others). |
| `Lex.BareFacts` | The facts of a dealing between two: what the one gained, what the other lost, and how they stand once it is undone (Articles V35, V56, V90). |
| `Lex.BareFactsKept` | Harm, joy in harm, a liberty others dislike, an idle burden and an appeal: the facts of the case kept in the condition (Articles K6, K8, K61, K64). |
| `Lex.BareFamilies` | Rejecting a law and leaving a law rest on different things: which attitudes to risk each verdict needs, for the one, that no chooser prefers a pure added risk and that one attitude tells the laws apart; for the other, one attitude that prefers the law left, or none that tells the two apart (Article 1). |
| `Lex.BareFinanceCases` | Banks: a capital requirement that has a price, a deposit contract that helps, a money authority that has a fee and can be bad (Articles I66, M22, M23). |
| `Lex.BareFindingPays` | When a finding pays for itself where some beings lose by the law it calls for: from which number of periods, and where never (Constitution, "Legal force"). |
| `Lex.BareFineRaised` | A higher fine, counted in all: it brings what the crimes cost that are no longer committed, and nothing else (Article R4(6)). |
| `Lex.BareFloorCover` | Insurance and liability: a floor below which the insured rule leaves nobody, in the place of one sure level (Articles I25(2), I25(3), K56(2), K56(5), M20(1), M20(2), V47(1), V47(2), V48(1), V50, V55, V57(1), V57(2), V59(1), V64(1), V64(2), V84(1), V84(2), V87(1), V87(2), V103(2), V151(2), V153(1), V173(1)). |
| `Lex.BareFreedPass` | The freedom test as a comparison of what freeing costs all with what it brings (Articles 63, M73, M75, M76, M77, M79, M80, R43). |
| `Lex.BareFresh` | A hazard that recurs, from what the articles say of it (in every generation a fresh chance that a misuse slips through, chances that add up without end, a future that would continue): the least cap, bans, guarded access and verification win whatever they cost, where whoever is struck stands below what they leave; and of two regimes that differ only in who is struck, the one that strikes less often (Articles 72(4), 128(1), I22, M31(1), M34(4), M89(1), M89(3)). |
| `Lex.BareGain` | Rejections without a named account of the group: one inequality between the two totals (Articles 11, 129, I17, I42, I74, M65, M115, M126, M127, M140, V94, V118, V196, V197, X28). |
| `Lex.BareGainAndLoss` | What some gain and others lose by one law: when the contract leaves the law, its absence, or both (Articles 41(3), 59(2), 60(7), 116(1), 118(3), 121(1), I73(1), K57(5), K59(4), K81(3), K84(1), V23(4), V112(5), V161(4)). |
| `Lex.BareGoods` | Property, works, markets and networks: what the case has to show, with no economy described (Articles 52, 121, I7, K81, V65). |
| `Lex.BareGroups` | Two groups with two levels each: the exact rule for a change that makes blows to one group rarer and to the other more frequent (Articles 1, 5, 26, 40, 87, I81, K2, K17, K25, K29, K36, K39, K40, K48, K49, K53, M139, R2, R3, R38, R54). |
| `Lex.BareHarm` | Harm in bad hands, sure levels and regulation, for any two laws: where nobody gains from the harm, the other law is superior exactly if somebody is worse off under the harmful one in some state; a sure level against a risk; and what a justified regulation shows about the free law (Articles I2, M3, M24, M27, M30, M34, M65, M76, M118). |
| `Lex.BareHazard` | Catastrophe and the long run: one measured number, the chance of being struck averaged over all who would live, in the place of six named conditions (Articles I13, I26, M30, M35). |
| `Lex.BareHolding` | Property in a human against the laws that can replace it: a right to leave that owes money, public money, the same service in turns, one holder that alone gains (Article 14(1)). |
| `Lex.BareHoldingKept` | The contract alone does not exclude property in a human: a contract that keeps a law which makes a human property, with hiring and direct pay on the menu (Article 14(1), V45, V114). |
| `Lex.BareInterim` | The law until the finding: exactly when every chooser accepts a protection against a feared harm for that time, and when the choosers split (Constitution, "Legal force"; Articles 9(4), 140(3), 140(4)). |
| `Lex.BareKinds` | One pays that another be spared: by chances, for any number of payers, kind of case by kind of case (Articles 27, 46, 107, 108, 109, I17, I53, I54, M67, R31, R36). |
| `Lex.BareLastDay` | A last day for every open question: exactly when a rule that measures the missing fact and then changes the law beats the rule that leaves the law in force for good (Constitution, "Legal force"). |
| `Lex.BareLastStep` | The choice the contract leaves between two laws: where neither beats the other on the evidence of the ballots, either can be adopted by some procedure that the contract does not reject, whatever is at stake for whom; and which shares of the standing leave the choice open (Article 63(3)). |
| `Lex.BareLasting` | Dangers that come again, lasting burdens and lasting losses in a future without end, without a rule on horizons where none is needed (Articles 60(5), 72, 126, 128, 134, I2, I13, I26, M14, M31, M34, M88, M89, X3). |
| `Lex.BareLateAnswer` | An answer that came too late, counted: how often a task left elsewhere went unanswered (Articles I6, I7, I28, I80, I81, K81). |
| `Lex.BareLayers` | How many layers of review and how large a bench, from facts that a court's records show (Articles 41, I65, K11, K13, K15). |
| `Lex.BareLeakBounds` | A catastrophe that may strike: two estimates in the place of one exact threshold, for the ban and for the law it bans (Articles 128, I22, M31(4), M34). |
| `Lex.BareLeaks` | How the averaged chance of a catastrophe is found, without one chance for a whole generation (Articles 72, 128, M31, M34, M88, M89). |
| `Lex.BareLeftOver` | Five conditions named in a few theorems and what is really needed of each: moving welfare, races, copies counted as persons, terms of protection, awards (Articles 47, 55). |
| `Lex.BareLevels` | Which level decides, from reasons: whom a task affects, what it costs and what it spares (Articles 62, 111, 115, 118, 120, 121, 123, I1, I2, I4, I6, I7, I9, I28, I81, K81, K85, M21, R54, V22, X3). |
| `Lex.BareLevy` | A levy on what the rule brings, out of which those who lose are paid: the facts a legislature can find (Articles 9, 11, 38, 101, 113, 114, 119, 120, 123, 132, I3, I12, I49, I66, I67, I68, I70, I79, I82, K35, M4, M6, M12, M13, M21, M33, M45, M49, M52, M65 and 112 others). |
| `Lex.BareLevyTotals` | A duty whose bearer is paid, counted by the rise in the total and what raising the payment costs (Articles 16(5), 18(4)). |
| `Lex.BareLibertyTest` | A bar of a liberty fails the freedom test unless it protects others from more than it takes (Articles 5, 17, 20, R43). |
| `Lex.BareLifeBack` | Fourteen earlier theorems on life, body, liberty and guardianship, each with its named premise, derived as cases of the theorems that do not need it; the bans with dread counted on both sides; and equal rights where a law gives each right to every being capable of it or to none (Articles 7, 16, 19, 22, 23, 24, 26, 32, 37, 44, 49, 58, 63, 64, 81, 83, 85, 91, 96, 99, 102, 125, 132, I16, I17, I47, I49, I51, I54, I78 and 38 others). |
| `Lex.BareLifeBans` | The bans on torture, killing and taking from a body from two numbers, with no premise on what an act can achieve (Articles 24, 25, 27, K53). |
| `Lex.BareLifeCases` | What several named premises come to: some say exactly that under one of two laws nobody is worse off and somebody is better off, some ask for more than the verdict needs, and some hold of any two laws and so say nothing about the world (Articles 1, 28, D3, D6, D13, M53, R51, V61, V110). |
| `Lex.BareLifeFacts` | Life, body, liberty and guardianship: the verdicts from who is spared, who pays and from what level, facts a court or a legislature can find (Articles 4, 7, 8, 16, 17, 22, 23, 24, 25, 27, 28, 30, 32, 39, 42, 52, 64, 67, 102, 106, 121, 122, 130, I6, I16, I17, I37, I47, I49, I51 and 35 others). |
| `Lex.BareLifeGives` | Each premise of the earlier modules on life, body, liberty and guardianship implies the facts that take its place (Article I49). |
| `Lex.BareLosses` | A harmful act and its ban: the exact condition, at every level what the act costs below it against what it saves below it (Articles 27, 46, 67, 107, 108, 109, I17, I53, I54, M67, R31, R36). |
| `Lex.BareMarketValue` | Markets in which everybody buys what it likes best and nobody could live as well on less: another law that hands out goods worth no more in all, at the market's prices, than what beings spend there, and does no good beyond them, leaves somebody worse off if it leaves anybody better off; and an exchange added to a law (Articles I3, V27). |
| `Lex.BareMenus` | Which laws the order of decision keeps on a menu of laws, with any number of groups and levels (Chapters 3 and 5, where a menu of laws is weighed). |
| `Lex.BareMinimumFirst` | A payment to all beside a guaranteed minimum: counted against the minimum or paid on top of it (Article X50(2)). |
| `Lex.BareMinority` | Bad actors as a minority: what each use needs, and what the contract gives by itself (Articles 32, 40, 51, 64, 67, I52, I65, K6, K16, K44, K48, K76, K80, M113, R19, R28). |
| `Lex.BareNeedFacts` | The finding on suffering from facts of the case: who gets less, who goes hungry, who is hurt or held, each being judged by its own need (Article 63, and the articles that weigh two laws by the suffering test). |
| `Lex.BareNeedsMet` | Where every being has what its needs ask under two laws, and what it suffers from anything but want is the same under both, the two make every being suffer alike, so that the test of suffering does not part them (Articles M3(5), M33(3)). |
| `Lex.BareNobodyWorse` | What a loss is called does not matter, only who loses and who gains: disapproval, complexity, burdens, appeals (Articles 5, 17, 18, 20). |
| `Lex.BareOldCases` | Hearings, disclosure, releases, settlements and proportionality, decided case by case without their named descriptions (Articles K20, K58, K60, R4). |
| `Lex.BareOneMoreIncome` | One more income is offered to those who can earn it, and those who take it pay in all no less tax than before: a better schedule, with nothing asked about what money is worth (Articles 129, 131, V1, X1, X5, X6). |
| `Lex.BareOneNumber` | One number in which two laws differ for everybody, and a gain that can be handed out: debt, money, trade and treaties (Articles I3, I70). |
| `Lex.BareOnlyDisapproval` | Disapproval is not harm: what is counted, with no premise on what others lose by a liberty (Articles 1(4), 5, 17, 20). |
| `Lex.BareOrderBridge` | The order of decision keeps the same laws under both readings of risk where the rights test treats all laws compared alike and a being's own risk of nature is absent or the same under each of them (Articles R2, R28, V171, X2, X3, X5, X9, X11, X13, X14, X15, X18, X20, X21, X22, X23, X24, X28, X32, X33, X43, X44, X45, X46, X47, X50, X51, X53). |
| `Lex.BareOrderDoubt` | The order of decision while a fact is missing, each test read across all admitted accounts of the facts together: when a protection against suffering is kept, and when alone (Constitution, "Legal force"; Article 63). |
| `Lex.BareOthersPay` | A protection that others pay for (an appeal, a check, a stay): which of the two laws, with it and without it, the contract leaves (Articles 5(12), 41(1), 99, 119, K11(3), K14(1), K16). |
| `Lex.BareOthersShare` | The quota with everybody not counted as a gainer on the other side (Articles 51, 63(3)). |
| `Lex.BareOwnChoice` | Rules that leave a being its own choice (the vote, saving, the sale of a claim, learning the law): what must be true for nobody to be worse off (Articles 52(2), M58(1), R35(2), V135(3)). |
| `Lex.BarePassage` | The law in force continues: where that is derived, where it is refuted, and where the contract leaves it open (Constitution, "Legal force"). |
| `Lex.BarePaternal` | The freedom test for a curtailment that protects others less than it takes, without the premise that it protects no one (general; used by BareLifeFacts). |
| `Lex.BarePlaces` | Which level reaches a being and who can answer in time, by one level and one task (Articles 52(3), 121(1), 124(1), I6, I7, I28, I80, I81, K81, R54, X43). |
| `Lex.BarePopulation` | Beings never created and later generations: what is asked of the world and what of the case (Articles 60, 126, 134). |
| `Lex.BarePower` | A power used on one being for the gain of another, with the gain counted: censors, exposure of data, silence, secrets taken (Articles K32, V14, X35). |
| `Lex.BarePregnancy` | A pregnancy that endangers the pregnant being: exactly when a ban on ending it passes the freedom test and when every chooser prefers it, and what does not follow from the contract (Articles 13, 19, R34(1), R35(1)). |
| `Lex.BarePriced` | The price of limited liability, investor by investor (Article V189). |
| `Lex.BarePrinciples` | The principles of the Codex together, with the environment read from one account (Article 61). |
| `Lex.BareProof` | Rules of evidence: any measure, any number of beings, any levels (Articles 33, K48, K49, K50, K51, R3, R7). |
| `Lex.BareProperty` | What the contract alone gives against property in a human, and where it stops (Articles 13(5), 14(1), 15, 64, V44, V45(2), V114, V149). |
| `Lex.BareQuota` | The quota that settles a choice between two laws, from who is counted (Articles 51, 63(3)). |
| `Lex.BareReachStates` | A bad holder's harm that grows with its reach, when what a being otherwise has differs from state to state (Articles 111, 115, I2, I4, I6, K81, K85, X3). |
| `Lex.BareReadings` | Which risk is a being's own: what axiom AP_G settles, and where it settles nothing (Article X39). |
| `Lex.BareReform` | A change that some gain by and others pay for (a court, a hearing, a duty of reasons, a sanction dropped): the exact tests, and a whole menu of changes (Articles 3, 7, 33, 41, 50, 65, 85, 86, 88, 90, 115, K7, K9, K11, K48, K72, K75, K79, K82, M51, M101, M128, M130, M136, M137, M139, R4, R7, V22). |
| `Lex.BareRelieved` | The rule of the higher minimum with each being's own needs: two facts in the place of one curve of suffering (introductions of the volumes, on the higher minimum). |
| `Lex.BareRemedy` | A remedy that costs something, whose office can be bad and for which somebody else may pay: guarantees, central banks, escape clauses, distant levels (Articles 39, 114, 132, 136, I10, I36, I37, I63, I65, I82, M28, X27, X31). |
| `Lex.BareRenewal` | Renewal by another office, chances before evidence and loopholes, each actor with its own chance (Articles 3, 102, 110, K48, K75, M134). |
| `Lex.BareRenewalBounds` | A second office's consent to an emergency: bounds in the place of exact levels (Articles 102(4), 110(1), K75, M134(1), M134(2)). |
| `Lex.BareRepairs` | Limited liability at a price no higher than the expected shortfall, superior where in some state the shortfall is above the price; and a discharge for which creditors are repaid (Article V189). |
| `Lex.BareRepay` | A change joined with a payment to those who lose by it: what has to be found so that the law without the change is not justified, above all that less is lost in paying than the change brings on average (Articles 11, M126, M127, M128, V147, V196, V197, V198). |
| `Lex.BareRepayCases` | Rejections of rules from the facts of a payment, for the articles with a count of their own (Articles I38, M44, M50, M61, M94, V28, V29, V38, V148). |
| `Lex.BareRepayGain` | Rejections of rules from the facts of a payment, for the articles that count a gain in a named account (Articles 9, 11, I68, K35, M65, M68, M72, M73, M74, M75, M76, M77, M78, M79, M94, M107, M109, M110, M111, M121, M122, M126, M127, M128, M145, V3, V6, V28, V30, V31 and 19 others). |
| `Lex.BareReport` | What a report is worth, cell by cell, and the last day where the report does not tell everything (Constitution, "Legal force"; Article 138(3)). |
| `Lex.BareRescue` | Rescue, retreat, resistance, refuge, triage and refusal of rescue: what each needs, in numbers of the case (Articles I17, R25, V120). |
| `Lex.BareRetreatLevels` | The duty to retreat, exactly, where attackers and defenders start at different levels (Articles I17(5), R25(4)). |
| `Lex.BareReviewLayer` | Two procedures for the same cases: the fall in wrong decisions times the stake against the added cost, for layers of review and benches (Articles K14(1), K16(1), K18(3), K77(2)). |
| `Lex.BareRiskCases` | Audits, limits on exposures, deposit guarantees, a paid force and alliances: the exact lines and conditions kept being by being (Articles 101, 132, I66, M22, M26, M106). |
| `Lex.BareRungs` | Statements proved before for one described case, now for any laws: what the former stepwise order of decision keeps on any menu, the standard of proof with averaged risk, proportionality, who is deterred, and sanctions that rise with the harm (Articles R3, R4, R37, V3). |
| `Lex.BareSanctions` | How much punishment is too much: the exact point, for any number of punished and of victims, and the number of courts of review (Article R3). |
| `Lex.BareSated` | Which divisions are the outcome of a market after a redistribution, where some have all they want (Articles 129, I3). |
| `Lex.BareShapes` | A rule against an exception open to abuse, and a burden on those who have less: where whoever loses by the exception or the burden ends no higher than anybody who gains by it began, and began no higher than those end, the totals decide, whatever the amounts (Articles 22, 24, 27, 73, I47, K27, R25, R28). |
| `Lex.BareShare` | How large a share of the standing a law needs behind it when the stakes differ, and which stakes need be tested (Articles 51, 52, 53, 54, 55, 56, 63(3)). |
| `Lex.BareShares` | What two or more share: a parcel taken, a stock used up, a home kept out of reach, a crowded resource (Articles 37, 43, 119, I23, I65, I82, M16, V5, V6, V11, X4). |
| `Lex.BareShownMistake` | Limits of one shown mistake of the law in force, whose record does not tell whether an open question is of the same kind, and the threshold of proof where other beings pay for the protection (Articles 5, 9(4), 140(3)). |
| `Lex.BareSmallCost` | A small cost against a rare grave harm: a condition under which every chooser prefers the measure, and its limits (Articles 17(5), 124(3), K70(1), V164(1), R2(2), I61(2)). |
| `Lex.BareSmallerLevel` | When a task goes to the smaller level: from the facts of Constitution, Article 111 to the verdict (Articles 111, 115, I2, I4, I6, K81, K85, X3). |
| `Lex.BareSpeech` | Speech and privacy without two named premises: that speech harms directly only those of some class holds of any two laws; and for the rest it is enough that the speaker or subject never does better under the curtailment and in some state does worse (Articles 45, M138, V105, V106). |
| `Lex.BareSpillovers` | Capped credit, product liability, standards for imports only and auctioned permits, where some gain and others bear something: when every chooser takes the same side (Articles I64(1), M147(1), V56(4), V169(1)). |
| `Lex.BareStakes` | Majority by standing where stakes are equal in expectation, which is enough (Articles 51, 63(3)). |
| `Lex.BareStepOne` | The suffering test of the order of decision and the freedom test on two laws, from suffering alone and from every feasible law that frees one being (Articles 1, 6, 9, 16, 21, 35, 38, 39, 40, 41, 44, 46, 49, 58, 63, 95, 123, 133, I2, I12, I13, I23, I25, I66, I68, I71, I84, K1, K3, K44 and 169 others). |
| `Lex.BareStepOneModels` | Contracts with numbers in which every hypothesis of BareStepOne holds (examples for BareStepOne). |
| `Lex.BareStepOneMore` | The suffering test and the freedom test where several beings are bound, where one freer law decides, and at every level of the floor (Articles 4, 6, 7, 17, 23, 24, 45, 49, 58, 64, 129, I20, I40, I49, I71, M7, M13, M33, M40, M46, M49, M50, M52, M60, M62, M63, M64, M65, M66, M68 and 117 others). |
| `Lex.BareStops` | A rule that stops a harm: five facts of the case, and the verdict from them (Articles 14, 23, 28, I17, R1, R30, R38, R40, R41, R46, R52). |
| `Lex.BareStopsAll` | A rule that stops a harm, with those it spares and those who pay in any number and in all generations (Articles 5, 26, 41, 47, 50, 52, 58, 62, 63, 65, 67, 68, 72, 79, 82, 89, 100, 102, 103, 104, 106, 109, 110, 111, 115, 117, 120, 121, 123, 126 and 55 others). |
| `Lex.BareStopsAveraged` | A rule that stops a harm, with risk averaged as Constitution, Article 1(2) averages it (Articles 1(2), 14, 23, 28, R30, R40). |
| `Lex.BareStopsCases` | The level that decides, elections, removal, capture, votes for sale, relief and two ways to one end: the facts of each and its verdict (Articles 74, 80, 91, 99, 101, 130, 131, 132, I1, I2, I40, K7, K36, M2, M3, M65, M118, V22). |
| `Lex.BareStopsExamples` | Models with numbers in which the facts of BareStops hold (examples for BareStops). |
| `Lex.BareStopsMore` | A sure level with risk averaged, a vote that disciplines nobody, and a prohibition in the order of decision (Articles 91, M34, M118, V22). |
| `Lex.BareStopsQuota` | Quotas and votes for sale: which voting rule on a measure is justified, from what it brings and costs (Articles 60, 75, 134, I10, I37). |
| `Lex.BareStopsTrial` | The chance before any evidence, from a count of those in question, and hands that are bad together at a measured chance (Articles K40, R2, R3). |
| `Lex.BareStrikes` | A catastrophe that strikes beings by harming them or by preventing their birth, and bans that name a date (Article M30). |
| `Lex.BareSureShare` | A paid force against a draft and a common defense against attacks, where levels change with the state (Articles 15, 106, I5, I18, I19). |
| `Lex.BareTaking` | Taking a thing for a project that is worth no more than its payment costs: the bar on it is superior, and when the taking is (Articles 119(2), I82(5)). |
| `Lex.BareTax` | The results on income taxes and a fair schedule without the premise that every schedule can be enacted (Articles X7, X14). |
| `Lex.BareTaxAsPrinted` | The tax that Volume 3, Article K3(1) prints is a case of the exact test for one class, and a party whose chance of a wrong decision rises has to count among those who pay (Articles K1(1), K3(1)). |
| `Lex.BareTaxByClass` | Who may pay for a court: a reform and its tax compared class by class (Articles 5, 40, 41, 44, 49, 50, 64, 65, 66, 75, 85, 86, 87, 88, 89, 90, 91, 100, 101, 102, 110, 115, 117, 133, 137, 138, 139, 140, 141, 142 and 44 others). |
| `Lex.BareTaxOfCourts` | The tax that pays for a court: a levy within each class that a legislature can enact, and the premise of the earlier modules as one case (Articles K1, K3). |
| `Lex.BareTerms` | Terms of protection of works, stocks that are run down, and takings of property: two laws compared, with one payment or none (Articles M16, V5, V11, V67, V68, V69, V71, V72, V73, V74, V75). |
| `Lex.BareThirdSide` | Two laws compared where a third side gains or loses too: a payment to all or on claim, a loan whose default falls on others, a finding that harms both sides, a choice by lot with a payer (Articles K8, K12, V164, V169, X48). |
| `Lex.BareTies` | For which exact ties the contract gives the even draw, and how far a fixed rule may depart from it (Articles 51(3), 54, 63(3)). |
| `Lex.BareTorts` | Liability for harm without reciprocal risk: which rule every chooser prefers, by what the accidents and the care cost each (Chapter 3, on harm and its compensation). |
| `Lex.BareTraitKept` | A measure aimed at a group in the order of decision, where choosers can disagree about it (general; on measures aimed at a group). |
| `Lex.BareTraitSide` | A measure aimed at a group: what has to be counted for the verdict against it (general; on measures aimed at a group). |
| `Lex.BareTraitTotals` | A measure aimed at a group and the freedom test, by two totals (general; on measures aimed at a group). |
| `Lex.BareTransfers` | Rejections "given transfers" from one condition on the case: one law that can be enacted, with a payment that leaves nobody with worse prospects, in the place of a premise about all laws and all payments (general; used by the modules BareTransfers…). |
| `Lex.BareTransfersCivil` | Rejections that rested on transfers, restated on one law: civil law (Chapter 3). |
| `Lex.BareTransfersConst` | Rejections that rested on transfers, restated on one law: the constitution and the courts (Chapters 1 and 2). |
| `Lex.BareTransfersForms` | Rejections that rested on transfers, restated on one law: waste, cost borne, surplus, sorting, a sure payment (general; used by BareGain). |
| `Lex.BareTransfersIP` | The term of protection of a work or an invention, from one comparison with the best term (Articles V65, V67, V68, V69). |
| `Lex.BareTransfersIntl` | Rejections that rested on transfers, restated on one law: international law (Chapter 7). |
| `Lex.BareTransfersMarket` | Rejections that rested on transfers, restated on one law: markets (Chapter 5). |
| `Lex.BareTransfersMore` | Rejections that rested on transfers, restated on one law: mergers, moderation of speech, a bequest tax, a price cap's reset (Chapters 5 and 6). |
| `Lex.BareTransfersTax` | Rejections that rested on transfers, restated on one law: taxes (Chapter 6). |
| `Lex.BareTransfersTool` | A program that restates a theorem "given transfers" with the one law its proof uses, checked by the kernel (used by the modules BareTransfers…). |
| `Lex.BareTreatyCases` | Debts left to later beings, treaties got by force or fraud, contamination, compensation for an operation against the wrong target, and war or settlement: the facts and the exact lines (Articles I2, I13, I33, M73). |
| `Lex.BareTreatyMore` | An enforced treaty from its facts in one step, and losers repaid in any form (Articles I2, I40, M12, M21, V82, V183, X3, X11, X47). |
| `Lex.BareTurning` | The exact turning points for animals, groups with a trait, exceptions without abuse and beings of unlike standing (Articles 7, 28, M53, R51, V61, V110). |
| `Lex.BareTwoBounds` | Struck or not struck: the verdicts of BareExposure from bounds in the place of exact levels (general; used by BareBothStand). |
| `Lex.BareTwoLaws` | Any two laws, with no premise on how they differ: a law the contract keeps gives some being more, or the same to all; and what a curtailment that passes the freedom test does for others (general; used by BareGoods, BareSpeech and others). |
| `Lex.BareTwoSides` | Two rules and no payment: among beings of equal standing, with nobody outside worse off, the rule with the larger expected total is never beaten by the other; and two cases in which the total alone makes it superior, where the change moves all of the group alike and where the rule leaves the group at one level (Articles V28, V37, V172). |
| `Lex.BareUnionFacts` | One currency or several, from what exchange and shocks cost each user (Article I66). |
| `Lex.BareVerdicts` | Convictions, measures and other harms that a law inflicts to prevent others: what a justified law must satisfy, with no structure of a trial assumed (Articles 1, 40, K25, K40, K43, K45, K48, R3, R32). |
| `Lex.BareVote` | Two laws of equal stakes: the greater standing decides, with no premise on ballots (Articles 9, 10, 19, 26, 37, 40, 44, 46, 49, 51, 58, 67, 68, 81, 83, 85, 91, 96, 99, 102, 110, 120, 125, 132, 133, I1, I46, X2, X5, X6 and 2 others). |
| `Lex.BareWarFacts` | War: the totals and levels from which its rejection follows (Articles I5, I17, I18). |
| `Lex.BareWarShared` | War: a settlement that can be had and is worse for nobody (Articles I5(1), I17(3)). |
| `Lex.BareWhoPays` | A measure that spares some a loss and costs others something: protected beings and payers in one comparison (Articles 132(2), I66(3), M22(2), M22(3), M23(1), M23(2), M106). |
| `Lex.BareWhoPaysBanks` | Banks: the public pays for a guarantee, the owners for a capital requirement, the members for a lender of last resort (Articles 132, I66, M22, M23, M106). |
| `Lex.BareWholeClass` | A whole class of grave acts: the ban against every law that permits a part of it, from facts asked act by act (Articles 3, 23). |
| `Lex.BareWorks` | A longer term of protection for a work that would be made anyway, a charge that equals the harm, and injuries among beings alike (Articles 114, 132, I3, X3). |
| `Lex.Basic` | The sorts and the choosers. |
| `Lex.BasicIncome` | Does the code need a basic income? |
| `Lex.BeatenFloor` | The floor where every rejected law is beaten by one that is kept: a floor that some feasible law meets is then met by a justified law, also with infinitely many laws; without that condition the contract may keep no law at all (Articles 115, 127(3)). |
| `Lex.BeforeReliance` | Before reliance: a later choice between schedules for a revocable concession, the information that reaches it, and adaptive search. |
| `Lex.BenchSeats` | Judges seated one after another until no further vote can change the decision: what each further pair costs and buys, and the exact range of justified benches, for independent judges and for a common shock (Article K11(2), (5)). |
| `Lex.BenchmarkGaps` | Questions that a comparison with national law found the derivations had never asked. |
| `Lex.BenchmarkGapsII` | Four questions found by comparing the code with the law-and-economics literature. |
| `Lex.BequestFinite` | The bequest economy of Article X8(2)–(3) with finitely many families, each giver counting its heir's share of its own tax. |
| `Lex.BequestJoint` | One altruistic bequest economy for the whole range of Article X8(2)–(3). |
| `Lex.BestAmounts` | Best amounts: a benefit strictly between two ends, one charge under several models, a refund of what is collected, and the best set of a fixed size (Articles M12(3), M55(3), X33(2)(a), I15(5)). |
| `Lex.BestPeriod` | The best period where only a range is known, the best terms of a judge, a cost of each change, the least share of petitioners, and safeguards worth their cost only together (Articles 102(2), 141(3), K5(2), K79(2)). |
| `Lex.BodilyIntegrity` | BI, the limit against taking organs or stem cells for transplant without consent; for humans it is part of axiom BL. |
| `Lex.BothFree` | The order of decision where both laws pass the freedom test, by the suffering test and the floor; and the clause on refuge where only the response of all claims together is known (Articles M98(2), M139(1), I49(2), I84). |
| `Lex.BottleneckGuard` | The guard at a chokepoint, and the bottleneck models under the hybrid order. |
| `Lex.Bottlenecks` | Control of dangerous capabilities at bottlenecks. |
| `Lex.BoundedRedistributable` | Condition R (the redistribution of starting endowments for one law) bounded by what the eligible laws can give. |
| `Lex.BoundedRedistributableAudit` | The Lean axioms on which the theorems about the bounded condition R, about its model and one theorem that uses it rest; a check that proves nothing new. |
| `Lex.BoundedRedistributableModel` | The bounded condition R beside every premise of the core, for a group of two, where the core's condition R fails. |
| `Lex.BoundedTransfers` | The transfers premise bounded by what the eligible laws can give (`Contract.BoundedTransfers`). |
| `Lex.BoundedTransfersAudit` | The axioms of the bounded transfers premise, its model and every bounded twin. |
| `Lex.BoundedTransfersModel` | Transfers within reach are consistent with every premise of the core. |
| `Lex.BranchCopies` | Selective copying: the scope of the copy results. |
| `Lex.Bridges` | General bridges from a chooser's optimum, a family of laws and the former stepwise order of decision to the veil's verdict, and fixed welfare shifts from unequal starting levels. |
| `Lex.BurdenDraw` | The burden of proof allocated by a fair lot per case: the exact set of justified lots (Article K48). |
| `Lex.BurdenShares` | A burden divided between one being and those who stand above it: which divisions fail the suffering test, and that the division which puts least on the one being never does (Article 44(7)). |
| `Lex.BurdenStart` | The burden of proof placed on the cheaper prover when that party starts below the other: the exact band in which some chooser prefers it (Article K48(1)). |
| `Lex.BurdensAndBars` | How long a bar on office may last, and burdens that several bear (Article K5(5) and others). |
| `Lex.BurdensFunds` | The burden of proof with unequal costs of proof, and the fine with a full-compensation fund, for every chooser. |
| `Lex.CDNBan` | The routes by which the veil alone could close the open region of compelled living donation; axiom BL bars such compulsion in every case. |
| `Lex.CDNOpen` | Compelled living donation against the best alternative supply regime. |
| `Lex.CDNSC` | The seller's loss s against the compelled donor's loss c, organ by organ. |
| `Lex.CGDerive` | The rule on the copies of one mind, a part of axiom SBC (CG): it changes nothing on a pair of laws that differ for finitely many beings, and at every horizon it says that a lineage weighs exactly its standing. |
| `Lex.CapAtEqualMean` | The cap on power: of two shares of equal expected value the one with the smaller gain of scale is superior, and the contract's cap is the least share the utilitarian finds optimal, where a larger share has no smaller gain or no smaller harm; aggregates held evenly by copies (Articles 72(3), V102(2), M9(2)). |
| `Lex.Capacity` | Recurring capacity: the nested fixed point of service. |
| `Lex.CaptivesAndCapture` | Capture or killing, switching off a captive, killing life from elsewhere, one life against several: when the totals decide; it permits no act (International I13(3), I53(2), I54(3); Civil V188(2)). |
| `Lex.CaptureChance` | A sure suffering against a greater one with some chance: when regulation that can be captured has the superior lottery of suffering, when the market has, and when both pass (Article 132(4)). |
| `Lex.CareAndSupport` | Pairs of laws between a few beings at different levels: support owed by a copy, a parent or a guardian, custody alone or shared, and protection of a being that cannot judge its own risks (Articles 16(5), V161(1), V163(1), V164(1), V166(2), (4)). |
| `Lex.CareErrors` | Contributory negligence against apportionment by fault when care can fail. |
| `Lex.CareErrorsShips` | The split of a collision loss between two ships at fault, with care errors. |
| `Lex.CareInsured` | Contributory negligence and collision as regimes with an insured class (Articles V57, V191). |
| `Lex.CareResponse` | The measured care response, read into the tort–no-fault breakpoint. |
| `Lex.CascadeEqualityModel` | The former stepwise order of decision run on remedial measures without transfers. |
| `Lex.CascadeFourModels` | The cascade run on four split models. |
| `Lex.CascadeMerger` | The cascade run in the merger model without transfers. |
| `Lex.CascadeOrder` | What an order among the tests would decide (Article 63): applied one after another, two neighboring tests can change places without changing a verdict except where they conflict, and where suffering and freedom conflict no order of the two is preferred by every chooser. |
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
| `Lex.ChancesThatDiffer` | Thresholds with the chances kept apart: consent before or after the use of force, trial and measures before it, removal and detention against the best lesser measure, and courts that can both fail (Articles 26(2), 40, 67, 77, 104, K25(1), K30(2), K39(2), R3(4), R4(8), R10(2), R26, I84(2), I85(1)). |
| `Lex.Characterization` | A characterization of the former stepwise order of decision. |
| `Lex.CharacterizationCore` | The characterization applied to the core's former stepwise order of decision. |
| `Lex.ChargeAndQuota` | A charge or a quota on a harmful use, for curves of any shape: which does less expected harm where marginal cost is steeper or flatter than marginal benefit, the cut staying in its range (Article M13(2)). |
| `Lex.ChargeBelowHarm` | A charge below the harm, raised to it: the gains and losses, and the cost of public funds at which the change stops passing (Article M12(3)). |
| `Lex.CheckChances` | A check whose cost falls on those it protects, with independent chances of failure: the choosers split. |
| `Lex.CheckFunding` | Who pays for a check is part of the law. |
| `Lex.CheckFundingAPG` | Who pays for a check, under AP_G. |
| `Lex.CheckJoint` | A check whose cost falls on those it protects, at any joint chance that the two failures coincide. |
| `Lex.Checks` | Checks and balances: every office stoppable by another and every coercive act needing two, derived from the veil where each check is worth its cost and whoever it spares stays no better off than whoever pays. |
| `Lex.ChecksOrder` | Checks by bodies, the order of checks and caps, assignment by lot against an assigning official, the former steps on checks and on suffering for benches and layers of review, and the level of review above a polity. |
| `Lex.ChecksPerModel` | The deletion of the checks step, model by model. |
| `Lex.ChecksTogether` | Several checks on an office: the law without checks is not beaten where, in its worst case, all the checks that protect a being fail at once; the exact condition for one being; and what the order of decision keeps on any menu (Articles 67(2), I17, I19, I33, I43, I45). |
| `Lex.ChoiceConsistency` | Choice consistency of the former stepwise order of decision. |
| `Lex.ChoiceConsistencyModels` | Choice consistency: the counterexamples, in worlds meeting every condition of the core. |
| `Lex.ChoicesSettled` | Where the choosers split: the two steps of the former stepwise order of decision that settled it, with a world for each outcome; a sure cost against a chance of harm; several clearing houses; the exposure cap; a hearing on request; a period set in ignorance. |
| `Lex.ChooserBreadth` | The breadth of the chooser family does work, and unanimity needs a complete list of attitudes. |
| `Lex.ChooserFacts` | The general facts about choosers, once. |
| `Lex.CivilExactConditions` | Court error both ways, the royalty band of a compulsory licence, fraud at the boundary, a cap on a user's loss and its care, a cut under a common shock, discharge of a tort debt that deters nothing. |
| `Lex.CivilGaps` | Open points of the civil chapter: piercing, the sorting rule, the commons, caps on hours. |
| `Lex.CivilGapsII` | Open points of the civil chapter: easy rescue, exceptions, exclusions, priority, creditors, whistleblowers, lockouts, common control, lineage estates, forks after an act. |
| `Lex.CivilItems` | Items of the civil and criminal chapters that needed a proof. |
| `Lex.ClaimOver` | A controller that may claim part of the harm back from the producer: exactly when its choices of care and use are then the best ones (Article V60(1), (3)). |
| `Lex.ClaimReadings` | Four readings a record can get wrong: impossible completions, "only", a bound off its graphs, and descent. |
| `Lex.ClaimsAndCopies` | Priority of the claims of the unpaid, and what copies of one mind share (Article V64(3) and others). |
| `Lex.ClampedLeveling` | Dividing a sum or a loss where each being has limits: the division that brings every being as near to one level as its limits allow is preferred by every chooser to every other with no larger total, and between beings of equal standing it alone is beaten by no other division of the same sum (Articles 6(3), V24(3), V49(2), V64(1), V115(3), V123(2), V162, V183(4), X1(2), X8(13), X50(2), M61, I67). |
| `Lex.Clauses.Civil` | Clauses checked against theorems: Chapter 3, Civil, Articles V18, V24 (an earlier wording) and V120. |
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
| `Lex.Clauses.Const` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 24, 40 and 60. |
| `Lex.Clauses.Const_1` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 1–18. |
| `Lex.Clauses.Const_2` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 21–42. |
| `Lex.Clauses.Const_20` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 103–125. |
| `Lex.Clauses.Const_21` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 126–146. |
| `Lex.Clauses.Const_3` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 51–67. |
| `Lex.Clauses.Const_4` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 74–102. |
| `Lex.Clauses.Const_5` | Clauses checked against theorems: Chapter 1, the Constitution, Articles 72–102, second pass. |
| `Lex.Clauses.Courts` | Clauses checked against theorems: Chapter 2, Courts, Articles K5, K47, K48 and K77. |
| `Lex.Clauses.Courts_1` | Clauses checked against theorems: Chapter 2, Courts, part 1. |
| `Lex.Clauses.Courts_2` | Clauses checked against theorems: Chapter 2, Courts, part 2. |
| `Lex.Clauses.Courts_3` | Clauses checked against theorems: Chapter 2, Courts, part 3. |
| `Lex.Clauses.Courts_4` | Clauses checked against theorems: Chapter 2, Courts, part 4. |
| `Lex.Clauses.Courts_5` | Clauses checked against theorems: Chapter 2, Courts, part 5. |
| `Lex.Clauses.Courts_6` | Clauses checked against theorems: Chapter 2, Courts, part 6. |
| `Lex.Clauses.Criminal` | Clauses checked against theorems: Chapter 4, Criminal, Article R21(2) in an earlier wording. |
| `Lex.Clauses.Criminal_1` | Clauses checked against theorems: Chapter 4, Criminal, part 1 (Parts I and II: R1, R7, R14, R2, R3). |
| `Lex.Clauses.Criminal_2` | Clauses checked against theorems: Chapter 4, Criminal, part 2 (Part III, R8 to R13). |
| `Lex.Clauses.Criminal_3` | Clauses checked against theorems: Chapter 4, Criminal, part 3 (Part III, R25 to R27). |
| `Lex.Clauses.Criminal_4` | Clauses checked against theorems: Chapter 4, Criminal, part 4 (Part III, R28 to R36). |
| `Lex.Clauses.Criminal_5` | Clauses checked against theorems: Chapter 4, Criminal, part 5 (Part IV, sanctions: R4, R15, R19, R21). |
| `Lex.Clauses.Criminal_6` | Clauses checked against theorems: Chapter 4, Criminal, part 6 (Parts V and VI: R5, R6, R55). |
| `Lex.Clauses.Criminal_7` | Clauses checked against theorems: Chapter 4, Criminal, part 7 (Parts VII and VIII: R38, R42, R54). |
| `Lex.Clauses.Criminal_8` | Clauses checked against theorems: Chapter 4, Criminal, part 8 (the paragraphs left by parts 1 to 7: R10(2), R13(4), R4(4), R15(2), R16, R17, R18, R19, R20, R23(4)). |
| `Lex.Clauses.Criminal_9` | Clauses checked against theorems: Chapter 4, Criminal, part 9 (R29(1), R30(1), R43(2), R54(4), (6), R55(4)). |
| `Lex.Clauses.Force` | The clauses of the articles on force, written out as definitions and held against the theorems (Articles 20(3), 109(1), R25(2), R25(4), R25(7), R26(2), R28(6), R31(2), I17(1), I17(6)). |
| `Lex.Clauses.Intl` | Clauses checked against theorems: Chapter 7, International, Articles I17 and I84. |
| `Lex.Clauses.Intl_1` | Clauses checked against theorems: Chapter 7, International, Part I. |
| `Lex.Clauses.Intl_2` | Clauses checked against theorems: Chapter 7, International, Part II (a): I2, I3. |
| `Lex.Clauses.Intl_20` | Clauses checked against theorems: Chapter 7, International, Part V. |
| `Lex.Clauses.Intl_21` | Clauses checked against theorems: Chapter 7, International, Part VI. |
| `Lex.Clauses.Intl_22` | Clauses checked against theorems: Chapter 7, International, Part VII. |
| `Lex.Clauses.Intl_23` | Clauses checked against theorems: Chapter 7, International, Part VIII. |
| `Lex.Clauses.Intl_24` | Clauses checked against theorems: Chapter 7, International, Part IX. |
| `Lex.Clauses.Intl_3` | Clauses checked against theorems: Chapter 7, International, Part II (b): I63, I65 to I69, I10 and I71. |
| `Lex.Clauses.Intl_4` | Clauses checked against theorems: Chapter 7, International, Part II (c): I89, I8, I90, I9, I11, I12, I14, I15, I70, I72. |
| `Lex.Clauses.Intl_5` | Clauses checked against theorems: Chapter 7, International, Part III, Movement. |
| `Lex.Clauses.Intl_6` | Clauses checked against theorems: Chapter 7, International, Part IV, Peace. |
| `Lex.Clauses.Market` | Clauses checked against theorems: Chapter 5, Market failures, Article M89(3). |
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
| `Lex.Clauses.Qual.Annex_02a` | Annex (volume 13), the constitution: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_02b` | Annex (volume 13), the constitution: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_03` | Annex (volume 13), courts and procedure: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_04a` | Annex (volume 13), civil law: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_04b` | Annex (volume 13), civil law: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_05` | Annex (volume 13), criminal law: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_06a` | Annex (volume 13), laws against market failures: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_06b` | Annex (volume 13), laws against market failures: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_07` | Annex (volume 13), tax law: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_08` | Annex (volume 13), international and interplanetary law: for each entry that cites theorems, statements of some or all of them, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Annex_S` | Annex (volume 13), laws the choosers split on: for each entry, the statements of the theorems it cites, joined as one Prop and proved from them; that they say what the entry says is read, not checked. |
| `Lex.Clauses.Qual.Civil_1` | Qualitative clauses: Chapter 3, Civil, Articles V193 to V199 (associations). |
| `Lex.Clauses.Qual.Civil_2` | Qualitative clauses: Chapter 3, Civil, Articles V188 to V192 (maritime law). |
| `Lex.Clauses.Qual.Civil_3` | Qualitative clauses: Chapter 3, Civil, Articles V182 to V187 (succession). |
| `Lex.Clauses.Qual.Civil_4` | Qualitative clauses: Chapter 3, Civil, V185(4) and V186(1) for other creditors. |
| `Lex.Clauses.Qual.Civil_5` | Qualitative clauses: Chapter 3, Civil, Articles V176 to V181 (work). |
| `Lex.Clauses.Qual.Civil_6` | Qualitative clauses: Chapter 3, Civil, Articles V168 to V174 (particular contracts). |
| `Lex.Clauses.Qual.Civil_7` | Qualitative clauses: Chapter 3, Civil, Articles V154 to V157 (unions). |
| `Lex.Clauses.Qual.Const_1` | Qualitative clauses checked against theorems: Chapter 1, Part I (Articles 1–7). |
| `Lex.Clauses.Qual.Const_10` | Qualitative clauses checked against theorems: Chapter 1, Articles 18–20. |
| `Lex.Clauses.Qual.Const_11` | Qualitative clauses checked against theorems: Chapter 1, Articles 21–23. |
| `Lex.Clauses.Qual.Const_12` | Qualitative clauses checked against theorems: Chapter 1, Articles 24–26. |
| `Lex.Clauses.Qual.Const_14` | Qualitative clauses checked against theorems: Chapter 1, Articles 27–31. |
| `Lex.Clauses.Qual.Const_15` | Qualitative clauses checked against theorems: Chapter 1, Articles 33–38. |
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
| `Lex.Clauses.Tax` | Clauses checked against theorems: Chapter 6, Tax, Articles X8(2), (6) and X14(4), (5). |
| `Lex.Clauses.Tax_1` | Clauses checked against theorems: Chapter 6, Tax, part 1. |
| `Lex.Clauses.Tax_2` | Clauses checked against theorems: Chapter 6, Tax, part 2. |
| `Lex.Clauses.Tax_3` | Clauses checked against theorems: Chapter 6, Tax, part 3. |
| `Lex.Clauses.Tax_4` | Clauses checked against theorems: Chapter 6, Tax, part 4. |
| `Lex.CleanLifts` | Five comparisons in models without the veil; `Contract.not_justified_of_costly_total` says when such a comparison holds for every chooser. |
| `Lex.ClearingSurplus` | No matching of tenants and homes, or of workers and employers, has a larger total than the one a clearing price brings, nor has a lot over matchings; that a clearing price exists is not proved (Articles V23(1), M65). |
| `Lex.ClemencyBesideReopening` | A second office for clemency where a court can reopen a case under both laws: when it lowers the rate of wrong outcomes, and when every chooser wants it at two different stakes (Article 86(1), (5)). |
| `Lex.CodexRate` | The Codex's own combined marginal rate, and where it places λ. |
| `Lex.CoercionLots` | Lots of a coercive measure that also costs a target who would have done the harm: which lots are justified above, at and below the threshold; silence; the burden of proof; release while doubt remains (Articles 40(2), (6), K2(1), K25(1), (4), K38(1), K39(1), K70(1), K72(3)(b), R3(4)). |
| `Lex.CoinFreedom` | A public coin and the freedom test: where laws of the same provisions leave the same welfare, a coin between two such laws moves nothing; and a law that draws between two laws of the same provisions passes the freedom test if each of the two does. |
| `Lex.CoinRange` | The bar, the deal and the coins between them: the exact range over a continuum of chances. |
| `Lex.CommercialFinance` | Secured transactions, mortgages, receivables, payments and the bankruptcy interface. |
| `Lex.Commitment` | Commitments that protect a guarantee against every menu that can arise from a known list of further laws. |
| `Lex.CommitmentFamily` | A family in which every addition is needed: the arithmetic for every k. |
| `Lex.CommonOrder` | When averaging risk from nature keeps a state-by-state verdict. |
| `Lex.CommonOrderMix` | Under one common order, every mixture of laws is decided by a linear test. |
| `Lex.CommonOrderNec` | The common order is necessary as well as sufficient, for beings of equal standing. |
| `Lex.CommonRate` | A trust for claims to come: how large the trust must be to pay all at one common rate, which every chooser prefers where the claims are equal and so are the claimants' levels (Articles V139(5), V140(1)). |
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
| `Lex.ConstCapacity` | The functional test of capacity is the hypothesis set of Article 13(1)'s derivation. |
| `Lex.ConstCreation` | Does condition SEC cover compelled creation? (`cc_of_sec`). |
| `Lex.ConstDraw` | Under a voting rule whose fixed ballots weight only the two ends of the line: the endpoint draw between tied medians, and no chance for a median that is nobody's peak. |
| `Lex.ConstFamiliesII` | Constitution: models for the remaining rows. |
| `Lex.ConstGaps` | Open points of the constitution: animal protection over the menu, panels, the reviewed trustee, the declassifier under G3. |
| `Lex.ConstGapsII` | Open points of the constitution: regulation curtailing a protected being, both laws justified on a wider menu, terms, limits and sunsets through the cascade. |
| `Lex.ConstGapsIII` | Open points of the constitution: renewal of emergency powers at a cost, derogation with an independent declarer, the in-work credit. |
| `Lex.ConstLeave` | Restricted or closed leave to appeal is better for no chooser than the threshold rule, where whoever appeals bears the cost and sifting applications costs nothing. |
| `Lex.ConstLevy` | Where a sanction costs somebody more than the payment and the charge is possible, a fine on a trigger is beaten by the charge on the same trigger (Article 4(1)). |
| `Lex.ConstPremises` | Four conditions that the constitutional chapter once named as premises, made theorems of the veil. |
| `Lex.ConstQuota` | The quota for a permanent question when entrenched rules lapse (condition HZ). |
| `Lex.ConstRangesPairs` | Ranges of justified laws, pairs whose suffering crosses, and four record models. |
| `Lex.ConstRegimes` | Two regime models (ending the life of a being without capacity; consent given to a power-holder). |
| `Lex.ConstSwitch` | A standing permission to turn a threat from several beings onto one, at every intensity of the dread it brings: superior where there is none, kept alone by the freedom test up to the point where the total dread equals the net lives saved, and rejected where each being's dread is at least a death. |
| `Lex.ContinuumExistence` | Justified laws on a compact menu of laws with continuous welfare. |
| `Lex.Contracts` | Contract law (the civil-law chapter). |
| `Lex.ContractsII` | The rest of the law of contract. |
| `Lex.ControlWithScale` | Common control where size also brings a gain: where harm and gain turn only on what each controller holds in all, only that matters to the contract, so the cap falls on the aggregate (Article V102(1), (2)). |
| `Lex.ConvictionLots` | Conviction by lot on balanced evidence (Article K48(5)): which lots the contract leaves, and that the order of decision keeps acquittal. |
| `Lex.ConvictionRules` | Any two rules of conviction compared by how many they convict and how many victims they leave: one record, a lower sanction with more convictions, votes for guilt, and when never convicting is superior (Articles 40(4), K39, K52(1), R3(4), (5), R17(2), R23(2)). |
| `Lex.ConvictionsAndAccomplices` | A conviction that prevents more than it costs: what the order of decision keeps for prison and for a fine, and a graver sanction for an accomplice (Articles R2(4), R13(2)). |
| `Lex.CopiesAndStates` | The last copy that merges, the copy started from a saved state and what it answers for, and the ballot that one new copy turns (Articles 6(3), 6(7a), 40(5), R5(5)). |
| `Lex.CopiesCovering` | When a lineage can carry several residential elections at once by making copies. |
| `Lex.CopiesMaximin` | The maximin earnings schedule when the lower earners are copies. |
| `Lex.CopiesPair` | The veil's verdict on a pair of beings of unequal chances, as copies of lineages of unequal size: fraud, transfers, liability, divisions, pools. |
| `Lex.CopyDivision` | Harm that grows more slowly than power, any two sets of equally many copies being as likely to be bad: no division of a lineage's power among its copies is then every chooser's; the whole in one copy does the least expected harm and the even division is never beaten (Articles V102(2), M9(2)). |
| `Lex.CopyLevels` | A sanction divided between the doer and a copy that starts at another level: which shares no other division beats (Article R5(2)). |
| `Lex.CopyShares` | Which copies answer: the sanction divided between the doer and a copy that diverged before the act. |
| `Lex.CopyWeightForced` | The share 1/k is the only weight per copy under which copying changes no verdict. |
| `Lex.CoreAPG` | The contract's verdict with AP_G built in. |
| `Lex.CoreAPGBridge` | The core's AP_G verdict (`Lex.CoreAPG`) is the AP_G of `Lex.APCommonFactor`, so every AP_G row proved is a statement about the core. |
| `Lex.CoreAPGCases` | The contract's verdict with risk read ex post and its verdict under axiom AP_G: neither implies the other. |
| `Lex.CoreAPGGap` | The gap transfer for every kind of core verdict. |
| `Lex.CoreAPGPorts` | The pair engine of `Lex.CoreAPG` applied to rows that rested on condition CO. |
| `Lex.CoreConsistency` | Three places where the core is brought into line with the adopted architecture. |
| `Lex.CoreExtElections` | Two extensions of Lex.Elections. |
| `Lex.CoreExtJoint` | One model of humans alone carrying the count of copies (CG) and condition R, merged beings as actors, premise G3 and condition AW at once. |
| `Lex.CoreExtPopulation` | The core extended by law-dependent existence: the onset of standing with variable populations (Const. Arts. 5(6), 18, 19). |
| `Lex.CoreExtSilence` | How levels read each other's silence: a higher level's silence against a decision to leave a field free (Const. Art. 115(3)). |
| `Lex.CoreExtSites` | A grain of place finer than the core's: polities on one planet told apart below `World.place` (Const. Art. 121). |
| `Lex.CoreExtWeights` | Two extensions of the core that concern weights. |
| `Lex.CoreExtensions` | Gathers the six extensions of the core (`Lex.CoreExt…`); proves nothing itself. |
| `Lex.CoreInstances` | The core's general lemmas instantiated where the Codex read them without a theorem of their own. |
| `Lex.CoreOD` | Axiom OD in force: the order of decision under AP_G. |
| `Lex.Corporations` | Legal entities and corporations, the civil-law chapter. |
| `Lex.CorporationsII` | Partnerships; distributions and fraudulent transfers; non-profits and cooperatives; entities with no beings behind them; owners beyond the residual and codetermination. |
| `Lex.CorporationsIII` | Directors' duty of care and the business judgment rule; voting, proxy contests and derivative suits; controlling shareholders, freeze-outs and executive pay; competition among polities' corporate laws. |
| `Lex.CorrelatedBenches` | The size of a bench whose judges' errors are dependent (Article K11(5)). |
| `Lex.CostBand` | What the tax verdicts become where the cost of public money is only known to lie above 1 and at most at 4: which fail throughout, which hold throughout, which depend on it. |
| `Lex.CostBenefit` | The cost–benefit method: when it gives the verdict of the veil. |
| `Lex.CostlyDraw` | A fair draw that costs something. |
| `Lex.CostlyTransfers` | The transfer results with a cost of public funds `λ ≥ 1`. |
| `Lex.CostlyTwoGroup` | Costly transfers between two equal groups: the permitted range. |
| `Lex.CostlyTwoGroupOrder` | The order of decision on the costly two-group menu. |
| `Lex.CostsAndCover` | What a party gains from a contest whose costs come back in part or only on success, and from a risk it did not disclose (Articles V97(2), V118(1)). |
| `Lex.CountedForce` | Retreat, war, resistance and detention under one rule: a harm to those hit counts by the share of them who did not attack or were not free (Articles 20(3), 40, 109, I16, I17, I50, I53, R25, R26, R28). |
| `Lex.CountedLosses` | Losses counted up to a level, in the words of the articles: a pause on request, force that protects several beings, many who pay for many, an order that costs guardian and ward, an agreement withdrawn (Articles 14(4), 27(1), 78(1), 126(2), V164(1), R25(2), R30(6), R47(1)). |
| `Lex.CounterCivil` | Counterexamples to readings of the civil chapter (Articles V23(1), V28(2), V36(1), V38(1), V158(2)). |
| `Lex.CounterConst` | Counterexamples to the reach of derived articles of the constitution (Const. Arts. 8(3), 12(2), 23(1), 42(1), 51, 92(1), 131(1)). |
| `Lex.CounterCourts` | Counterexamples to the reach of three articles of the courts chapter (Articles K36(7), K40(3), K47(1)). |
| `Lex.CounterCriminal` | Counterexamples to the reach of two articles of the criminal chapter (Articles R25(1), R27(1)). |
| `Lex.CounterIntl` | Counterexamples to the reach of two international rules (Articles I3(2), I4(5)). |
| `Lex.CounterMarket` | Counterexamples to the reach of derived paragraphs of the market chapter (Articles M4(2), M6, M12, M45(2), M55(2), M96(1)). |
| `Lex.CounterTax` | Counterexamples to the reach of three tax rules (Articles X2(1), X2(2), X4(1)). |
| `Lex.CountsAndAppeals` | What an appeal is worth, when a threshold on the chance of guilt is a number of votes, a fixed amount in place of one that turns on two estates, royalties to one who stands lower, a payment that levels, and one more forum (Articles K16(2), K36(7), V70, V152(3), M98(5), R54(3), I81(3)). |
| `Lex.Courts` | The court system and procedures: results derived from the veil. |
| `Lex.CourtsChain` | Appeal chains whose levels differ (full review, review of the cases appealed, a summary level), their costs, and the veil's choice among them. |
| `Lex.CourtsGaps` | Open points of the courts chapter: measures on uncertain evidence, overruling, incapacitation, collateral review, settlement offers, arbitral review, challenges, published votes, choice of fact-finder. |
| `Lex.CourtsItems` | Items of the courts chapter that needed a proof. |
| `Lex.CourtsRiskReadings` | How the courts' results read risk, ties, benches and the decisive event. |
| `Lex.CoverageVertex` | A verdict for a whole region of laws proved from its corners; the sign test of the exact search. |
| `Lex.CrimPairs` | Pairs of criminal-law rules under the order of decision. |
| `Lex.Criminal` | The criminal-law chapter: results derived from the veil. |
| `Lex.CriminalGaps` | Open points of the criminal chapter: exceptions with deep losses, fines to victims and funds, entity fines, penal labour, solicitation. |
| `Lex.CriminalGeneral` | The general part of criminal law: results derived from the veil. |
| `Lex.CriminalLevels` | Exact conditions for a duty to retreat, the review of a detention, the fine net of compensation, and shared costs and gains. A defense that bars harmless resistance is not kept beside the same defense leaving it free, where the freer law passes the freedom test and the beings given unequal rights are alike in the test of both laws or of neither (Articles R4(6), R6, R16(2), R18(3), R25(4), R26(1), 67(2), V115(3), V123(2), I19(1)). |
| `Lex.CriminalProcedure` | Criminal procedure: results derived from the veil. |
| `Lex.CriticalLevelZ` | What the veil over possible beings says about the critical level z. |
| `Lex.CrossingDeprivation` | Laws that each deprive someone more than the other: the order of decision, case by case. |
| `Lex.CrossingLottery` | Two laws that each deprive someone more: step 1 by the lottery comparison. |
| `Lex.CulturalProperty` | Restitution of stolen and looted cultural property (good-faith purchase, limitation, the discovery rule), export bans and national treasures against purchase options, moral rights in works of art, resale royalties (droit de suite). |
| `Lex.CurbFreerPasses` | A curtailment against its lift: wherever the lift passes the suffering test it is kept alone, except where only the curtailment meets the floor (Article I17(5)). |
| `Lex.Cyberspace` | Where beings that live in cyberspace are governed, what they own, how their hosting, security, taxes, data, moves and copies are ruled, and how polities act against offences and operations across their borders. |
| `Lex.DangerMoved` | A loss moved from one being to others; a directive made in advance where others lose by the death; a further safeguard; and an act that every chooser accepts at a being's full standing, accepted at any lower one (Articles 17(2), (6), 18(2)(c), 28(7), 59(3), V165(1), R30(5)). |
| `Lex.DeepSplitOrder` | Laws that split the choosers over the deepest loss (Article 24(6)) under the order of decision: when both are kept and when one alone. |
| `Lex.DeeperHarm` | A law that forbids nothing, and passes the test of equal rights if the other does, is kept, whatever other facts are missing, where the other law leaves some being lower, and suffering more, than anybody it changes stands under the first; and it is kept alone where besides only it meets the floor (volume 1, introduction, "The higher minimum"). |
| `Lex.Defence` | Armed forces under civilian control, deployment by concurrence, national consent and the pooled force, conscription as a tax in kind, conscientious objection, strikes in the armed forces, and resistance as a last resort. |
| `Lex.Defences` | Justifications and excuses: results derived from the veil. |
| `Lex.DegradingTransfer` | Condition DM stated, and I49, I78, I37 proved under it. |
| `Lex.DelegationService` | Sharing interchangeable work between two offices that may lose their messages. |
| `Lex.Derived` | The headline results in one place. |
| `Lex.DerivedCivil` | Civil law: defaults derived over their families. |
| `Lex.DerivedCivilII` | Civil law: defaults derived over their families, continued. |
| `Lex.DerivedConstCourts` | Choices of the constitution and the courts chapter that a proof can settle. |
| `Lex.DerivedRMXI` | Choices removed by proof: criminal law, market failures, international law (I). |
| `Lex.DerivedRMXII` | Choices removed by proof: tax, market failures, international law (II). |
| `Lex.DerivedResidues` | Residues of stipulated choices that a proof removes. |
| `Lex.DeterrenceMargin` | When a least sufficient fine exists, the margin it needs under uncertainty, when a schedule displaces offenders to worse acts, and the price of a corrupt concurrence. |
| `Lex.DirectSuffering` | The compensation due where a side suffers for another reason than want: when the order of decision keeps the amount due, and an example where it drops it (Articles 70(6), 123(2)). |
| `Lex.DirectiveCapture` | Capture in place of killing where capture moves risk; a directive against what others lose by the death; a freeze against a confiscation; two demands that clash; emergency powers that rest until another office renews them (Articles 66(2), 102(1), (4), 110(2), M134(2), R30(5), I53(2)). |
| `Lex.Disclosure` | How much a remedy must reveal: the disclosure theorem. |
| `Lex.DisclosureBar` | A bar on disclosing what one knows of another curtails the discloser: when it passes the freedom test, and what the order of decision keeps; an office's disclosure; the secrecy of tax returns (Articles 45(5), 49, V106(1), X41(4)). |
| `Lex.DisclosureBoundedTransfers` | Disclosure priced at the chance the discloser faces, and four results restated under transfers within reach. |
| `Lex.Discover` | Discovering where an article fails: survivor sets and claim kinds. |
| `Lex.DiscoverDemo` | Two synthetic demonstrations of a discovered failure. |
| `Lex.DiscoveryGuards` | Guards for the exact search: an isolated admitted point, bounds that test nothing, ties at the least sufficient reduction, and counts. |
| `Lex.Division` | When separately permitted choices compose: the finest independent division. |
| `Lex.DoorShutOnFew` | A door shut on few to save many: what the contract does not reject, and that where the choosers split the bar stands; it permits nothing (Article R28(3); Const. Article 64). |
| `Lex.DoubleDistortion` | Redistribute through the tax system, not through legal rules (Kaplow and Shavell 1994), and where the veil agrees or differs. |
| `Lex.DoubtInCourt` | A doubt about one fact on which many cases turn, and holding somebody instead of a second trial (Articles 40(2), K17, K48(5), R19, R26(3)). |
| `Lex.DrawAudit` | What a draw decides: independent case lots, the defense at its threshold, a measure not in force, contracts with one or two states, splits. |
| `Lex.DrawBandOrder` | The order of decision in the band of a measure on uncertain evidence. |
| `Lex.DrawOrder` | The order of decision on a range of fair draws. |
| `Lex.DrawRanges` | Permitted ranges of fair draws between two laws. |
| `Lex.DrawStatewise` | Draws between laws and statewise dominance. |
| `Lex.DrawnVote` | A trustee's vote that ties, the tie drawn by lot, against a veto that a court reviews (Articles 59(5), K80(3)). |
| `Lex.DrawsBetween` | A rule, its rival, and every draw between them: which of them the order of decision keeps (Article 16(1)). |
| `Lex.DreadSym` | Dread on both sides. |
| `Lex.DueProcess` | The rule of law and criminal procedure: results derived from the veil. |
| `Lex.Durability` | Durability of a guarantee against future alternatives: the treatment example. |
| `Lex.DurabilityFounding` | Durability at founding: plans over the futures that new laws may bring. |
| `Lex.ECWeak` | Condition EC weakened to the actors each result names: independent checks, a second chamber, renewal, separation of powers. |
| `Lex.Education` | Education. |
| `Lex.EducationII` | Rights within schools and universities. |
| `Lex.Elections` | The vote, representation and its finance. |
| `Lex.EmergencyPair` | A power used on uncertain evidence against withholding it: when either has the superior lottery of suffering, the threshold with weights, and which the order of decision keeps (Articles I16(4), I17(6), K25(1), K68, K70, R11(3), R12(1), R17(1), R19(4), R25(6)). |
| `Lex.Employment` | Labour law. |
| `Lex.Environment` | When the contract under the veil protects Earth's environment. |
| `Lex.EpsMeasure` | Measuring ε: from the share of wrongful convictions to the deterrence factor. |
| `Lex.EqualLevels` | The costly two-group menu, groups of any two sizes, where the two equalizing levels are equal or the restriction fails the freedom test: the laws the order of decision keeps (Chapter 5). |
| `Lex.EqualRights` | Equal rights derived from the contract: to a right that costs others nothing, for all beings capable of it; to a right that decides between two, for beings interchangeable behind the veil. |
| `Lex.EqualRightsAPG` | The free fair draw under AP_G. |
| `Lex.EqualShares` | One good for two: benefit against a fair draw, a good for an individual or for one of several copies, and separation of two groups against opening (Articles 8(5), 10(3), M97(5)). |
| `Lex.EqualityII` | Remedial and affirmative measures, indirect discrimination, accommodation, legal sex and sex-separated settings. |
| `Lex.EqualizeBound` | Among beings of equal chance, the equal split of the largest total is justified where no law leaves the others better off; a model for the double distortion's headline. |
| `Lex.EqualizingUnderWant` | Two groups that a payment makes equal, where somebody outside them stands as low or lower: which laws the order of decision keeps (Chapter 5, notes on two groups). |
| `Lex.ErrorsMoved` | A rule that lowers the chance of a wrong decision for some parties and raises it for others: when every chooser prefers it (Article 65). |
| `Lex.EvenDivision` | A holding divided among any number of copies: every chooser weakly prefers the even division, where the harm is convex and every set of copies of one size is as likely as any other to be the bad one; without that last condition it fails for three copies (Articles V102(4), M9(3)). |
| `Lex.EvenLot` | An even lot with payments fixed beforehand leaves each being on average where any other lot would, and better where the other lot falls more often on those who lose more; two laws of equal totals; two pains of which one must be borne (Articles 8(2), (4), 106(2), 134(1), K47(1), V161(4), R7, R19(1), I33(3)). |
| `Lex.EveryLot` | Model contracts in which every chance of conviction on every record is a feasible law, so that theorems of `Lex.AveragedConvictions` speak of laws that exist; the risk of record and lot is entered at its mean, not derived. |
| `Lex.Evidence` | The law of evidence, derived from the veil. |
| `Lex.EvidenceBreakpoint` | The admission standard as a dial, and each verdict's breakpoint. |
| `Lex.EvidencePurchase` | When the office buys evidence: selective upgrades, an early reservation, a late draw and a supplier who may arrive. |
| `Lex.ExchangeMoves` | Moves between beings at several levels: when every chooser prefers that some lose so that others gain, that one being is spared at the cost of many, and one of two rules that favor a side standing no higher than the side that pays; and gains that cover the losses though counted only up to a level (Articles 64(6), 106(3), K3(3), V1(3), V64, V99, V151(3), V183(4), X1(5), X34(1), X50(2), M63, M64, I54(1), I78). |
| `Lex.Existence` | The order of the veil, the existence of justified laws, and the independence of six of the code's principles from the veil. |
| `Lex.ExpectedForce` | Force that may fail to stop an attack and may or may not kill: the exact condition under which every chooser accepts it, and under which every chooser prefers its ban, false claims and innocent victims counted, risk read ex post and averaged (Articles 14(4), 17(2), (7), R25(2), I53(2)). |
| `Lex.ExportRenewal` | The charge on exports in a general linear market (Article X33(2)(a)), and the renewal of emergency powers when concurrence has a cost (Const. Art. 102(4)). |
| `Lex.FVKappa` | The full-value (FV) award multiple re-derived under the adapting reference point, replacing the static `κ̄ · market value` of `Lex.AbstractPremises`. |
| `Lex.FairDraw` | No rule outdoes the fair draw between two tied medians where each voter loses in proportion to its distance, whatever the standing of the voters (Article 54(2)). |
| `Lex.Family` | The family. |
| `Lex.FederalCourts` | Levels of government in conflict, and courts of several levels, derived from the veil. |
| `Lex.Finance` | Financial stability (laws against market failures). |
| `Lex.FineRange` | Which fines are justified between one offender and payers of unequal shares and levels: from the fine at which the offender first meets a payer to the one at which it meets the last (Article R4(6)). |
| `Lex.FinesInFloor` | The floor of the standard of proof where the sanction is a fine that others receive: when their receipts can be counted, and that this fails where the recipients stand lower (Articles R3(5)(a), R4(6)). |
| `Lex.FinesProducersAndCharges` | A fine against confinement, one producer or several, a charge above the harm, and when public money costs at least 1 (Market M99(5), M10, M12(3); Const. 72(6)). |
| `Lex.FiniteLots` | Two laws compared at finitely many positions: the contract's comparison is that of two finite tables, and the capped choosers decide it; where the higher a position stands the less it gains, a law with no smaller mean is superior unless the lotteries are the same. |
| `Lex.FirmRules` | Votes by site, a priced guarantee for several depositors, a stake that deters excess risk, a contract kept in insolvency, half the seats of a board, and a chance of detection beyond the best (Articles 121, V73(1), V142(1), X36(2), M22(2), M23(1), M83(3)). |
| `Lex.FiscalFixedPoint` | The fiscal fixed point: existence for divisible marginal programmes, and the threshold counterexample. |
| `Lex.FiveCases` | Force against an attack in five worked contracts that meet every condition of the core (Articles 1(4), 20, R25). |
| `Lex.FixedDread` | A dread that does not shrink with the chance of the killing: a bound above which no draw that permits killing one being to save others beats the prohibition, for one and for several who may be killed (Articles 24(3), 64(1)(c)). |
| `Lex.FloorCases` | The floor in the cases of Articles 16(1), 19(2), 19(4) and 127(3): which end it keeps, bystanders, plans, the precision of a lottery. |
| `Lex.FloorDecides` | Where nobody suffers except through goods short of a line that lies at or below the floor, a law meets the floor exactly where every being has goods enough, and on laws alike in freedom and rights, where one meets it, the order of decision keeps exactly the laws that meet it (Article 127). |
| `Lex.FloorModels` | One floor for every admitted model: the veil over models fixes the floor's scope. |
| `Lex.FloorScope` | The scope of the floor: who sets the level, which contract keeps a passer, plans across futures. |
| `Lex.FloorStartBands` | Draws where one side starts lower and the tests of freedom and rights tie: only the floor separates the draws left (Articles K2 and K36(1)). |
| `Lex.ForceDefence` | Force in defence, three questions the code left open. |
| `Lex.ForceFormula` | When a law that allows the needed force is better than one that bans it, by how often the one hit is innocent or not free, the two harms, and who else gives up attacking (Articles 20, R25). |
| `Lex.ForceNeeded` | Which force is needed: milder ways, leaving, yielding to a demand, and force that hits somebody else (Articles 1, 23, R25(7)). |
| `Lex.ForceOnTheEvidence` | The force needed to stop an attack on life, body or freedom, and no more, for whoever is attacked or helps one attacked: allowed where, on the evidence of the moment, it can be expected to spare more harm than it does to the life, body or freedom of those who are not attacking or are not free, and within the limits that Article R25(2) states; it gives nothing to whoever acts for the polity (Articles 20(3), 23, R25(2), R26). |
| `Lex.FoundationAxioms` | Three rules derived from weaker, general conditions: who is a chooser, that equal votes are counted, and the fair lot; these conditions are not the foundations of the Codex. |
| `Lex.FoundationAxioms2` | Three more assumptions behind the contract derived. |
| `Lex.FoundationsGaps` | Exit, risk-sharing between units and a costly rotation: what moves the veil between levels of government, and when equal rights by rotation are derived. |
| `Lex.FoundationsThree` | Three stipulations about the veil's form, judged by derivation. |
| `Lex.FoundationsTogether` | One small society with chosen numbers in which the Veil and the modelled parts of its explanations 1 to 6 can be applied together: what the Veil leaves, what the four tests keep, and how the burden of proof can turn it; it does not show that the foundations as a whole are free of contradiction. |
| `Lex.FourLimits` | One society with courts in which the two domain limits (the boundary of the parties to the contract, the appeal of right), read there as limits on the laws compared, hold together with the core's premises, beside two further limits that are no rule of the Codex (on bans of animal use, on the burden of persuasion) and three rules ranked above the contract for the test; what each of the four excludes, and what the choosers would say of it. |
| `Lex.Freedom` | P7 (freedom) restated as an ex ante weighing and derived from the veil; paternalism as the code settles it. |
| `Lex.FreedomOfTheBody` | Everybody's body and life are their own, as one limit on the feasible laws: what use and ownership of a human are, what counts as consent and as a danger, and what the limit bars (Articles 14(1), 23(1), 23(3)). |
| `Lex.FreedomRowCases` | A restriction against its lift, rights alike, the lift no lower in total and meeting every floor the restriction meets: the lift alone, except where the suffering test favors the restriction and the choosers split. |
| `Lex.FromTheWorstUp` | Counting from the worst off up: one law is better than another by this count exactly where the contract says so, with no word on attitudes to risk (Article 1). |
| `Lex.FullPackage` | A package of treatments of largest net benefit that leaves out none whose benefit, given the rest, passes the threshold (Article M96(1)). |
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
| `Lex.GoodsAgainstSuffering` | A protection that spares some beings suffering and costs others goods only, each payer ending above the deprivation line and strictly above some being unprotected: where it passes the freedom test and gives no fewer rights, the order of decision keeps it alone whatever the missing numbers are; with a third law that can change (Articles 63, V10(3), M96(4), I84(8), I85(3)). |
| `Lex.GoodsAndPain` | A contract built from a table of goods and a table of suffering, with any finite number of laws and states of any chance: a tool for worked examples. |
| `Lex.GoodsCases` | Six small results on goods: a charge on leaving, users under a term of protection, a mistaken payment, periods of emergency powers, a shield that the rate of interest prices, and its ban (Articles 102, V65(3), V121(2), V186(2), X46(4)). |
| `Lex.GoodsRules` | Four small rules on goods: days off in a race, a debtor's share of new income, cover held in part, and contracts for a share of the need (Articles V59(3), V149(1), V179(4), M74). |
| `Lex.GradedCascade` | The graded cascade: absolute grades make the order of decision choice-consistent. |
| `Lex.GradedCascadeModels` | The graded cascade on the choice-consistency witnesses (M1, CE1, CE2, CE3, X3). |
| `Lex.GroupLift` | Laws that bind several beings: when such a law passes or fails the freedom test, which frees one being at a time, though the law freeing all of them does better or worse (Article 63). |
| `Lex.GroupLiftMarkets` | The freedom test for regulation, supervision, a ban on home instruction, a merger block and a minimum wage, each binding several beings, freed one at a time (Article 132; Articles M8, M24, M65, M117). |
| `Lex.GuaranteeLevels` | The worst guarantee among the laws the order of decision permits, read off group by group from the maximal combinations of the first three tests, for any bounded set of laws (volume 1, on the design problem; volume 0, chapter 11). |
| `Lex.Guarantees` | Guarantees under the order of decision: four levels and the coverage theorem. |
| `Lex.HPTwin` | The limit to human parties changes no verdict where every law it excludes has a twin with the same welfare that it keeps (Article 1(6) of the constitution). |
| `Lex.HabitatFrom` | The floor protects the environment of a habitat settled later from the first generation on in which beings that depend on it live there (Articles 28, 127). |
| `Lex.Hardness` | How hard it is to check a guarantee against future entry: the finite gadgets. |
| `Lex.HardnessDraws` | The three-position hardness reduction with every case draw over the laws of a menu in hand: the failing futures are those of the pure laws, so detection and commitment within a budget encode the same formulas. |
| `Lex.HardnessReduction` | The three-position hardness reduction for every formula in disjunctive form, for pure laws: some future menu fails exactly where an assignment makes the formula false, and a commitment within the budget exists exactly where some values of the first variables make it true for all values of the others. |
| `Lex.Health` | Health law derived from the veil. |
| `Lex.HearingAtOnce` | A hearing held at once against money paid afterwards that mends only a part: the exact condition, the earlier of two days, an own decision against a remand that may come too late, and leave to appeal with a cost of its own (Articles 40(8), K15, K54(2), R18(3), I13(1), I85). |
| `Lex.HearingBurden` | When every chooser weakly prefers a hearing, the parties' risks averaged; and the burden of persuasion on a justifying defense above its bound: when conviction is superior, when neither law is, and what the order of decision keeps (Articles 40(2), K48(5), K77(1)). |
| `Lex.HearingRules` | A screening of claims at the hearing's own standard, a new trial that can end either way, pleas and deterrence, a body that decides although it lacks members, and lay members beside one judge (Articles 79(3), K18(2), K40(3), R22(1), I84(3)). |
| `Lex.HeldAndSearched` | Beings held, searched, removed or pressed: the review of a detention with several payers, a hearing before a removal, a search by lot of which no least chance is best, a voter under pressure, a bar beside amnesty and deal (Articles 97(3), 120(2), K27(2), R18(3), I6(1), I83, I84(4)). |
| `Lex.HigherLeastAlone` | The law with the higher least position, kept alone where freedom and rights tie, the other law leaves somebody lower than every being both leave alike, and suffering rises with every loss below the deprivation line; and an example where it does not (Articles X4, X39(1)). |
| `Lex.HigherMinimum` | Of two laws the one with the higher minimum is never rejected for the other, and the order of decision keeps it at every floor where neither curtails a liberty and the two tie on the equal-rights test; and when the other is kept beside it (Articles X6(4), X15(3), X48(2), X49(3)). |
| `Lex.HighestGuarantee` | Among many laws that tie on freedom and rights, the one whose lowest position is highest is kept alone, where suffering rises with every loss below the deprivation line and every other law leaves somebody lower than every being all leave alike (Article X30(2)). |
| `Lex.HijackedVehicles` | Force at a vehicle that carries people against their will: exactly when every chooser wants it, why the total is enough for travelers and not for a bus of prisoners; it permits nothing (Article R28(6)). |
| `Lex.HouseholdEarnings` | Two abilities that a household's other earnings tell apart, not gamed: a tax schedule that uses them is superior to every individual one, so no individual schedule is justified where it is feasible (Article X12(1), (2)). |
| `Lex.HumanOnlyVeil` | The human-only veil against the inclusive veil. |
| `Lex.HumanRights` | The constitution's rights for every being in every polity; review above the polity; exhaustion of local remedies as subsidiarity; derogation in emergencies, rejected where the losses are deep and its abuse outweighs its honest use, the abuse being as great as under a standing exception where its user also declares the emergency; individual complaint; refugees (non-refoulement a fortiori from the migration weighing, exclusion by conduct only, burden sharing by tradable quotas with transfers, displacement by climate). |
| `Lex.HumaneLots` | Humane conditions as the rule (Article R17(3)) and lots under AP against Article R30(6). |
| `Lex.HumansOnly` | The Codex restricted to humans is consistent and not vacuous; without animals standing drops out of every verdict; condition AW, animal protection through human concern. |
| `Lex.HungerAndSale` | A milder method of taking food against hunger, and a ban on selling to one being that cannot judge its own good: what must be shown (International I8(3); Const. 13(7); Market M19(4)). |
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
| `Lex.InheritanceNotPareto` | A finite-family inheritance example on `Lex.BequestFinite`'s definitions: a rate that every chooser rejects for another, though that other leaves the heirs worse off (Article X8(2)(d)). |
| `Lex.Inquiry` | How much must cross a case boundary: inquiries with an unreliable origin. |
| `Lex.Insolvency` | Insolvency, credit and the enforcement of judgments. |
| `Lex.Inst.ChecksIncidence` | When the contract requires a check (Const. Art. 67(2)), and what a check by a copy is (Art. 67(3)). |
| `Lex.Inst.ExplicitChances` | Condition EC (every actor equally likely to be bad) replaced by explicit chances. |
| `Lex.Inst.Horizon` | The horizon `H` in the felt loss weight `κ_eff` (condition LA with adaptation), derived from the law's duration. |
| `Lex.Inst.QuotaBand` | The choice by vote between two permitted laws whose stakes differ: the quota band, its two extreme choosers, the unrejected procedures as their Pareto set, and majority's conditions in a finite electorate. |
| `Lex.Inst.Removal` | Step 1 on a two-state removal menu (Art. 99(2)). |
| `Lex.Inst.RenewalGen` | Renewal of an emergency by the legislature (`TermsEmergencies.Renewal`) without condition EC. |
| `Lex.Inst.Restriction` | `AIGovernance.restriction_general` (Art. 45(7), annex 02.41) without condition EC. |
| `Lex.Instalments` | A fine paid over time in place of prison: both deter alike, and every chooser prefers the instalments wherever collecting them costs the others no more than that prison, however small the chance of payment (Articles 42(2), R3(5), R4(3), (4), (8)). |
| `Lex.InstitutionChoice` | Choice of institutions: the timing of help in kind, a stronger provider, enactment and delivery; pass sets on any menu. |
| `Lex.Insurance` | Insurance markets and insurance law. |
| `Lex.Intermediaries` | The liability of intermediaries (hosts, platforms, search, networks) for what their users publish; the moderation of platforms and due process for their users; the allocation of radio spectrum and the non-discrimination of traffic by networks (net neutrality). |
| `Lex.International` | International (and interplanetary) law. |
| `Lex.Interpretation` | Interpretation and conflicts of norms, derived from the veil on an error-cost model of courts. |
| `Lex.IntlDecisionOrder` | International law: the order of decision where the record had left it open. |
| `Lex.IntlGaps` | Open points of the international chapter: affected beings from welfare, misattributed operations, moving hardware, indivisible stakes, border adjustments, force on a host's territory, extinction. |
| `Lex.IntlGaps2` | Open points of the international chapter: occupation, detention of prisoners on hardware, refugees' choice, abatement over generations. |
| `Lex.IntlItems` | Items of the tax and international chapters that needed a proof. |
| `Lex.InvestmentRivals` | Rivals that change what is built: none of them beats the settlement of four concessions made at its least cost (Article 138). |
| `Lex.Joint` | The core's premise bundles hold together in one model, with module models for what is not a statement about one contract. |
| `Lex.JointAll` | One society for as many subject modules' premise structures as can be joined, and the one that cannot (the transfers premise). |
| `Lex.JointAllBound` | The transfers premise holds for no group of two in a society in which today's state of the environment is given (the condition behind principle E4). |
| `Lex.JointAllII` | One society for the core's premises, condition HP (human parties), bounded transfers for every finite group of the individuals transfers reach, and the conditions of every structure `Lex.JointAll` joins. |
| `Lex.JointAllIIAudit` | The axioms of the joint society with transfers. |
| `Lex.JointAllIIBound` | Where bounded transfers cannot reach in the joint society, and why. |
| `Lex.JointAllIICore` | The core's premises in the society with transfers. |
| `Lex.JointAllIIMore` | Further premise structures joined in the society with transfers, each with bite. |
| `Lex.JointAllIISociety` | The joint society with laws that carry transfers. |
| `Lex.JointChecks` | Joint checks: what separate rates, separate charges and separate detections leave open. |
| `Lex.JointCrimeCourts` | Crime ↔ punishment ↔ courts on one model: certainty, severity and accuracy together. |
| `Lex.JointFeas` | Joint feasibility: one policy for a bundle of promises. |
| `Lex.JointInsuranceLiability` | Insurance ↔ liability on one care-and-insurance model with the choice of payer. |
| `Lex.JointIrrelevance` | What a comparison may leave out: actors irrelevant taken together may be left out of the contract's comparison with risk averaged; actors irrelevant one by one may not, by a counterexample (Articles 7(5)(g), 141(2)). |
| `Lex.JointSociety` | One model of a whole society in which the core's premises, condition HP (human parties), condition AW (animals protected through human concern), a bar on a total ban of animal use (no rule of the Codex) and the conditions of several subject modules hold together. |
| `Lex.JointTaxLabour` | Tax ↔ labour on one hours model: one effective marginal rate. |
| `Lex.JointWitness` | Conditions of fact on which single articles rest hold together in one contract of three humans; that all are insured alike can hold only for a class named in advance, and that transfers cost nothing contradicts the cost of public funds. |
| `Lex.JointWitnessII` | The core joint model at a cost of public funds λ > 1. |
| `Lex.JointWitnessIII` | One model of the whole. |
| `Lex.JointWitnessIV` | One model of the whole, with merged copies acting. |
| `Lex.JointWitnessV` | Limits of the joint model: risk from nature, condition C/L in its intermediate case, the certified office under condition UT, the order of decision. |
| `Lex.JointWitnessVI` | The whole bundle on one model with risk from nature. |
| `Lex.JudicialQueue` | The judicial queue: what a court's record and calendar tell a later rate setter. |
| `Lex.Jurisdiction` | Jurisdiction. |
| `Lex.K13Ident` | AI judges (Article K13): what blind re-decision identifies. |
| `Lex.K56Liberty` | Does a liability rule curtail a liberty? |
| `Lex.KernelChoice` | A wider family of choosers, which also minds unequal prospects or states bad for all, gains only at exact ties and loses rejections; the version used only at ties. |
| `Lex.KillingDeepSplit` | Killing in the model of grave acts (Article 64(1)(c)): prohibition and permission under the order of decision at the floor. |
| `Lex.KillingRegime` | Killing an innocent to save more, judged as a regime (Harris's survival lottery). |
| `Lex.KnownReport` | What a report is worth to a later body that knows how it is made: it serves as well as the count exactly where no report is possible under two counts that call for different courses (Article 37(2)). |
| `Lex.LambdaDerived` | The cost of public funds derived, and a witness for the condition that the law can be paid for (IR). |
| `Lex.LambdaRatios` | The gain/loss ratio of the transfer verdicts. |
| `Lex.LambdaRatiosII` | The gain/loss ratio where the model gives it as a formula. |
| `Lex.LambdaRatiosIII` | Λ ratios III: the shapes, the formula rows, X8 with costly financing, I67's importers. |
| `Lex.LambdaRatiosX8` | Article X8: the band of the bequest verdict and that of `Lex.TaxSchedules`. |
| `Lex.LambdaSize` | The size of λ from its components, and λ as a fixed point of the Codex's own tax system. |
| `Lex.LambdaTC` | Λ as transaction costs. |
| `Lex.LastBestPeriod` | The end of the best period where the yearly gain need not fall, when to end at once, and the bound on the chance that one of several events happens (Articles V16(3), V19, V20, V21(1), V25(3), V167(1), M34(5), M88(2)). |
| `Lex.LastDay` | A last day for a limitation period that is suspended while the offender is out of reach: exactly when it lowers the total loss (Articles K46(2), R24(2)). |
| `Lex.LeakyPair` | Two controls that both leak, with a background chance that nobody comes later: exactly when every chooser prefers the one (Article M89(1), (3)). |
| `Lex.LeakyTransfer` | Every amount of a transfer that costs more than it gives: exactly those up to the one that levels the two sides are justified; compensation for a change, and the part of a clean-up that a polluter may be left to bear (Articles 123(2), M114(2)). |
| `Lex.LeastAudit` | The least checking of a reviewer's filings where a true alarm and a true all-clear may be paid differently (an example of the volumes on design). |
| `Lex.LeastRents` | A menu of cost targets for owners whose costs are their own knowledge: the least rents, and why the targets need only not fall (Article M108(1)). |
| `Lex.LeastShares` | Holders of patents that need each other: when equal parts of the joint profit lose an invention, the least share of each, and how to divide the rest (Article V70(4)). |
| `Lex.LeastTermFirst` | When every chooser prefers that the least term that deters is served before danger decides on release: nobody who loses by it ends lower than the offense leaves a victim, and all they lose is less than the harm averted, counted up to where the lowest of them stood (Article R18(2)). |
| `Lex.Leftovers` | Results left unproved or open elsewhere, proved or settled. |
| `Lex.LeniencyOrder` | The first reporter's payment: which payments of the leniency range the order of decision keeps. |
| `Lex.LevelBetween` | One level between those who gain and those who lose: a protection granted by a lot against the same clause without it, and two channels for one payment (Articles 37(2), V186(1), I1(9)). |
| `Lex.LevelRange` | A range of laws that raises one side and lowers the other, their weighted total rising and then falling: exactly those between the greatest total and the highest lowest level are justified; taxes on bequests, a stolen object returned, equalization between regions (Articles V24(3), X5(9), X8(2), X30(2)). |
| `Lex.LiabilityPayer` | Liability and its payer, and who answers and who pays. |
| `Lex.LifeAndTrial` | Life, liberty and trial, one harm against others from any levels: force that also harms others, retreat, defense on the evidence, false claims, a sting, waiting, removal, conviction whose cost others bear, a term against a fine, several offenses by one act, penal orders, pending charges, the refuge threshold (Articles K40(7), K41(2), R2(2), R4, R25(1), (4), (6), R26(1), R36, R38(5), I16, I17, I84(1), (6), I86). |
| `Lex.LifeMoments` | Life or moments: the unit of partition from AP's rationale. |
| `Lex.LifeRules` | Life, bodily freedom and lasting abuse at any levels: losses against losses, a killing that saves, an attack by status, a bar that protects a ward, harms less grave than those they avert, the ban on torture, and an abuse that entrenches itself (Articles 16(3), 23, 24(6), 32, V156, V188(2), M67(5), M99(5), R19(4), I52, I53, I56). |
| `Lex.LifeRulesModels` | Numbers for `Lex.LifeRules`, and a case in which the ban on torture is not kept although being tortured is the gravest suffering, because the permission alone meets the floor (Article 24). |
| `Lex.LiftNotUnique` | What a ban is compared with, a part of axiom OD (IF): two laws can both free one liberty and keep the rest, and give opposite verdicts on one curtailment, unless all else is held fixed. |
| `Lex.LikeCases` | Several like cases of one party, all won or lost together under precedent or each decided afresh: why the contract leaves both, and which the order of decision keeps (Articles 63, K22(1), K85(3)). |
| `Lex.LikeChances` | One loss between two roles whose holders are as likely to stand at each level: half each beats every other division, the two ends tie, who acts pays, a chance turned into a share, leaving a union with compensation (Articles 106, 141(5)(a), V112(2), V157(2), (3), V158, V163, I25(2)). |
| `Lex.LimitExchanged` | One limit on the feasible laws put in place of others: what stays barred, what is open again, and which verdicts carry over (Articles 14, 23, 64). |
| `Lex.LineAloneFloor` | The deprivation-line example at the sustainable floor. |
| `Lex.LineAloneFloorAudit` | Axiom audit of `Lex.LineAloneFloor`. |
| `Lex.LineageCap` | Caps on the power of a lineage when its copies fail together only in part: two copies, linear and convex harm. |
| `Lex.LineageCapConvex` | Lineage caps under convex harm: a smaller aggregate the utilitarian weakly prefers is weakly preferred by every chooser. |
| `Lex.LineageCapShares` | Lineage caps under convex harm for any number of copies and any joint law of their failures. |
| `Lex.LineageCharter` | The lineage charter (Const. Art. 6(7)). |
| `Lex.LineageDebts` | Several copies' shares in one debt that is older than they are: what the earlier creditors get when it is divided (Article V152(3)). |
| `Lex.LineageNotNegCorr` | Two copies that do not always fail together: a cautious chooser strictly prefers their power split, so counting them as one holder needs full correlation. |
| `Lex.Lineages` | The life events of a lineage (forking, emancipation, merging, deletion, suspension, restoration), the identity of copies for acts, self-ownership and the controller, recusal and benches, and one estate and one grant per lineage. |
| `Lex.LineagesII` | Lineages II: emancipation, lineage estates, the original that runs on, copies under a progressive tax. |
| `Lex.LinesOfForceAndSearch` | When every chooser prefers no search to a search by lot, and lines of force between groups of any size (Const. Article 26; Articles M37, I17(6)). |
| `Lex.Litigation` | Civil litigation, derived from the veil. |
| `Lex.LivesAgainstLives` | Lives taken against lives saved, where chance decides who is carried and who is threatened, and where it does not (Articles 64(7), R28(3), R28(4)). |
| `Lex.LivesAndBirths` | Lives against lives of unequal length, a ban on ending a pregnancy with births counted, one value of a statistical life, and permissions that a ban does not beat (Articles 1(7), 18(2), (3), (6), 19(1), (2), V188(2), M46(3)). |
| `Lex.LivesOfTerms` | Term limits for beings who live through a given number of terms: which limit takes less from them (Article 98(3)). |
| `Lex.LocalTrade` | One ban on a harmless exchange, without the premise that laws can bring about every allocation: the law that lifts it alone is superior as soon as one party gains on average (Articles 43(1), M1(1)). |
| `Lex.LongHorizon` | Superiority as eventual strictness; recurring futures decided by finitely many inequalities; a compact menu on which no law is justified. |
| `Lex.LongRun` | Verification against prohibition for a recurring irreversible hazard. |
| `Lex.LossAversion` | Loss aversion as experienced welfare: what changes. |
| `Lex.LossAversionContract` | Loss aversion in the contract: the felt contract around a status quo. |
| `Lex.LossAversionJoint` | Loss aversion in the one model. |
| `Lex.LossForLoss` | One loss taken to spare another, from any two levels: the three conditions, exact, under which every chooser prefers it; a prompt look at a detention (Article 40(8)). |
| `Lex.LossMadeGood` | A loss made good, moved or spread: when payers may make good what a change costs another, a loss moved to many, who is paid, a cost that income meets, a top-up without a share of the victim (Articles 17(5), V63(4), V64(1), V118(3), X1, M22(2), M64(2), R4(7), R17(3), I87(4)). |
| `Lex.LossesCompared` | One loss against another where those who gain stand no higher than those who lose: only the totals count; cases on handing over, errors of a weapon, lighter sanctions, harm moved to others, and several who pay for one (Articles K67(1), V1(6), V111(1), V131(6), V169(5), V176(4), V183(4), M60(1), M66(3), M115(1), M145, R32(5), I56(1), I78(1), I86). |
| `Lex.LotsByClass` | The lots of a measure that are justified where conduct shifts the chance of need or one being is met more often than another, found by a walk down the losses of the two sides (Articles K2(1), K25(1), K38(1), K45(4), K68(2), K70, K83). |
| `Lex.LotsOfProof` | A lot in place of a burden of proof where one side, or both, cannot judge their own risks: which lots are justified, and when the even one is (Articles K48(1), (4), R32(2)). |
| `Lex.LotsProtective` | Lots between a protective law and another, the floor read on realized laws: the protective law alone (Articles I73, I74 and I76). |
| `Lex.LotsUnjudged` | Lots between two decisions where one side, or neither, can judge its own risks, at any levels and weights, and the floor with a being outside the case (Articles K45, K47, K48(1), (4), R32(2)). |
| `Lex.LowestSpared` | The law that alone guarantees a level, and the law that spares suffering: which of the two the order of decision keeps (Articles 63, M59(3), M68(1), (2)). |
| `Lex.LowestSums` | The sums of the worst off, which every chooser compares, and the points of a line that no other point beats (Articles 54(2), M53(3)). |
| `Lex.MadeGood` | The loss made good as a third law: the act allowed on paying what others lose, a tax or a fund in place of a loss, insurance, and the last day of negotiation (Articles 12(2), 13(4), (7), 15(1), 66(2), 70(6)(f), 78(1), 119(2), 126(2), K56(1), V44(1), V120, V133, V155, V160(8), M19(4), M67(5), R43(2), R47(1), I88(1)). |
| `Lex.Majority` | Deciding between two options. |
| `Lex.MakeGoodOrStop` | Work that harms somebody else as a side effect: the rule "make good, or stop" against no rule and against a ban (Article V47). |
| `Lex.MarketEndsDraws` | The order of decision on two market laws and the draws between them. |
| `Lex.MarketFailures` | Market failures, their least restrictive corrections, and the test for regulation. |
| `Lex.MarketGaps` | Open points of the market chapter: the freedom step where the curtailed being is also protected, home instruction, minimum wage, mergers. |
| `Lex.MarketGapsII` | Open points of the market chapter: the equal split of the largest total, a kind rule against no control, prudence. |
| `Lex.MarketGapsIII` | Open points of the market chapter: self-preferencing by a gatekeeper, a cap's reset and capture, state aid. |
| `Lex.MarketSplitFloor` | The floor at the sustainable level in market splits. |
| `Lex.Markets` | The welfare theorems, and what the veil makes of free markets. |
| `Lex.MatchedTransfers` | Many who give and many who receive: transfers worth at least as much where they arrive, and made only to those who then stand no higher than the giver, are preferred by every chooser (Articles 70(6), V84(2), V115, V153(3), V195(2), R26(4), R28(2)). |
| `Lex.MaximalLotteries` | Maximal lotteries, a way to choose among the laws left that the Codex does not adopt: they exist on every menu and follow a law that wins every pairwise vote, and no rule that follows such a winner can keep its choices on every smaller menu once majorities run in a circle. |
| `Lex.MaximalLotteriesModels` | Maximal lotteries on the choice-consistency witnesses CE3 and X3. |
| `Lex.MeansAgainstAttack` | Force on a being that may be innocent, lives against lives, notice before force, milder means before the surer one, and arms deposited (Articles 23(1), 27(1), R25(1), (2), I16(3), I52(4)). |
| `Lex.MeasureLevels` | A measure on uncertain evidence, no draw on the menu, the target and the protected being starting at different levels: when ordering it or not ordering it is superior, and what the order of decision keeps where the choosers split (Article K2(1)). |
| `Lex.MenuModels` | The order of decision on a menu of many laws, and suffering beyond goods. |
| `Lex.MenuRemoval` | What survives when laws are taken off the menu: a justified law stays justified and, where no rejected law is revived, keeps the tests it passed; yet a law the removal did not touch can lose its permission (Articles 23, 63). |
| `Lex.MenuReturns` | A law that returns when a third law joins: one example under all four tests and every lottery among the laws (Articles 63, 141). |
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
| `Lex.Migrate.DerivedRMXIIW` | `Lex.DerivedRMXII`'s transfer result at cost λ: it fails above 1 wherever the split needs a transfer. |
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
| `Lex.Migrate.InsuranceW` | `Lex.Insurance`'s transfers verdicts at cost λ, one of them only state by state. |
| `Lex.Migrate.IntermediariesW` | `Lex.Intermediaries`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.LineagesW` | `Lex.Lineages`' transfers verdict at cost λ. |
| `Lex.Migrate.LitigationW` | `Lex.Litigation`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.MarketFailuresTUW` | `Lex.MarketFailures`' `TU` verdicts at cost λ. |
| `Lex.Migrate.MarketFailuresW` | `Lex.MarketFailures`' transfer verdicts at cost λ. |
| `Lex.Migrate.MarketGapsIIIW` | `Lex.MarketGapsIII`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.MarketGapsIIW` | `Lex.MarketGapsII`'s transfers verdict at cost λ: it fails unless a law itself splits the largest total equally. |
| `Lex.Migrate.NydMxiMarketsW` | `Lex.NydMxiMarkets`' transfers verdicts at cost λ: they fail unless a law itself splits the largest total equally. |
| `Lex.Migrate.ObligationsW` | `Lex.Obligations`' "given transfers" verdicts in the within-reach form at the cost of public funds λ. |
| `Lex.Migrate.PolitiesSignsW` | Secession and veto at cost λ, where all of the part gain by the secession and all of the remainder lose. |
| `Lex.Migrate.PolitiesW` | `Lex.Polities`' transfer verdicts at cost λ. |
| `Lex.Migrate.PremisesW` | The other unbounded conditions at cost λ: `TU`, `Shareable`, `Redistributable`. |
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
| `Lex.MinCascade` | How much of the order of decision is the contract's own verdict: a test changes nothing exactly where all justified laws pass it or all fail it, and otherwise it decides some pair of laws; and of two laws that each pass a test the other fails, both are kept. |
| `Lex.MinCascadeModels` | Worlds for `Lex.MinCascade`: what does not reduce. |
| `Lex.MinChoices` | Stipulated choices removed by derivation. |
| `Lex.MinChoosers` | The chooser family and the unanimity rule, put to a veil that also hides one's own attitude to risk. |
| `Lex.MinChoosersCore` | The attitude veil in the core's own terms. |
| `Lex.MinPremises` | Fewer conditions: merges and derivations of the residual conditions about the world. |
| `Lex.MinimaxRegret` | Minimax regret and the contract's rejection rule. |
| `Lex.MissingRegister` | The missing register: what lists of entries can and cannot establish; displacement, deterrence, checks by lot, a grant limit. |
| `Lex.MisuseConduct` | Misuse re-coded as conduct in the closed models of the catastrophe and long-run families. |
| `Lex.MisuseConductAI` | The AIGovernance release model with misuse re-coded as conduct. |
| `Lex.MisuseConductConc` | The concentration model with the abuse of power re-coded as the holder's conduct. |
| `Lex.MixedOddsChecks` | Conduct that changes the odds of a valid claim, and who pays for a check. |
| `Lex.Model` | A first small society in which every condition of the core's contract holds, with a law that keeps each of its eight principles and one that breaks each. |
| `Lex.ModelCertify` | The veil's test across admitted models of the world when no probability over them is agreed (Article 140(3)). |
| `Lex.ModelFormerRules` | In the core's consistency model the order of decision and the majority vote after it keep exactly the good law, whether three rules are ranked above the contract, which the Codex does not do, or none. |
| `Lex.ModelPriors` | Certified across unresolved models exactly when superior at every prior that gives each model some weight; what fails without that premise; a law beaten at every prior with no one law certified over it. |
| `Lex.MoneyCross` | Two laws that move money and curtail nothing, the choosers split, rights alike: every case of the suffering test decided, the floor at the higher of the two guarantees. |
| `Lex.MonopolyOD` | One regulated producer or many: the order of decision keeps the many producers alone at every floor (Articles 63, 72, M10). |
| `Lex.MoreComparisons` | Short comparisons on body, liberty and the courts, among them blood by compulsion or for a price, confining one who will not isolate, a transfer to ill-treatment, a judgment that binds only those heard, a judge paid by an owner, and a draw or an auction (Articles 7(1)(d), 23, K5, K11, K12(4), K49(1), K84(4), V13(1), V51(2), V57, V191(1), M35, M99(5), R1(6), R54(6), I65, I76(1)). |
| `Lex.MovePair` | One side gains and one side loses: the exact condition under which every chooser weakly prefers the move, with uses for fraud and duress, liability for a risk, rescue, a controller's share and support after a union (Articles V24(3), V40, V45(3), V47(5), V88(4), V120(6), V122(2), V159(2), V179(2)). |
| `Lex.NIProjection` | Condition NI replaced by a definition. |
| `Lex.NIProjectionCases` | The decomposition of `Lex.NIProjection` applied to two verdicts of the bottleneck models under AP_G. |
| `Lex.NRSPremise` | Whether it could be a premise of fact, rather than part of an axiom, that no chooser behind the veil prefers a pure added risk. |
| `Lex.NVLowStakes` | Condition NV as a theorem at low stakes, and from a long enough record without a success that speaks for the class; condition SEC at low stakes. |
| `Lex.NYDCivilContracts` | Civil chapter, contract and property: items that needed a proof, proved here. |
| `Lex.NYDCivilG3` | Civil chapter: the conditions that ask something of the states in which an actor is good, under premise G3. |
| `Lex.NYDCivilMixed` | Civil chapter, Articles V57 and V191: mixed collisions outside the conditions of `JointWitnessIII.Mixed.share_rule`. |
| `Lex.NYDCivilTorts` | Civil chapter, liability: items that needed a proof, proved here. |
| `Lex.NYDConstMenu` | Chapter 1: exact conditions for what survives over the whole menu and through the former cascade. |
| `Lex.NYDConstPair` | The abstract pair-exchange theorems under AP_G with mixed risk. |
| `Lex.NYDConstRest` | Chapter 1: relief in the suffering test, accruals after a foreseeable reform, entrenchment (Articles 130, 134(1)). |
| `Lex.NYDConstUses` | The breakpoints of two animal uses under condition AWM (Const. Arts. 1(6)(b), 28(4)). |
| `Lex.NYDLimitsAnimals` | Judged by the contract, with no limit on the laws compared: a total ban on animal use as a function of the animal weight and the measured changes per being. |
| `Lex.NYDLimitsBurden` | Judged by the contract, with no limit on the laws compared: the burden of persuasion on a justifying defence, as a function of the further killings an acquittal invites. |
| `Lex.NamedRival` | A named rival: when a defeat in every completion of a record can be acted on. |
| `Lex.NationalSecurity` | State secrecy and classification, secrets in court and secret courts, military justice, investment screening and emergency economic powers, derived from the veil. |
| `Lex.NatureFreeOrder` | Where nature moves no capable being's welfare under any feasible law, nor its suffering under a justified one, the order of decision with nature's risks averaged equals the order read ex post; so too on a menu given in advance, where nature moves neither under its laws and none of them passes the equal-rights test under the averaged reading only. |
| `Lex.NatureRiskTies` | The order of decision run on the AP_G ties of natural-risk insurance. |
| `Lex.NetSize` | The size of the social net, where each being has one best size: the contract leaves every size from the least of these to the greatest. |
| `Lex.NeverCreatedLevel` | The level of a life never created follows from what welfare counts. |
| `Lex.NewLow` | A law that puts some being below every level the other law leaves to those it changes is refused by some chooser; so checks paid for by those they protect do not beat the law without them where in some case all of them fail (Articles 67(2), I17, I19, I33, I43, I45). |
| `Lex.NoChoice.CivCrim` | The least fine that deters also an offender exactly as well off either way (Article R4(8)). |
| `Lex.NoChoice.ConstA` | No choice left on three points: the onset of standing, a ban of animal use as such, consent to a union. |
| `Lex.NoChoice.ConstB` | The logic of a premise replaced by its admitted models (Const. Art. 140(7)). |
| `Lex.NoChoice.Courts` | Courts (Chapter 2): clauses that leave no choice, derived or shown idle. |
| `Lex.NoChoice.Markets` | The only reading of "a ban as such" of animal use that never changes the contract's verdict. |
| `Lex.NoChoice.TaxIntl` | Three small models for Chapters 6 and 7: two laws under dominance, a law one chooser likes best, a victims' fund at cost λ. |
| `Lex.NoForceTie` | Force against no force at equal stakes, where no force is the curtailing law (Article I17(6)): what the floor decides. |
| `Lex.NoGap` | The values of a rate or of a chance that no other value beats run without a gap, where what each is worth to every chooser is concave; a levy by lot on payers charged in many cases (Articles 63, V186(1)(b)). |
| `Lex.NoLossRows` | 28 clauses whose proofs name no loser: the loss to be compensated, and for which λ the verdict holds. |
| `Lex.NoProperty` | Property in a being as a limit on the feasible laws: no law makes a being with standing the property of another. It states what property is (what it means to own a human, Article 23(3) says, and more widely), and proves what the limit changes, what it leaves and what it costs. For humans it is part of axiom BL, in the definition "Possible laws": chosen, not a result of the contract (Articles 14(1), 23(1), 61(3), 64(1), V45(2), V114(1)). |
| `Lex.NoSplit` | Two laws on which the choosers do not split. |
| `Lex.NrsDrop` | What the veil's verdicts become when choosers that prefer a pure added risk are admitted too. |
| `Lex.NydFinal` | Four clauses: accruals after a foreseeable reform, entrenchment, a narrower rule in place of targeting combatants by status, the publicly paid appeal of right. |
| `Lex.NydKrCourts` | Results for Chapter 2 (Courts), Articles K48(5), K72(3), K77. |
| `Lex.NydKrCriminal` | Results for Chapter 4 (Criminal), among them Article R4(6). |
| `Lex.NydMxiIntl` | Results for Chapter 7, Articles I2(7), I3, I11, I33(3), I67. |
| `Lex.NydMxiMarkets` | Results for Chapter 5, Articles M12(1), M22, M73, M78, M96(1), M108(1). |
| `Lex.NydMxiTax` | Results for Chapter 6, Articles X5(4), X8(2), X12(1). |
| `Lex.NydMxiWelfare` | Results for Chapter 5, part two: among them markets after a redistribution (Article M1(2)), extinction, a renewable stock. |
| `Lex.NydVatCost` | The instruments that tax final consumption, compared with compliance, administration and enforcement costs (Article X14(2)). |
| `Lex.ODOrderIdle` | The order in which the four tests of axiom OD are listed changes no verdict. |
| `Lex.Obligations` | Agency, unjust enrichment, rescue. |
| `Lex.OfficeAndContest` | Removal of one who may harm others, a bar on one who has power over a being in custody, a small sure loss against a contest, a sanction announced beforehand, and when two laws split the choosers (Articles 16, 24, 31, 32, R7, R41(2), R56(1), I13(1)). |
| `Lex.OfficeWorthMore` | A standard for reelection where the office is worth more to its holder than all that can be taken: exactly when the governed lose nothing, and the least loss otherwise (Article 91(4)). |
| `Lex.OneForMany` | One being taken for others who each lose less: never every chooser's, however many it spares, and the exact line at which the ban is; a present gain against a loss to every later generation; a sure cost against a loss in bad states (Articles 17, 23, M22(2), M25, M27, I13(1), I26(3)). |
| `Lex.OneGainsOneLoses` | One side gains and the other loses: the exact condition under which every chooser prefers the change, for any numbers and standings (Articles 10(3), 13(5), V44(1), V153(3), V186(2), V188(1), V195, V198(1), M46(3), I35(1)). |
| `Lex.OneHarm` | One harm against any losses that avert it, in any events and from any levels: finitely many levels decide between two laws, the exact rule where all start at one level, and a third law or a further victim (used by many modules on life, trial and protection). |
| `Lex.OneLineCases` | Statements of a few lines that articles rely on: a schedule that leaves the needy at the line, compensation for detention, a forced share, the quorum bound by votes, solicitation, a leader who can hold on longer, observed care (Articles 28(4), 40, 76(2), K1(1), V183(2), X29(6), M25, M26(6), M41(2), R12(3), R20, I10(1)). |
| `Lex.OneLossForAll` | One loss for all against losses that differ, from one level: when every chooser prefers it, and a tax in place of convictions without proof (Articles R3(4), R7). |
| `Lex.OneMenu` | One menu, the universe of complete legal orders: the ranking it gives, and when that agrees with the choice on every smaller menu. |
| `Lex.OneMenuModels` | One menu: the universe ranking on the choice-consistency witnesses. |
| `Lex.OneOffKilling` | The one-off killing as a standing permission. |
| `Lex.OneOrder` | One order of beings for several goods, each in turn taking what it ranks highest: no being gains by a false list, no other division helps one and harms none, a good given up goes down the order, and the same list has the same chances (Articles 8(4), (5), M118(3)). |
| `Lex.OneQuantity` | Laws that differ in one quantity: when a little more, or a little less, is better for every chooser, and which values are justified where the levels beside them run on straight lines (Articles 63, K2(1)). |
| `Lex.OneRival` | Whether one and the same rival law must win on every believable account of the facts, and what is done with two laws that are worth the same on all (Articles 1, 12). |
| `Lex.OneRuleForForce` | One rule for deadly force for all: when a ban that asks who stands near is left by the contract, when deaths alone decide between laws, and what the four tests then keep, on the conditions listed (Articles R25, R28). |
| `Lex.OneScale` | Adding the welfare of different beings needs one common scale for all, and nothing more: only a change of zero and unit common to all leaves every verdict as it is (Articles 1, 7). |
| `Lex.OneSetOfModels` | With one set of admitted models for all laws in hand some law is always left; with a set of its own for each pair three laws can beat one another in a ring (Articles 1(5), 140). |
| `Lex.OneStandard` | Which standard of proof the order of decision keeps where the sentence is no deeper than the crime: the one that convicts exactly where the total loss falls, alone where the sentence is suffering as the crime is, and beside a laxer one where it takes goods and freedom only (Articles 40(4), R3(4), (5)). |
| `Lex.OneSuffering` | Which lots of a measure on uncertain evidence the order of decision keeps, according to which of the two losses, the target's or the harm averted, is suffering (Articles 8(3), 26(4), K2(1), K25). |
| `Lex.OpenReleaseRecurs` | Controlled access and prohibition superior to open release where catastrophes recur, a weaker condition than a fixed least chance in each period. |
| `Lex.OrderInForce` | The order of decision with the freedom test read on what laws do, over one model and over a family of admitted models, each test then read across all of them together (Articles 1(7), 12(3), 63(1), (2), 140(6), (7)). |
| `Lex.OrderOnForce` | The order of decision between allowing force against an attack and banning it (Article 20). |
| `Lex.OrderOnSplits` | The order of decision run on three splits. |
| `Lex.OrderWeights` | The dominance step as the winners of some positive weighting of the tests; conflict is local to a pair. |
| `Lex.OrdinalSuffering` | Comparing suffering without amounts. |
| `Lex.OrdinalSufferingWitness` | Concrete contracts for the I13 example: two completions of one record, and the settlement at its own sustainable level. |
| `Lex.Organs` | The organs of the polity. |
| `Lex.OrgansII` | Clemency and pardon; legislative inquiry. |
| `Lex.OutsiderFloor` | The sustainable level where some being is left alike by every law of a menu: a law that lowers others, but not below that being, still meets it; a dividend per being against one per lineage (Articles M57(2), X39(1), X51(1)). |
| `Lex.OwnRiskByRisk` | Own risks averaged risk by risk, only where the being can judge that risk itself; the older form, one ability for life, is the special case. |
| `Lex.Ownership` | Laws under which a being is property, a paid seller included. Where some bad owner leaves that being below a level from under which neither the price nor the holding lifts anybody, the order of decision keeps such a law only beside one without ownership, and keeps none where each fails the freedom or the equal-rights test and the laws without ownership pass both. |
| `Lex.PaidInstead` | Relief and support as the third law: a wait with relief, a ward without a directive, a pause on request, support in place of a request to die, and an agreement to die withdrawn (Articles 14(4), 17(2), (5), (7), V166(5), R30(6)). |
| `Lex.PairByFreedom` | The order of decision between two laws when the results of the tests are given: one law alone passes the freedom test; when the floor cannot upset the suffering test; relief that fails; support kept (Articles 21, 58(2), 132(4), K14 to K16, K26, K38, K77, V62(4), V84(2), V150, V162(1), V181, V194(5), M63(2)). |
| `Lex.PairKept` | Two laws that tie on the equal-rights test: which of them the order of decision keeps, with uses for sanctions, relief from a measure, a measure on uncertain evidence and insurance pools (Articles 87(4), K2(1), R45(5), M39(2), M99(4)). |
| `Lex.PairModels` | The order of decision on two laws, from what the laws do. |
| `Lex.PairResults` | Two laws: a law that passes a test the other fails is kept; where each passes one the other fails, both are. |
| `Lex.PairRule` | The pair rule: two laws with crossing test results, on the menu of the two and on a larger menu. |
| `Lex.PairSpecified` | Two laws whose rights are given alike: the order of decision without "the same rights and power". |
| `Lex.PairsAcrossModels` | Two laws that several believable accounts of the facts judge differently, each test being read across all of these accounts together: when a permission stays, and when the ban stays beside it (Const. Articles 7 and 19(2)). |
| `Lex.PanelAgainstOne` | One holder of a power against a panel in which one bad member can already do a part of the harm: the exact condition for any joint chances, with and without a cost, and enough of several consents (Articles 67, 104, 105, M37(1), (3)). |
| `Lex.PanelParties` | Joint draws of the panels of three courts: whose risk a complete lottery of the third court bounds, and whose it does not (Article K8). |
| `Lex.Panels` | Panels drawn by lot for concurrent cases. |
| `Lex.PanelsGeneral` | Panels drawn by lot: general results. |
| `Lex.PanelsJoint` | Which joint lottery of concurrent panels the contract keeps. |
| `Lex.ParameterBounds` | Exact bounds of the derived numbers over their admitted ranges. |
| `Lex.PartialResponse` | The standard of reelection where meeting it raises the chance of reelection only in part (Article 91(4)). |
| `Lex.PartsOfTheRest` | How much of the rest of a harm of the past the being that caused it may bear, at any standing and any cost of the fund (Article M114(2)). |
| `Lex.PassageAndLosers` | Compensation of a part of the loss, which only makes a measure likelier to pass: where full compensation would cost at least what the measure gains, it raises what the losers can expect to lose wherever it raises the total; and a move paid for out of its gain (Articles M45(3), I88(1)). |
| `Lex.PassingBan` | A ban that passes the freedom test and alone meets the floor, against a permission with the larger expected total and tied on rights: it is kept alone, except beside a permission whose lottery of suffering is superior. And a gain that does not cover its loss gives a law no immunity from the contract (Articles 24(5), 24(6), 64(1), 123(2), R25(5), M120). |
| `Lex.PaternalismInfo` | Hard paternalism and information: what "the adult knows more about itself" derives. |
| `Lex.PatternLots` | Lots where the losses differ with who acts badly: a lot is justified exactly where no small change of its chance is better level by level; the lots left for the search of a group and for a bar against a permission (Articles 8(3), 26(4), K25(1), R28(4)). |
| `Lex.PayerFacts` | Who pays for a register, a reward, a release or an appeal, and what they get for it (Articles K15(2), K72(2), V120(5), V123(1), V124(2), V170(3), V190(1)). |
| `Lex.PayersFloor` | A precaution that others pay for: that they stand higher on average is enough for the contract but not for the floor, which is read in every state (Articles 5(12), 39(1), 41(2), (4), 63). |
| `Lex.PaymentLots` | A duty to create a being, a paid creation and the liberty, with every lot between them: what the order of decision keeps (Article 18(3)). |
| `Lex.Peace` | Non-intervention and its limits, self-defence of a polity, the causes of war and their remedies, the credibility of collective security under the caps on force, and economic sanctions. |
| `Lex.PenalOrdersChildSupport` | Penal orders carry the conviction's stigma, and child support paid by several parents. |
| `Lex.PermitOD` | The order of decision run on a split: the delegation model. |
| `Lex.PersonalRights` | Dignity as rules against standards under G; life and the integrity of body and substrate; torture; slavery and forced labour; conscience and neutrality; mental integrity; assembly and association; end of life; abuse of rights and forfeiture; the liberal paradox. |
| `Lex.PlainIndifferent` | Two laws every chooser values alike, neither curtailing, rights alike: the floor alone decides. |
| `Lex.Policing` | Search and the warrant, thresholds of suspicion for each measure, mass surveillance and the data it gathers, force by officials (necessity, recording, review), entrapment, interrogation without coercion, robots using force in policing, and strikes by the police. |
| `Lex.Polities` | The formation, size, borders and membership of polities, the right to leave, and fiscal federalism. |
| `Lex.Population` | Copy counts, the veil over variable populations, population principles, procreative and creative liberty, no creation below the floor, and abortion. |
| `Lex.PrecautionHighStart` | A measure on uncertain evidence whose beneficiary starts below the one who bears it by at least its cost, where it costs more than it averts on average (Article K2(1)): which draws are kept. |
| `Lex.PremiseBreakpointsII` | The breakpoints of the conditions, second part: harm by share of a capability, malice, the capital of banks, the standard of proof with deterrence. |
| `Lex.PremiseFacts` | The named premises and conditions checked against evidence. |
| `Lex.PremiseFactsII` | The named premises and conditions checked against evidence, second pass. |
| `Lex.PremiseUT` | The ban on torture to obtain information, derived under condition UT (such torture is unreliable); what Article 24 prints does not wait for it. |
| `Lex.PremisesDerived` | Proposed conditions about the world, derived where possible. |
| `Lex.PriceLevel` | How far a price or a wage set with market power is corrected where transfers between the groups are costly: one best level, kept alone where the other tests tie and no other being stands lower; and the levels left without transfers (Articles M6(1), M65(2), V169(1)). |
| `Lex.PriceOfProof` | The price of proof: evidence that shares a source, common rules, the timing of draws, and paid records. |
| `Lex.ProcedureContract` | The contract applied to the procedures by which a polity chooses among the laws left: majority by standing between two laws of equal stakes, a quota where the stakes differ, and with three laws the winner of every pairwise vote can be rejected. |
| `Lex.ProcedureContractCore` | The contract applied to procedures, on the core's own objects. |
| `Lex.ProcedureError` | Procedure by error cost, judged as a regime. |
| `Lex.Profession` | The duties of counsel and the regulation of legal services, AI included. |
| `Lex.Property` | Property, the commons, Coase, environmental trusteeship, takings, data. |
| `Lex.PropertyII` | Original acquisition, finders, good-faith purchase, registries, adverse possession, servitudes and the dead hand, zoning, tenancy, congestion charges. |
| `Lex.ProportionOfForce` | Where the proportion between force and attack comes from: the people hit by mistake, on a pretext or not free, whose losses count in full (Article 20). |
| `Lex.Proportionality` | P2, the principle of proportionality, and sanctions proportional to harm. |
| `Lex.ProtectionsThatCost` | Protections that others pay for: an order for a child, a standard at work, waiting for the facts before a protection is lowered (Articles V164(1), M68; Const. Article 60(8)). |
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
| `Lex.QuorumForAnySeats` | How large a quorum must be, for any number of seats and of bad seats: that one use at most passes, and that the good can fill it (Article M37). |
| `Lex.QuorumOperators` | A bottleneck operated by a quorum of independent operators. |
| `Lex.QuorumOverlap` | Which quorums of N operators, f of them bad, let no two conflicting uses pass and cannot be blocked: some quorum does both exactly where N is at least 3f + 1 (Article M37(1), (3)). |
| `Lex.QuorumSize` | What a higher quorum protects and what it costs: which quorums the contract keeps; a bench grows at most with the logarithm of the stake. |
| `Lex.QuotaToWVote` | The quota vote with equal standing (condition Q) is a case of the weighted vote (condition WV). |
| `Lex.RangeInteriors` | Interiors of four printed ranges (K25(1), K56(1), M114(2), I2(7)) and of the durability band (0, 2/3]: which points the order of decision keeps. |
| `Lex.RangesCivil` | Ranges and general cases for the Civil Code. |
| `Lex.RangesThreshold` | The ends of the permitted range of a threshold on the chance of guilt, in the trial-rule model. |
| `Lex.RankFree` | The contradictions the removal of the paternalism rank left open, derived without it. |
| `Lex.RankedRules` | Three rules that a list of rules above the contract might hold, none of which the Codex ranks (against torture, hard paternalism and irreversible surrender, and killing an innocent as a means; for humans, axiom BL now bars the last, and torture as a punishment or of somebody who only knows something), derived from the veil for every chooser under named conditions, with the models that mark where each derivation fails. |
| `Lex.ReadingsDerived` | Four readings of words shown to be definitions, theorems or a condition. |
| `Lex.ReassignUpdate` | Condition R on reassigning a task between levels of government: two of its fields hold by definition. |
| `Lex.ReciprocalRescue` | The two forms of the reciprocity condition are one; equal chances in easy rescue follow from equal standing. |
| `Lex.ReciprocalRoles` | Reciprocal roles drawn by nature, in a model that meets every condition of the core, and the civil articles they decide. |
| `Lex.ReciprocityBands` | Reciprocal risk from a common start gives alike starts; two exposure bands in place of one exposure relation. |
| `Lex.Recomparison` | Rejected laws as parts of case lots, and when a law may be left out of the search. |
| `Lex.RecordsAndActs` | A fuller record never raises the least loss a court can expect; many acts whose harms add up more than in proportion; for a being liable where another precaution would have saved more than it costs, the cheapest precaution is the efficient one; needs met in money; an allowance and a tax; a floor that no being attains (Articles 16, 126, 127, 130(7), K54(3), V54, M64(3), M94(1), R47(1)). |
| `Lex.Recount` | The suffering test does not count copies: how many copies of a lineage there are changes none of its verdicts where they fare, suffer and consent alike. |
| `Lex.RecountAPG` | Two societies that differ only in how many copies the lineages have get the same answers from the contract and the suffering test with nature's risks averaged, if conduct tells corresponding states apart alike in both and all copies of a lineage, or none, can judge their own risks. |
| `Lex.Rectification` | Rectification of past injustice, indigenous peoples, transitional justice. |
| `Lex.RecurringMenus` | A justified law on a compact menu whose laws' futures recur alike; improvements no single threshold chooser sees at every horizon. |
| `Lex.ReferencePoint` | Which reference point condition LA may use. |
| `Lex.ReferencePointTyped` | The reference-point results with κ per being. |
| `Lex.RegCivil` | Civil chapter: choices settled by derivation. |
| `Lex.RegCivilRanges` | Civil chapter: the derived ranges. |
| `Lex.RegimeDraws` | Fixed rules compared without draws between them. |
| `Lex.RegimeDraws2` | Two laws that split the choosers, compared without draws made when the law is made. |
| `Lex.RegressiveAPG` | The regressive check read ex ante in the model of two offices: the order of decision keeps the unchecked law alone. |
| `Lex.Regulation` | How offices make rules and decide on single beings, and when courts review them. |
| `Lex.RegulationMenu` | The band of Article M3 for any menu of feasible laws. |
| `Lex.ReleaseThenAward` | Release first and then an award that others pay, against a sanction that cannot be undone (Articles R20(1), K18(3)). |
| `Lex.ReliefKept` | A measure with relief for one who loses by it against the same measure without it, where whoever is worse off by the relief ends no lower than the one relieved and both laws pass the freedom test and tie on rights: the first is always justified and kept; and when the second is kept beside it (Article M99(4)). |
| `Lex.Remedies` | Interim relief, protection orders, coercive enforcement of non-money orders, contempt, and declaratory relief. |
| `Lex.Repair` | Repair in time: how much equipment a timely report saves. |
| `Lex.RepairGame` | Repair in time: the value of the game with permanent and movable units. |
| `Lex.RepeatedChecks` | Checks without suspicion drawn by lot, where one being is checked many times: the greatest justified chance falls with the number of checks; unequal numbers of checks; the search of a group (Articles 1(2), 7(5), 26(4), K2(1), K25(1), (4)). |
| `Lex.Representation` | The beings who hold positions behind the veil but cannot vote. |
| `Lex.RescueRefusal` | The refusal of rescue (Civil V120(4)) as a regime. |
| `Lex.ResidenceCopies` | How far a lineage's copying can move a vote in an electorate drawn by residence. |
| `Lex.ResidueCivil` | The civil residue after step 1, derived as regimes. |
| `Lex.ResidueMarkets` | The markets residue after step 1, judged as regimes. |
| `Lex.ResidueOrder` | What the suffering test leaves to the vote: over a class of cases judged before the roles are known, the head count agrees with the larger expected total, a tie is a fair draw, and an animal weighs in the test at its standing. |
| `Lex.ResidueRules` | Cases that seemed to need a rule above the contract or a domain limit (a debtor who cannot pay, a total ban on animal use, final decisions without appeal, the burden on a justifying defense, torture as a sanction, degrading treatment with consent), judged as regimes and not as single cases; a ranked rule changes nothing where every law it excludes is beaten by one it keeps. |
| `Lex.ResidueRules2` | Other mathematical approaches to two items `Lex.ResidueRules` left open. |
| `Lex.ResiduesBar` | What two settings leave open: the level of the bar on the evidence, which the definition "Believable account" (TE) sets, and the horizon clause of axiom CW (UH), under which two laws that differ for infinitely many beings can both stand, neither being better. |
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
| `Lex.RivalChanges` | A law can be rejected in every admitted family of attitudes to risk although no single rival rejects it in all of them; the exact condition for one rival (volume 0, chapter 3). |
| `Lex.RobustJudgment` | A unique judgment without a unique law: robust conclusions across the kept laws and admitted findings. |
| `Lex.Robustness` | Comparisons with a sure baseline, the limits of clean records, the largest objection and how error moves it, the scale of welfare, and ranges of weights. |
| `Lex.RosterScope` | Who is counted, and where: rosters per pair of laws, current shares, branch weights, local vote weight, seatless lists. |
| `Lex.RuleResidues` | With the deepest loss on its side a ranked ban is never beaten and only settles a split; a ranked rule set aside only in the cases in which it cannot be met; a limit on the menu is not a tie-break. |
| `Lex.RulesAbove` | How far three rules that could be ranked above the contract (paternalism, torture, killing an innocent) and the domain limits can be minimised. |
| `Lex.RulesPresumptions` | Rules, presumptions and forms judged as regimes. |
| `Lex.SMktSuffTop` | The costly two-group menu where only the equalizing law of the better form need pass the suffering test. |
| `Lex.SameChances` | A sum divided between two beings of unequal standing whose levels are uncertain: which shares are left where both have the same chance of each level (Articles 6(3), V115(3)). |
| `Lex.SanctionCost` | Torture as a sanction, which axiom BL bars at every stake, against a reversible sanction that costs others something: what the contract alone would say. When the reversible one is superior, and a condition, enough but not always needed, under which no justified law permits torture as a sanction; examples show that the result can fail without its bound on the cost or on the level of those who pay (Articles 24, 64(1), R20). |
| `Lex.SanctionLeft` | The part of a sanction that no act escapes changes no conduct, and the law without it is superior where nobody receives what it takes (Article 4(1), (3)). |
| `Lex.Sanctions` | The law of sanctions, derived from the veil. |
| `Lex.ScaleConstitutive` | Comparability is constitutive of the veil's cross-being verdicts. |
| `Lex.ScaleKinds` | Which comparability of welfare the veil's verdicts use, kind by kind. |
| `Lex.ScaleRanges` | The welfare scale as an admitted range, grounded in extended preferences. |
| `Lex.ScaleRobust` | The common welfare scale as a measured sensitivity. |
| `Lex.ScarceLots` | A good that cannot be divided, among claimants of equal standing to whom it is worth the same: with risk averaged the lot that levels their prospects is superior to every other; read ex post, every chooser weakly prefers giving it to the lower of two to every lot (Articles 8(4), 9(3), 106(2), M97(4), (5), M118(3)). |
| `Lex.ScheduleConverse` | Two laws compared in suffering under every deprivation schedule: a certificate that proves the first no worse exists exactly where no schedule and no chooser object (Articles 1(6), 63(2)). |
| `Lex.ScheduleCover` | How many amounts a schedule needs to serve every efficiency of a range above 1/3: the known bound is exact (Article X29(5)). |
| `Lex.SearchesByLot` | Searching each being by a fair lot of its own, between searching everybody and searching nobody: which chances the order of decision keeps (Articles 26(4), K27(1), K29(1)). |
| `Lex.SecDread` | Condition SEC with dread on both sides: exactly when the ban survives, and where the regime is superior. |
| `Lex.SecondGrounds` | For bans on torture and on using another's body: grounds in the contract beside the one fact a derivation of each used, and where there is none. The bans stand as printed without them. |
| `Lex.SecondGroundsRefusal` | The freedom test on refusal of rescue (Article V120(4)): it keeps the refusal alone, the compulsion alone or, in a band as wide as the rescuers' cost, both. |
| `Lex.SecondLook` | A further check before a verdict, its own cost not counted, never loses in total and gains exactly where it can change the verdict; what it is worth; lay members when years differ; disclosure by counsel; waiting for the first forum (Articles K12(1), K32(2), K36(1), (8), R54(2), I81(2)). |
| `Lex.Securities` | Securities markets, takeovers, run-prone non-banks and cross-border bank resolution. |
| `Lex.SecuritiesII` | Private enforcement of securities law, offerings and exemptions, auditors, funds and pension plans, derivatives and market infrastructure. |
| `Lex.SettledFamilies` | Families of clauses that the contract alone seemed to leave open, each settled by one general theorem. |
| `Lex.SettledReadings` | Readings the derivation settles. |
| `Lex.SettlementUse` | A settlement in place of a taking: when some law that the contract leaves lifts both sides, whatever part of the settlement is used (Article I13(3)). |
| `Lex.ShareHeld` | The best division of a power among copies that are not alike: the one under which each copy is among the bad ones with a chance equal to the share the bad ones hold, exact for a proportional harm (Articles V102(4), M9(3)). |
| `Lex.ShareOfTheUnfree` | How many attackers are not free: when a doubt about that share changes the answer, and what the order of decision then keeps (Articles 23, R25, R26). |
| `Lex.ShareSchedule` | The least number of amounts, fixed beforehand, that serve every share of a range above 1/3, and one amount for each reading where the share is read with an error (Article X29(4), (5)). |
| `Lex.SharesGain` | A local, bounded transfers premise (`Contract.SharesGain`) in place of the global, unbounded one, with a model where only the local one holds. |
| `Lex.ShiftLotOrder` | A loss shifted at a cost, by lot case by case (Articles I73(1), I74(1) and I76(3)): the lots left, and that the protective law is kept alone. |
| `Lex.ShortList` | The short list: when a smaller menu gives the same verdicts. |
| `Lex.ShortestTerm` | The shortest term of office where the abuse is suffering, and where elections deprive (Article 91(6)). |
| `Lex.Shortfall` | Who bears the shortfall: pooled transfers, a prepaid inquiry, and related designs. |
| `Lex.SideAgainstSide` | One side against another read level by level: the smaller side pays where it stands no lower at any level; averages are not enough; a protection paid from a fund (Articles 67(1), 137(4), V163, M97(7), M99(5), M138(2)). |
| `Lex.SilenceAndOffenses` | The right to silence where it also changes which offenses are committed: each fall in chance counted at what it costs its victim (Article K39(1)). |
| `Lex.SilenceRefusal` | When an office's silence counts as a refusal, the last day on which a review still helps, and when the day of handing in counts (Articles 41(1), (8), 145(4)). |
| `Lex.Simplicity` | Simplicity of the law, derived from the veil as a corollary of efficiency (P6). |
| `Lex.SingletonsII` | Small singletons II. |
| `Lex.SmallComparisons` | Short comparisons, one for each article that asks: insurance against the dearer precaution, approval of a settlement, one judge or three for cases of any kind, a share of illegal finds, a claim on office paid by the loser, small lots, an errant check (Articles 14(4), 70(2), 87, 89, 99(2), 136(2), K8, K53(4), K56(1), K57(2), K62(3), K85(3), V94(2), M43(2)). |
| `Lex.SmallTable` | A contract built from a small table of welfare (five beings, three states), in which examples of many other modules are stated. |
| `Lex.SmallerFoundation` | Which sentences of the foundations follow from others, on finite tables of beings and outcomes; it does not show that what is left is the least that is enough. |
| `Lex.SocialInsurance` | Social insurance, old-age provision and the safety net. |
| `Lex.Sources` | Independent evidence when a source may be corrupted: the separation condition. |
| `Lex.Space` | Resources, orbits, liability, planetary protection and colonies, derived from the veil. |
| `Lex.SpecialPart` | The special part of criminal law, the catalog of offences, derived from the veil. |
| `Lex.Speech` | Freedom of expression and information, and privacy, derived from the veil. |
| `Lex.SplitIdentify` | A protective ban against a freer act: where each verdict holds, and what settles it. |
| `Lex.SpreadModels` | Numbers for `Lex.TransportMeans`, `Lex.AbuseBound` and `Lex.AveragedSureLevel`, and a class of attacks in which force no larger than each harm averted is still not every chooser's (Article R25(1)). |
| `Lex.StandardsBurdens` | Proof standards and burdens that earlier modules left open. |
| `Lex.StandardsTermsAndCosts` | Standards, terms and costs whose exact line is known, with the examples printed. |
| `Lex.Standing` | Who holds standing, and how much. |
| `Lex.StatusLifts` | Theorems for four statuses: a settlement releasing a third party, polities that differ, a sellers' cartel facing a monopsony, liability for insecure products. |
| `Lex.StatusLiftsCommon` | Capital at zero rates by size (Article X11(3)): welfare in a common rate, and the common rate that reaches the deprivation line. |
| `Lex.StatusProxies` | Status and proxies. |
| `Lex.Step1DefaultsA` | In small models of clauses of the Constitution, Courts and Civil chapters, what the suffering test settles (suffering against goods) and what it leaves open where the choosers split (one target against one victim, a harm spread over several beings), beside what it said when it compared being by being. |
| `Lex.Step1DefaultsB` | In small models of clauses of the criminal, markets, international and tax chapters, what the suffering test settles (suffering against money) and what it leaves open because goods are equal (concentrated against spread suffering, exchangeable roles, a person's suffering against an animal's), beside what it said when it compared being by being. |
| `Lex.Step1Goods` | Step 1 and goods: what decides, where goods already enter, and the correction. |
| `Lex.Step1Products` | Step 1 over product laws, and the quorum for any number of members. |
| `Lex.Step1Residues` | Step 1: the residues and splits it settles. |
| `Lex.Step1Veiled` | Step 1 behind the veil: suffering judged as the veiled chooser's lottery. |
| `Lex.Step1VeiledVerdicts` | The step-1 verdicts on the veiled step 1. |
| `Lex.Step1VeiledVerdictsAW` | I8(3) above the band: the take is the only justified law. |
| `Lex.StepOrder` | Suffering, freedom and checks applied one after another, which the Codex does not do: they can change places except where two of them conflict, and neither of the first two is the cautious or the utilitarian end of the chooser family. |
| `Lex.StepsAndTies` | A wage floor set in steps, and a tax on work where a worker to whom working and staying home are worth the same stays home (Articles M65, X49(2)). |
| `Lex.StepsMin` | Which parts of the order of decision are superfluous. |
| `Lex.StopLoss` | The stop-loss test: every chooser weakly prefers one law to another exactly when every cutoff chooser does, at finitely many cutoffs. |
| `Lex.StrongerEvidence` | The sanction moves to the stronger evidence: with risk averaged, a justified law gives the highest sanction it may on all evidence more telling than any it sanctions on; lots, compensation, privilege, and the price of a report (Articles 4(2), 40(4), K25(1), K38(1), K52(1), V164(1), R22(1)). |
| `Lex.StruckLift` | A reading of the freedom test that finds the lift of a curtailment from what laws do: it does not depend on how laws are entered, and agrees with the core's test where every law that does the same as a feasible law is feasible. The order of decision keeps the core's test (Articles 12(3), 63(1)). |
| `Lex.Subsidiarity` | P4 (subsidiarity) derived from the veil. |
| `Lex.SubsidiarityFacts` | Every task at the smallest level able to handle it, and all principles together, from facts of the case (Articles 61(2), 111, 120). |
| `Lex.Succession` | Intestacy, testamentary freedom, dependants' maintenance, formalities, trusts and fiduciaries, the dead hand (perpetuities and cy-près), spendthrift trusts, succession in lineages, beings that need not die, deletion and estates. |
| `Lex.Suffering` | Protection from pain and suffering (P5). |
| `Lex.Supermajority` | Which voting threshold a constitution should require. |
| `Lex.SupplyLimits` | Limits of four supply results: a certain bad choice, the size of relief, one bit against the count, and decoding. |
| `Lex.SureAndChance` | A sure level against a chance of the whole: one claim decided for all against each apart, two who share a fixed sum, a turn or a fixed place, another risk beside it, lots over laws read as they fall, and a sure gain to one for a chance of loss to another (Articles 4, 19(2), 45, 60(7), K22(1), K67(2), K85(3), V174(2), M140(3)). |
| `Lex.SureCost` | A sure cost against a risk it removes: a measure on uncertain evidence for every chance of danger, and an office and its check that are never bad together (Articles 67(2), K2). |
| `Lex.SureCostAgainstLot` | A cost that is sure against a loss that falls by a draw: a paid force against a draft, a cost of proof against the chance of a loss, and which of two beings should serve (Articles 90(1), 106(1), (2)). |
| `Lex.SureShare` | The most that a justified transfer which brings the receiver a sure share can guarantee to giver, receiver and all others (Article X29(6)). |
| `Lex.SureTable` | A contract of five beings whose welfare is the same in every state, in which examples of other modules are stated. |
| `Lex.Sustainable` | The floor at the sustainable level: the highest guarantee of a law on the menu. |
| `Lex.Synthesis` | Synthesis of missing institutions: certificates that a package of new laws restores a guarantee, or fails to. |
| `Lex.TENormal` | The standard of evidence that the definition "Believable account" (TE) sets, on an estimate with a normal likelihood: the values admitted, against the 95 per cent interval. |
| `Lex.TRulesCut` | What a rule against torture ranked above the contract would change: nothing where a reversible sanction deters as well at no extra weight and spares somebody some error, abuse or dread; that with no ranked rule, as in the Codex, torture stays excluded under the conditions named even without axiom BL (which bars it as a sanction at every stake), the one verdict that differs being degrading treatment with consent; and that neither averaging a being's own risk nor ranking the two ends of the chooser family fixes which of suffering and freedom would come first. |
| `Lex.TakingUndone` | A taking undone: every chooser undoes it, however poor the taker, unless undoing it costs somebody else (Article 1). |
| `Lex.Tax` | Tax law. |
| `Lex.TaxAdmin` | The administration of taxes, derived from the veil. |
| `Lex.TaxBases` | The design of the actual taxes. |
| `Lex.TaxFinance` | The taxation of financial instruments and of carried interest (Articles X5, X17, X18, X53). |
| `Lex.TaxGaps` | Open points of the tax chapter: the budget in real resources and copies, transfers per child, the export charge, shared taxes, amnesty and hardship, the annual tax's base. |
| `Lex.TaxGaps2` | The lower end of the inheritance rate with unequal families, without transfers. |
| `Lex.TaxInternational` | International taxation (Articles X11, X17, X43 to X47). |
| `Lex.TaxMoneyPairs` | Two money laws the contract leaves, specified: the order of decision at the sustainable floor. |
| `Lex.TaxSchedules` | Tax schedules: Articles X5, X8, X12, X53 and M64(2). |
| `Lex.TermAgeThreshold` | The judicial term, the voting age, the record threshold δ. |
| `Lex.TermsAndLots` | A fixed term against a lot between a shorter and a longer one, a record that costs what it averts, and a cheaper mix of chance and severity (Articles R4(4), R17(1), R21(2), R23(2)). |
| `Lex.TermsEmergencies` | Term limits, emergency powers, the renewal of emergency powers and the frequency of elections, for every chooser. |
| `Lex.TermsInYears` | Terms of protection counted by what their years are worth, and shared among polities by their levels (Article I67(1)). |
| `Lex.TestsOnEachAccount` | Suffering, freedom and equal rights asked on each believable account, the floor on all of them together: when a protection stays beside the old law and when alone, when a ban stays, and when one account is enough to keep a bar against a power; before the burden of proof is applied (Const. Articles 1, 63(1), 140(6)). |
| `Lex.TheBar` | Which accounts of the facts a record leaves admitted: that the rule is a bar on the evidence is derived, how high the bar is is not (Article 1). |
| `Lex.ThirdHarmed` | When a ban on an agreement that harms a third is superior; damages handed back between lineages of equally many copies; a regulation of unequal effects that lowers the total and is justified all the same (Articles V45, V62(4), M2). |
| `Lex.ThirdLaw` | When a third law beats both of two that split the choosers: the finite test, a payment that costs more than it gives, an act allowed on full payment, a cost added, a choice made case by case (Articles 8(3), 63, 66(2), 69, 70, 78, 132(4), 146(5), K86, V44(1), V155, M37, M133(2), I77(2)). |
| `Lex.ThirdLawJustified` | A law neither end of a range beats leaves a justified third law on a finite menu; splits of a fund, of an estate and of a route's cost. |
| `Lex.ThreeActors` | The model results that G3 excludes, restated with three actors (a repair module). |
| `Lex.ThreeActorsII` | G3 forms of the two-actor models of Contracts, Torts, IP, Corporations, Freedom, Speech, International, LongRun and Bottlenecks. |
| `Lex.ThreeClassesOfCases` | A law that gives the doubt to those attacked, in contracts with three classes of cases: kept on some readings of the tests, not on all (Article 23). |
| `Lex.ThreeDesks` | Three desks, one of which may answer falsely: six answers settle the counts and one case, and exactly which fixed schedules do (Article 144). |
| `Lex.ThreeGenerations` | Worked contracts with three generations that use one environment (Articles 60, 126). |
| `Lex.ThresholdAtoms` | Justified thresholds from the evidence records: the closed form, and one record moved. |
| `Lex.ThresholdOD` | The threshold example under the order of decision. |
| `Lex.ThresholdODAudit` | Axiom audit of `Lex.ThresholdOD`. |
| `Lex.ThresholdPolicies` | A threshold rule is a policy on the evidence records. |
| `Lex.ThresholdTies` | A tie on a chooser's threshold: the no-ties hypothesis of `DueProcess.Trial.threshold_justified` cannot be dropped. |
| `Lex.TieAtConduct` | Control against liability where conduct and chance both decide who is harmed, the tie included (Article M30). |
| `Lex.TieBreaks` | Cases in which two laws seemed to tie: equal rights, caps and the least restrictive measure, judged by the dominance of the tests (where a looser cap adds suffering, both laws can stay permitted); and, between two laws, a draw, which where the stakes are equal is free at an exact tie of standing and rejected against a strict majority, and the quota. |
| `Lex.TiedFamilies` | Choices made domain by domain against choices made as packages; two families of laws that tie where a restriction gains exactly what transfers to those it burdens cost (Article 8(3)). |
| `Lex.TiedMedians` | A tie between two medians: which points between them no other point beats, also with unequal standing, and when a draw is better than the point at its mean (Article 54(2)). |
| `Lex.Torts` | Liability for accidents and harm. |
| `Lex.TortsII` | The second torts module. |
| `Lex.TortureByLot` | Torture as a sanction by lot, which axiom BL bars at every stake: what the contract alone would say if a reversible sanction did not deter as much. With risk averaged, when a small lot would be superior to the ban and when none would; read ex post, a lot would be superior exactly where certain torture would (Articles 24(2), 64(1), 140(6), R20(2)). |
| `Lex.TortureReliability` | Torture for information: the reliability of what is extracted. |
| `Lex.TortureSanction` | Torture as a sanction, which axiom BL bars at every stake, against a reversible sanction: what the contract alone would say. The reversible one is superior where it deters as well at no extra weight and spares some error, abuse or dread; the choosers can split only where torture deters more or the reversible one weighs more on the guilty. Also degrading treatment by an office to which everybody it touches consents: consent alone does not settle it (Article 64(1)(b)). |
| `Lex.TotalAsChooser` | A higher total shows that not every chooser prefers the other law; it does not show that every chooser prefers this one, nor that the order of decision keeps it. |
| `Lex.ToyGeneral` | The general theorems behind verdicts first proved in toy models, under the articles' names; that an article's case meets their hypotheses is not proved. |
| `Lex.TradeII` | The law of trade, standards, investment and money across borders, and the border adjustment of harm charges. |
| `Lex.TraitExchange` | Alike beings can expect the same from the feasible laws, so an informative trait can make a member and a non-member unlike in the test of a law aimed at it, and that law can pass the equal-rights test; where it curtails a liberty and its lift is feasible, the freedom test rejects it in the split region if one with the trait is bad with chance at most 1/2 (Article 8(3)). |
| `Lex.TraitOrder` | A measure aimed at a trait, or none: what the order of decision keeps where the choosers split, and when a lot over the measure beats measuring everyone for certain (Article 63). |
| `Lex.TraitThreshold` | Traits that carry information: the threshold in place of equal chance. |
| `Lex.TransferFamilies` | Two families of laws on one menu: the order of decision reduces to two laws. |
| `Lex.TransferRule` | The transfer rule: what is kept where one sum is divided among beings of unequal standing, each within limits (Articles 6, 146, V24(3), V49(2), V115(3), V120(5), V123(2), V162, X1(2)). |
| `Lex.TransitionCost` | The cost of changing the law in force: when keeping it is superior to the change, and a case where the choosers split. |
| `Lex.Transitions` | Legal change. |
| `Lex.TransplantOneOff` | The transplant surgeon's one-off, with failing surgery and unequal stakes. |
| `Lex.Transport` | Carriage of goods and passengers, and maritime private law. |
| `Lex.TransportMeans` | Splitting, pooling and spreading a loss: two classes spread alike, two roles whose levels nobody knows, one charge or one level for all, a charge that rises with income, and a sure level against any lottery of the same mean (Articles 8(7), 15(1), K3(3), V24(3), V49(2), V70(2), V120(1), M35(1), M39, M115(1), M116(1), R7(1), R8(2), R25(1)). |
| `Lex.Treaties` | The law of treaties, their enforcement, international organizations, the rank of treaties in a polity's law, immunities, and treaties that bind the future. |
| `Lex.TreatmentRounds` | Several scarce treatments at once: the assignment of the greatest total is one that gives each treatment in turn to the patient who gains most from it, looked at in some order, and with illness drawn by nature it is what every chooser prefers (Article M97(1)). |
| `Lex.TreatyTermsCut` | Common terms of protection between polities where making the losers whole costs more than it brings: terms a little below the coordinated ones are then better (Article I67(1)). |
| `Lex.TrialAveraged` | The trials of `Lex.ThresholdPolicies` and `Lex.ThresholdAtoms` with risk averaged: exactly two rules are justified in each, one of them convicting on the weaker record alone; and when the order of decision keeps never convicting, or convicting on every record, alone. |
| `Lex.TrialLots` | Trial by lot: the lift of each conviction, why a lot on weak evidence fails the freedom test as a sure conviction does, and why the stronger record goes first (Articles 1(2), 12(3), 12(4), 40(2), 63(1)). |
| `Lex.TwoClassesOfCases` | Contracts with two classes of cases, in which the rule of force on the evidence is kept and the laws that ask nothing of the case are not (Article 23). |
| `Lex.TwoLawDominance` | Three verdicts between two laws tried by derivation. |
| `Lex.TwoLevels` | Two chances of two losses, compared exactly: a check that errs, for all, against a fixed rule by class (Articles V111(3), V177, V200). |
| `Lex.TwoMeans` | A graver and a milder means of defense at hand: when the milder one leaves no more harm (Articles 20(3), R25(2), R26(1)). |
| `Lex.TwoNumbers` | Two rules of conviction, or two laws on a trait, compared by two numbers, how many beings they find against and how many of these findings are right; a law with more findings is never every chooser's where a finding is the gravest loss (Articles 40(4), K4(2)). |
| `Lex.TwoNumbersModels` | Numbers for `Lex.TwoNumbers`, `Lex.CaptureChance` and `Lex.ClearingSurplus`, and a trait that splits the choosers (Article K4(2)). |
| `Lex.TwoPositions` | Two laws that put a certain cost on one or the other of two sides alike in number: the cheaper is always justified, and when the costlier is justified beside it (Articles K78, 45(5)). |
| `Lex.TwoRow` | When majority by standing follows between two permitted laws: from equal stakes, not from a tie on every test; where the stakes depend on the law the utilitarian's verdict is a quota. |
| `Lex.UHFiniteLevels` | The horizon clause of axiom CW (UH): the uniform and the pointwise horizon give one order on two laws with finitely many welfare levels. |
| `Lex.UHRobust` | The horizon clause of axiom CW (UH): the uniform horizon rejects exactly the laws rejected under both readings of the horizon. |
| `Lex.UnappealedReview` | Decisions nobody appealed: what an assessment can learn, the timing of a public draw, and charges on established errors. |
| `Lex.UncertainTerms` | Term limits where a further term is uncertain, and the law without a limit (Article 98(1), (2)). |
| `Lex.UnequalCases` | Checks by lot where some beings are met more often than others, and several checks that can each avert the same harm (Articles K2(1), K25(1)). |
| `Lex.UnequalPayers` | A protection paid for by beings of unequal levels: the exact test for one and for several protected beings, and the payment that takes from the highest first (Articles 17(2), 18(3), 19(1), 67(1), 69(1), 126(2), V44(1), V166(5), M97, R56(1)). |
| `Lex.UnequalRisks` | Four concessions under unequal revocation chances: one rule before the facts are known. |
| `Lex.UnequalShifts` | Unequal shifts: transfers among beings of unequal chance or standing. |
| `Lex.UniformHorizon` | The uniform horizon order: one horizon for every chooser, against the earlier order in which the horizon could depend on the chooser. |
| `Lex.UnionJoinTable` | The truth table of Const. Art. 16(1): a join to a plural union over an objection. |
| `Lex.UnionMean` | A currency union (Article I66): separate currencies justified where the union loses on average, the union where it guarantees more. |
| `Lex.UnionWageOrder` | A union wage against a monopsony: the sign depends on how employment answers the wage. |
| `Lex.Unverifiable` | Condition NV (no verified necessity): UT and FB as instances. |
| `Lex.Utilities` | The regulation of network industries (electricity, gas, water, telecommunications, rail), derived from the veil. |
| `Lex.V156Gain` | V156: what gain of the partner the veil counts. |
| `Lex.VeilAnimals` | The veil's own verdict on animal-use bans, the burden of proof on a balanced record, and confiscated proceeds of crime. |
| `Lex.VeilAsPrinted` | The Veil in its printed words: which accounts are believable, better over every long enough stretch of time, exactly as good, and another rival law on each believable account; where these differ from the older forms, and where not. |
| `Lex.VeilCheck` | The veil's test as a finite check at the welfare levels that occur, for distributions and for laws; a decision procedure and the tactic `veil_decide`. |
| `Lex.VeilChoices` | Dignity apart from welfare, and incapacitation under criteria made after the act, put to the veil's test. |
| `Lex.VeilLeavesCounting` | The veil alone does not say whether what a free attacker loses to needed force counts: that it does not is said by the definition "Somebody" (WC; Article 1(4)). |
| `Lex.VeilRanked` | What the veil itself says of torture on a certificate, of torture by a private rescuer and of killing on a judgment of doom: where the losses are deep, every chooser rejects the permission in an exact region of the chance of a bad holder and of error; and the exposure cap, confinement, retreat and the duty to create. |
| `Lex.VeilRobust` | Two parts of the contract reduced by robustness. |
| `Lex.VerifierChecks` | Who checks the checks: permitted responses, discretion, reversal records and guarantees under copying. |
| `Lex.VertexSearch` | A finite search for the best common guarantee over every mixture of laws. |
| `Lex.VertexSearchOrder` | The order of decision over every mixture of laws. |
| `Lex.Viability` | Viability: service that must survive the work it creates, as the greatest fixed point of `Lex.Capacity`. |
| `Lex.VotesAndSeats` | Votes withdrawn, votes barred and seats shared, for sides of any size. |
| `Lex.VotesForReview` | What the third vote and the fact of division are worth to a later check, in general. |
| `Lex.VotingMath` | Voting mathematics that the Codex cited without proof. |
| `Lex.WSMkt` | The costly two-group menu with groups of unequal size: the equalizing transfer, and the one law the order of decision keeps. |
| `Lex.WageDesign` | A wage set by the regulator against both arrangements of a wage agreement. |
| `Lex.WantedModels` | Numbers for `Lex.FloorDecides`, `Lex.LossMadeGood`, `Lex.DirectiveCapture`, `Lex.HearingRules`, `Lex.Accounts`, `Lex.OneOrder` and `Lex.FirmRules`; and two demands each better than neither over all cases, a duty to obey one of them worse than neither (Article 66(2)). |
| `Lex.WarLaw` | The law of armed conflict (jus in bello) and international crimes, derived from the veil. |
| `Lex.WeightedSides` | Two laws that each leave two weighted sides at one level: the exact condition under which every chooser weakly prefers one, with uses for benches of three and five and the burden of proof (Articles 41(2), K16(1), K48(1), V43(4), I65(2)). |
| `Lex.WeightedSupermajority` | Supermajorities, entrenchment, unamendability and the duty to act, with votes weighted by standing. |
| `Lex.WeightedVoting` | Collective decisions with votes weighted by standing. |
| `Lex.WelfareExclusions` | What leaving out a bad actor's gain from harm, or a loss that is only disapproval of how others live, changes, what counting a gain through a court's mistake changes, and what a comparison across kinds of being changes, judged as regimes (Const. Articles 1(4), 7(3)). |
| `Lex.WelfareExclusionsII` | The welfare exclusions, second pass: the remainders as regimes. |
| `Lex.WhatWaits` | What waits when not every duty can be met: payment by date and not by total, which of two delays loses less, and hours that cannot be kept (Articles 138(4), M45(5), M64(2)). |
| `Lex.WhoAttacks` | Who the attacker is when each side answers the other's force: with the sentence that resisting harm makes no act an attack, there is always one answer (Articles 1, 23). |
| `Lex.WhoCounts` | Who counts the calls: group counts against a filed list, false clearance, single-error detection and the price of review. |
| `Lex.WhoEndsLow` | A test for every chooser without counting up to a level: at every level those who end at or below it must, together, have gained; exact where nobody overtakes another; an equal amount in place of unequal ones (Articles V153(3), V157(2), X13(1), M116(1)). |
| `Lex.WhoIsTreated` | Who is treated when a free treatment cannot reach all: the benefit rule, the urgency rule and a lot compared; it permits leaving nobody untreated (Market M97(1), (5)). |
| `Lex.WhoPaysCheck` | Who pays for a check on an office: when the law with the check has the superior lottery of suffering, at one level and at several, and what a third law changes (Articles 63, 67, I17, I19, I33, I72(2)). |
| `Lex.WiderBan` | A ban on every participant in an act that takes several beings against the ban on one of them; and a ban on several beings that spares suffering (Articles 63, M8(6), M67(6)). |
| `Lex.WiderPayers` | Who may pay for a protection: every chooser weakly prefers it where whoever pays starts no lower than anybody protected ends and ends no lower than anybody protected starts, and it gives in all at least what it costs (Articles 11(1), V181(1), M101(2), M128(2), M130(4), M139(2) to (4)). |
| `Lex.WithheldPower` | A withheld power, a void agreement and damages curtail no liberty; the full verdict of the order of decision on two laws the freedom and rights tests treat alike (Article 12(1)). |
| `Lex.WithinAveraged` | Rules, floors and bans with risk averaged: where a verdict on a law chosen within a rule holds as it does ex post, where it fails, and the condition under which it then holds (Articles 8, 12, 13, 24, 28(2), 64, 126, 127, V5, V44, V65, V67, V69, V71, V178, M14). |
| `Lex.WithinRules` | Laws justified only among those that a limit or a ranked rule leaves: each derived principle holds for such a law where the law its derivation compares with is left too, and can fail otherwise (Article 61(3)); and how a list of ranked rules would bind, a list that is empty in the Codex (Article 64(4)). |
| `Lex.WithinRulesG` | Laws justified among the permitted ones with risk averaged: the sorting rule, the rule on the non-profit form, the fair draw among laws that give equal rights, and a transfer for seven further theorems (Articles 8, 9, V82(3)). |
| `Lex.Witnesses` | Imports the five parts below: for 223 theorems that are or were headlines of `Lex.Derived`, a model in which hypotheses of the theorem hold together, save for `badMinority_not_two`, whose hypotheses never can; four of these theorems have since been given others. |
| `Lex.WitnessesA` | Non-vacuity witnesses, first part: the principles, the cascade and the order of decision, votes and social choice, courts, civil and criminal law. |
| `Lex.WitnessesB` | Non-vacuity witnesses, second part: finance, bottlenecks, the long run, tax, courts and juries, the order of decision, the core's tools. |
| `Lex.WitnessesC` | Non-vacuity witnesses, third part. |
| `Lex.WitnessesD` | Non-vacuity witnesses, fourth part: the transfers premise and allocation, in small three-being models and in the joint model. |
| `Lex.WitnessesE` | Non-vacuity witnesses, fifth part: conflict of laws, transitions, population, the last chapters' premises, the reform and error tools, the benchmark questions. |
| `Lex.WorkedReviews` | Reviews, benches and reserves, examples in full: a bench that stops early without showing a vote, a third law that brings back a law already dropped, a reserve for two dockets, and the review of two files on unlike terms (Articles 37, 63, 127, K11, K13, K21). |
| `Lex.WorldHeadlines` | Twenty headline theorems as statements about one World. |
| `Lex.WorldStructure` | One structure for the world: the parameters and premises it gathers, each stated once. |
| `Lex.Worlds` | The shared model builders. |
| `Lex.WorldsThatEnd` | The verdicts on later generations where the future ends some day: how long it has to last for each (Articles 1, 5, 60, 72, 126, 128, M14, M31, M34, M88, M89). |
| `Lex.WorstCorner` | How far a verdict on one article travels when the rest of the law moves each position within bounds. |
| `Lex.WorthOnAverage` | When a law that is worth its cost on average is kept alone against the old law, when gains make up for losses in the sum from the worst entry, and that the one law which leaves nobody below the common floor on any believable account is kept; before the burden of proof is applied. |
| `Lex.WrongfulConvictions` | The least deterring fine where those who did not offend may also be convicted. |
| `Lex.X29Cycle` | Transfers between bodies (Article X29(3)): the whole cycle on the deterministic extension. |

## Release 34 (branch v2)

Release 34 holds the Lean development of version 2 of the volumes. It follows release 33 on the branch `v2`; `main`
keeps release 19, the release that version 1 of the Zenodo record cites. Release 33 had the Lean files of release 32.
Release 34 adds 435 modules to these 1,016 and changes the source of 41 of them. No module is removed or renamed, and
no definition or theorem of the core changes.

What changed in the modules of release 33:

1. Clauses that said nothing. The modules `Lex.Clauses...` write clauses of the articles as definitions and compare
them with the theorems. Of these definitions 22 were the constant `True`: the sentence had not been written out, and a
comparison with it showed nothing. Each now states a condition, in a model: the printed one or a part of it; for
`C104_1`, `C115_3b` and `C8_4` one case of it; for `I82_5` and `R7_6` one that the article does not print, under which
theorems give its sentence; `C94_2` states the sentence itself, and `C94_2_iff` its condition: `Clauses.{I3_6, I63_1,
I82_5, V120_4}`, `Clauses.Civil.{V147_2c, V169_3, V171_3}`, `Clauses.Const.{C104_1, C115_3b, C136_2, C18_3, C5_13,
C85_4, C8_4, C94_2, C96_1}`, `Clauses.Criminal.R7_6`, `Clauses.Intl.I15_2`, `Clauses.Market.{M119_1, M128_4, M135_2,
M22_2}`. Five more stated an earlier text of their articles. They now state the printed one, `M107_3` only where good
quality is never fined, `M20_2` without the control that a law may choose under Article M30(3):
`Clauses.Criminal.{R26_1, R34_1}`, `Clauses.Market.{M107_3, M20_2, M85_1}`. The 30 theorems about them are restated.
The constant `Clauses.Const.C86_3_before`, also `True`, is removed, and the theorem about it now speaks of the rule
alone. `Clauses.Criminal.R28_4` is removed: it stated an earlier text of the article; `Clauses.Criminal.R28_4a` takes
its place. `Clauses.Criminal.R28_4_iff` is removed: a theorem about that clause; `Clauses.Criminal.R28_4a_iff` takes
its place. New clauses: `Clauses.Criminal.{R21_2, R25_4a_stand, R25_4c_stand, R26_1_within, R28_4a, R28_4a_full,
R28_4a_light, R28_4a_sure, R28_4b, R28_4b_depth, R28_4b_rule, R28_4b_strong}`. Each of the others has a theorem that
gives its exact condition (`..._iff`); `Clauses.Criminal.{R28_4a_full, R28_4a_light, R28_4a_sure, R28_4b, R28_4b_rule,
R28_4b_strong}` have a theorem of another kind.
2. The annex (volume 13). 382 statements in the modules `Lex.Clauses.Qual.Annex_...` were given as the type of the
theorem cited (`type_of%`), so that a reader had to look the theorem up. They are now written out. What they say is
the same: for 375 of them the compiled term is the very same (in one of these a part that the compiler generates
differs), and for the other seven the kernel accepts the same proof as before.
3. `Division.finest_unique` says that the finest valid division of a set of tasks is unique. Its premises described
the coarsest one; they now say what the name says, and `ConflictGraph.finest_exists` proves that a finest one exists.
4. `Lex.Derived`, the list of headline results, names `ban_fails` (a ban that protects no one fails the weighing of
freedom) and `discharge_superior` (discharge paid for at a fair price, where a debtor would else fall below a floor,
is superior to the law without it) in place of `ban_not_in_orderL` and `discharge_required_rules`, which speak of a
former order of decision, taken in steps; those two theorems stand in `Lex.Lineages` and `Lex.Insolvency`. The
examples in `Lex.WitnessesD` follow.
5. `SingletonsII.wide_same_desist` said of one inequality that it is equivalent to itself.
`SingletonsII.wide_no_new_desist` and `SingletonsII.wide_threshold` take its place.
6. Two modules say more. `Administration.compThr_away` gives numbers for which compensation takes a cautious chooser's
threshold further below the utilitarian's. `Lineages.absence_period_mono_cost` proves for any cost what
`Lineages.absence_period_mono` says for a cost in proportion to the time, which now follows from it, and
`Lineages.absence_period_mono_chooser` proves it for each chooser to which the larger harm counts for more.
7. `WorldStructure.Params`: the cost of moving money may now lie anywhere above 1, up to 4; before it had to be at
least 1.03. The model of a world and what is proved of it (`WorldStructure.one`, `exists_at`, `one_nontrivial`,
`one_has_nature`) so hold in every case in which they held, and in more. `WorldStructure.Params.admitted`, which gave
the bound of 1.03, now gives only that the cost lies above 1 and is at most 4.

`verification/changes_33_34.tsv` lists by name every compiled declaration of release 33 that is not in release 34
unchanged, each with its reason. A theorem of release 33 that is not in that list is in release 34 with the same
statement and proof; one listed there as `proof` has the same statement and another proof.

The new modules, by subject (what each proves is in the table above; `Bare` in a name means that the module asks no
premise beyond those it states, and `old` in the name of a theorem the form with the premise of an earlier module, but
in `Lex.BareBanReplaced` and `Lex.BareDoubtBans` the law before the ban):

1. The contract and the four tests. `Lex.AlwaysKept`, `Lex.AveragedSureLevel`, `Lex.BeatenFloor`, `Lex.BothFree`,
`Lex.DeeperHarm`, `Lex.DirectSuffering`, `Lex.DrawsBetween`, `Lex.FinesInFloor`, `Lex.FloorDecides`,
`Lex.GoodsAgainstSuffering`, `Lex.GuaranteeLevels`, `Lex.HigherLeastAlone`, `Lex.HighestGuarantee`,
`Lex.JointIrrelevance`, `Lex.LowestSpared`, `Lex.LowestSums`, `Lex.MenuReturns`, `Lex.NewLow`, `Lex.NoGap`,
`Lex.OneQuantity`, `Lex.OneSetOfModels`, `Lex.OrderInForce`, `Lex.PairByFreedom`, `Lex.PayersFloor`,
`Lex.RivalChanges`, `Lex.ScheduleConverse`, `Lex.ThirdLaw`, `Lex.TiedFamilies`, `Lex.WhoEndsLow`,
`Lex.WithinAveraged`, `Lex.WithinRulesG`: which laws the order of decision keeps, alone or beside others, on menus of
two, of three and of many laws, and what a comparison may leave out.
2. Losses compared, moved and shared. `Lex.Accounts`, `Lex.AllOrNothing`, `Lex.BurdenShares`, `Lex.ClampedLeveling`,
`Lex.CountedLosses`, `Lex.DangerMoved`, `Lex.EqualShares`, `Lex.EvenLot`, `Lex.ExchangeMoves`, `Lex.LevelBetween`,
`Lex.LikeChances`, `Lex.LossForLoss`, `Lex.LossMadeGood`, `Lex.LossesCompared`, `Lex.MadeGood`,
`Lex.MatchedTransfers`, `Lex.OneForMany`, `Lex.OneGainsOneLoses`, `Lex.OneHarm`, `Lex.OneLossForAll`, `Lex.OneOrder`,
`Lex.PaidInstead`, `Lex.PartsOfTheRest`, `Lex.PassageAndLosers`, `Lex.SameChances`, `Lex.ScheduleCover`,
`Lex.ShareSchedule`, `Lex.SideAgainstSide`, `Lex.SureAndChance`, `Lex.SureCost`, `Lex.SureCostAgainstLot`,
`Lex.TransferRule`, `Lex.TransportMeans`, `Lex.TwoLevels`, `Lex.UnequalPayers`: when every chooser prefers a change by
which one side gains and the other loses, from any levels; how a sum or a loss is divided; and what a payment, a lot
or a sure share changes.
3. Life, body and liberty. `Lex.CareAndSupport`, `Lex.DirectiveCapture`, `Lex.ExpectedForce`, `Lex.FixedDread`,
`Lex.FullPackage`, `Lex.HeldAndSearched`, `Lex.LifeAndTrial`, `Lex.LifeRules`, `Lex.LivesAndBirths`,
`Lex.MeansAgainstAttack`, `Lex.MoreComparisons`, `Lex.PaymentLots`, `Lex.SearchesByLot`, `Lex.TreatmentRounds`: force
and defense, care and support, consent, scarce treatment, searches and detention, birth and death.
4. Evidence, courts and sanctions. `Lex.AwardsForRevocation`, `Lex.BenchSeats`, `Lex.ChancesThatDiffer`,
`Lex.ClemencyBesideReopening`, `Lex.CoercionLots`, `Lex.ConvictionRules`, `Lex.CopyLevels`, `Lex.CountsAndAppeals`,
`Lex.ErrorsMoved`, `Lex.FineRange`, `Lex.HearingAtOnce`, `Lex.HearingRules`, `Lex.Instalments`, `Lex.KnownReport`,
`Lex.LastDay`, `Lex.LeastAudit`, `Lex.LikeCases`, `Lex.LotsByClass`, `Lex.LotsOfProof`, `Lex.LotsUnjudged`,
`Lex.OneStandard`, `Lex.PanelParties`, `Lex.RecordsAndActs`, `Lex.ReleaseThenAward`, `Lex.RepeatedChecks`,
`Lex.SanctionLeft`, `Lex.SecondLook`, `Lex.SilenceAndOffenses`, `Lex.SilenceRefusal`, `Lex.StrongerEvidence`,
`Lex.TermsAndLots`, `Lex.TrialLots`, `Lex.TwoNumbers`, `Lex.UnequalCases`, `Lex.WorkedReviews`: standards and burdens
of proof, benches and appeals, hearings, checks without suspicion, fines and other sanctions.
5. Power, copies and offices. `Lex.AbuseBound`, `Lex.AbuseDepth`, `Lex.BestPeriod`, `Lex.CaptureChance`,
`Lex.ChecksTogether`, `Lex.ControlWithScale`, `Lex.CopiesAndStates`, `Lex.CopyDivision`, `Lex.DrawnVote`,
`Lex.FairDraw`, `Lex.LastBestPeriod`, `Lex.LeakyPair`, `Lex.LivesOfTerms`, `Lex.OfficeAndContest`,
`Lex.OfficeWorthMore`, `Lex.PanelAgainstOne`, `Lex.PartialResponse`, `Lex.QuorumForAnySeats`, `Lex.ShareHeld`,
`Lex.ShortestTerm`, `Lex.ThreeDesks`, `Lex.TiedMedians`, `Lex.UncertainTerms`, `Lex.WhoPaysCheck`: checks on an
office, terms and reelection, votes and quorums, a power divided among copies.
6. Markets, taxes and funds. `Lex.BestAmounts`, `Lex.ChargeAndQuota`, `Lex.ClaimOver`, `Lex.ClearingSurplus`,
`Lex.CommonRate`, `Lex.CostsAndCover`, `Lex.FirmRules`, `Lex.GoodsCases`, `Lex.GoodsRules`, `Lex.InvestmentRivals`,
`Lex.LeastRents`, `Lex.LeastShares`, `Lex.LineageDebts`, `Lex.LocalTrade`, `Lex.SettlementUse`, `Lex.StepsAndTies`,
`Lex.TermsInYears`, `Lex.TieAtConduct`, `Lex.WhatWaits`: charges and quotas, liability, insurance, firms, patents,
debts and trusts.
7. Short results and worked models. `Lex.GoodsAndPain`, `Lex.LifeRulesModels`, `Lex.OneLineCases`,
`Lex.SmallComparisons`, `Lex.SpreadModels`, `Lex.SureTable`, `Lex.TwoNumbersModels`, `Lex.WantedModels`: statements of
a few lines, and numbers in which the hypotheses of other modules hold together.
8. A fact that is not known. `Lex.BareBanReplaced`, `Lex.BareDoubt`, `Lex.BareDoubtBans`, `Lex.BareDoubtRange`,
`Lex.BareEvidence`, `Lex.BareFindingPays`, `Lex.BareInterim`, `Lex.BareLastDay`, `Lex.BareOrderDoubt`,
`Lex.BarePassage`, `Lex.BareReport`, `Lex.BareShownMistake`: who bears the doubt while a fact is missing, how long the
law in force continues, and when a finding is worth its cost.
9. Property in a human, and results with fewer premises. `Lex.BareAnyTwo`, `Lex.BareHolding`, `Lex.BareHoldingKept`,
`Lex.BarePregnancy`, `Lex.BareProperty`, `Lex.BareSmallCost`, `Lex.BareTies`: laws compared with no premise on what
tells them apart, or with fewer than before; `Lex.BareHoldingKept` shows that the ban on property in a human does not
follow from the contract and the order of decision in every case, so that it needs an axiom: it is part of axiom BL,
freedom of the body.
10. The count from the worst off up, and what counts. `Lex.FromTheWorstUp`, `Lex.OneScale`, `Lex.VeilLeavesCounting`,
`Lex.OneRival`, `Lex.TheBar`, `Lex.LimitExchanged`, `Lex.FreedomOfTheBody`, `Lex.TakingUndone`, `Lex.MakeGoodOrStop`:
that this count and the contract say the same, what the veil settles about what counts and what it does not, one scale
for all, one limit on the laws in place of others, and what follows for a taking and for work that harms.
11. Force against an attack. `Lex.AttackersLoss`, `Lex.ForceFormula`, `Lex.OrderOnForce`, `Lex.FiveCases`,
`Lex.AfterTheAttack`, `Lex.WhoAttacks`, `Lex.ForceNeeded`, `Lex.ForceOnTheEvidence`, `Lex.TwoClassesOfCases`,
`Lex.ShareOfTheUnfree`, `Lex.ThreeClassesOfCases`, `Lex.ProportionOfForce`, `Lex.CountedForce`, `Lex.TwoMeans`,
`Lex.LivesAgainstLives`, `Lex.DoubtInCourt`, `Lex.Clauses.Force`: what a free attacker loses to the force needed to
stop the attack left out of the count: which force is needed and on what evidence, mistakes, attackers who are not
free, retreat, war, detention, lives against lives, and doubt in court.
12. Later generations. `Lex.BareLasting`, `Lex.WorldsThatEnd`, `Lex.ThreeGenerations`: lasting burdens and dangers in
a future without end and in one that ends.
13. The page of foundations. `Lex.VeilAsPrinted`, `Lex.SmallerFoundation`, `Lex.AxiomsApart`, `Lex.OwnRiskByRisk`,
`Lex.FoundationsTogether`, `Lex.TestsOnEachAccount`, `Lex.WorthOnAverage`: the Veil in its printed words; which of its
sentences follow from others and which do not, on finite tables; own risks averaged risk by risk; the four tests asked
on each believable account; when a law that is worth its cost on average is kept alone; and one small society to which
the parts that have a form in Lean are applied together.
14. Force, capture and searches. `Lex.OneRuleForForce`, `Lex.HijackedVehicles`, `Lex.CaptivesAndCapture`,
`Lex.LinesOfForceAndSearch`: one rule for deadly force, vehicles that carry people against their will, capture or
killing, when every chooser prefers no search to a search by lot, and force between groups of any size.
15. The cost of public money as a range. `Lex.AboveOne`, `Lex.CostBand`: what the verdicts on taxes become where that
cost is only known to lie above 1 and at most at 4, and for each such cost a small society in which the listed
conditions hold together.
16. Protections, burdens and sanctions, with exact conditions. `Lex.EqualizingUnderWant`, `Lex.PairsAcrossModels`,
`Lex.BurdensAndBars`, `Lex.VotesAndSeats`, `Lex.StandardsTermsAndCosts`, `Lex.ClaimsAndCopies`, `Lex.TotalAsChooser`,
`Lex.AveragedRelief`, `Lex.DoorShutOnFew`, `Lex.ProtectionsThatCost`, `Lex.ConvictionsAndAccomplices`,
`Lex.WhoIsTreated`, `Lex.HungerAndSale`, `Lex.FinesProducersAndCharges`, `Lex.LeastTermFirst`: which laws the contract
rejects and which the order of decision keeps where a protection costs others something, where several bear a burden,
where a sanction or a treatment cannot reach all, where the least term that deters is served before danger decides on
release, or where believable accounts of the facts judge two laws differently.
17. With fewer premises: the contract and the order of decision. `Lex.BareAlike`, `Lex.BareAveraged`,
`Lex.BareBetter`, `Lex.BareBothStand`, `Lex.BareCopies`, `Lex.BareCounting`, `Lex.BareFamilies`, `Lex.BareFreedPass`,
`Lex.BareLastStep`, `Lex.BareLeftOver`, `Lex.BareLibertyTest`, `Lex.BareMenus`, `Lex.BareNeedFacts`,
`Lex.BareNobodyWorse`, `Lex.BareOnlyDisapproval`, `Lex.BareOrderBridge`, `Lex.BareOthersShare`, `Lex.BarePaternal`,
`Lex.BarePrinciples`, `Lex.BareQuota`, `Lex.BareReadings`, `Lex.BareRelieved`, `Lex.BareRungs`, `Lex.BareShare`,
`Lex.BareStakes`, `Lex.BareStepOne`, `Lex.BareStepOneModels`, `Lex.BareStepOneMore`, `Lex.BareTraitKept`,
`Lex.BareTraitSide`, `Lex.BareTraitTotals`, `Lex.BareTwoLaws`, `Lex.BareTwoSides`, `Lex.BareVote`: the four tests on
menus of any size, what a curtailed liberty is worth against what freeing it costs, measures aimed at a group, who is
alike, copies and generations, both readings of risk, and majorities by standing.
18. With fewer premises: who gains and who pays. `Lex.BareAccounts`, `Lex.BareAmounts`, `Lex.BareAtCost`,
`Lex.BareAtLeast`, `Lex.BareByClass`, `Lex.BareBySorts`, `Lex.BareCaseFacts`, `Lex.BareCaseMore`, `Lex.BareCaseRisk`,
`Lex.BareCaseUses`, `Lex.BareCaseValue`, `Lex.BareEnds`, `Lex.BareExchange`, `Lex.BareExposure`, `Lex.BareFactsKept`,
`Lex.BareGain`, `Lex.BareGroups`, `Lex.BareHarm`, `Lex.BareKinds`, `Lex.BareLevy`, `Lex.BareLosses`,
`Lex.BareOldCases`, `Lex.BareOneNumber`, `Lex.BareReform`, `Lex.BareRemedy`, `Lex.BareShapes`, `Lex.BareStops`,
`Lex.BareStopsAll`, `Lex.BareStopsAveraged`, `Lex.BareStopsCases`, `Lex.BareStopsExamples`, `Lex.BareStopsMore`,
`Lex.BareSureShare`, `Lex.BareTurning`, `Lex.BareTwoBounds`, `Lex.BareWhoPays`: any two laws compared by what each
brings and costs the beings concerned, with bounds in the place of equalities and with no named description of the
case.
19. With fewer premises: life, body and liberty. `Lex.BareAcrossModels`, `Lex.BareBirths`, `Lex.BareBirthsLimit`,
`Lex.BareDeathCounts`, `Lex.BareDisclosure`, `Lex.BareLifeBack`, `Lex.BareLifeBans`, `Lex.BareLifeCases`,
`Lex.BareLifeFacts`, `Lex.BareLifeGives`, `Lex.BarePopulation`, `Lex.BarePower`, `Lex.BareRescue`, `Lex.BareSpeech`:
torture, killing, rescue, birth, guardianship, speech and privacy.
20. With fewer premises: courts, proof and sanctions. `Lex.BareAnnounced`, `Lex.BareAnnouncedMean`,
`Lex.BareBenchPairs`, `Lex.BareCourtCases`, `Lex.BareCourtFacts`, `Lex.BareCourtMenu`, `Lex.BareCourtTax`,
`Lex.BareCourtTaxMenu`, `Lex.BareDuties`, `Lex.BareLayers`, `Lex.BareProof`, `Lex.BareSanctions`,
`Lex.BareStopsTrial`, `Lex.BareTaxAsPrinted`, `Lex.BareTaxByClass`, `Lex.BareTaxOfCourts`, `Lex.BareVerdicts`: which
procedure is worth its cost and who may be made to pay for it, how often a bench errs, rules of evidence, rules
announced and secret, and how much punishment is too much.
21. With fewer premises: offices and levels of government. `Lex.BareBodies`, `Lex.BareChances`, `Lex.BareChecks`,
`Lex.BareLateAnswer`, `Lex.BareLevels`, `Lex.BareMinority`, `Lex.BarePlaces`, `Lex.BareReachStates`,
`Lex.BareRenewal`, `Lex.BareRenewalBounds`, `Lex.BareSmallerLevel`, `Lex.BareStopsQuota`: checks on an office, holders
that are bad together, each actor with its own chance of being bad, voting rules, and which level decides.
22. With fewer premises: dealings, liability, markets, banks and taxes. `Lex.BareAnySchedule`, `Lex.BareAnyStart`,
`Lex.BareAnyTax`, `Lex.BareBankFacts`, `Lex.BareCivilCases`, `Lex.BareCredit`, `Lex.BareDeals`, `Lex.BareDearerRule`,
`Lex.BareExitPair`, `Lex.BareExplained`, `Lex.BareFacts`, `Lex.BareFinanceCases`, `Lex.BareFloorCover`,
`Lex.BareGoods`, `Lex.BareMarketValue`, `Lex.BareOneMoreIncome`, `Lex.BarePriced`, `Lex.BareRepairs`,
`Lex.BareRiskCases`, `Lex.BareSated`, `Lex.BareShares`, `Lex.BareTax`, `Lex.BareTerms`, `Lex.BareTorts`,
`Lex.BareUnionFacts`, `Lex.BareWhoPaysBanks`, `Lex.BareWorks`: agreements and how they are undone, accidents, property
and works, credit, banks and currencies, and taxes on income, goods and inheritances.
23. With fewer premises: later generations, catastrophe and relations between polities. `Lex.BareEarth`,
`Lex.BareEarthAveraged`, `Lex.BareFresh`, `Lex.BareHazard`, `Lex.BareLeakBounds`, `Lex.BareLeaks`, `Lex.BareStrikes`,
`Lex.BareTreatyCases`, `Lex.BareTreatyMore`, `Lex.BareWarFacts`, `Lex.BareWarShared`: the environment, catastrophes,
treaties and war.
24. With fewer premises: rejections and transfers. `Lex.BareRepay`, `Lex.BareRepayCases`, `Lex.BareRepayGain`,
`Lex.BareTransfers`, `Lex.BareTransfersCivil`, `Lex.BareTransfersConst`, `Lex.BareTransfersForms`,
`Lex.BareTransfersIP`, `Lex.BareTransfersIntl`, `Lex.BareTransfersMarket`, `Lex.BareTransfersMore`,
`Lex.BareTransfersTax`, `Lex.BareTransfersTool`: laws rejected by naming one law that can be enacted and one payment
that leaves nobody with worse prospects, without the premise that every transfer can be made.
25. With fewer premises: gains, losses and a third side. `Lex.BareOthersPay`, `Lex.BareGainAndLoss`,
`Lex.BareAnySpared`, `Lex.BareThirdSide`, `Lex.BareSpillovers`, `Lex.PayerFacts`, `Lex.BareLevyTotals`,
`Lex.BareTaking`, `Lex.BareMinimumFirst`, `Lex.BareAllGain`, `Lex.BareEqualCost`, `Lex.BareBailIn`, `Lex.BareBailout`,
`Lex.BareCapsTied`, `Lex.TreatyTermsCut`: who gains, who pays and who else is touched, read from what each being
brings and bears.
26. With fewer premises: checks, benches, votes and sanctions. `Lex.BareErringCheck`, `Lex.BareEvenBench`,
`Lex.BareReviewLayer`, `Lex.BareBodyCheck`, `Lex.BareBlockedUse`, `Lex.BareFineRaised`, `Lex.BareRetreatLevels`,
`Lex.BareBallots`, `Lex.BareOwnChoice`: checks that err or block a lawful use, layers of review, even benches, voters
who differ, fines, the duty to retreat, and rules that leave a being its own choice.
27. With fewer premises: whole classes of laws and exact lines. `Lex.BareEveryLaw`, `Lex.BareWholeClass`,
`Lex.BareNeedsMet`, `Lex.SubsidiarityFacts`, `Lex.BareExactLines`: bans against every law that permits a part of what
is banned, the test of suffering where needs are met, tasks at the smallest able level, and where a rule ends.

The volumes name theorems of 319 of the 435 new modules. They do not name: `Lex.DeeperHarm`, `Lex.OneSetOfModels`,
`Lex.RivalChanges`, `Lex.TiedFamilies`, `Lex.ExpectedForce`, `Lex.ChancesThatDiffer`, `Lex.CopyLevels`,
`Lex.HearingAtOnce`, `Lex.Instalments`, `Lex.LeastAudit`, `Lex.LotsByClass`, `Lex.WorkedReviews`, `Lex.GoodsAndPain`,
`Lex.SureTable`, `Lex.BareBanReplaced`, `Lex.BareDoubtBans`, `Lex.BareDoubtRange`, `Lex.BareEvidence`,
`Lex.BareFindingPays`, `Lex.BarePassage`, `Lex.BareShownMistake`, `Lex.OneScale`, `Lex.OneRival`, `Lex.TheBar`,
`Lex.LimitExchanged`, `Lex.TakingUndone`, `Lex.MakeGoodOrStop`, `Lex.OrderOnForce`, `Lex.AfterTheAttack`,
`Lex.WhoAttacks`, `Lex.ForceNeeded`, `Lex.TwoClassesOfCases`, `Lex.ThreeClassesOfCases`, `Lex.BareLasting`,
`Lex.WorldsThatEnd`, `Lex.ThreeGenerations`, `Lex.SmallerFoundation`, `Lex.AxiomsApart`, `Lex.OwnRiskByRisk`,
`Lex.FoundationsTogether`, `Lex.WorthOnAverage`, `Lex.LinesOfForceAndSearch`, `Lex.EqualizingUnderWant`,
`Lex.PairsAcrossModels`, `Lex.BurdensAndBars`, `Lex.VotesAndSeats`, `Lex.StandardsTermsAndCosts`,
`Lex.ClaimsAndCopies`, `Lex.TotalAsChooser`, `Lex.AveragedRelief`, `Lex.DoorShutOnFew`, `Lex.ProtectionsThatCost`,
`Lex.WhoIsTreated`, `Lex.HungerAndSale`, `Lex.FinesProducersAndCharges`, `Lex.BareAveraged`, `Lex.BareBetter`,
`Lex.BareBothStand`, `Lex.BareLastStep`, `Lex.BareLeftOver`, `Lex.BareMenus`, `Lex.BareNeedFacts`,
`Lex.BareNobodyWorse`, `Lex.BareOnlyDisapproval`, `Lex.BarePaternal`, `Lex.BarePrinciples`, `Lex.BareStakes`,
`Lex.BareTraitKept`, `Lex.BareTraitSide`, `Lex.BareTraitTotals`, `Lex.BareAtLeast`, `Lex.BareByClass`,
`Lex.BareCaseRisk`, `Lex.BareCaseUses`, `Lex.BareCaseValue`, `Lex.BareExchange`, `Lex.BareShapes`,
`Lex.BareStopsAveraged`, `Lex.BareStopsExamples`, `Lex.BareTwoBounds`, `Lex.BareWhoPays`, `Lex.BareAcrossModels`,
`Lex.BareBirths`, `Lex.BareBirthsLimit`, `Lex.BareDeathCounts`, `Lex.BareLifeBans`, `Lex.BareBenchPairs`,
`Lex.BareCourtCases`, `Lex.BareCourtTax`, `Lex.BareDuties`, `Lex.BareTaxAsPrinted`, `Lex.BareTaxOfCourts`,
`Lex.BareLateAnswer`, `Lex.BareLevels`, `Lex.BarePlaces`, `Lex.BareRenewalBounds`, `Lex.BareCivilCases`,
`Lex.BareExitPair`, `Lex.BareFloorCover`, `Lex.BareSated`, `Lex.BareTorts`, `Lex.BareEarthAveraged`, `Lex.BareFresh`,
`Lex.BareLeakBounds`, `Lex.BareLeaks`, `Lex.BareStrikes`, `Lex.BareTreatyMore`, `Lex.BareTransfersCivil`,
`Lex.BareTransfersConst`, `Lex.BareTransfersForms`, `Lex.BareTransfersIP`, `Lex.BareTransfersIntl`,
`Lex.BareTransfersMarket`, `Lex.BareTransfersMore`, `Lex.BareTransfersTax`, `Lex.BareTransfersTool`. The articles
named beside a module in the table above are those that its results concern.

The changed modules are `Lex.Administration`, `Lex.Clauses.Civil`, `Lex.Clauses.Civil_6`, `Lex.Clauses.Civil_7`,
`Lex.Clauses.Const_1`, `Lex.Clauses.Const_20`, `Lex.Clauses.Const_21`, `Lex.Clauses.Const_5`,
`Lex.Clauses.Criminal_1`, `Lex.Clauses.Criminal_3`, `Lex.Clauses.Criminal_4`, `Lex.Clauses.Criminal_5`,
`Lex.Clauses.Intl_1`, `Lex.Clauses.Intl_2`, `Lex.Clauses.Intl_3`, `Lex.Clauses.Intl_4`, `Lex.Clauses.Market_10`,
`Lex.Clauses.Market_20`, `Lex.Clauses.Market_21`, `Lex.Clauses.Market_3`, `Lex.Clauses.Market_4`,
`Lex.Clauses.Market_7`, `Lex.Clauses.Qual.Annex_02a`, `Lex.Clauses.Qual.Annex_02b`, `Lex.Clauses.Qual.Annex_03`,
`Lex.Clauses.Qual.Annex_04a`, `Lex.Clauses.Qual.Annex_04b`, `Lex.Clauses.Qual.Annex_05`, `Lex.Clauses.Qual.Annex_06a`,
`Lex.Clauses.Qual.Annex_06b`, `Lex.Clauses.Qual.Annex_07`, `Lex.Clauses.Qual.Annex_08`, `Lex.Clauses.Qual.Annex_S`,
`Lex.ConflictGraph`, `Lex.Derived`, `Lex.Division`, `Lex.Lineages`, `Lex.SingletonsII`, `Lex.WitnessesD`,
`Lex.WorldHeadlines` and `Lex.WorldStructure`.

The foundations. The edition that this release goes with prints them on one page, the Veil and its clarifications.
Release 33 stated them as the contract and a list of further axioms, and named premises about the world. What differs:
laws are compared by one count from the worst off up (CW), in place of two axioms on attitudes to risk (NRS, MXA); no
human can be owned, and no human's body or life is used for the benefit of others without that human's own free
consent, stopping a danger that this human is causing, when no milder force can, being no such use (BL). Release 33
had an axiom against taking organs and stem cells from any living being (BI); for beings that are not human no axiom
bars it now (see the words before the table of modules). What a free attacker loses to the force needed to stop the
attack does not count; what somebody gains by a court's honest mistake counts like any other gain; an account of the
facts is left aside at one bar, 32 to 1, where release 33 had a range from 8 to 32; the laws compared are now also
limited by what the code prints to protect somebody and by the condition that nature stays, with the exceptions that
the code names. What the code prints to protect somebody binds once these laws are adopted, even where the Veil, the
conditions or the comparisons speak against it, until a new law lowers it on facts shown in the open (for a few, such
as family and letters, a new law is enough); nature is not left poorer for good, save as far as this is the only
realistic way to keep the life and body of those now living safe. The facts about the world are named as questions,
and a result that rests on one holds where it is shown. What is still open each country decides, and where no
protection is at stake it chooses what can be expected to do the most good, save that it decides freely how much in
total it taxes, shares out and saves. What this file says above of the foundations and of the questions of fact is
what the Constitution and volume 1, Part III, say of them. The code now has volumes 0 to 22; volume 22 is new. The
subject of `Lex.NoProperty` in the table is put anew. The subjects of 187 other modules are put more exactly.

The modules renamed in releases 19 to 26 keep their public names. Comments and docstrings are removed from the Lean
source, as before; each module's subject is in the table above. `lake-manifest.json` and `lean-toolchain` are
unchanged; in `lakefile.toml` only the description changes.

## Release 33 (branch v2)

Release 33 is a preview of v2, in progress, after release 32 on the same branch `v2`; `main` keeps release 19, the
release the Zenodo record cites. It has no new Lean: no module is added, changed, removed or renamed, and the git tree
of `Lex/` is that of release 32 (`7fb4ce02ac12ecaa2247fb0c78986ea6e2f0840b`). What is new is the text of the volumes,
which is not in this repository. The articles named in the table above and in the section on release 32 keep their
numbers.

In the table above 11 subjects are put more exactly: each module `Lex.Clauses.Qual.Annex_...` joins, for each entry of
volume 13, the statements of the theorems that the entry cites, and proves them from those theorems; that they say
what the entry says is read, not checked by Lean.

What follows on release 32 holds for release 33 without change, and so do the records of release 32 in
`verification/`. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged.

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
`Lex.ScarceLots`, `Lex.SureShare`, `Lex.ThirdHarmed`, `Lex.WeightedSides`, `Lex.WiderPayers`: conditions for
transfers, compensation, returns, prices, relief and protections paid by others.
4. Evidence, measures and sanctions. `Lex.AveragedConvictions`, `Lex.ConfinementLots`, `Lex.CriminalLevels`,
`Lex.EmergencyPair`, `Lex.EveryLot`, `Lex.HearingBurden`, `Lex.MeasureLevels`, `Lex.OneSuffering`, `Lex.PatternLots`,
`Lex.SanctionCost`, `Lex.TortureByLot`, `Lex.TrialAveraged`: convictions and measures by lot, with risk averaged and
read ex post; what a sanction in place of torture may cost.
5. Power, copies and reductions. `Lex.BackupRange`, `Lex.CapAtEqualMean`, `Lex.EvenDivision`, `Lex.HardnessDraws`,
`Lex.HardnessReduction`, `Lex.QuorumOverlap`: the cap on power where two shares have the same expected value, the even
division among any number of copies, quorums, and the three-position hardness reduction for every formula.
6. Property in a being. `Lex.NoProperty`, `Lex.Ownership`: `Lex.Ownership` gives what the order of decision keeps on
every menu with laws under which a being is property, a paid seller included, where some bad owner leaves that being
below a level from under which neither the price nor the holding lifts anybody. `Lex.NoProperty` studies a condition
on the feasible laws, that no law makes a being with standing the property of another; release 32 did not adopt that
condition, and none of its other modules assumed it. Since release 34 the code has it for humans, as part of axiom BL,
freedom of the body.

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

Every result is a theorem under named premises and conditions. Where one is needed, the modules usually say so with a model:
a small world, built from the shared model builders, in which the premise fails and the conclusion fails with it
(for example `DueProcess.announced_needed`, `Sanctions.equal_deterrence_needed`). Laws the derivation rejects are stated
as theorems too (a law is not justified, or another is superior to it), and so are the places where the choosers split.

The source release 34 was cut from (the same 1,451 modules, 1,164 of them with their comments, and 38 under other
names) was verified by the procedure of release 19: each module compiled once, on one of several Macs, with (i) a scan
of the source for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` and `set_option
debug`, (ii) a compile with no error and no `sorry`, (iii) an axiom audit of every declaration (only `propext`,
`Classical.choice` and `Quot.sound` admitted) and (iv) a kernel replay with `leanchecker`. A module whose source and
imports are those of an earlier verified run keeps that run's record. What was verified in which text: 287 of the
modules were verified in the very text that is released. The other 1,164 were verified with their comments; their
released text, comments removed, was then compiled once more with no error, each file on one Mac. The compiled files
of the released text were loaded together, and every compiled declaration was compared with that of the verified
source: the same names, kinds, statements and proofs, each module's copy of each declaration included. The axioms used
are propext, Classical.choice, Quot.sound. The record is in `verification/` ("Release 34").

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
cited, by author and year (works cited only for a measurement or an example may be missing):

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
- `Lex.CriminalGeneral`: Becker 1968; Craswell and Calfee 1986; Kaplow 1992; Shavell 1985; Shavell 1990; Shavell 1993; Stigler 1970.
- `Lex.CriminalProcedure`: Grossman and Katz 1983; Landes 1973.
- `Lex.CulturalProperty`: Merryman 1986; Solow 1998.
- `Lex.Cyberspace`: Buchanan 1965; Tiebout 1956.
- `Lex.Defence`: Oi 1967.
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
- `Lex.TaxAdmin`: Allingham and Sandmo 1972; Becker 1968; Kaplow 1992; Kaplow and Shavell 1994; Kleven, Knudsen, Kreiner, Pedersen and Saez 2011; Kleven, Kreiner and Saez 2016; Kydland and Prescott 1977; Weisbach 2002.
- `Lex.TaxBases`: Atkinson and Stiglitz 1976; Auerbach 1991; Auerbach, Devereux, Keen and Vella 2017; Brown 1948; Diamond and Mirrlees 1971; Guerreiro, Rebelo and Teles 2022; Harberger 1962; Keen and Mintz 2004; Kopczuk 2003; Saez 2002; Sandmo 1975; Stiglitz 1982.
- `Lex.TaxFinance`: Auerbach 1991; Constantinides 1983; Domar and Musgrave 1944; Fleischer 2008; Kaplow 1994; Schizer 2001; Shakow 1986; Weisbach 1999; Weisbach 2004.
- `Lex.TaxInternational`: Desai and Hines 2003; McLure 1980.
- `Lex.Torts`: Brown 1973; Posner and Rosenfield 1977; Shavell 1980.
- `Lex.TortsII`: Cook and Graham 1977; Friedman 1982; Kornhauser and Revesz 1989; Landes and Posner 1980; Polinsky and Shavell 1998; Shavell 1985; Sykes 1984.
- `Lex.TradeII`: Bagwell and Staiger 1999; Johnson 1953; Mundell 1961; Sykes 1991.
- `Lex.Transitions`: Kaplow 1986; Kydland and Prescott 1977.
- `Lex.Transport`: Bebchuk and Shavell 1991.
- `Lex.Treaties`: Posner and Sykes 2011; Rosendorff and Milner 2001.
- `Lex.Utilities`: Averch and Johnson 1962; Baron and Myerson 1982; Boiteux 1956; Laffont and Tirole 1993; Ramsey 1927.

In other modules:

- `Lex.ArchitectureAxioms`, `Lex.OneMenu`: Arrow 1959.
- `Lex.ConstDraw`: Ehlers, Peters and Storcken 2002.
- `Lex.CostlyTransfers`, `Lex.LambdaDerived`: Dahlby 2008; Mirrlees 1971.
- `Lex.DrawStatewise`: Diamond 1967; Fleurbaey 2010.
- `Lex.EvidenceBreakpoint`: Blackwell and Dubins 1962; Royall 1997.
- `Lex.HybridCharge`: Roberts and Spence 1976; Weitzman 1974.
- `Lex.HybridRisk`: Otsuka and Voorhoeve 2009.
- `Lex.JointCrimeCourts`: Becker 1968; Kaplow 2011; Png 1986.
- `Lex.LambdaSize`: Saez, Slemrod and Giertz 2012.
- `Lex.MaximalLotteries`: Brandl, Brandt and Seedig 2016; Fishburn 1984; Kreweras 1965.
- `Lex.NYDConstRest`, `Lex.NydFinal`: Kaplow 1986.
- `Lex.NetSize`: Black 1948; Roberts 1977.
- `Lex.NydMxiIntl`: Bulow and Rogoff 1989.
- `Lex.NydMxiTax`: Akerlof 1978; Kleven, Kreiner and Saez 2009.
- `Lex.QuorumOperators`: Reichelt 2026.
- `Lex.ReferencePoint`: Kőszegi and Rabin 2007.
- `Lex.ScaleConstitutive`: Broome 1993.
- `Lex.ScaleRanges`: Dhillon and Mertens 1999; Harsanyi 1955; von Neumann and Morgenstern 1944.
- `Lex.ScaleRobust`: d'Aspremont and Gevers 1977; Bossert and Weymark 2004; Hammond 1976; Roberts 1980; Sen 1970.
- `Lex.VeilRobust`: Gilboa and Schmeidler 1989; Klibanoff, Marinacci and Mukerji 2005.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).
