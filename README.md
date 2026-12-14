# codex

Lean 4 statements and proofs for the Codex (in full, *Codex Veli*, "the Code of the Veil"): a legal code in volumes
0 to 20 derived from one axiom, a social contract made behind a veil of ignorance.

The volumes are to be published separately. This repository holds the Lean development on which they rest and the
means to check it.

## What is here

The one normative axiom is `Contract.Justified` (`Lex.Axioms`): a law is justified when it is feasible and no feasible
law is superior to it, where `l` is superior to `l'` when every chooser behind the veil weakly prefers `l` and some
chooser strictly, over every long enough horizon, the horizon the same for every chooser. Behind the veil one knows
neither the state of the world (which actors are bad) nor which being one is. A chooser values a law by the expected
value of φ(welfare), for a family of choosers φ that are increasing and concave (`Lex.Chooser`): φ the identity is
Harsanyi's utilitarian chooser, and ever more concave φ approach Rawls's maximin in the limit. "Every chooser" in a
docstring means the whole family, Harsanyi and Rawls at once; where a result holds for fewer choosers, the docstring
says which. The other axioms are premises about the world, stated as fields of structures (`World`, `Contract`, and the
institutions) or as named premise structures, never as Lean `axiom` declarations; each theorem names the premises it
uses. `Lex.Model` gives a model in which every axiom holds, and `Lex.Joint` shows that the premise bundles of the whole
code hold together in one model.

The contract is among humans. Every being with a human part counts as human: an individual, a being that merged an
individual and an AI, and the copies or uploads of a human or merged mind (one standing per lineage). AIs without a
human part and animals hold no standing; animals are protected through the humans' own concern for them (premise AW).
The sorts of `Lex.Basic` and the joint models of `Lex.Joint` still admit AIs and animals as beings with standing.
`Lex.HumansOnly` shows that the code restricted to humans is consistent and not vacuous, that without animals standing
drops out of every verdict, and that under premise AW the protection of animals is set by human concern, not by
animal standing.

Each article of the code carries a status, and the docstrings use the same words:

- DERIVED: every law the contract does not reject satisfies it, under the premises named.
- TIE-BREAK: it chooses among the laws the contract does not reject (the cascade below the veil, `Contract.Cascade`:
  protection from suffering, freedom, checks, equal rights, the sustainability floor, majority weighted by standing)
  and never overrides the contract.
- PRIORITY RULE: a rule ranked above the contract, binding only where its derivation fails: the paternalism rules,
  the rule against torture and the rule against killing an innocent to save others, in that order (`Contract.TRules`).
- DEFAULT: where the contract and the cascade leave a choice to the legislature, the admissible set is derived and
  the code states a default within it, which the legislature may change within that set.
- NOT YET DERIVED: no theorem yet; the text so marked is a proposal.

The package has 269 modules in one library, `Lex` (207,595 lines of Lean). Their source states 12,630 theorems
(`theorem` declarations) and keeps 841 deprecated aliases for names that moved between modules; compiled, the
modules hold 35,641 declarations, 25,370 of them theorems (counts of the kernel's constants, auxiliary ones
included, measured by the axiom audit). The core is `Lex.Basic` (the sorts), `Lex.Axioms` (the axiom system, the
principles as theorems or priority rules, the cascade and the order of decision, and the lemmas the modules share),
`Lex.Model` and `Lex.Worlds` (models and the shared model builders). `Lex.Derived` collects the headline results,
one theorem each citing the module theorem that proves it; `Lex.Joint` imports everything. Article numbers in the
docstrings (for example 006.59(b), Article M34(4)(b), K36) are those of the volumes.

| Module | Subject |
| --- | --- |
| `Lex.AIGovernance` | Frontier AI and other dangerous capabilities. |
| `Lex.Accountability` | How office-holders are held to account: elections, terms, removal, and emergency powers. |
| `Lex.Adjudication` | Judges and courts as institutions, derived from the veil. |
| `Lex.Administration` | Liability of the polity for honest error and wrongful acts (compensation from general revenue, the office's Hand rule), compensation for wrongful conviction and detention and the standard of proof, access to the records of offices and reasons for their acts, standing for review, the standard of review (deference by error and capture rates), the civil service (budgets set by ano |
| `Lex.AghionBolton` | Aghion and Bolton (2003), Proposition 1, the optimal majority rule, checked; and the thresholds every chooser admits. |
| `Lex.Animals` | What animals with standing are owed beyond freedom from suffering. |
| `Lex.Antitrust` | Competition law beyond the core's monopoly, caps and mergers, derived from the veil. |
| `Lex.AppealsOscillating` | How many layers of review where review over-corrects (Article K15(4)). |
| `Lex.Application` | Questions that arise when the veil's test is applied to real reforms: composition, unknown backgrounds, compensation, model uncertainty, the threshold criterion, common causes. |
| `Lex.Arrow` | Deciding among three or more options. |
| `Lex.Associations` | Private associations and union representation. |
| `Lex.Axioms` | The axiom system. |
| `Lex.Basic` | The sorts of the axiom system. |
| `Lex.BasicIncome` | Does the code need a basic income? |
| `Lex.BenchmarkGaps` | Questions that a comparison with national law found the derivations had never asked. |
| `Lex.BenchmarkGapsII` | Four questions found by comparing the code with the law-and-economics literature. |
| `Lex.BequestFinite` | The bequest economy of Article X8(2)–(3) with finitely many families, each giver counting its heir's share of its own tax. |
| `Lex.BequestJoint` | One altruistic bequest economy for the whole range of Article X8(2)–(3). |
| `Lex.Bottlenecks` | Control of dangerous capabilities at bottlenecks. |
| `Lex.Bounded.Antitrust` | The results of `Lex.Antitrust` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Associations` | The results of `Lex.Associations` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.BasicIncome` | The results of `Lex.BasicIncome` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.BenchmarkGapsII` | The results of `Lex.BenchmarkGapsII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.BequestFinite` | The results of `Lex.BequestFinite` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.BequestJoint` | The results of `Lex.BequestJoint` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CivilGapsII` | The results of `Lex.CivilGapsII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CommercialFinance` | The results of `Lex.CommercialFinance` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Contracts` | The results of `Lex.Contracts` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.ContractsII` | The results of `Lex.ContractsII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CorporationsII` | The results of `Lex.CorporationsII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CorporationsIII` | The results of `Lex.CorporationsIII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CostBenefit` | The results of `Lex.CostBenefit` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.CulturalProperty` | The results of `Lex.CulturalProperty` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Cyberspace` | The results of `Lex.Cyberspace` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Employment` | The results of `Lex.Employment` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.EqualityII` | The results of `Lex.EqualityII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.ExportRenewal` | The results of `Lex.ExportRenewal` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Family` | The results of `Lex.Family` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Health` | The results of `Lex.Health` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.IP` | The results of `Lex.IP` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.IPII` | The results of `Lex.IPII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Immigration` | The results of `Lex.Immigration` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Insolvency` | The results of `Lex.Insolvency` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Insurance` | The results of `Lex.Insurance` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Intermediaries` | The results of `Lex.Intermediaries` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Lineages` | The results of `Lex.Lineages` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Litigation` | The results of `Lex.Litigation` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.MarketFailures` | The results of `Lex.MarketFailures` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.MarketGapsII` | The results of `Lex.MarketGapsII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.MarketGapsIII` | The results of `Lex.MarketGapsIII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Obligations` | The results of `Lex.Obligations` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Polities` | The results of `Lex.Polities` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Property` | The results of `Lex.Property` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.PropertyII` | The results of `Lex.PropertyII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.QuickWins` | The results of `Lex.QuickWins` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Redistributable` | The results that assume premise R for one law, re-proved under premise R within reach. |
| `Lex.Bounded.Resources` | The results of `Lex.Resources` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Securities` | The results of `Lex.Securities` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.SecuritiesII` | The results of `Lex.SecuritiesII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.SocialInsurance` | The results of `Lex.SocialInsurance` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Succession` | The results of `Lex.Succession` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Tax` | The results of `Lex.Tax` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.TaxBases` | The results of `Lex.TaxBases` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.TaxFinance` | The results of `Lex.TaxFinance` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.TaxInternational` | The results of `Lex.TaxInternational` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.TradeII` | The results of `Lex.TradeII` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Transitions` | The results of `Lex.Transitions` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Transport` | The results of `Lex.Transport` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Treaties` | The results of `Lex.Treaties` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.Bounded.Utilities` | The results of `Lex.Utilities` that assume the transfers premise, re-proved under transfers within reach. |
| `Lex.BoundedDerived` | The headline names of `Lex.Derived` that rest on the unbounded transfers premise, restated for their bounded twins (`Derived.Bounded.<name>`). |
| `Lex.BoundedDerivedAudit` | The axioms of every alias of `Lex.BoundedDerived`. |
| `Lex.BoundedRedistributable` | Premise R (the redistribution of starting endowments for one law) bounded by what the eligible laws can give. |
| `Lex.BoundedRedistributableAudit` | The axioms of the bounded premise R, its model and its twins. |
| `Lex.BoundedRedistributableModel` | The bounded premise R beside every premise of the core, for a group of two, where the core's premise R fails. |
| `Lex.BoundedTransfers` | The transfers premise bounded by what the eligible laws can give (`Contract.BoundedTransfers`). |
| `Lex.BoundedTransfersAudit` | The axioms of the bounded transfers premise, its model and every bounded twin. |
| `Lex.BoundedTransfersModel` | Transfers within reach are consistent with every premise of the core. |
| `Lex.Bridges` | General bridges from a chooser's optimum, a family of laws and the order of decision to the veil's verdict, and fixed welfare shifts from unequal starting levels. |
| `Lex.BurdensFunds` | The burden of proof with unequal costs of proof, and the fine with a full-compensation fund, for every chooser. |
| `Lex.Catastrophe` | Irreversible harm across generations, and where the veil then puts the cap on force and computation. |
| `Lex.Checks` | Checks and balances, clauses (a) and (b) of P3, derived from the veil. |
| `Lex.ChecksOrder` | Checks by bodies, the order of checks and caps, assignment by lot against an assigning official, the checks and suffering steps on benches and layers of review, and the level of review above a polity. |
| `Lex.ChoicesSettled` | Where the choosers split: the two steps that settle it, with a world for each outcome; a sure cost against a chance of harm; several clearing houses; the exposure cap; a hearing on request; a period set in ignorance. |
| `Lex.CivilGaps` | Open points of the civil chapter: piercing, the sorting rule, the commons, caps on hours. |
| `Lex.CivilGapsII` | Open points of the civil chapter: easy rescue, exceptions, exclusions, priority, creditors, whistleblowers, lockouts, common control, lineage estates, forks after an act. |
| `Lex.CommercialFinance` | Secured transactions, mortgages, receivables, payments and the bankruptcy interface. |
| `Lex.Concentration` | Where the veil puts the cap on concentrated power. |
| `Lex.ConflictOfLaws` | Which polity's law governs a case that touches several, which polity's courts hear it, when one polity gives effect to another's judgments, how a child taken across a border is returned, which polity may prosecute, and when a being is handed to another polity's courts. |
| `Lex.ConstGaps` | Open points of the constitution: animal protection over the menu, panels, the reviewed trustee, the declassifier under G3. |
| `Lex.ConstGapsII` | Open points of the constitution: regulation curtailing a protected being, both laws justified on a wider menu, terms, limits and sunsets through the cascade. |
| `Lex.ConstGapsIII` | Open points of the constitution: renewal of emergency powers at a cost, derogation with an independent declarer, the in-work credit. |
| `Lex.ConstPremises` | Four premises of the constitutional chapter made theorems of the veil. |
| `Lex.ContinuumExistence` | Justified laws on a compact menu of laws with continuous welfare. |
| `Lex.Contracts` | Contract law (the civil-law chapter). |
| `Lex.ContractsII` | The rest of the law of contract. |
| `Lex.CopiesPair` | The veil's verdict on a pair of beings of unequal chances, as copies of lineages of unequal size: fraud, transfers, liability, divisions, pools. |
| `Lex.CoreInstances` | The core's general lemmas instantiated where the Codex read them without a theorem of their own. |
| `Lex.Corporations` | Legal entities and corporations, the civil-law chapter. |
| `Lex.CorporationsII` | Partnerships; distributions and fraudulent transfers; non-profits and cooperatives; entities with no beings behind them; owners beyond the residual and codetermination. |
| `Lex.CorporationsIII` | Directors' duty of care and the business judgment rule; voting, proxy contests and derivative suits; controlling shareholders, freeze-outs and executive pay; competition among polities' corporate laws. |
| `Lex.CorrelatedBenches` | The size of a bench whose judges' errors are dependent (Article K11(5)). |
| `Lex.CostBenefit` | The cost–benefit method, derived from the veil. |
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
| `Lex.Criminal` | The criminal-law chapter, derived from the veil. |
| `Lex.CriminalGaps` | Open points of the criminal chapter: exceptions with deep losses, fines to victims and funds, entity fines, penal labour, solicitation. |
| `Lex.CriminalGeneral` | The general part of criminal law, derived from the veil. |
| `Lex.CriminalProcedure` | Criminal procedure, derived from the veil. |
| `Lex.CulturalProperty` | Restitution of stolen and looted cultural property (good-faith purchase, limitation, the discovery rule), export bans and national treasures against purchase options, moral rights in works of art, resale royalties (droit de suite). |
| `Lex.Cyberspace` | Where beings that live in cyberspace are governed, what they own, how their hosting, security, taxes, data, moves and copies are ruled, and how polities act against offences and operations across their borders. |
| `Lex.Defence` | Armed forces under civilian control, deployment by concurrence, national consent and the pooled force, conscription as a tax in kind, conscientious objection, strikes in the armed forces, and resistance as a last resort. |
| `Lex.Defences` | Justifications and excuses, derived from the veil. |
| `Lex.Derived` | The headline results in one place. |
| `Lex.DeterrenceMargin` | When a least sufficient fine exists, the margin it needs under uncertainty, when a schedule displaces offenders to worse acts, and the price of a corrupt concurrence. |
| `Lex.DoubleDistortion` | Redistribute through the tax system, not through legal rules (Kaplow and Shavell 1994), and where the veil agrees or differs. |
| `Lex.DueProcess` | The rule of law and criminal procedure, derived from the veil. |
| `Lex.Education` | Education. |
| `Lex.EducationII` | Rights within schools and universities (Article 006.76). |
| `Lex.Elections` | The vote, representation and its finance. |
| `Lex.Employment` | Labour law. |
| `Lex.Environment` | When the contract under the veil protects Earth's environment. |
| `Lex.EqualRights` | P1 (equal rights) derived from the contract under the veil. |
| `Lex.EqualityII` | Remedial and affirmative measures, indirect discrimination, accommodation, legal sex and sex-separated settings. |
| `Lex.EqualizeBound` | The equal split of the largest total is justified; a model for the double distortion's headline. |
| `Lex.Evidence` | The law of evidence, derived from the veil. |
| `Lex.Existence` | The order of the veil, the existence of justified laws, and the independence of six of the code's principles from the veil. |
| `Lex.ExportRenewal` | The charge on exports in a general linear market (Article X33(2)(a)), and the renewal of emergency powers when concurrence has a cost (Const. Art. 102(4)). |
| `Lex.Family` | The family. |
| `Lex.FederalCourts` | Levels of government in conflict, and courts of several levels, derived from the veil. |
| `Lex.Finance` | Financial stability (laws against market failures). |
| `Lex.ForceDefence` | Force in defence, three questions the code left open. |
| `Lex.FoundationsGaps` | Exit, risk-sharing between units and a costly rotation: what moves the veil between levels of government, and when equal rights by rotation are derived. |
| `Lex.FourLimits` | One society with courts in which all four domain limits hold together with the core's premises and the ranked rules; what each limit excludes, and what the choosers would say of it. |
| `Lex.Freedom` | P7 (freedom) restated as an ex ante weighing and derived from the veil; paternalism as the code settles it. |
| `Lex.GlobalGoods` | Global public goods and their institutions. |
| `Lex.Health` | Health law derived from the veil. |
| `Lex.HumanRights` | The constitution's rights for every being in every polity; review above the polity; exhaustion of local remedies as subsidiarity; derogation in emergencies, never from the rights ranked above the contract; individual complaint; refugees (non-refoulement a fortiori from the migration weighing, exclusion by conduct only, burden sharing by tradable quotas with transfers, displacement |
| `Lex.HumansOnly` | The Codex restricted to humans is consistent and not vacuous; without animals standing drops out of every verdict; premise AW, animal protection through human concern. |
| `Lex.IP` | Intellectual property (civil law). |
| `Lex.IPII` | Intellectual property, second part. |
| `Lex.Immigration` | The procedure of admission, removal and detention, and the schemes that ration labour migration where a restriction stands. |
| `Lex.Insolvency` | Insolvency, credit and the enforcement of judgments. |
| `Lex.Insurance` | Insurance markets and insurance law. |
| `Lex.Intermediaries` | The liability of intermediaries (hosts, platforms, search, networks) for what their users publish; the moderation of platforms and due process for their users; the allocation of radio spectrum and the non-discrimination of traffic by networks (net neutrality). |
| `Lex.International` | International (and interplanetary) law. |
| `Lex.Interpretation` | Interpretation and conflicts of norms, derived from the veil on an error-cost model of courts. |
| `Lex.IntlGaps` | Open points of the international chapter: affected beings from welfare, misattributed operations, moving hardware, indivisible stakes, border adjustments, force on a host's territory, extinction. |
| `Lex.IntlGaps2` | Open points of the international chapter: occupation, detention of prisoners on hardware, refugees' choice, abatement over generations. |
| `Lex.Joint` | The core's premise bundles, version 2 and versions 3 to 8 (the whole code, the 116 modules that `Lex.Derived` imports), hold together in one model, with module models for what is not a statement about one contract. |
| `Lex.JointAll` | One society for as many subject modules' premise structures as can be joined, and the one that cannot (the transfers premise). |
| `Lex.JointAllBound` | The transfers premise holds for no group of two in a society that meets the core's premise E4. |
| `Lex.JointAllII` | One society for the core, the humans-only premises, bounded transfers for every finite group of the individuals transfers reach, and every premise structure `Lex.JointAll` joins. |
| `Lex.JointAllIIAudit` | The axioms of the joint society with transfers. |
| `Lex.JointAllIIBound` | Where bounded transfers cannot reach in the joint society, and why. |
| `Lex.JointAllIICore` | The core's premises in the society with transfers. |
| `Lex.JointAllIIMore` | Further premise structures joined in the society with transfers, each with bite. |
| `Lex.JointAllIISociety` | The joint society with laws that carry transfers. |
| `Lex.JointSociety` | One model of a whole society in which the core, humans-only and animal-welfare premises, the domain limits and several subject premises hold together. |
| `Lex.KernelChoice` | A wider family of choosers, which also minds unequal prospects or states bad for all, gains only at exact ties and loses rejections; the version used only at ties. |
| `Lex.Lineages` | The life events of a lineage (forking, emancipation, merging, deletion, suspension, restoration), the identity of copies for acts, self-ownership and the controller, recusal and benches, and one estate and one grant per lineage. |
| `Lex.Litigation` | Civil litigation, derived from the veil. |
| `Lex.LongHorizon` | Superiority as eventual strictness; recurring futures decided by finitely many inequalities; a compact menu on which no law is justified. |
| `Lex.LongRun` | Verification against prohibition for a recurring irreversible hazard. |
| `Lex.Majority` | Deciding between two options. |
| `Lex.MarketFailures` | Market failures, their least restrictive corrections, and the test for regulation. |
| `Lex.MarketGaps` | Open points of the market chapter: the freedom step where the curtailed being is also protected, home instruction, minimum wage, mergers. |
| `Lex.MarketGapsII` | Open points of the market chapter: the equal split of the largest total, a kind rule against no control, prudence. |
| `Lex.MarketGapsIII` | Open points of the market chapter: self-preferencing by a gatekeeper, a cap's reset and capture, state aid. |
| `Lex.Markets` | The welfare theorems, and what the veil makes of free markets. |
| `Lex.Mergers` | A merger of humans, copies included: the merged being's share of standing, and no new lineage by merger. |
| `Lex.Model` | A model of the axiom system. |
| `Lex.ModelCertify` | The veil's test across admitted models of the world when no probability over them is agreed (Article 140(3)). |
| `Lex.ModelPriors` | Certified across unresolved models exactly when superior at every prior that gives each model some weight; what fails without that premise; a law beaten at every prior with no one law certified over it. |
| `Lex.NationalSecurity` | State secrecy and classification, secrets in court and secret courts, military justice, investment screening and emergency economic powers, derived from the veil. |
| `Lex.Obligations` | Agency, unjust enrichment, rescue. |
| `Lex.Organs` | The organs of the polity. |
| `Lex.OrgansII` | Clemency and pardon; legislative inquiry. |
| `Lex.Peace` | Non-intervention and its limits, self-defence of a polity, the causes of war and their remedies, the credibility of collective security under the caps on force, and economic sanctions. |
| `Lex.PersonalRights` | Dignity as rules against standards under G; life and the integrity of body and substrate; torture; slavery and forced labour; conscience and neutrality; mental integrity; assembly and association; end of life; abuse of rights and forfeiture; the liberal paradox. |
| `Lex.Policing` | Search and the warrant, thresholds of suspicion for each measure, mass surveillance and the data it gathers, force by officials (necessity, recording, review), entrapment, interrogation without coercion, robots using force in policing, and strikes by the police. |
| `Lex.Polities` | The formation, size, borders and membership of polities, the right to leave, and fiscal federalism. |
| `Lex.Population` | Copy counts, the veil over variable populations, population principles, procreative and creative liberty, no creation below the floor, and abortion. |
| `Lex.Profession` | The duties of counsel and the regulation of legal services, AI included. |
| `Lex.Property` | Property, the commons, Coase, environmental trusteeship, takings, data. |
| `Lex.PropertyII` | Original acquisition, finders, good-faith purchase, registries, adverse possession, servitudes and the dead hand, zoning, tenancy, congestion charges. |
| `Lex.Proportionality` | P2, the principle of proportionality, and sanctions proportional to harm. |
| `Lex.PublicDebt` | The budget and public debt, the audit of public accounts, seigniorage, user charges, and sovereign debt. |
| `Lex.QuickWins` | Short results for open items of the market, tax and civil chapters. |
| `Lex.QuorumSize` | What a higher quorum protects and what it costs: which quorums the contract keeps; a bench grows at most with the logarithm of the stake. |
| `Lex.RankedRules` | The three ranked rules (against torture, hard paternalism and irreversible surrender, and killing an innocent as a means) derived from the veil for every chooser under named premises, with the models that mark where each still binds as a priority rule. |
| `Lex.Recount` | The cascade's suffering step does not count copies. |
| `Lex.Rectification` | Rectification of past injustice, indigenous peoples, transitional justice. |
| `Lex.RecurringMenus` | A justified law on a compact menu whose laws' futures recur alike; improvements no single threshold chooser sees at every horizon. |
| `Lex.Regulation` | How offices make rules and decide on single beings, and when courts review them. |
| `Lex.RegulationMenu` | The band of Article M3 for any menu of feasible laws. |
| `Lex.Remedies` | Interim relief, protection orders, coercive enforcement of non-money orders, contempt, and declaratory relief. |
| `Lex.Representation` | The beings who hold positions behind the veil but cannot vote. |
| `Lex.Resources` | Water rights, electricity markets and transmission, agricultural support and public lands, derived from the veil. |
| `Lex.RetreatRegion` | The duty to retreat: the exact region in which every chooser agrees, unequal starting levels, and polities read through their members (Articles R25(4), I17(5)). |
| `Lex.Review4.Inheritance` | A finite-family inheritance example on `Lex.BequestFinite`'s definitions: a rate no other rate Pareto-dominates that every chooser still rejects (Article X8(2)(d)). |
| `Lex.Review4.RestrictedTrial` | Trials in which only admissible verdict rules are feasible: the prosecution's burden of persuasion re-proved over admissible rules. |
| `Lex.Review4.Threshold` | A tie on a chooser's threshold: the no-ties hypothesis of `DueProcess.Trial.threshold_justified` cannot be dropped. |
| `Lex.Review5` | Corrections: penal orders carry the conviction's stigma, and child support paid by several parents. |
| `Lex.Review6` | Corrections: court error both ways, the royalty band of a compulsory licence, fraud at the boundary, a cap on a user's loss and its care, a cut under a common shock, discharge of a tort debt that deters nothing. |
| `Lex.Review7` | Corrections: disclosure priced at the chance the discloser faces, and four results restated under transfers within reach. |
| `Lex.Robustness` | Comparisons with a sure baseline, the limits of clean records, the largest objection and how error moves it, the scale of welfare, and ranges of weights. |
| `Lex.RuleResidues` | With the deepest loss on its side a ranked ban is never beaten and only settles a split; a ranked rule set aside only in the cases in which it cannot be met; a limit on the menu is not a tie-break. |
| `Lex.Sanctions` | The law of sanctions, derived from the veil. |
| `Lex.Securities` | Securities markets, takeovers, run-prone non-banks and cross-border bank resolution. |
| `Lex.SecuritiesII` | Private enforcement of securities law, offerings and exemptions, auditors, funds and pension plans, derivatives and market infrastructure. |
| `Lex.SharesGain` | A local, bounded transfers premise (`Contract.SharesGain`) in place of the global, unbounded one, with a model where only the local one holds. |
| `Lex.SharesGainII` | The modules' "given transfers" rejections re-proved under `SharesGain`. |
| `Lex.Simplicity` | Simplicity of the law, derived from the veil as a corollary of efficiency (P6). |
| `Lex.SocialInsurance` | Social insurance, old-age provision and the safety net. |
| `Lex.Space` | Resources, orbits, liability, planetary protection and colonies, derived from the veil. |
| `Lex.SpecialPart` | The special part of criminal law, the catalog of offences, derived from the veil. |
| `Lex.Speech` | Freedom of expression and information, and privacy, derived from the veil. |
| `Lex.StandardsBurdens` | Proof standards and burdens that earlier modules left open. |
| `Lex.Standing` | Who holds standing, and how much. |
| `Lex.StatusLifts` | Theorems for four statuses: a settlement releasing a third party, polities that differ, a sellers' cartel facing a monopsony, liability for insecure products. |
| `Lex.StopLoss` | The stop-loss test: every chooser weakly prefers one law to another exactly when every cutoff chooser does, at finitely many cutoffs. |
| `Lex.Subsidiarity` | P4 (subsidiarity) derived from the veil. |
| `Lex.Succession` | Intestacy, testamentary freedom, dependants' maintenance, formalities, trusts and fiduciaries, the dead hand (perpetuities and cy-près), spendthrift trusts, succession in lineages, beings that need not die, deletion and estates. |
| `Lex.Suffering` | Protection from pain and suffering (P5). |
| `Lex.Supermajority` | Which voting threshold a constitution should require. |
| `Lex.Tax` | Tax law. |
| `Lex.TaxAdmin` | The administration of taxes, derived from the veil. |
| `Lex.TaxBases` | The design of the actual taxes. |
| `Lex.TaxFinance` | The taxation of financial instruments and of carried interest (Article 007.44). |
| `Lex.TaxGaps` | Open points of the tax chapter: the budget in real resources and copies, transfers per child, the export charge, shared taxes, amnesty and hardship, the annual tax's base. |
| `Lex.TaxGaps2` | The lower end of the inheritance rate with unequal families, without transfers. |
| `Lex.TaxInternational` | International taxation (topics 007.36, 008.28, 008.32 in part). |
| `Lex.TermsEmergencies` | Term limits, emergency powers, the renewal of emergency powers and the frequency of elections, for every chooser. |
| `Lex.ThreeActors` | The model results that G3 excludes, restated with three actors (a repair module). |
| `Lex.ThreeActorsII` | G3 forms of the two-actor models of Contracts, Torts, IP, Corporations, Freedom, Speech, International, LongRun and Bottlenecks. |
| `Lex.Torts` | Liability for accidents and harm. |
| `Lex.TortsII` | The second torts module. |
| `Lex.TradeII` | The law of trade, standards, investment and money across borders, and the border adjustment of harm charges. |
| `Lex.Transitions` | Legal change. |
| `Lex.Transport` | Carriage of goods and passengers, and maritime private law. |
| `Lex.Treaties` | The law of treaties, their enforcement, international organizations, the rank of treaties in a polity's law, immunities, and treaties that bind the future. |
| `Lex.UniformHorizon` | The uniform horizon order: one horizon for every chooser, against the earlier order in which the horizon could depend on the chooser. |
| `Lex.Utilities` | The regulation of network industries (electricity, gas, water, telecommunications, rail), derived from the veil. |
| `Lex.VeilAnimals` | The veil's own verdict on animal-use bans, the burden of proof on a balanced record, and confiscated proceeds of crime. |
| `Lex.VeilCheck` | The veil's test as a finite check at the welfare levels that occur, for distributions and for laws; a decision procedure and the tactic `veil_decide`. |
| `Lex.VeilChoices` | Dignity apart from welfare, and incapacitation under criteria made after the act, put to the veil's test. |
| `Lex.VeilRanked` | How far the veil reaches into the ranked rules (certified torture, private rescue, a judgment of doom), and the exposure cap, confinement, retreat and the duty to create. |
| `Lex.VotingMath` | Voting mathematics that the Codex cited without proof. |
| `Lex.WarLaw` | The law of armed conflict (jus in bello) and international crimes, derived from the veil. |
| `Lex.WeightedSupermajority` | Supermajorities, entrenchment, unamendability and the duty to act, with votes weighted by standing. |
| `Lex.WeightedVoting` | Collective decisions with votes weighted by standing. |
| `Lex.WithinRules` | The derived principles for a law justified only within the ranked rules (Article 61(3)), and the guarantees of the ranked rules (Article 64(4)). |
| `Lex.Witnesses` | Imports the five parts below: every headline theorem of `Lex.Derived` with hypotheses that can hold together is shown not to be vacuous. |
| `Lex.WitnessesA` | Non-vacuity witnesses, first part: the principles, the cascade and the order of decision, votes and social choice, courts, civil and criminal law. |
| `Lex.WitnessesB` | Non-vacuity witnesses, second part: finance, bottlenecks, the long run, tax, courts and juries, the order of decision, the core's tools. |
| `Lex.WitnessesC` | Non-vacuity witnesses, third part. |
| `Lex.WitnessesD` | Non-vacuity witnesses, fourth part: the transfers premise and allocation, in small three-being models and in the joint model. |
| `Lex.WitnessesE` | Non-vacuity witnesses, fifth part: conflict of laws, transitions, population, the last chapters' premises, the reform and error tools, the benchmark questions. |
| `Lex.Worlds` | The shared model builders. |
| `Lex.WrongfulConvictions` | The least deterring fine where those who did not offend may also be convicted. |

## Release 2

Release 2 adds one module, `Lex.AghionBolton`; the other 118 modules are unchanged from release 1. It imports only
mathlib and `Lex.Basic`, and is not imported by `Lex.Derived` or `Lex.Joint`. It formalizes Proposition 1 of
P. Aghion and P. Bolton, "Incomplete Social Contracts", *Journal of the European Economic Association* 1 (2003)
38–67 (Sections 2.4–3.2: Lemma 1, equations (1)–(5), Proposition 1 and the comparative statics after it), and then
judges the same thresholds by every chooser behind the veil. The names below are in `Lex.AghionBolton.Econ`.

- Lemma 1 is derived, not assumed: equation (1) is the chance-weighted sum of the payoffs over the four positions
  behind the veil (fortunate or harmed, in the coalition or in the minority) (`value1_id`), equation (2) likewise
  (`value0_id`), and the paper's `Π` is the veil's utilitarian value (`P_eq_veil`). Proposition 1 is proved as an
  exact argmax over the rules in `(0, 1]` (`opt_iff`, `opt_iff_mstar`, `prop1_interior`, `prop1_unanimity`).
- A sign error in the printed condition (5) and in the display of `Π¹(m*)`: the bracket printed as
  `b(1 − m̂) + w m̂ − c` should be `b(1 − m̂) + c − w m̂`, which is `(1 − m*)(w(1 − λ) + b)` (`P1_mstar`; `cond5` is
  the corrected condition, `cond5printed` the printed one; `printed_P1_mstar_wrong`). Counterexample to the printed
  proposition (`printed_prop1_fails`): `m̂ = 1/2`, `B = 11/6`, `b = w = 1`, `c = 1/4`, `λ = 1/2`. A1 and (4) hold and
  the printed (5) fails, so the printed proposition selects unanimity; but `m* = 5/6` is the unique optimum, with
  `Π(m*) = 13/12 > 1 = Π(1)`.
- Hypotheses added: `λ < 1`, unstated in the paper (in `Hyp`); "(4) implies `m* < 1`" holds only with (4) strict
  (`mstar_lt_one_iff`; at equality `m* = 1`, `mstar_eq_one_of_cond4_eq`); and Proposition 1 needs the budget half of
  assumption A1 (`prop1_needs_budget`: without it, (4) and (5) can hold while `m*` is strictly worse than unanimity).
- The Codex's verdict, for every chooser (Harsanyi and Rawls at once), under A1: a threshold in `(0, 1]` is justified
  if and only if it is unanimity, or it is `m*` with (4) strict and the corrected (5) holding (`justified_iff`).
  Unanimity is always justified (`unanimity_justified`). `m*` is justified if and only if the corrected (5) holds
  (`mstar_justified`; when (5) fails, unanimity is superior to it, `mstar_rejected`). `m*` is never superior to
  unanimity (`mstar_not_superior`): the utilitarian strictly prefers `m*` exactly when (5) holds
  (`utilitarian_prefers_mstar_iff`), while every cautious chooser `min · k` with `−b < k ≤ w` strictly prefers unanimity whenever `m* < 1`
  (`cautious_prefers_unanimity`). Every other threshold is rejected for every chooser: a rule other than `m*` that
  produces the good is rejected by `m*` (`good_rejected`), and a rule short of unanimity that does not produce it is
  rejected by unanimity (`nogood_rejected`).

The module was compiled, audited and replayed in the kernel with `leanchecker` once, on one Mac (an Apple M4 Pro);
the record is in `verification/`.

## Release 3

Release 3 adds fourteen modules; the 119 modules of release 2 are unchanged, and `lakefile.toml` changes only in its
description (the contract among humans). The new modules prove what the volumes had marked NOT YET DERIVED, and
`Lex.HumansOnly` supplies the contract among humans. None of them is imported by `Lex.Derived` or `Lex.Joint`. What
each proves, for every chooser unless it says otherwise:

- `Lex.RegulationMenu` (Article M3; Const. Art. 132(4)): a regulation that wins in expectation but loses to the market
  where the regulator is captured is incomparable with the market law in every contract; both are justified when every
  feasible law is dominated by a mixture of the two, and a third law better for some and worse for none rejects both.
- `Lex.CorrelatedBenches` (Article K11(5)): where judges decide as one with chance `ρ`, each further pair of judges is
  worth `(1 − ρ)` times its worth under independence; a bench is justified exactly when it has at least the pairs
  worth their cost, and at `ρ = 1` the single judge is the only justified bench.
- `Lex.AppealsOscillating` (Article K15(4)): where review over-corrects, the error rate alternates; one layer of
  review is always justified, none as well exactly when the first layer is not worth its cost, and never two or more.
- `Lex.BequestJoint` (Article X8(2)–(3)): in one altruistic bequest economy, given transfers only the subsidy rate
  `−1/β` is justified; without transfers no rate above `(k̄ − kmin)/(2k̄ − kmin) ≤ 1/2` is, and below it the choosers
  split.
- `Lex.WithinRules` (Const. Arts. 61(3), 64(4)): a law justified only within the ranked rules keeps each derived
  principle where the better law its derivation uses is permitted, and loses it otherwise (counterexamples); the
  ranked rules bind in rank order.
- `Lex.HumansOnly` (Const. Arts. 5, 7(4), 28(2)): the code restricted to humans is jointly consistent; without animals
  standing drops out of every verdict; premise AW sets the protection of animals by human concern.
- `Lex.ForceDefence` (Articles R25, R28, I17, I53): lethal force for property is ruled out by its abuse above a bound,
  not by the veil; a duty to retreat is superior exactly when retreating costs less than the least sufficient force
  (where it lets no attack through); where review keeps abuse below the honest gain, a ban on all incidental harm in
  defence is never superior to the Hand rule.
- `Lex.ChecksOrder` (Const. Arts. 67, 74; K8; I45): checks by bodies derived from the veil; a check that cuts harm
  comes before a cap exactly when it costs no more than the cap gives up; assignment by lot beats an assigning
  official; review of a polity's acts sits at a level above it.
- `Lex.QuickWins` (M2, M4, M33, M47, X6, X33, V63, V71, V84, V148): ten short results, among them that restrictiveness
  is a partial order, that the family of choosers fixes no precautionary term, and that, given transfers,
  insuring one's own intentional harm is not justified where damages would deter.
- `Lex.CoreInstances` (M3, M24, M25, M30, M34; Const. Art. 132(4)): the core's general lemmas instantiated: a
  regulation with a capture state is never superior to the market law, the freedom step in the band, and a sure law
  superior at the tie.
- `Lex.ConstPremises` (Const. Arts. 46, 58, 59, 60): the ban on buying votes, neutrality's second ground, a checked
  trustee against an imperfect floor, and unamendability over an unbounded horizon, as theorems of the veil.
- `Lex.StandardsBurdens` (R2–R4, K36, K44, V43; Const. Art. 32): with deterrence, the utilitarian's standard of proof is
  a floor for every justified law where the sanction is the more severe loss and a ceiling where the harm is; the fine
  to the victim; the burdens on a justifying defence.
- `Lex.TermsEmergencies` (Const. Arts. 91, 98, 102): the admissible term limits, sunset periods, renewal of emergency
  powers and terms between elections, for every chooser where earlier modules had the utilitarian's optimum only.
- `Lex.VotingMath` (Const. Arts. 55, 56, 93; I1(5)): no apportionment for four regions satisfies quota and
  population monotonicity (Balinski and Young); the median rule is strategy-proof on single-peaked preferences; the
  Schulze and ranked-pairs methods elect the Condorcet winner; one vote per polity depends on borders.

The fourteen modules are, byte for byte, those of a development commit that was verified in full (all 132 modules of
the commit, each once, on one of six Macs); the record is in `verification/`.

## Release 4

Release 4 adds four modules; the 133 modules of release 3 are unchanged, as are `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain`. They prove the conditions a second prepublication review asked for. None of them is imported by
`Lex.Derived` or `Lex.Joint`. What each proves, for every chooser unless it says otherwise:

- `Lex.RetreatRegion` (Articles R25(4), I17(5)): the exact chooser regions for a duty to retreat, also for polities.
- `Lex.BurdensFunds` (V43(4), K48(1), R4(6)–(8)): burdens of proof with unequal costs; fines with a compensation fund.
- `Lex.ExportRenewal` (X33(2)(a); Const. Art. 102(4)): the export charge in a general linear market; emergency renewal
  with a cost of concurrence.
- `Lex.BequestFinite` (X8(2)(d)): bequest taxes with finitely many families sharing the rebate.

The four modules are, byte for byte, those of a development commit that was verified in full (all 136 modules of the
commit, each once, on one of six Macs); the record is in `verification/`.

## Release 5

Release 5 adds eight modules; the 137 modules of release 4 are unchanged, as are `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain`. None of them is imported by `Lex.Derived` or `Lex.Joint`. They are of three kinds.

- General bridge lemmas, in `Lex.Bridges`, for every chooser: a law that some chooser values strictly above every
  other feasible law is justified; a weak utilitarian optimum can be rejected (a model shows an unequal law that ties
  with an equal one for the utilitarian, while every chooser prefers the equal one); a law justified within a family
  is justified in the whole set when every law outside the family is weakly worse than one inside it; a justified law
  survives the order of decision when each ranked rule and each step is met or met by no law; and fixed welfare shifts
  from unequal starting levels are compared exactly for two beings, and by a transport condition for any number.
- One model of a whole society, in `Lex.JointSociety`: a single world and contract in which the core premises, the
  humans-only and animal-welfare premises, the domain limits and the premise structures of several subject modules
  hold together. Its docstring lists what the model does not carry, and why.
- Non-vacuity witnesses, in `Lex.WitnessesA` to `Lex.WitnessesE`, collected by `Lex.Witnesses`: for 371 of the 372
  headline theorems of `Lex.Derived`, some model meets every hypothesis at once, either by a theorem
  `<headline>_nonvacuous` or by a model elsewhere in the package. The one left out, `badMinority_not_two`, has the
  conclusion `False` by design. Where a witness is degenerate, its docstring says so.

The eight modules are, byte for byte, those of a development commit that was verified in full (all 144 modules of the
commit, each once, on one of six Macs); the record is in `verification/`.

## Release 6

Release 6 adds one module, `Lex.RankedRules`; the 145 modules of release 5 are unchanged, as are `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. It imports only `Lex.Bridges`, and neither `Lex.Derived` nor `Lex.Joint`
imports it. It derives the three rules the code ranks above the contract (Const. Arts. 13(1) and (5), 24(3), 64(1))
from the veil, for every chooser, under named premises, each with a witness model in which the premises hold: the ban
on torture where torture's yield is unreliable (premise U), or where its losses are deep and its expected harm exceeds
its expected prevention; the ban on killing an innocent to save others where the permission does not lower the death
toll (premise T); the ban on hard paternalism where the being knows its own state, or can reverse its choice, and
nobody else is affected; and the refusal to enforce an irreversible surrender where damages make the counterparty
whole. Counterexample models mark where each derivation fails and the rule binds only as a priority rule: the ticking
bomb with reliable information, the bare trolley, the irreversible gamble on which the choosers split, and the
judgment-proof promisor.

The module is, byte for byte, that of a development commit that was verified in full (all 145 modules of the commit,
each once, on one of six Macs); the record is in `verification/`.

## Release 7

Release 7 changes comments only, in one module, `Lex.RankedRules`: its header no longer refers to a file outside this
repository and states the unreliability of torture's results in the module's own words. No declaration, statement or
proof changed; the other 145 modules, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged. The
module is, byte for byte, that of a development commit that was verified in full (all 145 modules of the commit, each
once, on one of six Macs); the record is in `verification/`.

## Release 8

Release 8 adds twenty modules; the 146 modules of release 7 are unchanged, as are `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. None of them is imported by `Lex.Derived` or `Lex.Joint`. They are of four
kinds; what each proves is for every chooser unless it says otherwise.

- The stop-loss test, in `Lex.StopLoss`: every chooser weakly prefers one law to another exactly when every cutoff
  chooser `min (·, t)` does, and only the finitely many welfare levels the two laws give need to be tried as cutoffs.
  Where every being belongs to a generation up to some horizon, `Prefers`, `Superior` and `Justified` reduce to
  finitely many linear inequalities; for any number of beings the test is necessary, and sufficient when it holds
  uniformly in the cutoff. It makes exact the fixed-shift step of `Lex.Bridges` for any number of shifted beings. A
  three-being model, `(1, 2, 4)` against `(0, 3, 3)`, shows it at work.
- Core lemmas for chains, lineages and transfers:
  - `Lex.EqualizeBound`: a law that gives every member of a group of equal chances the same welfare, at a level no
    feasible law's group total can exceed per member, and leaves nobody outside the group worse off, is justified.
    With it, the headline of `Lex.DoubleDistortion` has a model in which all its hypotheses hold.
  - `Lex.CourtsChain` (Const. Art. 41(2); Articles K14, K15): appeal chains whose levels differ (full review, review
    of the cases appealed, a summary level that confirms or remits). Review that makes more errors than it catches
    hurts at every number of layers; a stage lowers the error exactly when the error entering it is above its own
    level, and helps or hurts in a chain by the product of the later stages' slopes; among any family of costed
    procedures the justified ones are characterized exactly. In a court model where full review over-corrects, only
    full review followed by a summary level is justified.
  - `Lex.CopiesPair`: the veil's verdict on a pair of beings of unequal chances, as copies of lineages of unequal size
    are (a copy in a lineage of `k` weighs `1/k`): exact conditions for a pair moved on an event; fraud on a copy
    victim, where enforcement can be superior to voidability; transfers to and from copies (superior when the payer
    weighs less, never every chooser's when it weighs more); liability of one copy; divisions of an estate when a
    merger is undone; insurance pools of lineages of unequal size. Models show each case.
- A bounded transfers premise:
  - `Lex.SharesGain`: the core's premise `Contract.Transfers` makes every member's feasible welfare unbounded, so it
    cannot hold beside a fixed present environment or a member that cannot suffer. The local premise
    `Contract.SharesGain` asks only that the gain of one law over another can be shared within the group by one
    feasible law, every member ending no worse off; its transfers are bounded by the two laws. `Transfers` implies it,
    and a model holds it beside both premises that defeat `Transfers`.
  - `Lex.SharesGainII`: each "given transfers" rejection of the earlier modules re-proved under `SharesGain`, as a
    new theorem whose name ends in `_of_sharesGain` (or `_of_sharesSure`) in the namespace of the original; each
    implies its original.
- Results for open points of the chapters, each with its counterexamples where the choosers split:
  - `Lex.MarketGaps`, `Lex.MarketGapsII`, `Lex.MarketGapsIII` (market failures): the freedom step where the curtailed
    being is also protected, exactly; home instruction, a minimum wage in the monopsony band, mergers without
    transfers; the equal split of the largest total; a kind rule, never superior to no control, which the veil does
    not exclude by itself (a model where it, its mirror, no control and control of both are all justified); no chooser
    is prudent everywhere, and the choosers split on prudence; self-preferencing by a gatekeeper; a cap's reset and
    the regulator's capture; state aid where polities value a producer differently, where aid at the full Pigou
    charge can lose to the race.
  - `Lex.CourtsGaps` (courts): one threshold form for measures, detention and interim relief; overruling;
    incapacitation below the abuse bound; collateral review; offers of settlement; review of arbitral awards;
    peremptory challenges; publication of votes; choice of fact-finder, each by an exact condition.
  - `Lex.CivilGaps`, `Lex.CivilGapsII` (civil law): piercing where it deters in no state; the sorting rule; the
    commons; caps on hours; damages for a failure of easy rescue; exclusions with unequal gains; purchase-money
    priority; creditors who cannot spread risk, where a cautious chooser can reject protection; liability against
    property rules; whistleblowers and lockouts; a model of common control; lineage estates; a fork history from
    which the identity of an act's doer and its later copies is built.
  - `Lex.TaxGaps`, `Lex.TaxGaps2` (tax): the two-type results with the budget in real resources and copies among the
    taxpayers, where laissez-faire can be justified; transfers per child where the children are copies; the export
    charge with any demand; shared taxes; amnesty and hardship relief; the base of the annual tax; and, without
    transfers, no Pareto argument fixing the lower end of the inheritance rate where families are unequal (two rates
    both undominated in a two-family example).
  - `Lex.IntlGaps`, `Lex.IntlGaps2` (international law): the beings a task affects, defined from welfare;
    misattributed operations; hardware that moves faster than a decision; indivisible stakes and courts; border
    adjustments in Barrett's model; force on a host's territory; extinction; occupation, read as guardianship only;
    detention of prisoners who run on hardware; refugees' choice of destination in the quota market; abatement over
    generations, which the generation that abates gains nothing from.
  - `Lex.ConstGaps`, `Lex.ConstGapsII`, `Lex.ConstGapsIII` (the constitution): animal protection over the whole menu
    and through the cascade; a panel against a single checker; the trustee's veto under a fallible court; the
    declassifier under G3; a regulation curtailing a being it protects; market law and regulation both justified over
    a wider menu; terms, term limits and sunsets through the cascade; renewal of emergency powers at a cost; derogation
    with an independent declarer; and an in-work credit with a taxed high earner, to which a floor paid from the same
    tax is superior.
  - `Lex.CriminalGaps` (criminal law): exceptions with deep losses, where below the abuse bound both laws are
    justified and the choosers split; never convicting, with the fine paid to the victim; a fine with a victims' fund
    and many payers, where the one-payer test fails (model); entity fine against a sanction in person; penal labour;
    solicitation as its own offence.

The twenty modules are, byte for byte, those of a development commit that was verified in full (all 165 modules of
the commit, each once, on one of six Macs); the record is in `verification/`.

## Release 9

Release 9 adds 74 modules and changes the comments of 112 modules of release 8; the other 54 modules are unchanged,
as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. None of the added modules is imported by
`Lex.Derived` or `Lex.Joint`. Fifty-one of them are in a subdirectory, `Lex/Bounded/` (the modules `Lex.Bounded.*`),
and `scripts/check_sources.py` and `scripts/check_audit.py` read the subdirectory too. What each proves is for every
chooser unless it says otherwise.

- Article numbers: the code's articles are numbered in document order, without letters, and so are the paragraphs of
  each article (Const. Art. 2a is Art. 3, Article K15b is K38); the steps of the cascade run from 1 to 6, the order of
  decision's majority step being step 6. The comments and docstrings of 112 modules, and this file, give the numbers
  so; no declaration, statement or proof changed.
- The transfers premise against the bound:
  - `Lex.JointAllBound`: under the core's premises welfare on Earth is bounded under every law (E1–E4, with the
    present environment given), so `Contract.Transfers` holds for no group of two or more.
  - `Lex.BoundedTransfers`: the bounded premise `Contract.BoundedTransfers`. A budget-balanced scheme within the group
    is realised wherever each member's resulting welfare, in each state, lies within what the eligible laws give it
    there. It shares every gain of one law over another with no member worse off (unconditionally), so it gives
    `Lex.SharesGain`'s local premise for every pair, and every rejection "given transfers" that rests on a Pareto
    improvement holds under it. `Lex.BoundedTransfersModel` shows it beside every premise of the core
    (`Derived.PremisesV3`) for a group of two for which the global premise fails, and not vacuously.
  - `Lex.Bounded.*`: in fifty modules, each result of a subject module that assumes `Contract.Transfers`, re-proved
    under `Contract.BoundedTransfers`, with the same name in the namespace `<Module>.Bounded`; where an exact scheme is
    needed, its reach is a stated hypothesis. `Lex.BoundedDerived` restates for the bounded twins the headline names of
    `Lex.Derived` that rest on the unbounded premise (`Derived.Bounded.<name>`).
  - `Lex.BoundedRedistributable`, `Lex.BoundedRedistributableModel` and `Lex.Bounded.Redistributable`: premise R for
    one law, bounded in the same way, with a model where the core's premise R fails; the eight results that cite
    premise R re-proved, seven of them with no added condition.
- One society:
  - `Lex.JointAll`: the society of `Lex.JointSociety`, with the same institutions and the same justified law, also
    meets six further premise structures (premise H, abuse by a bad actor, an error against one being, the regulation
    premise, a sure loss against a lottery, a fair price), each with bite; the transfers premise cannot be joined.
  - `Lex.JointAllIISociety`, `Lex.JointAllIICore`, `Lex.JointAllII`, `Lex.JointAllIIMore`: a society whose laws may
    carry transfers, in which the core, the humans-only premises, every structure of `Lex.JointAll` and the bounded
    transfers premise for every finite group of the individuals transfers reach (an infinite set) hold together with
    one justified law; further structures (the pool and the stop-loss cut, insured liability, premise H, the
    structures of `Lex.Speech`, banded moves, exceptions, derogation, joint costs, surpluses and shifts, shared gains)
    join it, each with bite.
  - `Lex.JointAllIIBound`: why the society goes no further. Under premise R the copies of one lineage fare alike, so
    no group holding a copy beside a member with room to give meets bounded transfers; and a justified law leaves no
    transfer within reach that every chooser wants (Pigou–Dalton), so bounded transfers for such a pair rule it out.
- Counterexamples to the reach of articles marked DERIVED: in each, a small model in which the premises the article
  names hold and its text, read as written, fails, with the further premise the theorem it cites carries:
  - `Lex.CounterConst` (Const. Arts. 8(3), 12(2), 23(1), 42(1), 51, 92(1), 131(1)): a justified difference by kind;
    a curtailment kept by a cautious chooser; a minor bodily harm to save a life; a deterring schedule that does not
    rise with harm; majority with unequal levels; two voters against one; whole seats; a rate past its own base's peak.
  - `Lex.CounterCourts` (Articles K36(7), K40(3), K47(1)): a quota rule with members of unequal reliability; a plea
    discount where trial has a cost; the civil standard with unequal starting welfare.
  - `Lex.CounterCriminal` (Articles R25(1), R27(1)): the least sufficient force that costs the attacker more than it
    spares the victim; necessity without compensation.
  - `Lex.CounterCivil` (Articles V23(1), V28(2), V36(1), V38(1), V158(2)): the bearer of a risk, penalties, a rent
    ceiling under market power, the mailbox rule, compensation at the end of a union.
  - `Lex.CounterMarket` (Articles M4(2), M6, M12, M45(2), M55(2), M96(1)): a charge fixed before the harm is known; a
    cap without transfers; a charge on a monopolist; a measure with a negative net benefit; a costly spreading of a
    common shock; complementary treatments.
  - `Lex.CounterTax` (Articles X2(1), X2(2), X4(1)) and `Lex.CounterIntl` (Articles I3(2), I4(5)): a uniform levy; a
    small base that responds less; a rent tax at the full rate; who moves; a tariff where a harm is not charged.
- Audits: `Lex.BoundedTransfersAudit`, `Lex.BoundedDerivedAudit`, `Lex.BoundedRedistributableAudit` and
  `Lex.JointAllIIAudit` print the axioms of the results above (`#print axioms`).

The added modules and the 112 whose comments changed are those of a development commit that was verified in full (all
239 modules of the commit, each once, on one of six Macs): 99 of them byte for byte; the other 87 differ from the
commit's files in comments and docstrings only, and with comments and docstrings removed are identical to them. The
record is in `verification/`.

## Release 10

Release 10 adds three modules, in a subdirectory `Lex/Review4/` (the modules `Lex.Review4.*`), and corrects the
docstrings of two modules of release 9, `Lex.Bounded.Contracts` and `Lex.Bounded.MarketGapsII`; the other 238 modules
are unchanged, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. None of the added modules is
imported by `Lex.Derived` or `Lex.Joint`. They answer points raised by an outside review of 13 December 2026.

- `Lex.Review4.Inheritance` (Article X8(2)(d)): the lower end of the inheritance rate, on `Lex.BequestFinite`'s own
  definitions, for two families of unequal capacity with the equilibrium gifts. Going from the rate −10 to −2 both
  heirs lose, so the move is no Pareto improvement, and −10 is a rate that no other rate Pareto-dominates
  (`TaxGaps2.undominated_low_rates` applies). Yet every chooser weakly prefers −2, the utilitarian strictly, so −2 is
  superior to −10 in the core's sense and every chooser rejects −10: superiority behind the veil and Pareto dominance
  answer different questions (`veil_not_pareto`). The comparison is of the four positions (each heir, each giver) with
  equal chances; no core contract with a rate menu is built.
- `Lex.Review4.Threshold`: the hypothesis that no evidence sits exactly on a chooser's threshold (`hties`) cannot be
  dropped from `DueProcess.Trial.threshold_justified`. In a model in which every axiom holds, the utilitarian is tied
  on the only evidence, so its threshold rule acquits; every chooser weakly prefers conviction and one strictly, so
  that rule is not justified (`hties_needed`). A selection among one chooser's tied optima must itself be undominated.
- `Lex.Review4.RestrictedTrial`: trials in which only admissible verdict rules are feasible (a rule that, say,
  convicts where a raised defence was not disproved is off the menu), under the premise that removing a conviction
  from an admissible rule leaves it admissible. The favourable balanced-verdict result, that the prosecution bears the
  burden of persuasion (`StandardsBurdens.balanced_acquits`), is re-proved there, with the floor it rests on; the
  mirror results (the ceiling, and the accused bearing the burden) are proved only where the rule with the added
  conviction is admissible, an explicit hypothesis. Every unrestricted trial is a restricted one with every rule
  admissible, and the results there are the unrestricted ones.
- `Lex.Bounded.Contracts`, `Lex.Bounded.MarketGapsII`: docstrings only. They now say that the remaining hypotheses
  are stated in each declaration, and name the reach hypothesis (`hreach`) that the results needing an exact scheme
  carry. No declaration, statement or proof changed.

The five added or changed modules are byte for byte or, with comments and docstrings removed, identical to those of a
development commit that was verified in full (all 242 modules of the commit, each once, on one of six Macs). The
record is in `verification/`.

## Release 11

Release 11 adds one module, `Lex.Application`; the 243 modules of release 10 are unchanged, as are `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. It is not imported by `Lex.Derived` or `Lex.Joint`, and it imports only
`Lex.Basic`. It answers questions that arise when the veil's test (every chooser weakly prefers a change, some chooser
strictly) is applied to real reforms, put by an outside review of 13 December 2026. Each result is stated on small
explicit numbers or on finite weighted lists of positions.

- Composition (`combined_dominated`): reforms that are each justified need not be justified together. From `(0, 4)`,
  reform X gives `(2, 2)` and is justified, reform Y gives `(100, 4)` and is a Pareto improvement, yet every chooser
  weakly prefers Y alone to both together, `(102, 2)`, and one strictly. Each reform has to be judged against the
  state it will be applied to.
- Unknown backgrounds (`survives_all_shifts_iff_pareto`): a change is weakly preferred by every chooser after every
  shift of what each position already has exactly when it leaves no position worse off. Only pointwise improvements
  survive every background shift; a verdict that relies on concavity relies on knowing where people stand.
- Compensation (`compensation_iff`, `compensation_strict_iff`): in a model with a fixed loss `k`, a loss `λ` per unit
  transferred and a capacity `T` (the most compensation allowed), some compensation leaves no one worse off exactly
  when `T ≥ 2` and `k + 2λ ≤ 4`, and also makes the reform justified exactly when `T ≥ 2` and `k + 2λ < 4`. A gain
  that could compensate on paper justifies the reform only when the compensation is possible.
- Model uncertainty (`exists_per_model_not_common`): in each of two models some policy improves on the status quo,
  but no one policy improves on it in both; where the models disagree, the status quo can be the only policy no model
  rejects.
- The threshold criterion (`threshold_criterion`, `threshold_counterchooser`): for two finite weighted distributions
  of the same total weight, every chooser weakly prefers `a` to `b` exactly when, for every threshold `t`, the
  expected shortfall below `t` is no larger under `a` (second-order stochastic dominance). Where it is larger at `t`,
  the chooser `min(w, t)` strictly prefers `b`: a failure names its own objector.
- Common causes (`common_cause_floor`, `common_cause_antitone`, `common_cause_limit`): if a failure gets past every
  check with chance `ρ` through a cause the checks share, it gets through with chance at least `ρ`, however many
  checks of the same kind are added; the chance falls toward `ρ`, never below it. Only a check that does not share
  the cause can remove it.

The module is byte for byte that of a development commit that was verified in full (all 243 modules of the commit,
each once, on one of six Macs). The record is in `verification/`.

## Release 12

Release 12 adds six modules, `Lex.VeilChoices`, `Lex.VeilRanked`, `Lex.VeilAnimals`, `Lex.Review5`, `Lex.Review6` and
`Lex.Review7`; the 244 modules of release 11 are unchanged, as are `lakefile.toml`, `lake-manifest.json` and
`lean-toolchain`. None of the added modules is imported by `Lex.Derived` or `Lex.Joint`. The first three put choices
the code had left open to the veil's own test; the last three correct results found defective by outside reviews of
13 December 2026. What each proves is for every chooser unless it says otherwise.

- Dignity and retroactivity (`Lex.VeilChoices`):
  - Dignity apart from welfare: the veil finds none, but it counts a degradation by the loss the subject suffers by
    its own values, whether or not the subject learns of it. With an equal start it bans a degradation whose gain to
    the degraders is at most the losses (and wherever no loser starts above a gainer); where the gain exceeds the
    losses the choosers split; and it never bans what the subject consents to, which would need a rule ranked above
    the veil (hard paternalism).
  - No incapacitation under criteria made after the act: in the generational model, where an abuse can entrench
    itself, announced criteria are preferred over every long enough horizon, the utilitarian strictly; over any set
    of admitted models one of which is at or above the abuse bound, announced criteria are rejected in none, and
    designation after the act in at least one.
- The ranked rules and the veil (`Lex.VeilRanked`):
  - A law can only permit torture when an official certifies a ticking bomb, not when there is one. Every chooser
    rejects the certified permission (where losses are deep) once the chance of a bad office is above a bound set by
    the certificates' error rate; what is left to the ranked rule against torture is the residue where certification
    is (near) error-free and the office (near) never bad. A private rescuer, neither selected nor checked, is rejected
    wherever the office is.
  - Killing an innocent on a judgment that the victims are doomed anyway is rejected in the same way; the residue is
    the case with no misjudgment and no abuse, where the victims are no worse off.
  - A cap on large exposures contains a bank's loss, so the chain premise follows from it; court-ordered
    confinement of an infectious refuser who cannot pay a fine is preferred exactly when the refuser's loss is at
    most the expected harm to the other, with the exact region where the choosers split; retreat in complete safety
    is derived, and harm a fight does to bystanders only strengthens the duty; a duty to create is preferred, refused,
    or splits the choosers in three exact regions.
- Animal use, the burden of proof and proceeds of crime (`Lex.VeilAnimals`), through the threshold criterion of
  `Lex.Application`:
  - The animal-use limit: a change whose losses fall on positions no better off than those who gain, and whose total
    is not positive, is rejected by every chooser; under that premise (AWL) a total ban on an animal use is rejected,
    and the domain limit against total bans is idle. A ban whose producers are compensated in full by those it
    benefits, funded from the top, is chosen; without compensation the choosers split.
  - The burden partition: on evidence as likely under guilt as under innocence, the burden of proof is idle, binds,
    or splits the choosers, exactly one of the three, each read off the shortfalls of two two-point distributions.
  - Proceeds of crime: between giving the victim the confiscated proceeds beyond half its harm and passing them to a
    victims' fund, the choosers' verdict is exact: where the fund passes all of it on, they agree, for the fund
    exactly when the other victim is no better off; where the fund loses some, they never all prefer the fund.
- The review corrections:
  - `Lex.Review5`: a penal order that goes unanswered is a conviction and carries its stigma, so the test of a safe
    order adds the stigma to the sanction and to the sentence at trial; where the stigma alone exceeds the expected
    burden of trial, no order is safe for the innocent; and where trial costs the innocent enough, no plea discount
    keeps it from pleading. Child support with several parents: the premise that each parent ends no lower than the
    unsupported child is too weak (a counterexample); with each parent ending no lower than the child with all the
    support, every chooser prefers support.
  - `Lex.Review6`: a liability rule loses no more than a property rule for every taker exactly when the court never
    undervalues and overvalues by no more than the cost of bargaining; when a compulsory licence has a royalty that
    keeps both inventions made; enforcement against fraud on a victim of lower standing at the boundary case the
    text names; when a cap on a user's loss keeps its care; a fairly priced cut under a shock common to all that a
    cautious chooser rejects; and, where excluding a tort debt from discharge deters nothing, discharge is superior if
    the injurer, having paid, would end no higher than the victim, and the exclusion if it would stay no lower.
  - `Lex.Review7`: a payment for voluntary disclosure must be priced at the chance of detection the discloser faces
    when it discloses, not the prior chance, or waiting for a sign of an audit pays; and four results stated under
    the unbounded transfers premise, re-proved under transfers within reach.

The added modules are those of a development commit that was verified in full (all 249 modules of the commit, each
once, on one of six Macs): 1 byte for byte, the other 5 differing in comments only and identical to it with comments
and docstrings removed. The record is in `verification/`.

## Release 13

Release 13 changes the core's order of preference and adds seven modules, `Lex.UniformHorizon`, `Lex.ModelCertify`,
`Lex.Recount`, `Lex.Mergers`, `Lex.ContinuumExistence`, `Lex.StatusLifts` and `Lex.FoundationsGaps`. The core and 72
other modules change with the order; the other 177 modules of release 12 are unchanged, as are `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. None of the added modules is imported by `Lex.Derived` or `Lex.Joint`.

- One horizon for every chooser. A chooser compares two laws over a horizon of generations, and a law is preferred
  when it is weakly preferred over every long enough horizon. Until this release the long enough horizon could
  depend on the chooser: `Contract.Prefers` read "for every chooser, beyond some horizon". An outside review of 13
  December 2026 found that this admits a law beaten for the worst off at every horizon: `Lex.UniformHorizon` gives
  a law superior in that order although, at every horizon, the chooser that cares only for the worst off
  (`min (·, w)` at that horizon's lowest level) strictly prefers the other. `Contract.Prefers`, `Contract.PrefersP`
  and `OpenVeil.Prefers` now read "beyond some horizon, for every chooser": one horizon for every chooser. The
  strict half of superiority is unchanged in form (some one chooser strictly, beyond a horizon of its own).
  `Superior` is still a strict partial order and `Prefers` a preorder.
- What it changes. The new order implies the old (`UniformHorizon.prefers_old`, `superior_old`), so a law superior
  now was superior before: every "`l` is justified" result stays true, and every rejection had to be re-proved.
  Every module was re-proved under the new order; no statement was found false. Three proofs needed a new argument,
  a bound on each chooser that does not depend on the chooser (`Catastrophe.chooser_chord_bound`, giving
  `Catastrophe.eventually_prefers_uniform`, `Catastrophe.eventually_cautious_uniform` and
  `LongRun.dying_prefers_recurring_uniform`); `Catastrophe.superior_of_worse`, `Bottlenecks.control_superior_longrun`
  and `AIGovernance.controlled_access_superior` keep their statements. The other repairs give each producer of a
  preference one horizon for all choosers. Statements that restate the order changed with it:
  `HumansOnly.prefers_iff_plain` and `superior_iff_plain` (their right-hand sides);
  `Proportionality.Settled` (now: the uniform preference, or some chooser strictly against it);
  `ConstPremises.superior_iff_twoOutcome` (a hypothesis) and `ConstPremises.rejects_of_sorted` (its conclusion, now
  stronger); `CostBenefit.prefers_of_weighted` (a hypothesis); `RetreatRegion.prefers_iff_of_eq` and
  `superior_iff_of_eq` (a hypothesis). No declaration was renamed; the per-chooser lemmas are kept, and lemmas
  giving a horizon free of the chooser are added beside them.
- The added modules:
  - `Lex.UniformHorizon`: the earlier order as `OldPrefers` and `OldSuperior`, that the new order implies it, and
    the review's example, in which the converse fails.
  - `Lex.ModelCertify` (Constitution Article 140(3)): where several models of the world are admitted and no
    probability over them is agreed, each chooser holds some prior over them. A law is preferred by every chooser
    with every prior exactly when it is preferred by every chooser in every model, and it is certified (some chooser
    with some prior strictly) exactly when moreover some chooser strictly prefers it in one model; the former
    model-by-model test is stronger than this. Where a prior is agreed, the models form one lottery.
  - `Lex.Recount`: the cascade's step against suffering compares beings one at a time, so the number of copies
    faring alike cannot change its verdict: a law passes the step in one society exactly when the corresponding law
    does in a society with other copy counts.
  - `Lex.Mergers`: a merged being that continues a lineage holds that lineage's share of standing, the same as each
    other copy, so a rule summing the merging humans' standings would add standing; a merger forms no new lineage,
    and standing never grows by merger.
  - `Lex.ContinuumExistence`: on a compact menu of laws with continuous welfare, the laws agreeing beyond some
    generation, a justified law exists, and every feasible law is justified or beaten by a justified law; the proof
    goes through one strictly concave chooser that no superior law can tie. Without such agreement, a law maximising
    that chooser's value at every long enough horizon is justified; whether one exists is not derived.
  - `Lex.StatusLifts`: four statuses lifted, given transfers within reach: a settlement may not release a third
    party's claim where the lost deterrence costs something; local tax rates are rejected for a common rise among
    polities that differ; a sellers' cartel facing a monopsony buyer is rejected where competition law can bring the
    buyer to the efficient quantity, and the uncorrected monopsony otherwise; a regime without liability for insecure
    products is rejected where some security is worth its cost.
  - `Lex.FoundationsGaps`: two things that move the veil between levels of government with no premise that harm
    grows with reach: exit (a being under a bad local holder may leave for less than the harm) and risk-sharing
    between units (by Jensen); and a costly rotation of unequal positions, preferred by every chooser only when it
    costs nothing, rejected when its cost exceeds half the gap, and splitting the choosers in between.

The added and changed modules are those of a development commit that was verified in full (all 256 modules of the
commit, each once, on one of six Macs): byte for byte, or with comments and docstrings removed identical to it. The
record is in `verification/`.

## Release 14

Release 14 adds two modules, `Lex.RuleResidues` and `Lex.ModelPriors`; the 257 modules of release 13 are unchanged,
as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Neither is imported by `Lex.Derived` or `Lex.Joint`. They answer an outside
review of 13 December 2026 of the rules ranked above the contract (Constitution Articles 24 and 64) and of the test
across unresolved models of the world (Article 140).

- Deep losses (`deep_ban_never_beaten`, `deep_superior_iff`, `deep_split`, `closed_region_rejected`). Let a permission
  (to torture, or to kill an innocent) impose deep losses in the sense of `Contract.Banded`, and leave some being
  strictly lower than any being it benefits would have been. Then the permission is superior to the ban for no net
  gain, however large: the chooser `min(w, lo)` objects. The ban is superior exactly when the net gain is eventually
  not positive, the boundary included; where it is positive the choosers split. A ranked rule for the ban settles that
  split and does not override the veil. In `RankedRules.Models.bomb_boundary`, where every chooser prefers the
  permission, the tortured end higher than those saved would have; `Models.deep_bomb` is the same emergency with torture
  the deepest loss, and there the choosers split.
- Setting a rule aside (`keepLeast`, `ruleBaseLeast`). The core's step `Contract.filterOr` keeps every law in hand
  when none meets a ranked rule, so one unavoidable breach releases the rule everywhere (`filterOr_releases`). The
  step `keepLeast` keeps only the laws whose breach no law in hand has a strictly smaller part of. It is the core's
  step wherever some law in hand meets the rule (`keepLeast_eq_filterOr`, `ruleBaseLeast_eq`), it keeps no law that
  breaks the rule in a case another law in hand avoids without a new breach (`avoidable_case_binds`,
  `keepLeast_holds`), and on a finite nonempty menu it always leaves a justified law (`exists_justified_least`). The
  core's order of decision is not changed.
- A limit on the menu is not a tie-break (`limit_not_tiebreak`): a law removed before the comparison can save a law it
  would have beaten, which choosing among the laws the comparison leaves cannot do.
- Unresolved models (`Lex.ModelPriors`). A law is certified over another across finitely many models exactly when it is
  superior to it at every prior that gives each model some weight (`certified_iff_fullSupport`), and then at any
  positive weights (`certified_superior_pos`). With priors that give a model no weight the test is strict in every model
  (`superior_allPriors_iff_modelwise`); over a continuum a strict preference at one model of probability zero is worth
  nothing (`null_model_tie`); a chooser who looks only at the worst model never objects to a certified law but may be
  indifferent (`worst_weak`, `worst_tie`).
- Rejection without a common better law. A law can be beaten at every prior, by one law or another, with none certified
  over it (`review_rejectedAt`, `review_not_certified`); on a finite nonempty menu some law is always left
  (`exists_not_rejectedEvery`).

`Lex.RuleResidues` is the module of a development commit that was verified in full (all 257 modules of the commit, each
once, on one of six Macs), and differs from it in one comment only. `Lex.ModelPriors` was verified in a second run, of
itself and the two modules it imports, and is identical to the file verified. The record is in `verification/`.

## Release 15

Release 15 adds four modules; the 259 modules of release 14 are unchanged, as are `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain`. None is imported by `Lex.Derived` or `Lex.Joint`.

- The four domain limits together (`Lex.FourLimits`, `fourLimits_consistent`; Constitution Article 1(6)). The laws of
  the society of `Lex.JointSociety` are paired with court laws: who has an appeal of right, which higher levels hear
  appeals by leave, who bears the burden of persuasion on a justifying defence, who has legal standing. In one world
  and contract the core's premises and the minority of bad actors hold, one law is justified and admitted by the order
  of decision with the three ranked rules, and every eligible law meets all four limits. Under the appeal limit no
  final decision is wrong in any state, every case ends, and the courts are paid for (`no_final_error`,
  `hearings_end`, `courts_paid`). Each limit excludes a law. Without the appeal of right, or with the burden on the
  accused, the choosers split (`split_noAppeal`, `split_accused`); closing the levels above the first appeal would there
  be superior, so that limit overrides the contract (`closed_superior`). The model leaves out delay, the number of
  cases and the errors of good judges; it shows consistency, not that a real state can provide the courts.
- The veil's test as a finite check (`Lex.VeilCheck`). For two finite distributions of the same total weight, every
  chooser weakly prefers the first exactly when its expected shortfall is no larger at each welfare level that occurs
  under the second (`weak_iff_levels`); some chooser then strictly prefers it exactly when the shortfalls differ at a
  level that occurs under the first (`strict_iff_levels`). The same for laws of a contract
  (`Contract.prefers_iff_levels`, `Contract.superior_of_levels`). For lotteries in rational numbers the test is
  decidable (`better_iff`), the tactic `veil_decide` proves either answer by computation in the kernel, and a failure
  names a chooser who objects (`objector_spec`).
- The quorum (`Lex.QuorumSize`; Constitution Article 76). A higher quorum stops more blocs that act while the others
  stay away, and fails more sittings. It is superior exactly when it is at least as good on average (`higher_iff`); a
  lower one is superior exactly when it stops the same blocs (`lower_iff`). So usually several quorums are left
  (`undominated_iff`), and an odd one above the least never is (`odd_dominated`). With five members a bare majority is
  left only when the bloc's weighted harm is the smaller (`five_members`). Members are assumed independent.
- The bench (`Lex.QuorumSize`; Courts Article K11). The error of a bench of independent judges falls at least
  exponentially in their number (`bench_err_le`), so the number of pairs of judges worth their cost grows at most with
  the logarithm of the stake (`floorPairs_log`).
- The choice of the axiom (`Lex.KernelChoice`). A family that contains every present chooser and adds valuations that
  mind unequal prospects, or states bad for all, makes a law superior that was not only where every present chooser is
  exactly indifferent (`wide_gains_only_at_ties`). At such ties it prefers a fair draw to a fixed hierarchy and
  independent offices to one ruler (`draw_over_caste`, `dispersed_over_ruler`); any cost of the draw undoes it
  (`costly_draw_loses`), and elsewhere it loses rejections (`wide_loses`). Used only at ties it is a strict partial
  order that keeps every present rejection (`now_refined`, `refined_irrefl`, `refined_trans`). The axiom is unchanged.

The four modules were verified in one run, with every module they import, and are identical to the files verified. The
record is in `verification/`.

## Release 16

Release 16 adds three modules; the 263 modules of release 15 are unchanged, as are `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain`. None is imported by `Lex.Derived` or `Lex.Joint`.

- Infinitely many generations (`Lex.LongHorizon`). A law is superior exactly when, at every long enough horizon, every
  chooser weakly prefers it and some chooser, who may differ from horizon to horizon, strictly
  (`superior_iff_eventually`, `superior_iff_levels`). Where finitely many welfare levels occur and the generations'
  contributions eventually repeat, superiority over the infinite future is equivalent to finitely many inequalities
  (`superior_iff_recurs`).
- Existence (`Lex.LongHorizon`, `compact_no_justified`). In a contract meeting every axiom, a compact menu, with welfare
  between 0 and 1 and continuous in the law, has no justified law: each law is beaten by one that serves a larger share of
  later generations after a longer wait. `Lex.ContinuumExistence` proves existence on compact menus whose laws agree
  beyond some generation; this shows that the condition cannot simply be dropped.
- Error (`Lex.Robustness`). Every chooser weakly prefers a lottery to a sure outcome exactly when it never falls below it
  (`sure_baseline`, `prefers_sure_iff`), and no test of finitely many independent trials reliably certifies that
  (`no_certificate`). The largest loss of a chooser whose valuation rises by at most one per unit of welfare is a
  finite maximum (`objection_iff`), and error in the welfare figures moves it by at most the sum of the average errors
  (`objection_transport`).
- Scale and weights (`Lex.Robustness`). The comparisons survive a change of the common scale of welfare exactly when it is a
  shift and a positive rescaling (`scale_necessary`, `scale_sufficient`). Under every positive weighting of the
  positions only a change that leaves nobody worse off passes (`every_weight_iff`); over the weightings spanned by a
  set, it is enough to check that set (`robust_weights`).
- Sanctions (`Lex.DeterrenceMargin`; Criminal Chapter, Article R4). A least sufficient fine exists if an exactly
  indifferent offender obeys (`least_weak`); otherwise none exists among the real numbers (`no_least_strict`), and one
  does in whole units of currency (`least_unit`). The worst case over ranges of the parameters is a corner
  (`margin_robust`). A schedule that adds no smaller a cost to a more harmful act moves no offender to a worse act than it
  found best before (`no_upward_displacement`).
- Corrupt concurrence (`Lex.DeterrenceMargin`; Constitution Article 68). Those whose concurrence an act needs can divide
  the gain to the profit of all exactly when it exceeds the sum of what they expect to lose (`deal_checkers_iff`), so
  each further concurring office adds its own expected sanction to the price.

The three modules were verified in one run, with every module they import, and are identical to the files verified. The
record is in `verification/`.

## Release 17

Release 17 adds two modules; the 266 modules of release 16 are unchanged, as are `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain`. Neither is imported by `Lex.Derived` or `Lex.Joint`.

- Existence (`Lex.RecurringMenus`). On a nonempty compact menu, with welfare continuous in the law, a justified law exists
  if the laws' futures recur from a common generation on with a common period (`exists_justified_of_repeats`); it is
  enough that the differences between the laws' values to one strictly concave chooser recur
  (`exists_justified_of_recurs`), and laws that agree beyond a generation are a case (`recurs_of_agreeBeyond`). This is
  the positive side of `LongHorizon.compact_no_justified`. It is not shown that each law not justified is beaten by a
  justified one. An example shows two improvements that no single threshold chooser strictly prefers both of
  (`thresholds_alternate`).
- Wrongful convictions (`Lex.WrongfulConvictions`; Criminal Chapter, Article R4). Where those who did not offend are
  convicted with some chance, the fine that deters depends on the difference the offence makes to the chance of
  conviction (`deters_iff`) and rises with wrongful convictions (`fine_mono`); without that difference no fine deters
  (`no_fine_deters`).

The two modules were verified in one run, with every module they import, and are identical to the files verified. The
record is in `verification/`.

## Release 18

Release 18 adds one module, `Lex.ChoicesSettled`; the 268 modules of release 17 are unchanged, as are `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. It is not imported by `Lex.Derived` or `Lex.Joint`.

- Splits. Where the choosers split between a law that curtails and one that frees, and the first fails the freedom step,
  steps 1 and 2 of the cascade leave one law (`two_steps`); both outcomes occur in a world that meets every axiom
  (`Confinement.cascade_confines`, `Confinement.cascade_fines`).
- A gap in the suffering test. A being that suffers greatly under every law alike lets any law pass
  `Contract.ProtectsExAnte` (`bystander_silences`). `ProtectsAffected` counts only beings the law spares and implies the
  core's form. The core is not changed in this release.
- A sure cost against a chance of harm: several exposed beings (`confinement_many`), and the chance at which every chooser
  prefers the precaution (`threshold_iff`, `half_too_strict`, `bare_assertion`).
- Trades spread over several clearing houses (`houses_prefer`); the cap on exposures that withstands a given number of joint
  failures (`cap_iff`, `quarter`); a hearing at the cost of whoever asks (`request_prefers`); claims that are not liberties
  (`no_lift_of_incompatible`); the period to set where the best is not known (`default_period`).

The module was verified in one run with every module it imports, and is identical to the file verified. The record is in
`verification/`.

## How it was made

Every result is a theorem under named premises. Where a premise is needed, the modules usually say so with a model:
a small world, built from the shared model builders, in which the premise fails and the conclusion fails with it
(for example `Litigation.premiseM_needed`, `Sanctions.equal_deterrence_needed`); `Lex.Existence` shows that six of the
code's principles are independent of the veil. Laws the derivation rejects are stated as theorems too (a law is not
justified, or another is superior to it), and so are the places where the choosers split.

The final verification compiled each module once, on one of six Macs, with its dependencies' compiled files shipped
from the Macs that verified them and checked by SHA-256 on arrival; no module was checked twice. For each module:
(i) a scan of the source, comments removed, for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`extern`, `unsafe` and `set_option debug`; (ii) a compile with no error and no `sorry`; (iii) an axiom audit of every
declaration of the module (only `propext`, `Classical.choice` and `Quot.sound` admitted); (iv) a kernel replay of
the module with `leanchecker`. On each Mac a planted `sorry` and a planted `axiom` had to be caught, and a clean
control had to pass. The record is in `verification/`. The module added in release 2 was compiled, audited and replayed
once, on one Mac (see "Release 2"); the modules added in release 3 were verified in the same way as release 1's, each
once, on one of six Macs (see "Release 3"), and so were those added in releases 4, 5 and 6 (see "Release 4",
"Release 5" and "Release 6"), the module changed in release 7 (see "Release 7"), the modules added in release 8
(see "Release 8"), the modules added or changed in release 9 (see "Release 9"), the modules added or changed in
release 10 (see "Release 10"), the module added in release 11 (see "Release 11"), the modules added in release 12 (see "Release 12"), the modules added or
changed in release 13 (see "Release 13"), the modules added in
release 14 (see "Release 14"), the modules added in
release 15 (see "Release 15"), the modules added in release 16
(see "Release 16") the modules added in release 17
(see "Release 17") and the module added in release 18 (see "Release 18").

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

The docstrings credit the results they restate or build on; the Lean here is our own. The choosers behind the veil
run from Harsanyi's utilitarian to Rawls's maximin (in the limit). `Lex.Arrow` proves Arrow's impossibility theorem
by Geanakoplos's pivotal voter, and `Lex.Majority` proves May's theorem (1952). By module, the works the docstrings
cite by author and year:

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
- `Lex.Bounded.Employment`: Epstein 1984.
- `Lex.Bounded.TradeII`: Sykes 1991.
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
