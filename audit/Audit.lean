/- codex: the axiom audit of the release, from a separate file. It imports every module of the library `Lex` and
audits every declaration those modules contain (the constants each module's .olean lists), module by module and in
all. Expected (scripts/check_audit.py): one line per module, axiom_declarations=0, sorryAx_dependents=0,
nonallowlisted=0, and no axiom used beyond propext, Classical.choice and Quot.sound. audit/AuditCtl.lean runs the same
procedure on a planted `sorry` and a planted axiom, which it must flag. -/
import Lean
import Lex.Basic
import Lex.Axioms
import Lex.Catastrophe
import Lex.Concentration
import Lex.Torts
import Lex.Bottlenecks
import Lex.LongRun
import Lex.Worlds
import Lex.DueProcess
import Lex.Criminal
import Lex.Proportionality
import Lex.Simplicity
import Lex.CriminalGeneral
import Lex.Corporations
import Lex.Lineages
import Lex.Sanctions
import Lex.PersonalRights
import Lex.Freedom
import Lex.Speech
import Lex.SpecialPart
import Lex.MarketFailures
import Lex.Tax
import Lex.Majority
import Lex.Courts
import Lex.ThreeActors
import Lex.CostBenefit
import Lex.Subsidiarity
import Lex.International
import Lex.AIGovernance
import Lex.Accountability
import Lex.AghionBolton
import Lex.Evidence
import Lex.Adjudication
import Lex.CriminalProcedure
import Lex.Defences
import Lex.Checks
import Lex.Policing
import Lex.Property
import Lex.Finance
import Lex.Contracts
import Lex.Insolvency
import Lex.Arrow
import Lex.WeightedVoting
import Lex.Organs
import Lex.Elections
import Lex.WeightedSupermajority
import Lex.PublicDebt
import Lex.Litigation
import Lex.Administration
import Lex.Suffering
import Lex.Environment
import Lex.Animals
import Lex.EqualRights
import Lex.Insurance
import Lex.Employment
import Lex.Antitrust
import Lex.Securities
import Lex.CorporationsII
import Lex.CorporationsIII
import Lex.Polities
import Lex.Associations
import Lex.DoubleDistortion
import Lex.TaxBases
import Lex.SocialInsurance
import Lex.BasicIncome
import Lex.BenchmarkGaps
import Lex.IP
import Lex.IPII
import Lex.HumanRights
import Lex.Regulation
import Lex.Standing
import Lex.Space
import Lex.Immigration
import Lex.BenchmarkGapsII
import Lex.CommercialFinance
import Lex.Cyberspace
import Lex.Family
import Lex.ContractsII
import Lex.Treaties
import Lex.ConflictOfLaws
import Lex.PropertyII
import Lex.CulturalProperty
import Lex.Peace
import Lex.Defence
import Lex.Existence
import Lex.Markets
import Lex.Supermajority
import Lex.Representation
import Lex.Model
import Lex.WarLaw
import Lex.Health
import Lex.TortsII
import Lex.ThreeActorsII
import Lex.Obligations
import Lex.TaxAdmin
import Lex.TradeII
import Lex.TaxInternational
import Lex.GlobalGoods
import Lex.Succession
import Lex.Transitions
import Lex.Utilities
import Lex.Education
import Lex.Population
import Lex.Interpretation
import Lex.Profession
import Lex.FederalCourts
import Lex.EqualityII
import Lex.Remedies
import Lex.Intermediaries
import Lex.SecuritiesII
import Lex.NationalSecurity
import Lex.Transport
import Lex.Rectification
import Lex.OrgansII
import Lex.Resources
import Lex.TaxFinance
import Lex.EducationII
import Lex.Derived
import Lex.Joint
import Lex.RegulationMenu
import Lex.CorrelatedBenches
import Lex.AppealsOscillating
import Lex.BequestJoint
import Lex.WithinRules
import Lex.HumansOnly
import Lex.ForceDefence
import Lex.ChecksOrder
import Lex.QuickWins
import Lex.CoreInstances
import Lex.ConstPremises
import Lex.StandardsBurdens
import Lex.TermsEmergencies
import Lex.VotingMath
import Lex.RetreatRegion
import Lex.BurdensFunds
import Lex.ExportRenewal
import Lex.BequestFinite
import Lex.Bridges
import Lex.JointSociety
import Lex.WitnessesA
import Lex.WitnessesB
import Lex.WitnessesC
import Lex.WitnessesD
import Lex.WitnessesE
import Lex.Witnesses
import Lex.RankedRules
import Lex.StopLoss
import Lex.EqualizeBound
import Lex.CourtsChain
import Lex.CopiesPair
import Lex.SharesGain
import Lex.SharesGainII
import Lex.MarketGaps
import Lex.MarketGapsII
import Lex.MarketGapsIII
import Lex.CourtsGaps
import Lex.CivilGaps
import Lex.CivilGapsII
import Lex.TaxGaps
import Lex.TaxGaps2
import Lex.IntlGaps
import Lex.IntlGaps2
import Lex.ConstGaps
import Lex.ConstGapsII
import Lex.ConstGapsIII
import Lex.CriminalGaps
import Lex.BoundedTransfers
import Lex.Bounded.Antitrust
import Lex.Bounded.Associations
import Lex.Bounded.MarketFailures
import Lex.Bounded.BasicIncome
import Lex.Bounded.BenchmarkGapsII
import Lex.Bounded.BequestFinite
import Lex.Bounded.BequestJoint
import Lex.Bounded.CivilGapsII
import Lex.Bounded.CommercialFinance
import Lex.Bounded.Contracts
import Lex.Bounded.ContractsII
import Lex.Bounded.CorporationsII
import Lex.Bounded.CorporationsIII
import Lex.Bounded.CostBenefit
import Lex.Bounded.PropertyII
import Lex.Bounded.CulturalProperty
import Lex.Bounded.Cyberspace
import Lex.Bounded.Lineages
import Lex.Bounded.Employment
import Lex.Bounded.EqualityII
import Lex.Bounded.ExportRenewal
import Lex.Bounded.Family
import Lex.Bounded.Health
import Lex.Bounded.IP
import Lex.Bounded.IPII
import Lex.Bounded.Immigration
import Lex.Bounded.Insolvency
import Lex.Bounded.Insurance
import Lex.Bounded.Intermediaries
import Lex.Bounded.Litigation
import Lex.Bounded.MarketGapsII
import Lex.Bounded.MarketGapsIII
import Lex.Bounded.Obligations
import Lex.Bounded.Polities
import Lex.Bounded.Property
import Lex.Bounded.QuickWins
import Lex.BoundedRedistributable
import Lex.Bounded.Redistributable
import Lex.Bounded.Resources
import Lex.Bounded.Securities
import Lex.Bounded.SecuritiesII
import Lex.Bounded.SocialInsurance
import Lex.Bounded.Succession
import Lex.Bounded.Tax
import Lex.Bounded.TaxBases
import Lex.Bounded.TaxFinance
import Lex.Bounded.TaxInternational
import Lex.Bounded.TradeII
import Lex.Bounded.Transitions
import Lex.Bounded.Transport
import Lex.Bounded.Treaties
import Lex.Bounded.Utilities
import Lex.BoundedDerived
import Lex.BoundedDerivedAudit
import Lex.BoundedTransfersModel
import Lex.BoundedRedistributableModel
import Lex.BoundedRedistributableAudit
import Lex.BoundedTransfersAudit
import Lex.CounterCivil
import Lex.CounterConst
import Lex.CounterCourts
import Lex.CounterCriminal
import Lex.CounterIntl
import Lex.CounterMarket
import Lex.CounterTax
import Lex.JointAllBound
import Lex.JointAll
import Lex.JointAllIISociety
import Lex.JointAllIICore
import Lex.JointAllII
import Lex.JointAllIIBound
import Lex.JointAllIIMore
import Lex.JointAllIIAudit
import Lex.Review4.Inheritance
import Lex.Review4.Threshold
import Lex.Review4.RestrictedTrial
import Lex.Application
import Lex.VeilChoices
import Lex.VeilRanked
import Lex.VeilAnimals
import Lex.Review5
import Lex.Review7
import Lex.Review6
import Lex.UniformHorizon
import Lex.ModelCertify
import Lex.Recount
import Lex.Mergers
import Lex.ContinuumExistence
import Lex.StatusLifts
import Lex.FoundationsGaps
import Lex.ModelPriors
import Lex.RuleResidues
import Lex.FourLimits
import Lex.KernelChoice
import Lex.QuorumSize
import Lex.VeilCheck
import Lex.DeterrenceMargin
import Lex.LongHorizon
import Lex.Robustness
import Lex.RecurringMenus
import Lex.WrongfulConvictions
import Lex.ChoicesSettled

open Lean Elab Command

-- BEGIN AUDIT PROCEDURE (identical in audit/Audit.lean and audit/AuditCtl.lean; scripts/check_audit.py compares them)
/-- The audit of the declarations `names`, printed under `tag`: how many there are and how many are theorems; how many
are `axiom` declarations; how many depend on `sorryAx`; how many depend on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (by `collectAxioms`, as `#print axioms` reports them), each such one named; and
every axiom used. -/
def lexAudit (tag : String) (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let penv := env.setExporting false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut nAxDecl : Nat := 0
  let mut nSorry : Nat := 0
  let mut nBad : Nat := 0
  let mut used : Array Name := #[]
  for c in names do
    let some ci := penv.find? c
      | throwError "LEXAUDIT {tag}: {c} is not in the environment"
    if ci matches .thmInfo _ then
      nThm := nThm + 1
    if ci matches .axiomInfo _ then
      nAxDecl := nAxDecl + 1
      logInfo m!"LEXAUDIT {tag} AXIOM {c}"
    let axs ← collectAxioms c
    for a in axs do
      if !used.contains a then
        used := used.push a
    if axs.contains ``sorryAx then
      nSorry := nSorry + 1
    let bad := axs.filter (fun a => !allowed.contains a)
    if !bad.isEmpty then
      nBad := nBad + 1
      logInfo m!"LEXAUDIT {tag} BAD {c} uses {bad}"
  let usedS := ",".intercalate ((used.qsort Name.lt).toList.map toString)
  logInfo m!"LEXAUDIT {tag} declarations={names.size}"
  logInfo m!"LEXAUDIT {tag} theorems={nThm}"
  logInfo m!"LEXAUDIT {tag} axiom_declarations={nAxDecl}"
  logInfo m!"LEXAUDIT {tag} sorryAx_dependents={nSorry}"
  logInfo m!"LEXAUDIT {tag} nonallowlisted={nBad}"
  logInfo m!"LEXAUDIT {tag} USED {usedS}"
-- END AUDIT PROCEDURE

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut all : Array Name := #[]
  let mut nMod : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Lex).isPrefixOf m then
      nMod := nMod + 1
      let cs := (env.header.moduleData[i]!).constNames.qsort Name.lt
      let penv := env.setExporting false
      let nThm := (cs.filter fun c => (penv.find? c) matches some (.thmInfo _)).size
      logInfo m!"LEXAUDIT lex MODULE {m} declarations={cs.size} theorems={nThm}"
      all := all ++ cs
  logInfo m!"LEXAUDIT lex modules={nMod}"
  lexAudit "lex" all
