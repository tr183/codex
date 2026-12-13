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
