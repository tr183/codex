/-
Axiom audit of the bounded transfers premise, its model, and every bounded twin: each `#print axioms` line
should name only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Lex.BoundedTransfers
import Lex.BoundedTransfersModel
import Lex.Bounded.Antitrust
import Lex.Bounded.Associations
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
import Lex.Bounded.CulturalProperty
import Lex.Bounded.Cyberspace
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
import Lex.Bounded.Lineages
import Lex.Bounded.Litigation
import Lex.Bounded.MarketFailures
import Lex.Bounded.MarketGapsII
import Lex.Bounded.MarketGapsIII
import Lex.Bounded.Obligations
import Lex.Bounded.Polities
import Lex.Bounded.Property
import Lex.Bounded.PropertyII
import Lex.Bounded.QuickWins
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

#print axioms Lex.Contract.Transfers.boundedTransfers
#print axioms Lex.Contract.BoundedTransfers.withTransfers
#print axioms Lex.Contract.withinReach_of_between
#print axioms Lex.Contract.BoundedTransfers.sharesGain
#print axioms Lex.Contract.BoundedTransfers.sharesGains
#print axioms Lex.Contract.BoundedTransfers.shareable
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_redistribution
#print axioms Lex.Contract.BoundedTransfers.compensates
#print axioms Lex.Contract.BoundedTransfers.compensable
#print axioms Lex.Contract.BoundedTransfers.sharesSure
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_sure
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_insurable
#print axioms Lex.Contract.Waste.not_justified_bt
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_surplus
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_total
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_loss
#print axioms Lex.Contract.BoundedTransfers.not_justified_of_per_item
#print axioms Lex.Contract.SocialCost.not_justified_bt
#print axioms Lex.Contract.costlier_not_justified_bt
#print axioms Lex.Contract.Costlier.not_justified_bt
#print axioms Lex.Contract.Burns.not_justified_bt
#print axioms Lex.Contract.Selects.not_justified_bt
#print axioms Lex.Contract.Alloc.not_justified_of_bt
#print axioms Lex.Contract.Alloc.not_justified_bt
#print axioms Lex.Contract.Sorting.not_justified_bt
#print axioms Lex.Contract.Sorting.all_not_justified_bt
#print axioms Lex.Contract.Sorting.none_not_justified_bt
#print axioms Lex.Contract.not_justified_of_pairTotal_bt
#print axioms Lex.Contract.JointCost.not_justified_bt
#print axioms Lex.Contract.JointCost.not_justified_of_mean_bt
#print axioms Lex.BoundedTransfersModel.shareB_nonneg
#print axioms Lex.BoundedTransfersModel.shareB_le
#print axioms Lex.BoundedTransfersModel.sum_pair_shareB
#print axioms Lex.BoundedTransfersModel.welfare_eq_share
#print axioms Lex.BoundedTransfersModel.welfare_le
#print axioms Lex.BoundedTransfersModel.welfare_ge
#print axioms Lex.BoundedTransfersModel.welfare_out
#print axioms Lex.BoundedTransfersModel.welfare_ample'
#print axioms Lex.BoundedTransfersModel.welfare_ample
#print axioms Lex.BoundedTransfersModel.welfare_lean_ind
#print axioms Lex.BoundedTransfersModel.welfare_lean_dol
#print axioms Lex.BoundedTransfersModel.same_iff
#print axioms Lex.BoundedTransfersModel.not_same_01
#print axioms Lex.BoundedTransfersModel.not_same_10
#print axioms Lex.BoundedTransfersModel.premiseAmong
#print axioms Lex.BoundedTransfersModel.measuresMatter
#print axioms Lex.BoundedTransfersModel.checkPremiseC
#print axioms Lex.BoundedTransfersModel.reassign
#print axioms Lex.BoundedTransfersModel.devolution
#print axioms Lex.BoundedTransfersModel.capable
#print axioms Lex.BoundedTransfersModel.unable
#print axioms Lex.BoundedTransfersModel.not_spares
#print axioms Lex.BoundedTransfersModel.triageAt
#print axioms Lex.BoundedTransfersModel.sovereign
#print axioms Lex.BoundedTransfersModel.oneEarthGen
#print axioms Lex.BoundedTransfersModel.presentEnv
#print axioms Lex.BoundedTransfersModel.mattersEnough
#print axioms Lex.BoundedTransfersModel.floor_ample
#print axioms Lex.BoundedTransfersModel.justified_ample
#print axioms Lex.BoundedTransfersModel.premisesV3
#print axioms Lex.BoundedTransfersModel.boundedTransfers_G0
#print axioms Lex.BoundedTransfersModel.not_transfers_G0
#print axioms Lex.BoundedTransfersModel.transfer_realised
#print axioms Lex.BoundedTransfersModel.lean_not_justified
#print axioms Lex.premisesV3_boundedTransfers_consistent
#print axioms Lex.Antitrust.Bounded.cartel_fine_required
#print axioms Lex.Antitrust.Bounded.separation_not_justified
#print axioms Lex.Antitrust.Bounded.blocking_not_justified
#print axioms Lex.Antitrust.Bounded.subsidy_race_not_justified
#print axioms Lex.Associations.Bounded.forcedAdmission_not_justified
#print axioms Lex.Associations.Bounded.noDuty_not_justified
#print axioms Lex.Associations.Bounded.duty_not_justified
#print axioms Lex.Associations.Bounded.noReview_not_justified
#print axioms Lex.Associations.Bounded.review_not_justified
#print axioms Lex.Associations.Bounded.summaryExpulsion_not_justified
#print axioms Lex.Associations.Bounded.nonuniform_not_justified
#print axioms Lex.Associations.Bounded.unfairTerms_not_justified
#print axioms Lex.Associations.Bounded.vetoByStake_not_justified
#print axioms Lex.BasicIncome.Bounded.dividend_before_needs_not_justified
#print axioms Lex.BenchmarkGapsII.Bounded.profile_not_justified
#print axioms Lex.BenchmarkGapsII.Bounded.uniform_not_justified
#print axioms Lex.BenchmarkGapsII.Bounded.nash_not_justified
#print axioms Lex.BenchmarkGapsII.Bounded.rate_not_justified
#print axioms Lex.BenchmarkGapsII.Bounded.zero_rate_not_justified
#print axioms Lex.BequestFinite.Bounded.rate_not_justified_strat
#print axioms Lex.BequestJoint.Bounded.rate_not_justified
#print axioms Lex.CivilGapsII.Bounded.lossier_rule_not_justified
#print axioms Lex.CommercialFinance.Bounded.hiddenLien_not_justified
#print axioms Lex.CommercialFinance.Bounded.uptier_not_justified
#print axioms Lex.Contracts.Bounded.compensable_of_transfers
#print axioms Lex.Contracts.Bounded.justified_remedy_efficient_of_transfers
#print axioms Lex.ContractsII.Bounded.superiorRiskBearer
#print axioms Lex.CorporationsII.Bounded.majorityFundamental_not_justified
#print axioms Lex.CorporationsII.Bounded.noTest_not_justified
#print axioms Lex.CorporationsII.Bounded.capitalRule_not_justified
#print axioms Lex.CorporationsII.Bounded.noAvoidance_not_justified
#print axioms Lex.CorporationsII.Bounded.overAvoidance_not_justified
#print axioms Lex.CorporationsII.Bounded.nonprofitBan_not_justified
#print axioms Lex.CorporationsII.Bounded.nonprofitMandate_not_justified
#print axioms Lex.CorporationsII.Bounded.investorOnly_not_justified
#print axioms Lex.CorporationsII.Bounded.codeterminationMandate_not_justified
#print axioms Lex.CorporationsII.Bounded.codeterminationBan_not_justified
#print axioms Lex.CorporationsIII.Bounded.outcomeLiability_not_justified
#print axioms Lex.CorporationsIII.Bounded.deferConflicted_not_justified
#print axioms Lex.CorporationsIII.Bounded.boardAlways_not_justified
#print axioms Lex.CorporationsIII.Bounded.anyHolder_not_justified
#print axioms Lex.CorporationsIII.Bounded.freezeoutBan_not_justified
#print axioms Lex.CorporationsIII.Bounded.payCap_not_justified
#print axioms Lex.CorporationsIII.Bounded.managerReincorporation_not_justified
#print axioms Lex.CostBenefit.Bounded.cba_compensated
#print axioms Lex.CostBenefit.Bounded.quota_not_justified
#print axioms Lex.CostBenefit.Bounded.price_not_justified
#print axioms Lex.CulturalProperty.Bounded.stolenWork_owner_wins
#print axioms Lex.CulturalProperty.Bounded.costlyBan_not_justified
#print axioms Lex.Cyberspace.Bounded.standard_beats_liability
#print axioms Lex.Cyberspace.Bounded.dst_not_justified
#print axioms Lex.Employment.Bounded.atWill_not_justified
#print axioms Lex.Employment.Bounded.protection_not_justified
#print axioms Lex.Employment.Bounded.noRepayment_not_justified
#print axioms Lex.Employment.Bounded.groupRule_not_justified
#print axioms Lex.Employment.Bounded.unpaid_not_justified
#print axioms Lex.Employment.Bounded.monopsony_not_justified
#print axioms Lex.Employment.Bounded.minimumWage_not_justified
#print axioms Lex.Employment.Bounded.cartel_not_justified
#print axioms Lex.Employment.Bounded.unionBan_not_justified
#print axioms Lex.Employment.Bounded.nondisclosure_not_justified
#print axioms Lex.Employment.Bounded.standard_not_justified
#print axioms Lex.EqualityII.Bounded.stuck_not_justified
#print axioms Lex.EqualityII.Bounded.permanentPreference_not_justified
#print axioms Lex.EqualityII.Bounded.groupTarget_not_justified
#print axioms Lex.EqualityII.Bounded.proxy_not_justified
#print axioms Lex.EqualityII.Bounded.proxyByGroup_not_justified
#print axioms Lex.EqualityII.Bounded.unconditionalDuty_not_justified
#print axioms Lex.EqualityII.Bounded.kindAccommodation_not_justified
#print axioms Lex.EqualityII.Bounded.proxyCategory_not_justified
#print axioms Lex.ExportRenewal.Bounded.charge_not_justified
#print axioms Lex.Family.Bounded.DivorceRules.not_justified
#print axioms Lex.Family.Bounded.compensation_required
#print axioms Lex.Family.Bounded.decider_duty
#print axioms Lex.Health.Bounded.liability_rejected
#print axioms Lex.Health.Bounded.approval_rejected_of_deters
#print axioms Lex.Health.Bounded.omission_not_justified
#print axioms Lex.IP.Bounded.shareable_of_transfers
#print axioms Lex.IPII.Bounded.design_not_justified
#print axioms Lex.IPII.Bounded.lost_pair_not_justified
#print axioms Lex.IPII.Bounded.frand_not_justified
#print axioms Lex.IPII.Bounded.funding_not_justified
#print axioms Lex.IPII.Bounded.term_not_justified
#print axioms Lex.Immigration.Bounded.quota_not_justified
#print axioms Lex.Immigration.Bounded.free_entry_not_justified
#print axioms Lex.Insolvency.Bounded.deviation_not_justified
#print axioms Lex.Insolvency.Bounded.valuation_not_justified
#print axioms Lex.Insolvency.Bounded.noDuty_not_justified
#print axioms Lex.Insurance.Bounded.wager_not_justified
#print axioms Lex.Insurance.Bounded.noRequirement_not_justified
#print axioms Lex.Intermediaries.Bounded.immunity_not_justified
#print axioms Lex.Intermediaries.Bounded.nt_not_justified
#print axioms Lex.Intermediaries.Bounded.strict_not_justified
#print axioms Lex.Intermediaries.Bounded.mustcarry_not_justified
#print axioms Lex.Intermediaries.Bounded.moderation_not_justified
#print axioms Lex.Intermediaries.Bounded.lottery_not_justified
#print axioms Lex.Intermediaries.Bounded.blocking_not_justified
#print axioms Lex.Intermediaries.Bounded.priority_ban_not_justified
#print axioms Lex.Intermediaries.Bounded.priority_without_floor_not_justified
#print axioms Lex.Lineages.Bounded.ownership_beaten_by_contract
#print axioms Lex.Litigation.Bounded.suit_fee_not_justified
#print axioms Lex.Litigation.Bounded.collective_required
#print axioms Lex.Litigation.Bounded.ban_not_justified
#print axioms Lex.Litigation.Bounded.limitation_not_justified
#print axioms Lex.MarketFailures.Bounded.not_justified_of_deadweight
#print axioms Lex.MarketFailures.Bounded.not_justified_of_wedge
#print axioms Lex.MarketFailures.Bounded.rule_required
#print axioms Lex.MarketFailures.Bounded.ban_not_justified_of_harmless
#print axioms Lex.MarketGapsII.Bounded.equal_split_of_largest_justified
#print axioms Lex.MarketGapsIII.Bounded.selfpref_not_justified
#print axioms Lex.MarketGapsIII.Bounded.discretion_not_justified
#print axioms Lex.Obligations.Bounded.cheaper_bearer_not_justified
#print axioms Lex.Obligations.Bounded.unrequested_not_justified
#print axioms Lex.Polities.Bounded.border_change_rejected
#print axioms Lex.Polities.Bounded.secession_by_part_rejected
#print axioms Lex.Polities.Bounded.veto_by_remainder_rejected
#print axioms Lex.PropertyII.Bounded.dearerAvoider_not_justified
#print axioms Lex.PropertyII.Bounded.rentControl_not_justified
#print axioms Lex.QuickWins.Bounded.rebate_not_justified
#print axioms Lex.QuickWins.Bounded.one_verifier_not_justified
#print axioms Lex.QuickWins.Bounded.two_verifiers_not_justified
#print axioms Lex.QuickWins.Bounded.cover_not_justified
#print axioms Lex.QuickWins.Bounded.noLiability_not_justified
#print axioms Lex.QuickWins.Bounded.prize_not_justified
#print axioms Lex.QuickWins.Bounded.right_not_justified
#print axioms Lex.Resources.Bounded.transferRule_not_justified
#print axioms Lex.Resources.Bounded.freeWater_not_justified
#print axioms Lex.Resources.Bounded.missingMoney_not_justified
#print axioms Lex.Resources.Bounded.zonal_not_justified
#print axioms Lex.Resources.Bounded.priceSupport_not_justified
#print axioms Lex.Securities.Bounded.merit_not_justified
#print axioms Lex.Securities.Bounded.voluntary_not_justified
#print axioms Lex.Securities.Bounded.defence_not_justified
#print axioms Lex.Securities.Bounded.freeRider_not_justified
#print axioms Lex.Securities.Bounded.mr_not_justified
#print axioms Lex.Securities.Bounded.eor_not_justified
#print axioms Lex.Securities.Bounded.single_procedure_not_justified
#print axioms Lex.SecuritiesII.Bounded.circular_not_justified
#print axioms Lex.SecuritiesII.Bounded.proxy_not_justified
#print axioms Lex.SecuritiesII.Bounded.captured_audit_not_justified
#print axioms Lex.SecuritiesII.Bounded.voluntary_clearing_not_justified
#print axioms Lex.SecuritiesII.Bounded.blanket_mandate_not_justified
#print axioms Lex.SecuritiesII.Bounded.race_not_justified
#print axioms Lex.SocialInsurance.Bounded.tort_not_justified
#print axioms Lex.SocialInsurance.Bounded.samaritan_mandate
#print axioms Lex.SocialInsurance.Bounded.useTax_not_justified
#print axioms Lex.SocialInsurance.Bounded.unlinked_not_justified
#print axioms Lex.Succession.Bounded.minority_default_not_justified
#print axioms Lex.Succession.Bounded.ForcedShare.not_justified
#print axioms Lex.Tax.Bounded.distorting_mix_not_justified_of_transfers
#print axioms Lex.TaxBases.Bounded.pigou_exact_not_justified_flat
#print axioms Lex.TaxBases.Bounded.excise_not_justified
#print axioms Lex.TaxFinance.Bounded.Justified.no_costly_structuring
#print axioms Lex.TaxInternational.Bounded.wedge_not_justified
#print axioms Lex.TaxInternational.Bounded.national_rule_not_justified
#print axioms Lex.TaxInternational.Bounded.reach_not_justified
#print axioms Lex.TaxInternational.Bounded.costlier_rule_not_justified
#print axioms Lex.TaxInternational.Bounded.deferral_not_justified
#print axioms Lex.TaxInternational.Bounded.exit_charge_not_justified
#print axioms Lex.TradeII.Bounded.largeTariff_not_justified
#print axioms Lex.TradeII.Bounded.nashTariffs_not_justified
#print axioms Lex.TradeII.Bounded.discrimination_not_justified
#print axioms Lex.TradeII.Bounded.duty_not_justified
#print axioms Lex.TradeII.Bounded.safeguard_not_justified
#print axioms Lex.TradeII.Bounded.manipulation_not_justified
#print axioms Lex.TradeII.Bounded.border_charge_not_justified
#print axioms Lex.Transitions.Bounded.permanent_grandfathering_not_justified
#print axioms Lex.Transport.Bounded.unlimitedCargo_not_justified
#print axioms Lex.Transport.Bounded.nauticalFault_not_justified
#print axioms Lex.Treaties.Bounded.change_of_circumstances
#print axioms Lex.Utilities.Bounded.ror_not_justified
#print axioms Lex.Utilities.Bounded.costAccess_not_justified
#print axioms Lex.Utilities.Bounded.uniform_markup_not_justified
#print axioms Lex.Utilities.Bounded.crossSubsidy_not_justified
