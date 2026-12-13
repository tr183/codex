/-
Lex.BoundedDerived: the headline names of `Lex.Derived` that name a result assuming the unbounded transfers premise,
restated for its bounded twin (transfers within reach). Each `Derived.Bounded.<name>` is an alias of the twin
`<Module>.Bounded.<theorem>` of the theorem that `Derived.<name>` names; the statements are the twins' own.
-/
import Lex.Bounded.Antitrust
import Lex.Bounded.BasicIncome
import Lex.Bounded.BenchmarkGapsII
import Lex.Bounded.CorporationsII
import Lex.Bounded.CulturalProperty
import Lex.Bounded.Employment
import Lex.Bounded.EqualityII
import Lex.Bounded.Health
import Lex.Bounded.IPII
import Lex.Bounded.Intermediaries
import Lex.Bounded.Litigation
import Lex.Bounded.Polities
import Lex.Bounded.PropertyII
import Lex.Bounded.Redistributable
import Lex.Bounded.Resources
import Lex.Bounded.Securities
import Lex.Bounded.SecuritiesII
import Lex.Bounded.Succession
import Lex.Bounded.TaxFinance
import Lex.Bounded.TaxInternational
import Lex.Bounded.TradeII
import Lex.Bounded.Transitions
import Lex.Bounded.Transport
import Lex.Bounded.Utilities

namespace Lex.Derived.Bounded

/-- Headline `Derived.litigation_fees` (`Litigation.suit_fee_not_justified`), given transfers within reach. -/
alias litigation_fees := Litigation.Bounded.suit_fee_not_justified
/-- Headline `Derived.employment_minimum_wage` (`Employment.minimumWage_not_justified`), given transfers within reach. -/
alias employment_minimum_wage := Employment.Bounded.minimumWage_not_justified
/-- Headline `Derived.antitrust_welfare_standard` (`Antitrust.blocking_not_justified`), given transfers within reach. -/
alias antitrust_welfare_standard := Antitrust.Bounded.blocking_not_justified
/-- Headline `Derived.humanrights_refuge` (`HumanRights.return_rejected_with_sharing`), given transfers within reach. -/
alias humanrights_refuge := HumanRights.Bounded.return_rejected_with_sharing
/-- Headline `Derived.propertyII_rent_control` (`PropertyII.rentControl_not_justified`), given transfers within reach. -/
alias propertyII_rent_control := PropertyII.Bounded.rentControl_not_justified
/-- Headline `Derived.health_approval` (`Health.approval_rejected_of_deters`), given transfers within reach. -/
alias health_approval := Health.Bounded.approval_rejected_of_deters
/-- Headline `Derived.securities_market_rule` (`Securities.mr_not_justified`), given transfers within reach. -/
alias securities_market_rule := Securities.Bounded.mr_not_justified
/-- Headline `Derived.securities_merit_review` (`Securities.merit_not_justified`), given transfers within reach. -/
alias securities_merit_review := Securities.Bounded.merit_not_justified
/-- Headline `Derived.polities_secession` (`Polities.secession_by_part_rejected`), given transfers within reach. -/
alias polities_secession := Polities.Bounded.secession_by_part_rejected
/-- Headline `Derived.tradeII_tariff` (`TradeII.largeTariff_not_justified`), given transfers within reach. -/
alias tradeII_tariff := TradeII.Bounded.largeTariff_not_justified
/-- Headline `Derived.tradeII_duties` (`TradeII.duty_not_justified`), given transfers within reach. -/
alias tradeII_duties := TradeII.Bounded.duty_not_justified
/-- Headline `Derived.taxInternational_exit` (`TaxInternational.exit_charge_not_justified`), given transfers within reach. -/
alias taxInternational_exit := TaxInternational.Bounded.exit_charge_not_justified
/-- Headline `Derived.taxInternational_wedge` (`TaxInternational.wedge_not_justified`), given transfers within reach. -/
alias taxInternational_wedge := TaxInternational.Bounded.wedge_not_justified
/-- Headline `Derived.ipII_term` (`IPII.term_not_justified`), given transfers within reach. -/
alias ipII_term := IPII.Bounded.term_not_justified
/-- Headline `Derived.corporationsII_distributions` (`CorporationsII.noTest_not_justified`), given transfers within reach. -/
alias corporationsII_distributions := CorporationsII.Bounded.noTest_not_justified
/-- Headline `Derived.corporationsII_codetermination` (`CorporationsII.codeterminationMandate_not_justified`), given transfers within reach. -/
alias corporationsII_codetermination := CorporationsII.Bounded.codeterminationMandate_not_justified
/-- Headline `Derived.succession_forced_share` (`Succession.ForcedShare.not_justified`), given transfers within reach. -/
alias succession_forced_share := Succession.Bounded.ForcedShare.not_justified
/-- Headline `Derived.transitions_grandfathering` (`Transitions.permanent_grandfathering_not_justified`), given transfers within reach. -/
alias transitions_grandfathering := Transitions.Bounded.permanent_grandfathering_not_justified
/-- Headline `Derived.utilities_price_cap` (`Utilities.ror_not_justified`), given transfers within reach. -/
alias utilities_price_cap := Utilities.Bounded.ror_not_justified
/-- Headline `Derived.utilities_access` (`Utilities.costAccess_not_justified`), given transfers within reach. -/
alias utilities_access := Utilities.Bounded.costAccess_not_justified
/-- Headline `Derived.basicIncome_rents_first` (`BasicIncome.dividend_before_needs_not_justified`), given transfers within reach. -/
alias basicIncome_rents_first := BasicIncome.Bounded.dividend_before_needs_not_justified
/-- Headline `Derived.equalityII_permanent_preference` (`EqualityII.permanentPreference_not_justified`), given transfers within reach. -/
alias equalityII_permanent_preference := EqualityII.Bounded.permanentPreference_not_justified
/-- Headline `Derived.intermediaries_immunity` (`Intermediaries.immunity_not_justified`), given transfers within reach. -/
alias intermediaries_immunity := Intermediaries.Bounded.immunity_not_justified
/-- Headline `Derived.intermediaries_moderation` (`Intermediaries.moderation_not_justified`), given transfers within reach. -/
alias intermediaries_moderation := Intermediaries.Bounded.moderation_not_justified
/-- Headline `Derived.securitiesII_circularity` (`SecuritiesII.circular_not_justified`), given transfers within reach. -/
alias securitiesII_circularity := SecuritiesII.Bounded.circular_not_justified
/-- Headline `Derived.securitiesII_batch_auctions` (`SecuritiesII.race_not_justified`), given transfers within reach. -/
alias securitiesII_batch_auctions := SecuritiesII.Bounded.race_not_justified
/-- Headline `Derived.transport_cargo_liability` (`Transport.unlimitedCargo_not_justified`), given transfers within reach. -/
alias transport_cargo_liability := Transport.Bounded.unlimitedCargo_not_justified
/-- Headline `Derived.resources_free_water` (`Resources.freeWater_not_justified`), given transfers within reach. -/
alias resources_free_water := Resources.Bounded.freeWater_not_justified
/-- Headline `Derived.taxFinance_no_structuring` (`TaxFinance.Justified.no_costly_structuring`), given transfers within reach. -/
alias taxFinance_no_structuring := TaxFinance.Bounded.Justified.no_costly_structuring
/-- Headline `Derived.culturalProperty_stolen_work` (`CulturalProperty.stolenWork_owner_wins`), given transfers within reach. -/
alias culturalProperty_stolen_work := CulturalProperty.Bounded.stolenWork_owner_wins
/-- Headline `Derived.benchmark_i67_unlike_polities` (`BenchmarkGapsII.uniform_not_justified`), given transfers within reach. -/
alias benchmark_i67_unlike_polities := BenchmarkGapsII.Bounded.uniform_not_justified
/-- Headline `Derived.benchmark_x8_bequest_subsidy` (`BenchmarkGapsII.rate_not_justified`), given transfers within reach. -/
alias benchmark_x8_bequest_subsidy := BenchmarkGapsII.Bounded.rate_not_justified

end Lex.Derived.Bounded
