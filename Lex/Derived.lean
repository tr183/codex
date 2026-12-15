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

theorem p1_equalRights {l : C.Law} (h : C.Justified l) (hp : EqualRights.PremiseAmong C (C.Alike l)) :
    C.EqualRightsAmong (C.Alike l) l :=
  EqualRights.equalRightsAmong h hp

theorem p2_proportionality {l : C.Law} (h : C.Justified l) (hp : Proportionality.MeasuresMatter C) :
    C.ProportionateV l :=
  Proportionality.proportionateV_of_justified h hp

theorem p3_checks {l : C.Law} (I : Institutions C) (h : C.Justified l) (hp : Checks.CheckPremiseH C I.holder) :
    C.CheckedH I.holder l :=
  Checks.justified_checkedH h hp

theorem p4_subsidiarity {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hR : Subsidiarity.Reassign C I.move I.can) (hH : Subsidiarity.DevolutionC C I.move I.can)
    (hU : Subsidiarity.UnableC C I.move I.can) : C.SubsidiaryCapable I.move I.can l :=
  Subsidiarity.Justified.subsidiaryCapable h hR hH hU

theorem p5_weak {l : C.Law} (h : C.Justified l) : Suffering.WeakProtects C l :=
  Suffering.justified_weakProtects h

theorem p5_triage {l : C.Law} (h : C.Justified l) (hp : Suffering.Triage C) : C.ProtectsExAnte l :=
  Suffering.protectsExAnte_of_triage h hp

theorem p5_maximin {l : C.Law} (h : Suffering.MaxFloor C l) (hsf : Suffering.SufferingFirst C)
    (hfa : Suffering.FloorAttained C) (hst : Suffering.Stateless C) (hov : Suffering.OneVictim C) :
    C.ProtectsExAnte l :=
  Suffering.maxFloor_protectsExAnte h hsf hfa hst hov

theorem p6_efficiency {l : C.Law} (h : C.Justified l) : C.Efficient l :=
  h.efficient

theorem p7_freedom {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hS : Freedom.Sovereign C I.competent I.lift) : C.ExAnteFreedom I.competent I.lift l :=
  Freedom.exAnteFreedom_of_justified hS h

theorem e4_environment {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.Justified l) (hE : Environment.OneEarth C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (hSf : lS ∈ C.feasible)
    (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood hE hP.present hM hSf hS h

structure PremisesV2 (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where

  equal_rights : EqualRights.PremiseAmong C (C.Alike l)

  measures_matter : Proportionality.MeasuresMatter C

  checks : Checks.CheckPremiseH C I.holder

  reassign : Subsidiarity.Reassign C I.move I.can
  devolution : Subsidiarity.DevolutionC C I.move I.can
  unable : Subsidiarity.UnableC C I.move I.can

  triage : Suffering.Triage C

  sovereign : Freedom.Sovereign C I.competent I.lift

  one_earth : Environment.OneEarth C

  environment : ∃ e0 t a c ρ, PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧
    ∃ lS ∈ C.feasible, C.Floor t lS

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

theorem p3_checksC {l : C.Law} (I : Institutions C) (h : C.Justified l)
    (hp : Checks.CheckPremiseC C I.holder I.toControl) : C.CheckedC I.holder I.toControl l :=
  Checks.justified_checkedC h hp

theorem p5_triageAt {l : C.Law} (h : C.Justified l) (hp : Suffering.TriageAt C l) : C.ProtectsExAnte l :=
  Suffering.protectsExAnte_of_triageAt h hp

theorem e4_environment_gen {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.Justified l) (hE : Environment.OneEarthGen C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (hSf : lS ∈ C.feasible)
    (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood_gen hE hP.present hM hSf hS h

structure PremisesV3 (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where

  equal_rights : EqualRights.PremiseAmong C (C.Alike l)

  measures_matter : Proportionality.MeasuresMatter C

  checks : Checks.CheckPremiseC C I.holder I.toControl

  reassign : Subsidiarity.Reassign C I.move I.can
  devolution : Subsidiarity.DevolutionC C I.move I.can
  unable : Subsidiarity.UnableC C I.move I.can

  triage : Suffering.TriageAt C l

  sovereign : Freedom.Sovereign C I.competent I.lift

  one_earth : Environment.OneEarthGen C

  environment : ∃ e0 t a c ρ, PresentEnv C e0 ∧ Environment.MattersEnough C e0 t a c ρ ∧
    ∃ lS ∈ C.feasible, C.Floor t lS

theorem justified_veiledV3 {l : C.Law} (I : Institutions C) (h : C.Justified l) (hp : PremisesV3 C I l) :
    C.VeiledProtects l :=
  Suffering.veiledProtects_of_triageAt h hp.triage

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

alias consistent_v3 := Model.consistent_v3

theorem paternalism_rules_exist (I : Institutions C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (hfin : C.feasible.Finite) (hfree : ∃ l ∈ C.feasible, ∀ b x, C.free l b x) :
    ∃ l, C.JustifiedWithin (C.PaternalismRules I.toLiberties bySurrender irreversible) l := by
  obtain ⟨l₀, h₀, hall⟩ := hfree
  exact Contract.exists_justifiedWithin_of_finite _ hfin
    ⟨l₀, Contract.mem_paternalismRules_of_free I.toLiberties hall, h₀⟩

theorem cascade_nonempty (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.Cascade I t).Nonempty :=
  Contract.cascade_nonempty I t hfin hne

theorem cascade_justified {I : Institutions C} {t : ℝ} {l : C.Law} (h : l ∈ C.Cascade I t) : C.Justified l :=
  Contract.cascade_justified h

theorem cascade_protectsEnv {I : Institutions C} {e0 t a c ρ : ℝ} (hE : Environment.OneEarth C)
    (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ) (ha : 0 < a)
    (hfloor : ∃ l ∈ Contract.cascadeRights C I, C.Floor t l) {l : C.Law} (hl : l ∈ C.Cascade I t) :
    C.ProtectsEnv l :=
  Environment.protectsEnv_of_floor hE hP.present hM ha (Contract.cascade_floor hfloor hl)

theorem freestJustified_exists [Finite C.Law] (h : ∃ l, C.Justified l) : ∃ l, C.FreestJustified l :=
  Freedom.exists_freestJustified h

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

theorem cascade_six_steps {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law}
    (hl : l ∈ Contract.stepFloor C I t S) :
    l ∈ S ∧ ((∃ l' ∈ S, C.VeiledProtects l') → C.VeiledProtects l) ∧
      ((∃ l' ∈ Contract.stepSuffering C S, C.WeighedFreedomStrict I.competent I.lift l') →
        C.WeighedFreedomStrict I.competent I.lift l) ∧
      ((∃ l' ∈ Contract.stepRights C I S, C.Floor t l') → C.Floor t l) :=
  ⟨Contract.stepFloor_subset I t S hl, fun h => Contract.stepFloor_suffering h hl,
    fun h => Contract.stepFloor_freedom h hl, fun h => Contract.stepFloor_floor h hl⟩

alias decision_eq_of_winner := Contract.decision_eq_of_winner

theorem never_convict_not_in_cascade {R : Type} (D : Criminal.DeterCase C R) {r : R} (hd : D.Deters r)
    (hs : D.HarmSevere) (hp : D.Pays r) (I : Institutions C) (t : ℝ) : D.law D.never ∉ C.Cascade I t :=
  fun h => D.never_not_justified hd hs hp (Contract.cascade_justified h)

alias badMinority_not_two := BadMinority.not_two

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

theorem prebirth_insurance {Gr : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ Gr → C.welfare le s b = MarketFailures.mean C Gr lu s)
    (hout : ∀ s b, b ∉ Gr → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ Gr, C.welfare lu s b ≠ MarketFailures.mean C Gr lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

def Cautious (d : Domain) : Prop := d = .force ∨ d = .computational

def CapRule {E : Concentration.Exposure C} (K : Concentration.CapLaws E) (x : ℝ) : Prop :=
  x ∈ K.grid ∧ C.Justified (K.law x) ∧
    (Cautious K.d → ∀ y ∈ K.grid, C.Justified (K.law y) → x ≤ y) ∧
    (¬ Cautious K.d → ∀ y ∈ K.grid, C.Justified (K.law y) → y ≤ x)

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

theorem capRule_ends_justified {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hP : Concentration.ScaleAndHarm K)
    (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ)) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : Concentration.lowCap (Concentration.capValue id E.p K.gain K.harm) K.grid K.grid_nonempty =
      K.utilCap) :
    C.Justified (K.law (K.grid.min' K.grid_nonempty)) ∧
      IsGreatest {x | x ∈ K.grid ∧ C.Justified (K.law x)} K.utilCap :=
  ⟨K.maximinCap_justified hP.harm_nonneg hL hp only, K.isGreatest_justified hP hp hp1 only huniq⟩

theorem capRule_utilCap {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hP : Concentration.ScaleAndHarm K) (hp : 0 < E.p) (hp1 : E.p < 1)
    (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x)
    (huniq : Concentration.lowCap (Concentration.capValue id E.p K.gain K.harm) K.grid K.grid_nonempty =
      K.utilCap)
    (hnc : ¬ Cautious K.d) : CapRule K K.utilCap := by
  obtain ⟨⟨hu, huJ⟩, hmax⟩ := K.isGreatest_justified hP hp hp1 only huniq
  exact ⟨hu, huJ, fun h => absurd h hnc, fun _ y hy hyJ => hmax ⟨hy, hyJ⟩⟩

theorem capRule_cautious {E : Concentration.Exposure C} (K : Concentration.CapLaws E)
    (hD : ∀ x ∈ K.grid, 0 ≤ K.harm x) (hL : StrictAntiOn (fun x => K.gain x - K.harm x) (K.grid : Set ℝ))
    (hp : 0 < E.p) (only : ∀ l ∈ C.feasible, ∃ x ∈ K.grid, l = K.law x) (hc : Cautious K.d) :
    CapRule K (K.grid.min' K.grid_nonempty) :=
  ⟨Finset.min'_mem K.grid K.grid_nonempty, K.maximinCap_justified hD hL hp only,
    fun _ y hy _ => Finset.min'_le K.grid y hy, fun h => absurd hc h⟩

theorem nulla_poena {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} (h : C.Justified l) : ∀ s b, S.sanction l s b ≤ S.prescribed l s b :=
  DueProcess.nulla_poena hA hC h

theorem transfers_unify {G : Finset W.Being} (h : C.Transfers G) [Nonempty C.State] :
    C.TU G ∧ C.Shareable G ∧ ∀ l ∈ C.feasible, C.Redistributable G l :=
  ⟨h.tu, h.shareable, fun _ hl => h.redistributable hl⟩

alias const_may := Majority.may

alias const_weighted_may := Majority.weighted_may

alias const_veil_majority := Majority.core_veil_majority

alias const_arrow := Arrow.arrow

alias const_black := Arrow.black

alias const_gibbard_satterthwaite := Arrow.gibbard_satterthwaite

alias const_weighted_impossibility := WeightedVoting.weighted_impossibility

alias const_weighted_single_peaked := WeightedVoting.wmaj_trans_sp

alias const_weighted_black := WeightedVoting.weighted_black

alias const_optimal_quota := Supermajority.optimal_iff

alias const_entrenchment := Supermajority.QuotaVote.entrenchment

alias const_weighted_band := WeightedSupermajority.WVote.justified_iff

alias const_weighted_entrenchment := WeightedSupermajority.WVote.entrenchment_iff

alias const_unamendable := WeightedSupermajority.WVote.unamendable

alias const_duty_to_act := WeightedSupermajority.WVote.duty_to_act

alias const_status_quo_label := WeightedSupermajority.cost_relabel

alias const_term_limits := Accountability.limit_iff

alias const_sunset := Accountability.sunset_optimal

alias const_voiceless := Representation.TwoGroup.superior_iff

alias const_catastrophe_caps := Catastrophe.CatLaws.justified_iff

alias const_blackwell := Speech.blackwell

alias const_speech_boundary := Speech.speech_boundary

alias const_privacy := Speech.privacy_superior

alias intl_one_veil := International.veil_ignores_borders

alias intl_trade := International.TradeLaws.not_justified

alias intl_climate := International.ClimateLaws.not_justified

alias intl_war := International.War.not_justified

alias intl_colonies := International.Justified.decides_at_site

alias courts_reform := Courts.Reform.prefers_iff

alias courts_independence := Courts.insulation_superior

alias courts_legal_aid := Courts.progressive_needed

alias courts_ladder := Courts.Ladder.justified_iff

alias civil_enforcement := Contracts.not_justified_no_enforcement

alias civil_efficient_breach := Contracts.efficient_breach

alias civil_consent := Contracts.ConsentDefect.not_justified

alias civil_no_compelled_service := Contracts.Surrender.not_justified

alias civil_hand_rule := Torts.hand_rule

alias civil_controller_liability := Torts.controller_superior

alias civil_commons := Property.quotas_superior

alias civil_trusteeship := Property.trusteeship_superior

alias civil_takings := Property.compensation_superior

alias civil_ip_term := IP.OneWork.insufficient_not_justified

alias civil_ip_fair_use := IP.HarmlessUse.not_justified

alias civil_ip_kind_blind := IP.PolicyFamily.justified_kind_blind

alias civil_no_tort_shield := Corporations.tortShield_not_justified

alias civil_no_entity_standing := Corporations.entityRight_rejected

alias civil_common_control := Corporations.BadHands.commonControl_justified_iff

alias crim_deterrence := Criminal.DeterCase.superior

alias crim_never_convict := Criminal.DeterCase.never_not_justified

alias fin_deposit_insurance := Finance.deposits_insure

alias fin_no_run := Finance.selfish_waits_guaranteed

alias fin_guarantee_alone := Finance.guarantee_alone_not_justified

alias fin_package := Finance.package

alias fin_systemic := Finance.Systemic.too_concentrated

alias fin_money := Finance.Monetary.superior

alias bott_boundary := Bottlenecks.boundary

alias bott_control_longrun := Bottlenecks.control_superior_longrun

alias bott_bottleneck := Bottlenecks.bottleneck_superior

alias bott_verifier := Bottlenecks.verifier_superior

alias bott_prohibition := Bottlenecks.prohibition_out_of_cascade

alias bott_capability_rule := Bottlenecks.capability_rule_superior

alias longrun_prohibition_superior := LongRun.prohibition_superior

alias longrun_verification_not_justified := LongRun.verification_not_justified

alias longrun_threshold := LongRun.threshold

alias longrun_recurs_iff := LongRun.recurs_iff

alias longrun_leaks_threshold_iff := LongRun.leaks_threshold_iff

alias longrun_justified_of_summable := LongRun.justified_of_summable

alias longrun_prohibition_out_of_cascade := LongRun.prohibition_out_of_cascade

alias longrun_prohibition_out_of_cascade_of_le := LongRun.prohibition_out_of_cascade_of_le

alias tax_base_order := Tax.distorting_mix_not_justified

alias tax_highest_type := Tax.highest_type_undistorted

alias tax_consumption := Tax.consumption_tax_better

alias tax_atkinson_stiglitz := Tax.atkinson_stiglitz

alias tax_coordination := Tax.coordinated_beats_race

alias g3_jury := Majority.jury_strictMono_of_badMinority

alias g3_bench := Courts.bench_size_of_badMinority

alias g3_panels := Courts.panel_review_helps_of_badMinority

alias courts_jury_identity := Courts.juryLaw_jury

alias const_weighted_impossibility_three := WeightedVoting.weighted_impossibility_three

alias crim_disapproval := Criminal.selfRegarding_of_disapproval

alias civil_reversible_ok := Contracts.Surrender.reversible_ok

alias const_speech_cascade := Speech.cascade_censor_bar_strict

alias intl_movement_cascade := International.cascade_movement_strict

alias tax_responsive_half := Tax.responsive_rate_le_half

alias civil_common_control_bad := Corporations.LineageControl.same_bad

theorem order_of_decision_rules (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task)
    (j : C.Level) (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.DecisionL I t (C.TRules permits) task j E).Nonempty ∧
      C.DecisionL I t (C.TRules permits) task j E ⊆ C.OrderL I t (C.TRules permits) ∧
      C.OrderL I t (C.TRules permits) = C.Cascade I t ∧
      ((∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, C.Superior l' l) →
        ∀ l ∈ C.OrderL I t (C.TRules permits), ¬ permits l) :=
  ⟨Contract.decisionL_nonempty I t _ task j E hfin hne, Contract.decisionL_subset I t _ task j E,
    Contract.orderL_tRules I t permits, fun hdom _ hl => Contract.orderL_tRules_no_torture hdom hl⟩

theorem order_of_decision_rulesV9 (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task)
    (j : C.Level) (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (C.DecisionL I t (C.TRulesV9 permits) task j E).Nonempty ∧
      C.DecisionL I t (C.TRulesV9 permits) task j E ⊆ C.OrderL I t (C.TRulesV9 permits) ∧
      ((∃ l' ∈ C.feasible, ¬ permits l') →
        ∀ l ∈ C.OrderL I t (C.TRulesV9 permits),
          ¬ permits l ∧ C.JustifiedWithin {l | ∀ R ∈ C.TRulesV9 permits, l ∈ R} l) ∧
      ((∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) →
        C.OrderL I t (C.TRulesV9 permits) = C.Cascade I t) := by
  refine ⟨Contract.decisionL_nonempty I t _ task j E hfin hne, Contract.decisionL_subset I t _ task j E,
    fun hex l hl => ⟨Contract.orderL_tRulesV9_mem hl hex, ?_⟩,
    Contract.orderL_tRulesV9_eq_cascade I t permits⟩
  obtain ⟨l', hl', h1⟩ := hex
  refine Contract.orderL_justifiedWithin hl ⟨l', hl', fun R hR => ?_⟩
  simp only [Contract.TRulesV9, List.mem_cons, List.not_mem_nil, or_false] at hR
  subst hR
  exact h1

alias intl_light_delay := International.lightDelay_iff_delay

alias order_sacrifice_dominated := Contract.orderL_tRulesV5_eq_v4

alias order_three_rules_dominated := Contract.orderL_tRulesV5_eq_order

alias order_three_rules_bind := Contract.orderL_tRulesV5_mem

alias order_torture_rank_idle := Contract.orderL_tRulesV9_eq_cascade

alias order_is_cascade := Contract.orderL_tRules

alias open_kinds_conservative := OpenVeil.justified_ofContract

alias open_listed_animal_lower := OpenWorld.listed_animal_lower

alias open_unlisted_by_class := OpenWorld.unlisted_by_class

alias hidden_ability := HiddenAbility.not_justified

alias relief_step0 := Contract.Relieves.not_mem_cascade

alias pair_shift := Contract.PairShift.superior

alias curtailment_stands := Contract.stands_of_harm

alias freedom_step_rule := Contract.exAnteFreedomStrict_of_weighed

alias later_losses_outweigh := Contract.netGain_eventually_neg

alias standing_exact := Contract.exact_iff_proportional

alias weighting_decides := Weighting.weighting_decides

alias surplus_shared := Contract.Transfers.not_justified_of_surplus

alias rate_not_past_peak := Contract.Justified.not_past_peak

alias quasi_option_value := qov_nonneg

alias joint_cost_default := Contract.JointCost.not_justified

alias shift_ledger := Contract.Shift.netGain_eq

alias animals_cruelty_step0 := Animals.cruelty_fails_step0

alias animals_life_at_standing := Animals.killing_weighed_at_standing

alias specialpart_listing := SpecialPart.listing_superior

alias defences_sacrifice_rule := Defences.sacrifice_rule_superior

alias defences_sacrifice_order := Defences.sacrifice_rule_order

alias elections_stake_majority := Elections.stake_majority_best

alias employment_minimum_wage := Employment.minimumWage_not_justified

alias costbenefit_separated := CostBenefit.cba_iff_of_separated

alias doubledistortion_efficient_rule := DoubleDistortion.Justified.efficient_rule

alias standing_entity := Standing.withEntity_exact_iff

alias socialinsurance_payg := SocialInsurance.payg_not_justified

alias contractsII_third_party := ContractsII.ThirdPartyHarm.not_justified

alias policing_mass_surveillance := Policing.massSurveillance_rejected_G3

alias policing_warrant := Policing.search_needs_concurrence

alias publicdebt_consumption := PublicDebt.consumption_debt_superior

alias taxbases_charge_exact := TaxBases.Justified.charge_exact

alias harms_superior := Contract.Harms.superior

alias exception_rule_superior := Contract.Exception.rule_superior_above_bound

alias ban_not_derived_G3 := Contract.ban_not_derived_G3

alias derogation_rule_superior := Contract.Derogation.rule_superior

alias no_derogation := Contract.orderR_no_derogation

alias countermeasure_breach := Lex.countermeasure_breach

alias countermeasure_conduct := Lex.countermeasure_conduct

alias spares_superior := Contract.Spares.superior

alias social_cost_waste := Contract.SocialCost.toWaste

alias rent_in_trust := Contract.superior_of_trust

alias tenancy_notice := Contract.Tenancy.not_justified

alias discharge_required_rules := Insolvency.discharge_required_rules

alias ban_not_in_orderL := Lineages.ban_not_in_orderL

alias contracts_G3 := ThreeActorsII.Contracts.models_G3

alias torts_G3 := ThreeActorsII.Torts.models_G3

alias ip_G3 := ThreeActorsII.IP.models_G3

alias corporations_G3 := ThreeActorsII.Corporations.models_G3

alias freedom_G3 := ThreeActorsII.Freedom.models_G3

alias speech_G3 := ThreeActorsII.Speech.models_G3

alias international_G3 := ThreeActorsII.International.models_G3

alias longrun_G3 := ThreeActorsII.LongRun.models_G3

alias bottlenecks_G3 := ThreeActorsII.Bottlenecks.models_G3

alias antitrust_welfare_standard := Antitrust.blocking_not_justified

alias humanrights_review_above := HumanRights.above_superior

alias humanrights_refuge := HumanRights.return_rejected_with_sharing

alias aigovernance_controlled_access := AIGovernance.controlled_access_superior

alias cyberspace_hardware_rule := Cyberspace.hardware_rule

alias cyberspace_countermeasure := Cyberspace.Countermeasure.excess_not_justified

alias space_no_race := Space.Race.not_justified

alias space_tipping := Space.tipping_not_justified

alias treaties_countermeasure := Treaties.countermeasure_excess

alias administration_error_compensation := Courts.ErrorComp.uncompensated_not_justified

alias administration_disclosure := Administration.disclosure_superior

alias peace_no_unilateral := Peace.unilateral_not_justified

alias peace_body := Peace.body_beats_unilateral

alias warlaw_restraint := WarLaw.restraint_superior

alias warlaw_means_rule := WarLaw.means_rule_superior

alias propertyII_rent_control := PropertyII.rentControl_not_justified

alias propertyII_first_possession := PropertyII.firstPossession_not_justified

alias health_approval := Health.approval_rejected_of_deters

alias health_vaccination := Health.vaccineMandate_stands

alias tortsII_proportional_causation := TortsII.prepBelow_not_justified

alias alloc_not_justified := Contract.Alloc.not_justified

alias sorting_not_justified := Contract.Sorting.not_justified

alias regressive_transfer_superior := Contract.RegressiveTransfer.superior

alias not_justified_of_total := Contract.Transfers.not_justified_of_total

alias justified_of_equal := Contract.justified_of_equal

alias not_justified_of_unharmed := Contract.not_justified_of_unharmed

alias paretoBetter_of_pair := Contract.paretoBetter_of_pair

alias through_another_le := Contract.through_another_le

alias value_lineage := Contract.value_lineage

alias share_loss := Contract.share_loss

alias captured_rejected := Contract.Captured.rejected

alias guardian_check_superior := Contract.GuardianCheck.superior

alias regulation_test := Contract.Regulation.test

alias reform_superior_of_rates := Courts.Reform.superior_of_rates

alias lot_panel_of_badMinority := Majority.lot_panel_of_badMinority

alias ban_fails_freedom_step := International.ban_fails_freedom_step

alias sure_loss_superior := International.SureLoss.superior

alias control_together_lineage := Corporations.ControlTogether.lineageControl

alias securities_market_rule := Securities.mr_not_justified

alias securities_merit_review := Securities.merit_not_justified

alias polities_secession := Polities.secession_by_part_rejected

alias polities_leaving := Polities.leave_fails_weighing

alias adjudication_review := Adjudication.review_superior

alias adjudication_ai_judges := Adjudication.ai_bar_not_justified

alias obligations_restitution := Obligations.MistakenPayment.not_justified

alias obligations_both_sides := Obligations.BothSides.copies_not_justified

alias taxadmin_reporting := TaxAdmin.cheaper_enforcement_superior

alias taxadmin_honest_error := TaxAdmin.honest_error_penalty_not_justified

alias tradeII_tariff := TradeII.largeTariff_not_justified

alias tradeII_duties := TradeII.duty_not_justified

alias taxInternational_exit := TaxInternational.exit_charge_not_justified

alias taxInternational_wedge := TaxInternational.wedge_not_justified

alias globalGoods_direct_aid := GlobalGoods.direct_superior

alias globalGoods_capacity := GlobalGoods.transfer_raises

alias ipII_training := IPII.training_ban_not_justified

alias ipII_term := IPII.term_not_justified

alias corporationsII_distributions := CorporationsII.noTest_not_justified

alias corporationsII_codetermination := CorporationsII.codeterminationMandate_not_justified

alias conflictOfLaws_recognition := ConflictOfLaws.unconditional_recognition_rejected

alias conflictOfLaws_double_criminality := ConflictOfLaws.double_criminality

alias succession_forced_share := Succession.ForcedShare.not_justified

alias succession_cy_pres := Succession.lapsed_condition_not_justified

alias transitions_no_relief := Transitions.kaplow_role_lottery

alias transitions_grandfathering := Transitions.permanent_grandfathering_not_justified

alias utilities_price_cap := Utilities.ror_not_justified

alias utilities_access := Utilities.costAccess_not_justified

alias defence_draft := Defence.draft_not_justified

alias defence_resistance := Defence.resistance_superior

alias education_basic := Education.private_not_justified

alias education_guardianship := Education.parentalAbsolute_not_justified

alias population_copy_counts := Population.Recount.justified_iff

alias population_floor := Population.creation_below_floor_rejected

alias saving_not_justified := Contract.Saving.not_justified

alias costlier_rejected := Contract.Costlier.not_justified

alias burns_not_justified := Contract.Burns.not_justified

alias superior_of_operatesAs := Contract.superior_of_operatesAs

alias not_justified_of_loss := Contract.Transfers.not_justified_of_loss

alias exit_hirschman := Contract.ExitCap.hirschman

alias err_le := Contract.err_le

alias spread_n := Contract.spread_n

alias select_optimal := Lex.select_optimal

alias individual_beats_group := Lex.individual_beats_group

alias groupRule_best := Lex.groupRule_best

alias mathews_iff := Courts.mathews_iff

alias review_worth_iff := Courts.review_worth_iff

alias reform_superior_of_gap := Courts.Reform.superior_of_gap

alias reform_band_both_justified := Courts.Reform.band_both_justified

alias together_mass := Courts.together_mass

alias disinterested_adopts_iff := Corporations.disinterested_adopts_iff

alias misprice_loss := CostBenefit.misprice_loss

alias directHarmOnly_of_only := Speech.directHarmOnly_of_only

alias basicIncome_no_work_condition := BasicIncome.induced_work_not_justified

alias basicIncome_rents_first := BasicIncome.dividend_before_needs_not_justified

alias interpretation_lex_superior := Interpretation.lexSuperior_superior

alias interpretation_lex_specialis := Interpretation.specialis_superior

alias commercialFinance_secret_lien := CommercialFinance.secretLien_not_justified

alias commercialFinance_anti_assignment := CommercialFinance.antiAssign_not_justified

alias regulation_hearing := Regulation.hearing_superior

alias regulation_notice_and_comment := Regulation.comment_superior

alias profession_outside_ownership := Profession.OwnerLiability.ban_not_justified

alias profession_confidentiality := Profession.FutureHarm.not_justified

alias federalCourts_overreach := FederalCourts.overreach_not_justified

alias federalCourts_no_exemption := FederalCourts.exemption_not_justified

alias equalityII_permanent_preference := EqualityII.permanentPreference_not_justified

alias equalityII_separation := EqualityII.separation_not_justified

alias remedies_interim_relief := Remedies.lp_every_chooser

alias remedies_burdens := Remedies.Burdens.not_justified

alias intermediaries_immunity := Intermediaries.immunity_not_justified

alias intermediaries_moderation := Intermediaries.moderation_not_justified

alias corporationsIII_freezeout := CorporationsIII.unfairFreezeout_not_justified

alias corporationsIII_say_on_pay := CorporationsIII.sayOnPay_superior

alias securitiesII_circularity := SecuritiesII.circular_not_justified

alias securitiesII_batch_auctions := SecuritiesII.race_not_justified

alias nationalSecurity_classification := NationalSecurity.unreviewed_classification_not_justified

alias nationalSecurity_screen := NationalSecurity.nationality_screen_not_justified

alias immigration_removal_hearing := Immigration.removal_hearing_superior

alias immigration_tied_visa := Immigration.tied_not_justified

alias transport_cargo_liability := Transport.unlimitedCargo_not_justified

alias transport_general_average := Transport.noGA_not_justified

alias rectification_heirs := Rectification.heir_sanction_rejected

alias rectification_disclosure_deal := Rectification.Models.deal_consistent

alias associations_exclusion := Associations.exclusionByDisapproval_not_justified

alias associations_resignation := Associations.noResignation_not_justified

alias organsII_pardon := OrgansII.single_pardon_not_justified

alias organsII_minority_right := OrgansII.minority_right_superior

alias resources_free_water := Resources.freeWater_not_justified

alias resources_appropriation := Resources.appropriation_race_not_justified

alias taxFinance_no_structuring := TaxFinance.Justified.no_costly_structuring

alias taxFinance_realization := TaxFinance.realization_eq_mtm

alias culturalProperty_export_ban := CulturalProperty.banNoAccess_not_justified

alias culturalProperty_stolen_work := CulturalProperty.stolenWork_owner_wins

alias educationII_viewpoint := EducationII.viewpoint_not_justified

alias educationII_academic_freedom := EducationII.academicFreedom_superior

section Readings

variable {W : World} {C : Contract W}

theorem not_race_of_gain {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {V : ℝ} {c : ℝ → ℝ}
    {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} {s : C.State} {b : W.Being}
    (hb : b ∈ G) (hgain : base b < C.welfare l s b) : ¬ Space.Race C G l base V c win t e :=
  fun hR => absurd (hR.welfare_le s b hb) (not_le.2 hgain)

theorem grandfathering_not_first_possession {G : Finset W.Being} {l : C.Law} {base : W.Being → ℝ} {V : ℝ}
    {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ} {s : C.State}
    {b : W.Being} (hb : b ∈ G) {A : ℝ → ℝ} {cu Xs E ei : ℝ} (hE : 0 < E) (hei : 0 < ei)
    (hS : Property.surplus A cu E < Property.surplus A cu Xs) (hbase : base b = ei * (A E - cu))
    (hquota : C.welfare l s b = ei * Xs / E * (A Xs - cu)) : ¬ Space.Race C G l base V c win t e :=
  not_race_of_gain hb (by rw [hbase, hquota]; exact Property.proportional_quota_gt hE hei hS)

theorem limitation_claims_not_registered_right {d δ L k : ℝ} {e : ℕ → ℝ} (hδ1 : δ < 1) (hk : 0 < k)
    (hLe : ∀ t, 0 ≤ L * e t) {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) :
    (∃ t, Litigation.lateValue d δ L k e t < 0) ∧ ∀ T : ℝ, c * a (T + 1) + g0 < c * a T + g0 :=
  ⟨Litigation.period_finite hδ1 hk hLe, PropertyII.registered_no_best ha hc⟩

theorem civil_measure_net_restores {X : Type*} {c π : X → ℝ} {h p r S : ℝ} (hp : 0 < p) {x : X} :
    Minimizes (fun y => c y + π y * (p * ((h - r * S) / p) + r * S)) x ↔ Torts.EfficientCare c π h x := by
  have e : p * ((h - r * S) / p) + r * S = h := by field_simp; ring
  rw [e]
  exact Iff.rfl

theorem civil_measure_eq_multiplier_iff {h p r S : ℝ} (hp : 0 < p) : (h - r * S) / p = h / p ↔ r * S = 0 := by
  rw [div_left_inj₀ hp.ne']
  constructor <;> intro h' <;> linarith

theorem multiplier_with_sanction_overdeters {X : Type*} {c π : X → ℝ} {h p r S : ℝ} (hp : 0 < p) (hrS : 0 < r * S)
    {x xs : X} (hx : Minimizes (fun y => c y + π y * (p * (h / p) + r * S)) x)
    (hs : Torts.EfficientCare c π h xs) : π x ≤ π xs := by
  have e : p * (h / p) = h := by field_simp
  rw [e] at hx
  exact Torts.risk_antitone_harm (by linarith) hs hx

end Readings

alias benchmark_v14_apportionment := BenchmarkGaps.ap_nash_iff

alias benchmark_k8_even_bench := BenchmarkGaps.even_loss_sub

alias benchmark_k8_unanimity := BenchmarkGaps.unanimity_iff_threshold

alias benchmark_v55_negligent_debt := BenchmarkGaps.negligentDebt_not_justified

alias benchmark_k20a_hearing := BenchmarkGaps.Hearing.always_due

alias benchmark_i67_unlike_polities := BenchmarkGapsII.uniform_not_justified

alias benchmark_i85_induced_claims := BenchmarkGapsII.marg_pos_iff

alias benchmark_i11_targeted_lending := BenchmarkGapsII.targeted_superior_of_reach

alias benchmark_x8_bequest_subsidy := BenchmarkGapsII.rate_not_justified

end Lex.Derived
