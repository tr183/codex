import Lex.Administration
import Lex.Animals
import Lex.Antitrust
import Lex.Axioms
import Lex.BasicIncome
import Lex.Bottlenecks
import Lex.BoundedTransfers
import Lex.Checks
import Lex.Clauses.Qual.FeaturesAnnex
import Lex.Concentration
import Lex.ContractsII
import Lex.CoreOD
import Lex.Corporations
import Lex.CostBenefit
import Lex.CounterMarket
import Lex.Criminal
import Lex.Employment
import Lex.Finance
import Lex.Freedom
import Lex.Health
import Lex.HumansOnly
import Lex.Insurance
import Lex.Lineages
import Lex.MarketFailures
import Lex.MarketGaps
import Lex.Migrate.AntitrustW
import Lex.Migrate.EmploymentW
import Lex.Migrate.HealthW
import Lex.Migrate.MarketFailuresTUW
import Lex.Migrate.MarketFailuresW
import Lex.Migrate.ResourcesW
import Lex.Migrate.SecuritiesIIW
import Lex.Migrate.SecuritiesW
import Lex.Migrate.SocialInsuranceW
import Lex.MinCascade
import Lex.Policing
import Lex.Property
import Lex.PropertyII
import Lex.Resources
import Lex.DisclosureBoundedTransfers
import Lex.Sanctions
import Lex.Securities
import Lex.SecuritiesII
import Lex.SocialInsurance
import Lex.Space
import Lex.Tax
import Lex.TaxBases
import Lex.Torts

set_option linter.unusedVariables false

universe u_1 u_2 u_3 u_4 u_5 u_6

namespace Lex.Clauses.Qual.Annex

def E06_1_c1 : Prop :=
  ∀ (S : ℝ → ℝ) (qs : ℝ), (∀ (q : ℝ), S q ≤ S qs) → (∃ q, S 0 < S q) → S 0 < S qs

def E06_1_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam L : ℝ) (_inst : Nonempty C.State) (lb lp : C.Law) (π H : ℝ → ℝ) (κ qs : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lp ∈ C.feasible → (∀ (s : C.State), C.total G lb s = π 0 - H 0 + κ) → (∀ (s : C.State), C.total G lp s = π qs - H qs + κ) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lb s c ≤ C.welfare lp s c) → (∀ (s : C.State), C.lossOf G lb lp s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (π qs - H qs - (π 0 - H 0)) → ¬C.Justified lb

def E06_1_c3 : Prop :=
  ∀ (a h : ℝ), 0 < h → h < a → (∀ (q : ℝ), a * q - q ^ 2 / 2 ≤ a * a - a ^ 2 / 2) ∧ (∀ (q : ℝ), a * q - q ^ 2 / 2 - h * q ≤ a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) ∧ a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h) - (a * a - a ^ 2 / 2 - h * a) = h ^ 2 / 2 ∧ a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h) = (a - h) ^ 2 / 2 ∧ 0 < h ^ 2 / 2 ∧ 0 < (a - h) ^ 2 / 2

def E06_1_c4 : Prop :=
  ∀ (π H : ℝ → ℝ) (qs : ℝ), ConcaveOn ℝ Set.univ π → DifferentiableAt ℝ π qs → DifferentiableAt ℝ H qs → (∀ (q : ℝ), π q - H q ≤ π qs - H qs) → ∀ (q : ℝ), π q - deriv H qs * q ≤ π qs - deriv H qs * qs

def E06_1_c5 : Prop :=
  Lex.CounterMarket.banC.Justified Bool.false ∧ Lex.CounterMarket.banC.Justified Bool.true ∧ Lex.CounterMarket.banC.TU Finset.univ ∧ Lex.BadMinority Lex.CounterMarket.banC

def E06_1_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lb lp : C.Law) (π H : ℝ → ℝ) (κ qs : ℝ) (_inst : Nonempty C.State), C.BoundedTransfers G → lp ∈ C.feasible → (∀ (s : C.State), C.total G lb s = π 0 - H 0 + κ) → (∀ (s : C.State), C.total G lp s = π qs - H qs + κ) → (∀ (s : C.State), ∀ c ∉ G, C.welfare lb s c ≤ C.welfare lp s c) → (∀ (q : ℝ), π q - H q ≤ π qs - H qs) → (∃ q, π 0 - H 0 < π q - H q) → ¬C.Justified lb

def E06_1 : Prop :=
  E06_1_c1 ∧ E06_1_c2 ∧ E06_1_c3 ∧ E06_1_c4 ∧ E06_1_c5 ∧ E06_1_c6

theorem E06_1_holds : E06_1 := by
  unfold E06_1
  exact ⟨(by unfold E06_1_c1; exact @Lex.MarketFailures.pigou_beats_ban), (by unfold E06_1_c2; exact @Lex.Migrate.MarketFailuresTUW.ban_not_justified_W), (by unfold E06_1_c3; exact @Lex.MarketFailures.quad_externality), (by unfold E06_1_c4; exact @Lex.MarketFailures.pigou_charge), (by unfold E06_1_c5; exact @Lex.CounterMarket.ban_justified), (by unfold E06_1_c6; exact @Lex.DisclosureBoundedTransfers.ban_not_justified_bounded)⟩

def E06_2_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law) (m : ℝ), C.Regressive l l' m → (∃ s b, C.welfare l s b < C.welfare l' s b) → ¬C.Superior l l'

def E06_2_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (t : ℝ) (l l' : C.Law), (∀ (b : W.Being), Lex.Courts.Separated C t l' l b) → (∀ᶠ (T : ℕ) in Filter.atTop, 0 < C.netGain l l' T) → C.Superior l l'

def E06_2_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (t : ℝ) (l l' : C.Law), (∀ (b : W.Being), Lex.Courts.Separated C t l' l b) → (C.Prefers l l' ↔ ∀ᶠ (T : ℕ) in Filter.atTop, 0 ≤ C.netGain l l' T)

def E06_2_c4 : Prop :=
  Lex.CostBenefit.Models.khC.Justified Bool.false ∧ Lex.CostBenefit.Models.khC.Justified Bool.true ∧ Lex.BadMinority Lex.CostBenefit.Models.khC

def E06_2_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (φ : ℝ → ℝ) (hφ : Lex.Chooser φ) (l l' : C.Law) (T : ℕ), Lex.CostBenefit.weightedNet C hφ l l l' T ≤ C.value T φ l - C.value T φ l' ∧ C.value T φ l - C.value T φ l' ≤ Lex.CostBenefit.weightedNet C hφ l' l l' T

def E06_2_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l l' : C.Law), (∀ᶠ (T : ℕ) in Filter.atTop, ∀ (φ : ℝ → ℝ) (hφ : Lex.Chooser φ), 0 ≤ Lex.CostBenefit.weightedNet C hφ l l l' T) → C.Prefers l l'

def E06_2_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (φ : ℝ → ℝ) (hφ : Lex.Chooser φ) (l l' : C.Law), (∀ᶠ (T : ℕ) in Filter.atTop, Lex.CostBenefit.weightedNet C hφ l' l l' T < 0) → ¬C.Superior l l'

def E06_2 : Prop :=
  E06_2_c1 ∧ E06_2_c2 ∧ E06_2_c3 ∧ E06_2_c4 ∧ E06_2_c5 ∧ E06_2_c6 ∧ E06_2_c7

theorem E06_2_holds : E06_2 := by
  unfold E06_2
  exact ⟨(by unfold E06_2_c1; exact @Lex.Contract.not_superior_of_regressive), (by unfold E06_2_c2; exact @Lex.CostBenefit.cba_superior_of_separated), (by unfold E06_2_c3; exact @Lex.CostBenefit.cba_iff_of_separated), (by unfold E06_2_c4; exact @Lex.CostBenefit.Models.kaldorHicks_split), (by unfold E06_2_c5; exact @Lex.CostBenefit.weighted_bracket), (by unfold E06_2_c6; exact @Lex.CostBenefit.prefers_of_weighted), (by unfold E06_2_c7; exact @Lex.CostBenefit.not_superior_of_weighted)⟩

def E06_4_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBlock lMerge : C.Law) (x y M : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lMerge ∈ C.feasible → C.Surplus G k0 lBlock x → C.Surplus G k0 lMerge y → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBlock s b ≤ C.welfare lMerge s b) → (∀ (s : C.State), C.lossOf G lBlock lMerge s ≤ M) → (lam - 1) * M < y - x → ¬C.Justified lBlock

def E06_4_c2 : Prop :=
  ∀ (a b p0 p1 c0 c1 q0 q1 : ℝ), b * q0 = a - p0 → b * q1 = a - p1 → Lex.Antitrust.ts a b c1 q1 - Lex.Antitrust.ts a b c0 q0 = (c0 - c1) * q1 - (q0 - q1) * ((p0 + p1) / 2 - c0)

def E06_4_c3 : Prop :=
  ∀ (a b p1 c0 c1 q0 q1 : ℝ), b * q0 = a - c0 → b * q1 = a - p1 → Lex.Antitrust.ts a b c1 q1 - Lex.Antitrust.ts a b c0 q0 = (c0 - c1) * q1 - b * (q0 - q1) ^ 2 / 2

def E06_4_c4 : Prop :=
  ∀ (a b p1 c0 c1 q0 q1 : ℝ), b * q0 = a - c0 → b * q1 = a - p1 → (Lex.Antitrust.ts a b c0 q0 < Lex.Antitrust.ts a b c1 q1 ↔ b * (q0 - q1) ^ 2 < 2 * ((c0 - c1) * q1))

def E06_4_c5 : Prop :=
  ∀ (b q0 q1 : ℝ), 0 < b → 0 ≤ q1 → q1 < q0 → Lex.Antitrust.consumerSurplus b q1 < Lex.Antitrust.consumerSurplus b q0

def E06_4_c6 : Prop :=
  Lex.Antitrust.ts 10 1 4 6 < Lex.Antitrust.ts 10 1 3 5 ∧ Lex.Antitrust.consumerSurplus 1 5 < Lex.Antitrust.consumerSurplus 1 6

def E06_4_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lMerge lBlock : C.Law) (G e D Ds : ℝ), E.Gives lMerge (G + e) (G + e - D) → E.Gives lBlock G (G - Ds) → lBlock ∈ C.feasible → 0 ≤ e → 0 ≤ Ds → e + Ds ≤ D → (1 - E.p) * e < E.p * (D - e - Ds) → ¬C.Justified lMerge

def E06_4_c8 : Prop :=
  LT.lt (α := ℝ) (∑ b : Lex.Worlds.Gen3.B3, Lex.Antitrust.Models.wMerge Bool.false 0 b) (∑ b : Lex.Worlds.Gen3.B3, Lex.Antitrust.Models.wMerge Bool.true 0 b) ∧ Lex.Antitrust.Models.mergeC.Justified Bool.false ∧ Lex.Antitrust.Models.mergeC.Justified Bool.true ∧ Lex.BadMinority Lex.Antitrust.Models.mergeC

def E06_4_c9 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lBlock lMerge : C.Law) (m : ℝ), C.Regressive lMerge lBlock m → (∃ s b, C.welfare lMerge s b < C.welfare lBlock s b) → ¬C.Superior lMerge lBlock

def E06_4_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (G : Finset W.Being) (k0 : C.State → ℝ) (χ : ℝ) (_inst : Nonempty C.State) (lB lM : C.Law) (xB xM : ℝ), (∀ (b : W.Being) (x : W.Liberty), ¬C.free lB b x → lift lB b x = lM) → lM ∈ C.feasible → (∀ (b : W.Being) (x : W.Liberty), ¬C.free lB b x → ∀ (s : C.State), C.welfare lB s b ≤ C.welfare lM s b) → (∃ b x, ¬C.free lB b x) → 0 < χ → (∀ b ∈ G, C.chance b = χ) → C.Surplus G k0 lB xB → C.Surplus G k0 lM xM → (∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b = C.welfare lM s b) → (C.WeighedFreedomStrict compt lift lB ↔ xM < xB)

def E06_4 : Prop :=
  E06_4_c1 ∧ E06_4_c2 ∧ E06_4_c3 ∧ E06_4_c4 ∧ E06_4_c5 ∧ E06_4_c6 ∧ E06_4_c7 ∧ E06_4_c8 ∧ E06_4_c9 ∧ E06_4_c10

theorem E06_4_holds : E06_4 := by
  unfold E06_4
  exact ⟨(by unfold E06_4_c1; exact @Lex.Migrate.AntitrustW.blocking_not_justified_reach), (by unfold E06_4_c2; exact @Lex.Antitrust.williamson_identity), (by unfold E06_4_c3; exact @Lex.Antitrust.williamson), (by unfold E06_4_c4; exact @Lex.Antitrust.williamson_iff), (by unfold E06_4_c5; exact @Lex.Antitrust.consumer_loss), (by unfold E06_4_c6; exact @Lex.Antitrust.standards_diverge), (by unfold E06_4_c7; exact @Lex.Antitrust.cap_backstop), (by unfold E06_4_c8; exact @Lex.Antitrust.Models.standard_needs_transfers), (by unfold E06_4_c9; exact @Lex.Antitrust.merger_not_superior_of_regressive), (by unfold E06_4_c10; exact @Lex.MarketGaps.block_weighing_iff_surplus)⟩

def E06_5_c1 : Prop :=
  ∀ (a b c QM QE : ℝ), 0 < b → c < a → 2 * b * QM = a - c → b * QE = a - c → Lex.Antitrust.profit a b c QE = 0 ∧ (∀ (Q : ℝ), Lex.Antitrust.profit a b c Q ≤ Lex.Antitrust.profit a b c QM) ∧ Lex.Antitrust.profit a b c QM = (a - c) ^ 2 / (4 * b) ∧ Lex.Antitrust.consumerSurplus b QE - Lex.Antitrust.consumerSurplus b QM = Lex.Antitrust.profit a b c QM + (a - c) ^ 2 / (8 * b)

def E06_5_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lVoid lFine : C.Law) (a b c QM QE E M : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lFine ∈ C.feasible → C.Surplus G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2) → C.Surplus G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E) → (∀ (s : C.State), ∀ x ∉ G, C.welfare lVoid s x ≤ C.welfare lFine s x) → 0 < b → 2 * b * QM = a - c → b * QE = a - c → (∀ (s : C.State), C.lossOf G lVoid lFine s ≤ M) → (lam - 1) * M < (a - c) ^ 2 / (8 * b) - E → ¬C.Justified lVoid

def E06_5_c3 : Prop :=
  ∀ (p G F : ℝ), 0 < p → (G ≤ p * F ↔ G / p ≤ F)

def E06_5_c4 : Prop :=
  ∀ (g α A : ℝ), 0 ≤ α → α * A < g → (∀ F ≤ A, ∀ (s : ℝ), Lex.Criminal.Deterred g α F s → g - α * A ≤ s) ∧ 0 < g - α * A ∧ Lex.Criminal.Deterred g α A (g - α * A)

def E06_5_c5 : Prop :=
  ∀ (g α A : ℝ), 0 ≤ α → α * A < g → ∀ (F : ℝ), F ≤ A → ¬Lex.Criminal.Deterred g α F 0

def E06_5_c6 : Prop :=
  ∀ (p F rL rB : ℝ), rL < p * F → rL < F → rB ≤ F → ∀ (k : ℕ), Lex.Antitrust.reportCost rL rB (k + 1) < Lex.Antitrust.silentCost p F k

def E06_5 : Prop :=
  E06_5_c1 ∧ E06_5_c2 ∧ E06_5_c3 ∧ E06_5_c4 ∧ E06_5_c5 ∧ E06_5_c6

theorem E06_5_holds : E06_5 := by
  unfold E06_5
  exact ⟨(by unfold E06_5_c1; exact @Lex.Antitrust.cartel_gain), (by unfold E06_5_c2; exact @Lex.Migrate.AntitrustW.cartel_fine_required_reach), (by unfold E06_5_c3; exact @Lex.Sanctions.money_deters_iff), (by unfold E06_5_c4; exact @Lex.Criminal.individual_needed), (by unfold E06_5_c5; exact @Lex.Criminal.entity_fine_cannot_deter), (by unfold E06_5_c6; exact @Lex.Antitrust.silence_breaks)⟩

def E06_6_c1 : Prop :=
  ∀ (δ πP πD πM q : ℝ), 0 ≤ δ → δ < 1 → q * (πM - πD) ≤ 0 → πP < πD → ¬Lex.Antitrust.stream δ πD < Lex.Antitrust.predValue δ πP πD πM q

def E06_6_c2 : Prop :=
  ∀ (δ πP πD πM q : ℝ), 0 ≤ δ → δ < 1 → 0 ≤ q → πP < 0 → 0 ≤ πD → Lex.Antitrust.stream δ πD < Lex.Antitrust.predValue δ πP πD πM q → 0 < q ∧ πD < πM

def E06_6_c3 : Prop :=
  ∀ (p c y : ℝ), p < c → 0 < y → (p - c) * y < 0

def E06_6_c4 : Prop :=
  ∀ (δ πP πD πM q : ℝ), δ < 1 → (Lex.Antitrust.stream δ πD < Lex.Antitrust.predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD))

def E06_6_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lScoped : C.Law) (x e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lScoped ∈ C.feasible → C.Surplus G k0 lBan (x - e) → C.Surplus G k0 lScoped x → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) → (∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L e → ¬C.Justified lBan

def E06_6_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_6 : Prop :=
  E06_6_c1 ∧ E06_6_c2 ∧ E06_6_c3 ∧ E06_6_c4 ∧ E06_6_c5 ∧ E06_6_c6

theorem E06_6_holds : E06_6 := by
  unfold E06_6
  exact ⟨(by unfold E06_6_c1; exact @Lex.Antitrust.no_recoupment), (by unfold E06_6_c2; exact @Lex.Antitrust.predation_needs_recoupment), (by unfold E06_6_c3; exact @Lex.Antitrust.below_cost_loses), (by unfold E06_6_c4; exact @Lex.Antitrust.predation_pays_iff), (by unfold E06_6_c5; exact @Lex.Migrate.MarketFailuresW.ban_not_justified_of_harmless_W), (by unfold E06_6_c6; exact @Lex.Migrate.MarketFailuresW.rule_required_W)⟩

def E06_7_c1 : Prop :=
  ∀ (uM uE x : ℝ) (N m : ℕ), 2 ≤ m → 1 ≤ N → 0 ≤ x → ¬Lex.Antitrust.Entry N N m ∧ Lex.Antitrust.freePay uM uE N (N - 1) m ≤ uM + x

def E06_7_c2 : Prop :=
  ∀ (N m : ℕ), m ≤ N → ¬Lex.Antitrust.Entry N (N - m + 1) m

def E06_7_c3 : Prop :=
  ∀ (uM uE x : ℝ), uE - uM ≤ x → uM ≤ uE → ∀ (N S m : ℕ), Lex.Antitrust.freePay uM uE N S m ≤ uM + x

def E06_7_c4 : Prop :=
  ∀ (uM uE x : ℝ) (N : ℕ), 1 ≤ N → (Lex.Antitrust.freePay uM uE N (N - 1) 1 ≤ uM + x ↔ uE - uM ≤ x)

def E06_7_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_7_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lScoped : C.Law) (x e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lScoped ∈ C.feasible → C.Surplus G k0 lBan (x - e) → C.Surplus G k0 lScoped x → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) → (∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L e → ¬C.Justified lBan

def E06_7 : Prop :=
  E06_7_c1 ∧ E06_7_c2 ∧ E06_7_c3 ∧ E06_7_c4 ∧ E06_7_c5 ∧ E06_7_c6

theorem E06_7_holds : E06_7 := by
  unfold E06_7
  exact ⟨(by unfold E06_7_c1; exact @Lex.Antitrust.rrw), (by unfold E06_7_c2; exact @Lex.Antitrust.segal_whinston), (by unfold E06_7_c3; exact @Lex.Antitrust.signing_dominant), (by unfold E06_7_c4; exact @Lex.Antitrust.chicago_iff), (by unfold E06_7_c5; exact @Lex.Migrate.MarketFailuresW.rule_required_W), (by unfold E06_7_c6; exact @Lex.Migrate.MarketFailuresW.ban_not_justified_of_harmless_W)⟩

def E06_8_c1 : Prop :=
  ∀ (vA vB pR cA cM P : ℝ), pR ≤ cM → vB - pR ≤ vA + vB - P → P - cA - cM ≤ vA - cA

def E06_8_c2 : Prop :=
  ∀ (n2 cM cR K : ℝ), K ≤ (cM - cR) * n2 → 0 ≤ (cM - cR) * n2 - K

def E06_8_c3 : Prop :=
  ∀ (n1 n2 vA vB cA cM cR K : ℝ), 0 ≤ n2 → 0 < n1 + n2 → cM < vB → K ≤ (n1 + n2) * (cM - cR) → (cM - cR) * n2 < K → (∀ pR ≤ cM, (pR - cR) * n2 - K < 0) ∧ n1 * (vA + vB - cA - cM) + n2 * (vB - cM) - n1 * (vA - cA) = (n1 + n2) * (vB - cM) ∧ 0 < (n1 + n2) * (vB - cM) ∧ n1 * (vA - cA) + (n1 + n2) * (vB - cR) - K - (n1 * (vA - cA) + (n1 + n2) * (vB - cM)) = (n1 + n2) * (cM - cR) - K ∧ 0 ≤ (n1 + n2) * (cM - cR) - K

def E06_8_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lScoped : C.Law) (x e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lScoped ∈ C.feasible → C.Surplus G k0 lBan (x - e) → C.Surplus G k0 lScoped x → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) → (∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L e → ¬C.Justified lBan

def E06_8_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_8 : Prop :=
  E06_8_c1 ∧ E06_8_c2 ∧ E06_8_c3 ∧ E06_8_c4 ∧ E06_8_c5

theorem E06_8_holds : E06_8 := by
  unfold E06_8
  exact ⟨(by unfold E06_8_c1; exact @Lex.Antitrust.single_monopoly_profit), (by unfold E06_8_c2; exact @Lex.Antitrust.rival_stays), (by unfold E06_8_c3; exact @Lex.Antitrust.whinston), (by unfold E06_8_c4; exact @Lex.Migrate.MarketFailuresW.ban_not_justified_of_harmless_W), (by unfold E06_8_c5; exact @Lex.Migrate.MarketFailuresW.rule_required_W)⟩

def E06_9_c1 : Prop :=
  ∀ (SM SC K r : ℝ), (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K)

def E06_9_c2 : Prop :=
  ∀ (πO a c qR I : ℝ), 0 < qR → c + (I - πO) / qR ≤ a → I ≤ πO + (a - c) * qR

def E06_9_c3 : Prop :=
  ∀ (p a d dR y : ℝ), p - a < d → d ≤ dR → 0 < y → (p - a - dR) * y < 0

def E06_9_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_9_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (E : Lex.Concentration.Exposure C) (lM lN : C.Law) (B₁ r Bₘ D₁ Dₘ : ℝ), E.Gives lM (B₁ - r) (B₁ - r - D₁) → E.Gives lN Bₘ (Bₘ - Dₘ) → lM ∈ C.feasible → lN ∈ C.feasible → 0 ≤ Dₘ → Dₘ ≤ D₁ → 0 ≤ B₁ - r - Bₘ → 0 < E.p → (B₁ - r - Bₘ < E.p * (D₁ - Dₘ) → ¬C.Justified lM) ∧ (D₁ - Dₘ < B₁ - r - Bₘ → ¬C.Justified lN) ∧ ((∀ l ∈ C.feasible, l = lM ∨ l = lN) → E.p * (D₁ - Dₘ) < B₁ - r - Bₘ → B₁ - r - Bₘ < D₁ - Dₘ → C.Justified lM ∧ C.Justified lN)

def E06_9 : Prop :=
  E06_9_c1 ∧ E06_9_c2 ∧ E06_9_c3 ∧ E06_9_c4 ∧ E06_9_c5

theorem E06_9_holds : E06_9 := by
  unfold E06_9
  exact ⟨(by unfold E06_9_c1; exact @Lex.Antitrust.access_least_cost), (by unfold E06_9_c2; exact @Lex.Antitrust.access_price_keeps_investment), (by unfold E06_9_c3; exact @Lex.Antitrust.margin_squeeze), (by unfold E06_9_c4; exact @Lex.Migrate.MarketFailuresW.rule_required_W), (by unfold E06_9_c5; exact @Lex.Concentration.Exposure.natural_monopoly)⟩

def E06_10_c1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (u : ι → ℝ → ℝ) (c P : ℝ) (q q0 : ι → ℝ), (∀ i ∈ I, ∀ (y : ℝ), u i y ≤ u i (q0 i) + P * (y - q0 i)) → c ≤ P → LE.le (α := ℝ) (∑ i ∈ I, q i) (∑ i ∈ I, q0 i) → Lex.Antitrust.tsurplus I u c q ≤ Lex.Antitrust.tsurplus I u c q0

def E06_10_c2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (u : ι → ℝ → ℝ) (c P : ℝ) (q q0 : ι → ℝ), (∀ i ∈ I, ∀ (y : ℝ), u i y ≤ u i (q0 i) + P * (y - q0 i)) → c < P → LT.lt (α := ℝ) (∑ i ∈ I, q i) (∑ i ∈ I, q0 i) → Lex.Antitrust.tsurplus I u c q < Lex.Antitrust.tsurplus I u c q0

def E06_10_c3 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q q0 p0 : ι → ℝ), (∀ i ∈ I, ∀ (y : ℝ), u i y ≤ u i (q0 i) + p0 i * (y - q0 i)) → Lex.Antitrust.tsurplus I u c q - Lex.Antitrust.tsurplus I u c q0 ≤ ∑ i ∈ I, (p0 i - c) * (q i - q0 i)

def E06_10_c4 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q q0 p : ι → ℝ),
    (∀ i ∈ I, ∀ (y : ℝ), u i y ≤ u i (q i) + p i * (y - q i)) →
      ∑ i ∈ I, (p i - c) * (q i - q0 i) ≤ Lex.Antitrust.tsurplus I u c q - Lex.Antitrust.tsurplus I u c q0

def E06_10_c5 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q q0 p : ι → ℝ),
    (∀ i ∈ I, ∀ (y : ℝ), u i y ≤ u i (q i) + p i * (y - q i)) →
      (∀ i ∈ I, c ≤ p i) → (∀ i ∈ I, q0 i ≤ q i) → Lex.Antitrust.tsurplus I u c q0 ≤ Lex.Antitrust.tsurplus I u c q

def E06_10_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lScoped : C.Law) (x e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lScoped ∈ C.feasible → C.Surplus G k0 lBan (x - e) → C.Surplus G k0 lScoped x → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) → (∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L e → ¬C.Justified lBan

def E06_10_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_10 : Prop :=
  E06_10_c1 ∧ E06_10_c2 ∧ E06_10_c3 ∧ E06_10_c4 ∧ E06_10_c5 ∧ E06_10_c6 ∧ E06_10_c7

theorem E06_10_holds : E06_10 := by
  unfold E06_10
  exact ⟨(by unfold E06_10_c1; exact @Lex.Antitrust.schmalensee), (by unfold E06_10_c2; exact @Lex.Antitrust.schmalensee_strict), (by unfold E06_10_c3; exact @Lex.Antitrust.varian_upper), (by unfold E06_10_c4; exact @Lex.Antitrust.varian_lower), (by unfold E06_10_c5; exact @Lex.Antitrust.opening_markets), (by unfold E06_10_c6; exact @Lex.Migrate.MarketFailuresW.ban_not_justified_of_harmless_W), (by unfold E06_10_c7; exact @Lex.Migrate.MarketFailuresW.rule_required_W)⟩

def E06_11_c1 : Prop :=
  ∀ (δ π : ℝ) (n k : ℕ), 0 < n → 0 < π → 0 ≤ δ → δ < 1 → 1 ≤ k → 1 < (1 - δ) * ↑n → ¬Lex.Antitrust.Sustains δ (π / ↑n) π k

def E06_11_c2 : Prop :=
  Lex.Antitrust.Sustains (3 / 5) (1 / 2) 1 1 ∧ ¬Lex.Antitrust.Sustains (3 / 5) (1 / 2) 1 3

def E06_11_c3 : Prop :=
  ∀ (δ π : ℝ) (n : ℕ), 0 < n → 0 < π → δ < 1 → (Lex.Antitrust.Sustains δ (π / ↑n) π 1 ↔ 1 - 1 / ↑n ≤ δ)

def E06_11_c4 : Prop :=
  ∀ (δ s d : ℝ) (k k' : ℕ), 0 ≤ δ → δ < 1 → 0 ≤ d → k' ≤ k → Lex.Antitrust.Sustains δ s d k → Lex.Antitrust.Sustains δ s d k'

def E06_11_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lBan lScoped : C.Law) (x e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lScoped ∈ C.feasible → C.Surplus G k0 lBan (x - e) → C.Surplus G k0 lScoped x → (∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) → (∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L e → ¬C.Justified lBan

def E06_11_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lFree lRule : C.Law) (x D e lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lRule ∈ C.feasible → C.Surplus G k0 lFree (x - D) → C.Surplus G k0 lRule (x - e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) → (∀ (s : C.State), C.lossOf G lFree lRule s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (D - e) → ¬C.Justified lFree

def E06_11 : Prop :=
  E06_11_c1 ∧ E06_11_c2 ∧ E06_11_c3 ∧ E06_11_c4 ∧ E06_11_c5 ∧ E06_11_c6

theorem E06_11_holds : E06_11 := by
  unfold E06_11
  exact ⟨(by unfold E06_11_c1; exact @Lex.Antitrust.rpm_harmless_of_many), (by unfold E06_11_c2; exact @Lex.Antitrust.rpm_facilitates_example), (by unfold E06_11_c3; exact @Lex.Antitrust.bertrand_iff), (by unfold E06_11_c4; exact @Lex.Antitrust.sustains_of_faster), (by unfold E06_11_c5; exact @Lex.Migrate.MarketFailuresW.ban_not_justified_of_harmless_W), (by unfold E06_11_c6; exact @Lex.Migrate.MarketFailuresW.rule_required_W)⟩

def E06_12_c1 : Prop :=
  ∀ (B lam σ : ℝ), 0 ≤ lam → (∀ (σ' : ℝ), σ < σ' → B - (1 + lam) * σ' ≤ 0) → 0 ≤ B - (1 + lam) * σ → σ = B / (1 + lam)

def E06_12_c2 : Prop :=
  ∀ (B lam : ℝ), 0 < lam → 0 < B → B - (B / (1 + lam) + (B - (1 + lam) * (B / (1 + lam)))) = lam * B / (1 + lam) ∧ 0 < lam * B / (1 + lam)

def E06_12_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lam : ℝ) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lRace lDisc : C.Law) (x B μ M : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lDisc ∈ C.feasible → C.Surplus G k0 lRace (x + B / (1 + μ)) → C.Surplus G k0 lDisc (x + B) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lRace s b ≤ C.welfare lDisc s b) → (∀ (s : C.State), C.lossOf G lRace lDisc s ≤ M) → (lam - 1) * M < B - B / (1 + μ) → ¬C.Justified lRace

def E06_12_c4 : Prop :=
  ∀ (π E : ℝ → ℝ) (qs : ℝ), ConcaveOn ℝ Set.univ π → DifferentiableAt ℝ π qs → DifferentiableAt ℝ E qs → (∀ (q : ℝ), π q + E q ≤ π qs + E qs) → ∀ (q : ℝ), π q + deriv E qs * q ≤ π qs + deriv E qs * qs

def E06_12_c5 : Prop :=
  ∀ (J : Type) [inst : Fintype J] (W : Lex.World) (C : Lex.Contract W) [Nonempty J] (home : W.Being → J)
    (a κ β ν tC : ℝ) (lrace lco : C.Law),
    (∀ (s : C.State) (b : W.Being),
        C.welfare lrace s b = Lex.Tax.Wj a κ β ν (fun x => Lex.Tax.tNash J κ β ν) (home b)) →
      (∀ (s : C.State) (b : W.Being), C.welfare lco s b = Lex.Tax.Wj a κ β ν (fun x => tC) (home b)) →
        lco ∈ C.feasible →
          0 < κ → 1 < ν → Lex.Tax.tNash J κ β ν < tC → ∀ (s₀ : C.State) (b₀ : W.Being), ¬C.Justified lrace

def E06_12_c6 : Prop :=
  ∀ (J : Type) [inst : Fintype J] [Nonempty J] (a κ β ν tC : ℝ),
    0 < κ →
      1 < ν →
        Lex.Tax.tNash J κ β ν < tC →
          ∀ (i : J), Lex.Tax.Wj a κ β ν (fun x => Lex.Tax.tNash J κ β ν) i < Lex.Tax.Wj a κ β ν (fun x => tC) i

def E06_12 : Prop :=
  E06_12_c1 ∧ E06_12_c2 ∧ E06_12_c3 ∧ E06_12_c4 ∧ E06_12_c5 ∧ E06_12_c6

theorem E06_12_holds : E06_12 := by
  unfold E06_12
  exact ⟨(by unfold E06_12_c1; exact @Lex.Antitrust.race_dissipates), (by unfold E06_12_c2; exact @Lex.Antitrust.race_loss), (by unfold E06_12_c3; exact @Lex.Migrate.AntitrustW.subsidy_race_not_justified_reach), (by unfold E06_12_c4; exact @Lex.Antitrust.aid_pigou), (by unfold E06_12_c5; exact @Lex.Tax.race_not_justified), (by unfold E06_12_c6; exact @Lex.Tax.coordinated_beats_race)⟩

def E06_13_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lD lR : C.Law) (w0 Δ ρ : ℝ) (o : W.Being), (Lex.PublicDebt.Audit C G lD lR w0 Δ ρ fun x => C.bad x o) → C.mass * ρ < Δ * C.pBad o → G.Nonempty → lR ∈ C.feasible → C.Superior lR lD ∧ ¬C.Justified lD

def E06_13_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lD lR : C.Law) (w0 Δ ρ : ℝ) (o : W.Being), (Lex.PublicDebt.Audit C G lD lR w0 Δ ρ fun x => C.bad x o) → C.mass * ρ ≤ Δ * C.pBad o → C.Prefers lR lD

def E06_13_c3 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wPR (1 / 2))) ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wPR (1 / 2))) Bool.true ∧ ¬Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wPR (1 / 2))) Bool.false

def E06_13_c4 : Prop :=
  ∀ (c b m : ℝ), Lex.Administration.vickreyPay c b m ≤ Lex.Administration.vickreyPay c c m

def E06_13_c5 : Prop :=
  ∀ (ι : Type) (inst : DecidableEq ι) (S : Finset ι) (c : ι → ℝ) (i : ι) (hS : (S.erase i).Nonempty), c i < (S.erase i).inf' hS c ↔ ∀ j ∈ S, j ≠ i → c i < c j

def E06_13_c6 : Prop :=
  ∀ (c : ℝ), Lex.Administration.fpBid c * (1 - c) = ∫ (t : ℝ) in c..1, t

def E06_13_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lD lR : C.Law) (w0 Δ ρ : ℝ)
    (o : W.Being),
    (Lex.PublicDebt.Audit C G lD lR w0 Δ ρ fun x => C.bad x o) →
      Δ * C.pBad o < C.mass * ρ → G.Nonempty → ¬C.Superior lR lD

def E06_13 : Prop :=
  E06_13_c1 ∧ E06_13_c2 ∧ E06_13_c3 ∧ E06_13_c4 ∧ E06_13_c5 ∧ E06_13_c6 ∧ E06_13_c7

theorem E06_13_holds : E06_13 := by
  unfold E06_13
  exact ⟨(by unfold E06_13_c1; exact @Lex.Administration.rules_superior), (by unfold E06_13_c2; exact @Lex.Administration.rules_prefers), (by unfold E06_13_c3; exact @Lex.Administration.Models.procurement_model), (by unfold E06_13_c4; exact @Lex.Administration.vickrey_truthful), (by unfold E06_13_c5; exact @Lex.Administration.vickrey_winner), (by unfold E06_13_c6; exact @Lex.Administration.revenue_equivalence), (by unfold E06_13_c7; exact @Lex.Administration.discretion_kept)⟩

def E06_14_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lC : C.Law), Lex.Administration.Informed C lL lC → lC ∈ C.feasible → ¬C.Justified lL

def E06_14_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lC : C.Law), Lex.Administration.Informed C lL lC → C.Superior lC lL

def E06_14_c3 : Prop :=
  ∀ (sH sL : ℝ), Max.max sH 0 ≤ Max.max (Max.max sH sL) 0

def E06_14_c4 : Prop :=
  ∀ (sH sL : ℝ), Max.max sH 0 < Max.max (Max.max sH sL) 0 ↔ Max.max sH 0 < sL

def E06_14_c5 : Prop :=
  ∀ (kd : Fin 3 → Lex.Kind) (hna : ∀ (b : Fin 3), kd b ≠ Lex.Kind.animal), Lex.BadMinority (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wLC 0)) ∧ Lex.Administration.Informed (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wLC 0)) Bool.false Bool.true ∧ Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wLC 0)) Bool.true ∧ ¬Lex.Contract.Justified (W := Lex.Worlds.pers 3 kd hna) (Lex.Worlds.Two3.M (Lex.Administration.Models.wLC 0)) Bool.false

def E06_14_c6 : Prop :=
  ∀ (lam sH sL : ℝ), lam < 1 → (lam * sH + (1 - lam) * sL < sH ↔ sL < sH)

def E06_14_c7 : Prop :=
  ∀ (sH sL h : ℝ), sL - h < Max.max sH 0 ↔ sL - Max.max sH 0 < h

def E06_14 : Prop :=
  E06_14_c1 ∧ E06_14_c2 ∧ E06_14_c3 ∧ E06_14_c4 ∧ E06_14_c5 ∧ E06_14_c6 ∧ E06_14_c7

theorem E06_14_holds : E06_14 := by
  unfold E06_14
  exact ⟨(by unfold E06_14_c1; exact @Lex.Administration.Informed.licensing_not_justified), (by unfold E06_14_c2; exact @Lex.Administration.Informed.superior), (by unfold E06_14_c3; exact @Lex.Administration.certification_ge), (by unfold E06_14_c4; exact @Lex.Administration.certification_gt_iff), (by unfold E06_14_c5; exact @Lex.Administration.Models.licensing_model), (by unfold E06_14_c6; exact @Lex.Administration.uninformed_licensing_iff), (by unfold E06_14_c7; exact @Lex.Administration.licensing_better_iff_harm)⟩

def E06_15_c1 : Prop :=
  ∀ (a b c : ℝ), 0 < b → c < a → (∀ (q : ℝ), (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧ (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b)

def E06_15_c2 : Prop :=
  ∀ (a b c qM qE : ℝ), 0 < b → c < a → 2 * b * qM = a - c → b * qE = a - c → (∀ (q : ℝ), (a - b * q - c) * q ≤ (a - b * qM - c) * qM) ∧ (∀ (q : ℝ), (a - c) * q - b * q ^ 2 / 2 ≤ (a - c) * qE - b * qE ^ 2 / 2) ∧ qM < qE ∧ (a - c) * qE - b * qE ^ 2 / 2 - ((a - c) * qM - b * qM ^ 2 / 2) = b * qM ^ 2 / 2 ∧ b * qM ^ 2 / 2 = (a - c) ^ 2 / (8 * b) ∧ 0 < (a - c) ^ 2 / (8 * b)

def E06_15_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Lex.Checks.Remedy C holder l l'), R.Progressive → R.Worth → C.Superior l' l

def E06_15_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (holder : C.Office → W.Being) (K : Lex.Control C) (l : C.Law), C.Justified l → Lex.MinCascade.CheckedWorth C holder K l

def E06_15_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (Θ : Type) (M : Finset Θ) (p : Θ → C.State → ℝ) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) (holder : C.Office → W.Being) (K : Lex.Control C) (t : ℝ), Lex.MinCascade.undom [C.SufferingTest A (Lex.CoreOD.JBy C (Lex.AdmittedPriors.Beats C M p)), C.FreedomTest compt, Lex.CoreOD.CheckedBy C (Lex.AdmittedPriors.Beats C M p) holder K, Lex.AlikeReading.RightsTestR C A, C.Floor t] (Lex.CoreOD.JBy C (Lex.AdmittedPriors.Beats C M p)) = C.OrderOfDecision A (Lex.CoreOD.JBy C (Lex.AdmittedPriors.Beats C M p)) compt t

def E06_15_c6 : Prop :=
  ∀ (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c), 4 * c < H → 0 < c → (Lex.Checks.TwoOffices.cm H c hH hc Bool.true).Justified (Bool.true, Bool.true) ∧ (Lex.Checks.TwoOffices.cm H c hH hc Bool.true).Justified (Bool.false, Bool.false)

def E06_15 : Prop :=
  E06_15_c1 ∧ E06_15_c2 ∧ E06_15_c3 ∧ E06_15_c4 ∧ E06_15_c5 ∧ E06_15_c6

theorem E06_15_holds : E06_15 := by
  unfold E06_15
  exact ⟨(by unfold E06_15_c1; exact @Lex.Administration.board_restricts), (by unfold E06_15_c2; exact @Lex.MarketFailures.linear_monopoly), (by unfold E06_15_c3; exact @Lex.Checks.Remedy.superior), (by unfold E06_15_c4; exact @Lex.MinCascade.justified_checkedWorth), (by unfold E06_15_c5; exact @Lex.CoreOD.deletionAcross), (by unfold E06_15_c6; exact @Lex.Checks.TwoOffices.regressive_both_justified)⟩

def E06_16_c1 : Prop :=
  ∀ (a t x : ℝ), Lex.CostBenefit.userW a t x ≤ Lex.CostBenefit.userW a t (a - t)

def E06_16_c2 : Prop :=
  ∀ (n : ℕ) (a h t x : ℝ), Lex.CostBenefit.userW a t x - h * ((↑n - 1) * x) + t * x = Lex.CostBenefit.commonsW n a h x

def E06_16_c3 : Prop :=
  ∀ (n : ℕ) (a h t : ℝ), Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h) - Lex.CostBenefit.commonsW n a h (a - t) = (t - (↑n - 1) * h) ^ 2 / 2

def E06_16_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lO lC : C.Law) (n : ℕ) (a h t : ℝ), lC ∈ C.feasible → t ≠ (↑n - 1) * h → ∀ (b₀ : W.Being), b₀ ∈ G → (∀ (s : C.State), ∀ b ∈ G, C.welfare lO s b = Lex.CostBenefit.commonsW n a h (a - t)) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lO s b ≤ C.welfare lC s b) → ¬C.Justified lO

def E06_16_c5 : Prop :=
  ∀ (n : ℕ) (a h : ℝ), (↑n - 1) * h = 0 → Lex.CostBenefit.commonsW n a h (a - 0) = Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h)

def E06_16_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Lex.Property.Commons C G lo lq A c Xs d e κ → lq ∈ C.feasible → ¬C.Justified lo

def E06_16_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ) (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ), Lex.Property.Commons C G lo lq A c Xs d e κ → C.Superior lq lo

def E06_16_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lO lC : C.Law) (n : ℕ) (a h t : ℝ), lC ∈ C.feasible → t ≠ (↑n - 1) * h → ∀ (b₀ : W.Being), b₀ ∈ G → (∀ (s : C.State), ∀ b ∈ G, C.welfare lO s b = Lex.CostBenefit.commonsW n a h (a - t)) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lO s b ≤ C.welfare lC s b) → ¬C.Justified lO

def E06_16 : Prop :=
  E06_16_c1 ∧ E06_16_c2 ∧ E06_16_c3 ∧ E06_16_c4 ∧ E06_16_c5 ∧ E06_16_c6 ∧ E06_16_c7 ∧ E06_16_c8

theorem E06_16_holds : E06_16 := by
  unfold E06_16
  exact ⟨(by unfold E06_16_c1; exact @Lex.CostBenefit.user_best_response), (by unfold E06_16_c2; exact @Lex.CostBenefit.commons_symmetric), (by unfold E06_16_c3; exact @Lex.CostBenefit.commons_gain), (by unfold E06_16_c4; exact @Lex.CostBenefit.charge_not_justified), (by unfold E06_16_c5; exact @Lex.CostBenefit.openAccess_efficient_of_no_harm), (by unfold E06_16_c6; exact @Lex.Property.openAccess_not_justified), (by unfold E06_16_c7; exact @Lex.Property.quotas_superior), (by unfold E06_16_c8; exact @Lex.Resources.pumping_charge_not_justified)⟩

def E06_17_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lO lC : C.Law) (n : ℕ) (a h t : ℝ), lC ∈ C.feasible → t ≠ (↑n - 1) * h → ∀ (b₀ : W.Being), b₀ ∈ G → (∀ (s : C.State), ∀ b ∈ G, C.welfare lO s b = Lex.CostBenefit.commonsW n a h (a - t)) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lO s b ≤ C.welfare lC s b) → ¬C.Justified lO

def E06_17_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lO lC : C.Law) (n : ℕ) (a h t : ℝ), lC ∈ C.feasible → t ≠ (↑n - 1) * h → ∀ (b₀ : W.Being), b₀ ∈ G → (∀ (s : C.State), ∀ b ∈ G, C.welfare lO s b = Lex.CostBenefit.commonsW n a h (a - t)) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = Lex.CostBenefit.commonsW n a h (a - (↑n - 1) * h)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lO s b ≤ C.welfare lC s b) → ¬C.Justified lO

def E06_17_c3 : Prop :=
  ∀ (n : ℕ) (h1 h2 t : ℝ),
    (↑n : ℝ) ≠ (1 : ℝ) →
      h1 ≠ h2 →
        (0 : ℝ) <
          (t - ((↑n : ℝ) - (1 : ℝ)) * h1) ^ (2 : ℕ) / (2 : ℝ) + (t - ((↑n : ℝ) - (1 : ℝ)) * h2) ^ (2 : ℕ) / (2 : ℝ)

def E06_17_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lU lV : C.Law) (n : ℕ)
    (a1 a2 h1 h2 t : ℝ),
    lV ∈ C.feasible →
      (↑n : ℝ) ≠ (1 : ℝ) →
        h1 ≠ h2 →
          ∀ b₀ ∈ G,
            (∀ (s : C.State),
                ∀ b ∈ G,
                  C.welfare lU s b =
                    Lex.CostBenefit.commonsW n a1 h1 (a1 - t) + Lex.CostBenefit.commonsW n a2 h2 (a2 - t)) →
              (∀ (s : C.State),
                  ∀ b ∈ G,
                    C.welfare lV s b =
                      Lex.CostBenefit.commonsW n a1 h1 (a1 - ((↑n : ℝ) - (1 : ℝ)) * h1) +
                        Lex.CostBenefit.commonsW n a2 h2 (a2 - ((↑n : ℝ) - (1 : ℝ)) * h2)) →
                (∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lV s b) → ¬C.Justified lU

def E06_17 : Prop :=
  E06_17_c1 ∧ E06_17_c2 ∧ E06_17_c3 ∧ E06_17_c4

theorem E06_17_holds : E06_17 := by
  unfold E06_17
  exact ⟨(by unfold E06_17_c1; exact @Lex.PropertyII.congestion_charge_not_justified), (by unfold E06_17_c2; exact @Lex.CostBenefit.charge_not_justified), (by unfold E06_17_c3; exact @Lex.PropertyII.peak_loss_pos), (by unfold E06_17_c4; exact @Lex.PropertyII.uniform_charge_not_justified)⟩

def E06_18_c1 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ), (∀ s ∈ S, 0 ≤ π s) → ∑ s ∈ S, π s = 1 → ∀ (X : σ → ℝ) (d : ℝ), Max.max (∑ s ∈ S, π s * X s) d ≤ ∑ s ∈ S, π s * Max.max (X s) d

def E06_18_c2 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ),
    (∀ s ∈ S, 0 < π s) →
      ∑ s ∈ S, π s = 1 →
        ∀ (X : σ → ℝ) (d : ℝ) (s₁ s₂ : σ),
          s₁ ∈ S → s₂ ∈ S → d < X s₁ → X s₂ < d → Max.max (∑ s ∈ S, π s * X s) d < ∑ s ∈ S, π s * Max.max (X s) d

def E06_18_c3 : Prop :=
  ∀ (σ : Type) (S : Finset σ) (π : σ → ℝ),
    ∑ s ∈ S, π s = 1 →
      ∀ (X : σ → ℝ) (d κ : ℝ), d < ∑ s ∈ S, π s * Max.max (X s) d - κ ↔ κ < ∑ s ∈ S, π s * Max.max (X s - d) 0

def E06_18_c4 : Prop :=
  (∑ s : Bool, (1 / 2 : ℝ) * if s = Bool.true then (3 : ℝ) else (0 : ℝ)) < (2 : ℝ) ∧
    (2 : ℝ) < ∑ s : Bool, (1 / 2 : ℝ) * Max.max (if s = Bool.true then (3 : ℝ) else (0 : ℝ)) (2 : ℝ) ∧
      ∑ s : Bool, (1 / 2 : ℝ) * Max.max ((if s = Bool.true then (3 : ℝ) else (0 : ℝ)) - (2 : ℝ)) (0 : ℝ) =
        (1 / 2 : ℝ)

def E06_18_c5 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [DecidableEq ι] (V K : ι → ℝ) (B : ℝ),
    (∀ (i : ι), 0 < K i) →
      ∀ (x : ι → ℝ),
        Lex.Animals.ArkFeasible K B x →
          ∀ (i j : ι),
            V j / K j < V i / K i →
              x i < 1 →
                0 < x j →
                  ∃ x', Lex.Animals.ArkFeasible K B x' ∧ Lex.Animals.arkValue V x < Lex.Animals.arkValue V x'

def E06_18_c6 : Prop :=
  ∀ (ι : Type) [inst : Fintype ι] [DecidableEq ι] (V K : ι → ℝ) (B : ℝ),
    (∀ (i : ι), 0 < K i) →
      ∀ (x : ι → ℝ),
        Lex.Animals.ArkFeasible K B x →
          (∀ (x' : ι → ℝ), Lex.Animals.ArkFeasible K B x' → Lex.Animals.arkValue V x' ≤ Lex.Animals.arkValue V x) →
            ∀ (i j : ι), V j / K j < V i / K i → x i = 1 ∨ x j = 0

def E06_18 : Prop :=
  E06_18_c1 ∧ E06_18_c2 ∧ E06_18_c3 ∧ E06_18_c4 ∧ E06_18_c5 ∧ E06_18_c6

theorem E06_18_holds : E06_18 := by
  unfold E06_18
  exact ⟨(by unfold E06_18_c1; exact @Lex.Animals.option_ge), (by unfold E06_18_c2; exact @Lex.option_gt), (by unfold E06_18_c3; exact @Lex.option_value_iff), (by unfold E06_18_c4; exact @Lex.Animals.option_reverses_naive), (by unfold E06_18_c5; exact @Lex.Animals.weitzman_exchange), (by unfold E06_18_c6; exact @Lex.Animals.weitzman_ranking)⟩

def E06_19_c1 : Prop :=
  ∀ (c t : ℝ), 0 < c → 0 ≤ t → Lex.CostBenefit.choice c t 0 0 = Bool.false

def E06_19_c2 : Prop :=
  ∀ (c t : ℝ) (h : ℝ), 0 < c → 0 ≤ t → Lex.CostBenefit.socialCost c h (Lex.CostBenefit.choice c t 0 0) = h

def E06_19_c3 : Prop :=
  ∀ (c d : ℝ), Lex.CostBenefit.choice c 0 0 d = Lex.CostBenefit.choice c 0 d 0

def E06_19_c4 : Prop :=
  ∀ (c h : ℝ), Lex.CostBenefit.socialCost c h (Lex.CostBenefit.choice c 0 0 h) = Min.min c h

def E06_19_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) (_inst : Nonempty C.State) (κ : C.State → ℝ) (x y : ℝ), C.BoundedTransfers G → l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s = κ s - x) → (∀ (s : C.State), C.total G l' s = κ s - y) → y < x → ¬C.Justified l

def E06_19 : Prop :=
  E06_19_c1 ∧ E06_19_c2 ∧ E06_19_c3 ∧ E06_19_c4 ∧ E06_19_c5

theorem E06_19_holds : E06_19 := by
  unfold E06_19
  exact ⟨(by unfold E06_19_c1; exact @Lex.CostBenefit.charge_invites_dumping), (by unfold E06_19_c2; exact @Lex.CostBenefit.charge_cost), (by unfold E06_19_c3; exact @Lex.CostBenefit.deposit_eq_pigou), (by unfold E06_19_c4; exact @Lex.CostBenefit.deposit_cost), (by unfold E06_19_c5; exact @Lex.Contract.costlier_not_justified_bt)⟩

def E06_20_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), Lex.HumansOnly.AnimalConcern C lP lN cost concern → (∀ (s : C.State) (b : W.Being), cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) → C.Superior lP lN

def E06_20_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), Lex.HumansOnly.AnimalConcern C lP lN cost concern → lP ∈ C.feasible → (∀ (s : C.State) (b : W.Being), cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) → ¬C.Justified lN

def E06_20 : Prop :=
  E06_20_c1 ∧ E06_20_c2

theorem E06_20_holds : E06_20 := by
  unfold E06_20
  exact ⟨(by unfold E06_20_c1; exact @Lex.HumansOnly.AnimalConcern.superior), (by unfold E06_20_c2; exact @Lex.HumansOnly.AnimalConcern.unprotected_rejected)⟩

def E06_21_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lr base V c win t e → ∀ (la : C.Law), la ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E06_21_c2 : Prop :=
  ∀ (V : ℝ) (c : ℝ → ℝ) (t : ℝ), ContinuousWithinAt c (Set.Iio t) t → Lex.Space.NoPreempt V c t → V - c t ≤ 0

def E06_21_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
    (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ),
    Lex.Space.Race C G lr base V c win t e →
      ∀ la ∈ C.feasible,
        (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E06_21 : Prop :=
  E06_21_c1 ∧ E06_21_c2 ∧ E06_21_c3

theorem E06_21_holds : E06_21 := by
  unfold E06_21
  exact ⟨(by unfold E06_21_c1; exact @Lex.Resources.appropriation_race_not_justified), (by unfold E06_21_c2; exact @Lex.Space.race_dissipates), (by unfold E06_21_c3; exact @Lex.Space.Race.not_justified)⟩

def E06_22_c1 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) → Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, xs i) → (∃ i ∈ s, x i ≠ xs i) → LT.lt (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) (∑ i ∈ s, Lex.Resources.wv (a i) (xs i))

def E06_22_c2 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) → Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, xs i) → HSub.hSub (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (xs i)) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) = ∑ i ∈ s, (x i - xs i) ^ 2 / 2

def E06_22_c3 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x : ι → ℝ) (p : ℝ), Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, (a i - p)) → LE.le (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) (∑ i ∈ s, Lex.Resources.wv (a i) (a i - p))

def E06_22_c4 : Prop :=
  ∀ (a p x : ℝ), Lex.CostBenefit.userW a p x ≤ Lex.CostBenefit.userW a p (a - p)

def E06_22_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) [Nonempty C.State] (k0 : C.State → ℝ)
    (x y : ℝ),
    C.BoundedTransfers G →
      l' ∈ C.feasible →
        C.Surplus G k0 l x →
          C.Surplus G k0 l' y →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → x < y → ¬C.Justified l

def E06_22 : Prop :=
  E06_22_c1 ∧ E06_22_c2 ∧ E06_22_c3 ∧ E06_22_c4 ∧ E06_22_c5

theorem E06_22_holds : E06_22 := by
  unfold E06_22
  exact ⟨(by unfold E06_22_c1; exact @Lex.Resources.water_market_strict), (by unfold E06_22_c2; exact @Lex.Resources.water_identity), (by unfold E06_22_c3; exact @Lex.Resources.market_allocation_efficient), (by unfold E06_22_c4; exact @Lex.Resources.price_takes), (by unfold E06_22_c5; exact @Lex.Contract.BoundedTransfers.not_justified_of_surplus)⟩

def E06_23_c1 : Prop :=
  ∀ (vb vs h : ℝ), 0 < h → h < vb - vs → Lex.Resources.noInjuryOutcome vb vs h < Lex.Resources.transferOutcome vb vs h h

def E06_23_c2 : Prop :=
  ∀ (vb vs h : ℝ), Lex.Resources.noInjuryOutcome vb vs h ≤ Lex.Resources.transferOutcome vb vs h h

def E06_23_c3 : Prop :=
  ∀ (vb vs h t : ℝ), Lex.Resources.transferOutcome vb vs h t ≤ Lex.Resources.transferOutcome vb vs h h

def E06_23_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (κ : C.State → ℝ) (lX lH : C.Law) (gX gH lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lH ∈ C.feasible → (∀ (s : C.State), C.total G lX s = κ s + gX) → (∀ (s : C.State), C.total G lH s = κ s + gH) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b) → (∀ (s : C.State), C.lossOf G lX lH s ≤ M) → Max.max (lam - 1) 0 * M < gH - gX → ¬C.Justified lX

def E06_23 : Prop :=
  E06_23_c1 ∧ E06_23_c2 ∧ E06_23_c3 ∧ E06_23_c4

theorem E06_23_holds : E06_23 := by
  unfold E06_23
  exact ⟨(by unfold E06_23_c1; exact @Lex.Resources.noInjury_strict), (by unfold E06_23_c2; exact @Lex.Resources.noInjury_le), (by unfold E06_23_c3; exact @Lex.Resources.harm_charge_best), (by unfold E06_23_c4; exact @Lex.Migrate.ResourcesW.transferRule_not_justified_W)⟩

def E06_24_c1 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) → Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, xs i) → (∃ i ∈ s, x i ≠ xs i) → LT.lt (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) (∑ i ∈ s, Lex.Resources.wv (a i) (xs i))

def E06_24_c2 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) → Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, xs i) → LE.le (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) (∑ i ∈ s, Lex.Resources.wv (a i) (xs i))

def E06_24_c3 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x xs : ι → ℝ) (μ : ℝ), (∀ i ∈ s, a i - xs i = μ) → Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, xs i) → HSub.hSub (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (xs i)) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) = ∑ i ∈ s, (x i - xs i) ^ 2 / 2

def E06_24_c4 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (a x : ι → ℝ) (p : ℝ), Eq (α := ℝ) (∑ i ∈ s, x i) (∑ i ∈ s, (a i - p)) → LE.le (α := ℝ) (∑ i ∈ s, Lex.Resources.wv (a i) (x i)) (∑ i ∈ s, Lex.Resources.wv (a i) (a i - p))

def E06_24_c5 : Prop :=
  ∀ (vb vs h t : ℝ), Lex.Resources.transferOutcome vb vs h t ≤ Lex.Resources.transferOutcome vb vs h h

def E06_24_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) [Nonempty C.State] (k0 : C.State → ℝ)
    (x y : ℝ),
    C.BoundedTransfers G →
      l' ∈ C.feasible →
        C.Surplus G k0 l x →
          C.Surplus G k0 l' y →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → x < y → ¬C.Justified l

def E06_24 : Prop :=
  E06_24_c1 ∧ E06_24_c2 ∧ E06_24_c3 ∧ E06_24_c4 ∧ E06_24_c5 ∧ E06_24_c6

theorem E06_24_holds : E06_24 := by
  unfold E06_24
  exact ⟨(by unfold E06_24_c1; exact @Lex.Resources.water_market_strict), (by unfold E06_24_c2; exact @Lex.Resources.water_market_ge), (by unfold E06_24_c3; exact @Lex.Resources.water_identity), (by unfold E06_24_c4; exact @Lex.Resources.market_allocation_efficient), (by unfold E06_24_c5; exact @Lex.Resources.harm_charge_best), (by unfold E06_24_c6; exact @Lex.Contract.BoundedTransfers.not_justified_of_surplus)⟩

def E06_25_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (κ : C.State → ℝ) (lF lC : C.Law) (N p lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lC ∈ C.feasible → (∀ (s : C.State), C.total G lF s = κ s + -(N * (p ^ 2 / 2))) → (∀ (s : C.State), C.total G lC s = κ s + 0) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lC s b) → (∀ (s : C.State), C.lossOf G lF lC s ≤ M) → Max.max (lam - 1) 0 * M < N * (p ^ 2 / 2) → ¬C.Justified lF

def E06_25_c2 : Prop :=
  ∀ (a p : ℝ), Lex.CostBenefit.userW a p (a - p) + p * a = Lex.CostBenefit.userW a 0 a + p ^ 2 / 2

def E06_25_c3 : Prop :=
  ∀ (a m p : ℝ), Lex.CostBenefit.userW a m (a - m) - Lex.CostBenefit.userW a m (a - p) = (p - m) ^ 2 / 2

def E06_25_c4 : Prop :=
  ∀ (a p q0 : ℝ), 0 ≤ p → q0 ≤ a - p → ∀ (x : ℝ), Lex.Resources.blockW a p q0 x ≤ Lex.Resources.blockW a p q0 (a - p)

def E06_25 : Prop :=
  E06_25_c1 ∧ E06_25_c2 ∧ E06_25_c3 ∧ E06_25_c4

theorem E06_25_holds : E06_25 := by
  unfold E06_25
  exact ⟨(by unfold E06_25_c1; exact @Lex.Migrate.ResourcesW.freeWater_not_justified_W), (by unfold E06_25_c2; exact @Lex.Resources.cash_beats_free), (by unfold E06_25_c3; exact @Lex.CostBenefit.misprice_loss), (by unfold E06_25_c4; exact @Lex.Resources.freeBlock_best)⟩

def E06_26_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (κ : C.State → ℝ) (lZ lN : C.Law) (Lz e lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lN ∈ C.feasible → (∀ (s : C.State), C.total G lZ s = κ s + -Lz) → (∀ (s : C.State), C.total G lN s = κ s + -e) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lN s b) → (∀ (s : C.State), C.lossOf G lZ lN s ≤ M) → Max.max (lam - 1) 0 * M < Lz - e → ¬C.Justified lZ

def E06_26_c2 : Prop :=
  ∀ (p lmp₁ lmp₂ e₁ e₂ : ℝ), e₁ < e₂ → lmp₁ - e₁ < lmp₂ - e₂ → p - e₂ < p - e₁ ∧ 0 < lmp₂ - e₂ - (lmp₁ - e₁)

def E06_26_c3 : Prop :=
  ∀ (c₁ c₂ Q K : ℝ), c₁ * K + c₂ * (Q - K) - c₁ * Q = (c₂ - c₁) * (Q - K)

def E06_26_c4 : Prop :=
  ∀ (lmp₁ lmp₂ K : ℝ), lmp₂ * K - lmp₁ * K = (lmp₂ - lmp₁) * K

def E06_26 : Prop :=
  E06_26_c1 ∧ E06_26_c2 ∧ E06_26_c3 ∧ E06_26_c4

theorem E06_26_holds : E06_26 := by
  unfold E06_26
  exact ⟨(by unfold E06_26_c1; exact @Lex.Migrate.ResourcesW.zonal_not_justified_W), (by unfold E06_26_c2; exact @Lex.Resources.zonal_misplaces), (by unfold E06_26_c3; exact @Lex.Resources.redispatch_cost), (by unfold E06_26_c4; exact @Lex.Resources.congestion_rent)⟩

def E06_27_c1 : Prop :=
  ∀ (J : Type) (s : Finset J) (b : J → ℝ) (F : ℝ), (∀ j ∈ s, 0 ≤ b j) → 0 < ∑ j ∈ s, b j → ((∀ j ∈ s, 0 ≤ b j - (b j / ∑ k ∈ s, b k) * F) ↔ F ≤ ∑ j ∈ s, b j)

def E06_27_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (J : Type) (inst : Fintype J) (_inst : Nonempty C.State) (home : W.Being → J) (lN lL : C.Law), lL ∈ C.feasible → ∀ (b : J → ℝ) (F : ℝ), (∀ (j : J), 0 ≤ b j) → F < ∑ j : J, b j → (∀ (s : C.State) (x : W.Being), C.welfare lL s x = C.welfare lN s x + (b (home x) - (b (home x) / ∑ j : J, b j) * F)) → ∀ (x₀ : W.Being), 0 < b (home x₀) → ¬C.Justified lN

def E06_27_c3 : Prop :=
  (3 : ℝ) + (1 : ℝ) ≥ (3 : ℝ) ∧
    (1 : ℝ) < (3 : ℝ) ∧
      (1 : ℝ) - (3 / 2 : ℝ) < (0 : ℝ) ∧
        (0 : ℝ) < (3 : ℝ) - (3 / 4 : ℝ) * (3 : ℝ) ∧ (0 : ℝ) < (1 : ℝ) - (1 / 4 : ℝ) * (3 : ℝ)

def E06_27 : Prop :=
  E06_27_c1 ∧ E06_27_c2 ∧ E06_27_c3

theorem E06_27_holds : E06_27 := by
  unfold E06_27
  exact ⟨(by unfold E06_27_c1; exact @Lex.Resources.beneficiary_pays), (by unfold E06_27_c2; exact @Lex.Resources.noLine_not_justified), (by unfold E06_27_c3; exact @Lex.Resources.postage_example)⟩

def E06_28_c1 : Prop :=
  ∀ (Δ A h : ℝ), 0 < Δ → A < h → ∃ c ≤ Δ * h, ¬Lex.CostBenefit.Deters c Δ 1 A h

def E06_28_c2 : Prop :=
  ∀ (c Δ A h : ℝ), h ≤ A → (Lex.CostBenefit.Deters c Δ 1 A h ↔ c ≤ Δ * h)

def E06_28_c3 : Prop :=
  ∀ (c Δ A h : ℝ), h ≤ A → (Lex.CostBenefit.Deters c Δ 1 A h ↔ c ≤ Δ * h)

def E06_28_c4 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h : ℝ) (x : X), Lex.Minimizes (fun y => c y + π y * h) x ↔ Lex.Torts.EfficientCare c π h x

def E06_28_c5 : Prop :=
  ∀ (c Δb q A h p₀ p₁ k r : ℝ),
    Lex.CostBenefit.costReg c p₁ h r < Lex.CostBenefit.costLiab c p₀ p₁ h k (Lex.CostBenefit.liabCare c Δb q A h) ↔
      ¬Lex.CostBenefit.Deters c Δb q A h ∧ c + r < (p₀ - p₁) * h + p₀ * k ∨
        Lex.CostBenefit.Deters c Δb q A h ∧ r < p₁ * k

def E06_28 : Prop :=
  E06_28_c1 ∧ E06_28_c2 ∧ E06_28_c3 ∧ E06_28_c4 ∧ E06_28_c5

theorem E06_28_holds : E06_28 := by
  unfold E06_28
  exact ⟨(by unfold E06_28_c1; exact @Lex.Resources.liabilityCap_underdeters), (by unfold E06_28_c2; exact @Lex.Resources.fullLiability_deters_iff), (by unfold E06_28_c3; exact @Lex.CostBenefit.deters_iff_of_full), (by unfold E06_28_c4; exact @Lex.Torts.mandatoryInsurance_iff), (by unfold E06_28_c5; exact @Lex.CostBenefit.shavell)⟩

def E06_29_c1 : Prop :=
  ∀ (a m p : ℝ), Lex.CostBenefit.userW a m (a - m) - Lex.CostBenefit.userW a m (a - p) = (p - m) ^ 2 / 2

def E06_29_c2 : Prop :=
  ∀ (a p p1 q0 x : ℝ), q0 ≤ x → Lex.Resources.brakeW a p p1 q0 x = Lex.CostBenefit.userW a p x + (p - p1) * q0

def E06_29_c3 : Prop :=
  ∀ (a p p1 q0 : ℝ), p1 ≤ p → q0 ≤ a - p → ∀ (x : ℝ), Lex.Resources.brakeW a p p1 q0 x ≤ Lex.Resources.brakeW a p p1 q0 (a - p)

def E06_29_c4 : Prop :=
  ∀ (a p q0 : ℝ), 0 ≤ p → q0 ≤ a - p → ∀ (x : ℝ), Lex.Resources.blockW a p q0 x ≤ Lex.Resources.blockW a p q0 (a - p)

def E06_29_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (l l' : C.Law) [Nonempty C.State] (k0 : C.State → ℝ)
    (x y : ℝ),
    C.BoundedTransfers G →
      l' ∈ C.feasible →
        C.Surplus G k0 l x →
          C.Surplus G k0 l' y →
            (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → x < y → ¬C.Justified l

def E06_29 : Prop :=
  E06_29_c1 ∧ E06_29_c2 ∧ E06_29_c3 ∧ E06_29_c4 ∧ E06_29_c5

theorem E06_29_holds : E06_29 := by
  unfold E06_29
  exact ⟨(by unfold E06_29_c1; exact @Lex.CostBenefit.misprice_loss), (by unfold E06_29_c2; exact @Lex.Resources.priceBrake_payoff), (by unfold E06_29_c3; exact @Lex.Resources.priceBrake_best), (by unfold E06_29_c4; exact @Lex.Resources.freeBlock_best), (by unfold E06_29_c5; exact @Lex.Contract.BoundedTransfers.not_justified_of_surplus)⟩

def E06_30_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (κ : C.State → ℝ) (lS lD : C.Law) (N P p₀ lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lD ∈ C.feasible → (∀ (s : C.State), C.total G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) → (∀ (s : C.State), C.total G lD s = κ s + 0) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf G lS lD s ≤ M) → Max.max (lam - 1) 0 * M < N * ((P - p₀) ^ 2 / 2) → ¬C.Justified lS

def E06_30_c2 : Prop :=
  ∀ (P p₀ : ℝ), (P - p₀) * P - (P ^ 2 / 2 - p₀ ^ 2 / 2) = (P - p₀) ^ 2 / 2

def E06_30_c3 : Prop :=
  ∀ (P x : ℝ), P * x - x ^ 2 / 2 ≤ P * P - P ^ 2 / 2

def E06_30_c4 : Prop :=
  ∀ (a m p : ℝ), Lex.CostBenefit.userW a m (a - m) - Lex.CostBenefit.userW a m (a - p) = (p - m) ^ 2 / 2

def E06_30_c5 : Prop :=
  LT.lt (α := ℝ) (∑ b : Lex.Worlds.Gen3.B3, Lex.Resources.Models.wSup Bool.false 0 b) (∑ b : Lex.Worlds.Gen3.B3, Lex.Resources.Models.wSup Bool.true 0 b) ∧ Lex.Resources.Models.supC.Justified Bool.false ∧ Lex.Resources.Models.supC.Justified Bool.true ∧ Lex.BadMinority Lex.Resources.Models.supC

def E06_30 : Prop :=
  E06_30_c1 ∧ E06_30_c2 ∧ E06_30_c3 ∧ E06_30_c4 ∧ E06_30_c5

theorem E06_30_holds : E06_30 := by
  unfold E06_30
  exact ⟨(by unfold E06_30_c1; exact @Lex.Migrate.ResourcesW.priceSupport_not_justified_W), (by unfold E06_30_c2; exact @Lex.Resources.support_net_loss), (by unfold E06_30_c3; exact @Lex.Resources.farmer_supply), (by unfold E06_30_c4; exact @Lex.CostBenefit.misprice_loss), (by unfold E06_30_c5; exact @Lex.Resources.Models.support_needs_transfers)⟩

def E06_31_c1 : Prop :=
  ∀ (a c Q : ℝ), Lex.CostBenefit.userW a c (a - c) - Lex.CostBenefit.userW a c Q = (a - c - Q) ^ 2 / 2

def E06_31_c2 : Prop :=
  ∀ (r i : ℝ), 0 < r → 0 < i → r / i - r / i = 0 ∧ 0 < r / i

def E06_31_c3 : Prop :=
  ∀ (a P p₀ : ℝ), p₀ * p₀ - p₀ ^ 2 / 2 - (p₀ * P - P ^ 2 / 2) + (Lex.CostBenefit.userW a p₀ (a - p₀) - Lex.CostBenefit.userW a p₀ (a - P)) = (P - p₀) ^ 2

def E06_31_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (κ : C.State → ℝ) (lS lD : C.Law) (N P p₀ lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lD ∈ C.feasible → (∀ (s : C.State), C.total G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2))) → (∀ (s : C.State), C.total G lD s = κ s + 0) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b) → (∀ (s : C.State), C.lossOf G lS lD s ≤ M) → Max.max (lam - 1) 0 * M < N * ((P - p₀) ^ 2 / 2) → ¬C.Justified lS

def E06_31 : Prop :=
  E06_31_c1 ∧ E06_31_c2 ∧ E06_31_c3 ∧ E06_31_c4

theorem E06_31_holds : E06_31 := by
  unfold E06_31
  exact ⟨(by unfold E06_31_c1; exact @Lex.Resources.quota_loss), (by unfold E06_31_c2; exact @Lex.Resources.quota_capitalized), (by unfold E06_31_c3; exact @Lex.Resources.selfSufficiency_loss), (by unfold E06_31_c4; exact @Lex.Migrate.ResourcesW.priceSupport_not_justified_W)⟩

def E06_32_c1 : Prop :=
  ∀ (ret r σ : ℝ), ret + σ - (r + σ) = ret - r

def E06_32_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lF lN : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lF s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lF s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lN s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lF s b = C.welfare lN s b) → C.Superior lN lF

def E06_32_c3 : Prop :=
  ∀ (P p₀ : ℝ), (P - p₀) * P - (P ^ 2 / 2 - p₀ ^ 2 / 2) = (P - p₀) ^ 2 / 2

def E06_32 : Prop :=
  E06_32_c1 ∧ E06_32_c2 ∧ E06_32_c3

theorem E06_32_holds : E06_32 := by
  unfold E06_32
  exact ⟨(by unfold E06_32_c1; exact @Lex.Resources.areaPayment_to_landowner), (by unfold E06_32_c2; exact @Lex.Resources.needBased_superior), (by unfold E06_32_c3; exact @Lex.Resources.support_net_loss)⟩

def E06_33_c1 : Prop :=
  ∀ (σ : ℝ), 0 < σ → ∃ E k, E - k < 0 ∧ 0 ≤ E - k + σ

def E06_33_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lF lN : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lF s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lF s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lN s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lF s b = C.welfare lN s b) → C.Superior lN lF

def E06_33_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lN lM : C.Law) (τ lam : ℝ) (c : W.Being → ℝ), C.WastefulTransfers G lam → lM ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lM s b) → (∀ (s : C.State), C.total G lM s = τ) → (∀ (s : C.State), ∀ b ∈ G, C.WithinReach s b (c b)) → (∀ (s : C.State), (lam - 1) * ∑ b ∈ G, Max.max (c b - C.welfare lM s b) 0 ≤ τ - ∑ b ∈ G, c b) → (∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ C.mass * c b) → (∃ b0 ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lN s b0 < C.mass * c b0) → ¬C.Justified lN

def E06_33_c4 : Prop :=
  ∀ (n b p K : ℝ), n * b ≤ n * (p * b) + K ↔ n * ((1 - p) * b) ≤ K

def E06_33 : Prop :=
  E06_33_c1 ∧ E06_33_c2 ∧ E06_33_c3 ∧ E06_33_c4

theorem E06_33_holds : E06_33 := by
  unfold E06_33
  exact ⟨(by unfold E06_33_c1; exact @Lex.Resources.premiumSubsidy_margin), (by unfold E06_33_c2; exact @Lex.Resources.needBased_superior), (by unfold E06_33_c3; exact @Lex.Migrate.SocialInsuranceW.samaritan_mandate_W), (by unfold E06_33_c4; exact @Lex.SocialInsurance.correlated_capital_iff)⟩

def E06_34_c1 : Prop :=
  ∀ (a P p₀ : ℝ), p₀ * p₀ - p₀ ^ 2 / 2 - (p₀ * P - P ^ 2 / 2) + (Lex.CostBenefit.userW a p₀ (a - p₀) - Lex.CostBenefit.userW a p₀ (a - P)) = (P - p₀) ^ 2

def E06_34_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lF lN : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lF s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lF s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lN s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lF s b = C.welfare lN s b) → C.Superior lN lF

def E06_34 : Prop :=
  E06_34_c1 ∧ E06_34_c2

theorem E06_34_holds : E06_34 := by
  unfold E06_34
  exact ⟨(by unfold E06_34_c1; exact @Lex.Resources.selfSufficiency_loss), (by unfold E06_34_c2; exact @Lex.Resources.needBased_superior)⟩

def E06_35_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Lex.Space.Race C G lr base V c win t e → ∀ (la : C.Law), la ∈ C.feasible → (∀ (s : C.State), ∀ b ∈ G, base b < C.welfare la s b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) → ¬C.Justified lr

def E06_35_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (inst : DecidableEq W.Being) (P L : Finset W.Being), Disjoint P L → P.Nonempty → L.Nonempty → ∀ (lp lt : C.Law) (w0 x R : ℝ), 0 < R → (∀ b ∈ P ∪ L, C.chance b = w0) → (∀ (s : C.State), ∀ b ∈ P, C.welfare lp s b = x + R / ↑P.card) → (∀ (s : C.State), ∀ b ∈ L, C.welfare lp s b = x) → (∀ (s : C.State), ∀ b ∈ P ∪ L, C.welfare lt s b = x + R / ↑(P ∪ L).card) → (∀ (s : C.State), ∀ b ∉ P ∪ L, C.welfare lp s b = C.welfare lt s b) → C.Superior lt lp

def E06_35_c3 : Prop :=
  ∀ (v₁ v₂ : ℝ), v₁ < v₂ → Lex.Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Lex.Space.vickrey v₁ v₁ v₂ = 0

def E06_35_c4 : Prop :=
  ∀ (p R k : ℝ), 0 < p → (0 ≤ Lex.PropertyII.searchPay p R k ↔ k / p ≤ R)

def E06_35_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (_inst : DecidableEq W.Being) (G : Finset W.Being) (f : W.Being), f ∈ G → 2 ≤ G.card → ∀ (lR lT : C.Law) (w0 x g : ℝ), 0 < g → (∀ b ∈ G, C.chance b = w0) → (∀ (s : C.State), C.welfare lR s f = x + g) → (∀ (s : C.State), ∀ b ∈ G, b ≠ f → C.welfare lR s b = x) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = x + g / ↑G.card) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b = C.welfare lT s b) → C.Superior lT lR

def E06_35 : Prop :=
  E06_35_c1 ∧ E06_35_c2 ∧ E06_35_c3 ∧ E06_35_c4 ∧ E06_35_c5

theorem E06_35_holds : E06_35 := by
  unfold E06_35
  exact ⟨(by unfold E06_35_c1; exact @Lex.Resources.appropriation_race_not_justified), (by unfold E06_35_c2; exact @Lex.Resources.publicLandRent_in_trust), (by unfold E06_35_c3; exact @Lex.Resources.openAuction_nonuse), (by unfold E06_35_c4; exact @Lex.PropertyII.searches_iff), (by unfold E06_35_c5; exact @Lex.PropertyII.leastReward_superior)⟩

def E06_36_c1 : Prop :=
  ∀ (v c ρ : ℝ), c < v → v < c + ρ → v - c - ρ < 0 ∧ 0 < v - c

def E06_36_c2 : Prop :=
  ∀ (X : Type) (f : X → ℝ) (R : ℝ) (x : X), (∀ (y : X), f y - R ≤ f x - R) ↔ ∀ (y : X), f y ≤ f x

def E06_36_c3 : Prop :=
  ∀ (v₁ v₂ : ℝ), v₁ < v₂ → Lex.Space.vickrey v₂ v₂ v₁ = v₂ - v₁ ∧ Lex.Space.vickrey v₁ v₁ v₂ = 0

def E06_36_c4 : Prop :=
  ∀ (r τ : ℝ),
    τ < 1 →
      ∀ (I R I' R' : ℝ),
        -(1 - τ) * I + (1 - τ) * R / (1 + r) = (1 - τ) * Lex.TaxBases.npv r I R ∧
          ((1 - τ) * Lex.TaxBases.npv r I R ≤ (1 - τ) * Lex.TaxBases.npv r I' R' ↔
            Lex.TaxBases.npv r I R ≤ Lex.TaxBases.npv r I' R')

def E06_36 : Prop :=
  E06_36_c1 ∧ E06_36_c2 ∧ E06_36_c3 ∧ E06_36_c4

theorem E06_36_holds : E06_36 := by
  unfold E06_36
  exact ⟨(by unfold E06_36_c1; exact @Lex.Resources.royalty_strands), (by unfold E06_36_c2; exact @Lex.Space.charge_neutral), (by unfold E06_36_c3; exact @Lex.Resources.openAuction_nonuse), (by unfold E06_36_c4; exact @Lex.TaxBases.cashflow_neutral)⟩

def E06_37_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty), (∀ (s : C.State), compt s b) → ¬C.free l b x → lift l b x ∈ C.feasible → (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) → (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬C.ExAnteFreedom compt lift l

def E06_37_c2 : Prop :=
  ∀ (g k h : ℝ), (Lex.Freedom.Small.softM g k h).Superior Lex.Freedom.Small.Policy.soft Lex.Freedom.Small.Policy.ban ↔ k < g

def E06_37_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law), (∀ (b : W.Being) (x : W.Liberty), C.free l b x) → C.ExAnteFreedomStrict compt lift l ∧ C.ExAnteFreedom compt lift l ∧ C.MaxFreedom l

def E06_37_c4 : Prop :=
  ∀ (g k h : ℝ), 0 < g → g < h → (Lex.Freedom.Small.softM g k h).ExAnteFreedom Lex.Freedom.Small.capG Lex.Freedom.Small.softLift Lex.Freedom.Small.Policy.ban ∧ ¬(Lex.Freedom.Small.softM g k h).ExAnteFreedom Lex.Freedom.Small.capAll Lex.Freedom.Small.softLift Lex.Freedom.Small.Policy.ban

def E06_37_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law), C.Justified l → ∀ (b : W.Being) (x : W.Liberty), (∀ (s : C.State), ¬compt s b) → lift l b x ∈ C.feasible → ¬C.SuperiorP (C.judged compt l (lift l b x) b) (C.welfare l)

def E06_37 : Prop :=
  E06_37_c1 ∧ E06_37_c2 ∧ E06_37_c3 ∧ E06_37_c4 ∧ E06_37_c5

theorem E06_37_holds : E06_37 := by
  unfold E06_37
  exact ⟨(by unfold E06_37_c1; exact @Lex.Freedom.not_exAnteFreedom_of_selfRegarding), (by unfold E06_37_c2; exact @Lex.Freedom.Small.soft_superior_ban_iff), (by unfold E06_37_c3; exact @Lex.Freedom.freedom_of_free), (by unfold E06_37_c4; exact @Lex.Freedom.Small.passing_incapacity), (by unfold E06_37_c5; exact @Lex.Freedom.guardianship)⟩

def E06_38_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lL lA : C.Law) (κ : C.State → ℝ) (c p₁ h k r e lag lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lL ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lL s b) → (∀ (s : C.State), C.total G lL s = κ s - (c + p₁ * (h + k))) → (∀ (s : C.State), C.total G lA s = κ s - Lex.Health.costApprove c p₁ h r e lag) → (∀ (s : C.State), C.lossOf G lA lL s ≤ M) → Max.max (lam - 1) 0 * M < Lex.Health.costApprove c p₁ h r e lag - (c + p₁ * (h + k)) → ¬C.Justified lA

def E06_38_c2 : Prop :=
  ∀ (c Δb q A h p₀ p₁ k r e lag : ℝ), Lex.Health.costApprove c p₁ h r e lag < Lex.CostBenefit.costLiab c p₀ p₁ h k (Lex.CostBenefit.liabCare c Δb q A h) ↔ ¬Lex.CostBenefit.Deters c Δb q A h ∧ c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k ∨ Lex.CostBenefit.Deters c Δb q A h ∧ r + e + lag < p₁ * k

def E06_38_c3 : Prop :=
  ∀ (c Δb q A h p₀ p₁ k r e lag : ℝ), Lex.CostBenefit.Deters c Δb q A h → p₁ * k ≤ r + e + lag → ¬Lex.Health.costApprove c p₁ h r e lag < Lex.CostBenefit.costLiab c p₀ p₁ h k (Lex.CostBenefit.liabCare c Δb q A h)

def E06_38_c4 : Prop :=
  ∀ (Z : Type) (f g : Z → ℝ) (zo zs : Z), (∀ (z : Z), f zo ≤ f z) → (∀ (z : Z), f zs + g zs ≤ f z + g z) → g zs ≤ g zo

def E06_38_c5 : Prop :=
  ∀ (c Δb q A h p₀ p₁ k r e lag : ℝ), ¬Lex.CostBenefit.Deters c Δb q A h → (Lex.Health.costApprove c p₁ h r e lag < Lex.CostBenefit.costLiab c p₀ p₁ h k (Lex.CostBenefit.liabCare c Δb q A h) ↔ lag < (p₀ - p₁) * h + p₀ * k - c - r - e)

def E06_38_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lX : C.Law) (v : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lL s b = v) → (∀ (s : C.State) (b : W.Being), C.welfare lX s b ≤ v) → (∃ s b, C.welfare lX s b < v) → lL ∈ C.feasible → ¬C.Justified lX

def E06_38_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lL lX : C.Law) (v : ℝ), (∀ (s : C.State) (b : W.Being), C.welfare lL s b = v) → (∀ (s : C.State) (b : W.Being), C.welfare lX s b ≤ v) → (∃ s b, C.welfare lX s b < v) → C.Superior lL lX

def E06_38_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (m : C.Measure),
    C.Superior (C.without l m) l → ¬C.NotRejected l m

def E06_38 : Prop :=
  E06_38_c1 ∧ E06_38_c2 ∧ E06_38_c3 ∧ E06_38_c4 ∧ E06_38_c5 ∧ E06_38_c6 ∧ E06_38_c7 ∧ E06_38_c8

theorem E06_38_holds : E06_38 := by
  unfold E06_38
  exact ⟨(by unfold E06_38_c1; exact @Lex.Migrate.HealthW.approval_rejected_of_deters_W), (by unfold E06_38_c2; exact @Lex.Health.approval_iff), (by unfold E06_38_c3; exact @Lex.Health.approval_not_better_of_deters), (by unfold E06_38_c4; exact @Lex.Health.office_overstrict), (by unfold E06_38_c5; exact @Lex.Health.drug_lag_bound), (by unfold E06_38_c6; exact @Lex.Bottlenecks.ordinary_control_rejected), (by unfold E06_38_c7; exact @Lex.Bottlenecks.ordinary_liability_superior), (by unfold E06_38_c8; exact @Lex.Bottlenecks.measure_rejected)⟩

def E06_39_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (z : W.Liberty), ¬C.free l b z → lift l b z ∈ C.feasible → Lex.Lineages.ProtectsNoOne C compt l (lift l b z) b → ¬C.WeighedFreedomStrict compt lift l ∧ ¬C.ExAnteFreedomStrict compt lift l

def E06_39_c2 : Prop :=
  ∀ (lam sG bG bB sB : ℝ), 0 < lam → sG < bG → (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB)

def E06_39_c3 : Prop :=
  (¬Lex.ContractsII.LossyTransfer Lex.ContractsII.Models.cM2 0 1 Bool.true Bool.false fun s => s = 1) ∧ ¬Lex.ContractsII.Models.cM2.Justified Bool.false ∧ Lex.BadMinority Lex.ContractsII.Models.cM2

def E06_39_c4 : Prop :=
  ∀ (g k h : ℝ), (Lex.Freedom.Small.softM g k h).Superior Lex.Freedom.Small.Policy.soft Lex.Freedom.Small.Policy.ban ↔ k < g

def E06_39 : Prop :=
  E06_39_c1 ∧ E06_39_c2 ∧ E06_39_c3 ∧ E06_39_c4

theorem E06_39_holds : E06_39 := by
  unfold E06_39
  exact ⟨(by unfold E06_39_c1; exact @Lex.Lineages.ban_fails), (by unfold E06_39_c2; exact @Lex.MarketFailures.disclosure_gain), (by unfold E06_39_c3; exact @Lex.ContractsII.Models.manipulation_informs), (by unfold E06_39_c4; exact @Lex.Freedom.Small.soft_superior_ban_iff)⟩

def E06_40_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lA lM : C.Law) (v : ℝ), C.Pool G lA lM v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lA s₀ b₀ < v → lM ∈ C.feasible → C.Superior lM lA ∧ ¬C.Justified lA

def E06_40_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lP : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lR s b = a - π b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * π b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b = C.welfare lP s b) → C.Pool G lR lP (a - q)

def E06_40_c3 : Prop :=
  ∀ (lam pL pH d rL : ℝ), rL < lam * (pL * d) + (1 - lam) * (pH * d) → ∀ (P : ℝ), -P = Lex.MarketFailures.lemonValue lam (-rL) (-(pL * d)) (-(pH * d)) (-P) → rL < P

def E06_40_c4 : Prop :=
  ∀ (pL pH lam d : ℝ), pL < pH → lam < 1 → 0 < d → (lam * pH + (1 - lam) * pL) * d < pH * d

def E06_40_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (buy decline : C.Action) (p g : ℝ), C.Choice l s b buy decline p g → W.actor b → C.selfish s b → g < 0 → C.act l s b ≠ buy

def E06_40_c6 : Prop :=
  ∀ (u : ℝ → ℝ) (w d pL pH c0 P0 A B : ℝ), 0 ≤ pL → pL < pH → pH ≤ 1 → HasDerivAt u A (w - P0) → HasDerivAt u B (w - d + c0 - P0) → 0 < A → 0 < B → 0 < c0 → pL * c0 < P0 → ∃ c P, 0 ≤ c ∧ c < c0 ∧ Lex.Insurance.eu u w d pL c0 P0 < Lex.Insurance.eu u w d pL c P ∧ Lex.Insurance.eu u w d pH c P < Lex.Insurance.eu u w d pH c0 P0 ∧ pL * c < P

def E06_40_c7 : Prop :=
  ∀ (u : ℝ → ℝ) (w d pL pH lam c0 A B : ℝ), 0 ≤ pL → pL < pH → pH ≤ 1 → 0 < lam → HasDerivAt u A (w - (lam * pH + (1 - lam) * pL) * c0) → HasDerivAt u B (w - d + c0 - (lam * pH + (1 - lam) * pL) * c0) → 0 < A → 0 < B → 0 < c0 → ∃ c P, 0 ≤ c ∧ c < c0 ∧ Lex.Insurance.eu u w d pL c0 ((lam * pH + (1 - lam) * pL) * c0) < Lex.Insurance.eu u w d pL c P ∧ Lex.Insurance.eu u w d pH c P < Lex.Insurance.eu u w d pH c0 ((lam * pH + (1 - lam) * pL) * c0) ∧ pL * c < P

def E06_40_c8 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ), (∀ (s : C.State) (c : W.Being), t ≤ C.welfare l s c) → (∃ s c, c ≠ b ∧ C.welfare l' s c < t) → ¬C.PrefersP (C.judged compt l l' b) (C.welfare l)

def E06_40 : Prop :=
  E06_40_c1 ∧ E06_40_c2 ∧ E06_40_c3 ∧ E06_40_c4 ∧ E06_40_c5 ∧ E06_40_c6 ∧ E06_40_c7 ∧ E06_40_c8

theorem E06_40_holds : E06_40 := by
  unfold E06_40
  exact ⟨(by unfold E06_40_c1; exact @Lex.Insurance.mandate_superior), (by unfold E06_40_c2; exact @Lex.Contract.Pool.of_rated), (by unfold E06_40_c3; exact @Lex.Insurance.adverse_selection), (by unfold E06_40_c4; exact @Lex.Insurance.unravels), (by unfold E06_40_c5; exact @Lex.Insurance.optOut), (by unfold E06_40_c6; exact @Lex.Insurance.cream_skim), (by unfold E06_40_c7; exact @Lex.Insurance.no_pooling), (by unfold E06_40_c8; exact @Lex.Contract.mandate_stands)⟩

def E06_41_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lA lM : C.Law) (v : ℝ), C.Pool G lA lM v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lA s₀ b₀ < v → lM ∈ C.feasible → C.Superior lM lA ∧ ¬C.Justified lA

def E06_41_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lP : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lR s b = a - π b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lP s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * π b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b = C.welfare lP s b) → C.Pool G lR lP (a - q)

def E06_41_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lC : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - π b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * π b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lC s b) → ∀ (b₀ : W.Being), b₀ ∈ G → q < π b₀ → lC ∈ C.feasible → C.Superior lC lT ∧ ¬C.Justified lT

def E06_41_c4 : Prop :=
  ∀ (φ : ℝ → ℝ), ConcaveOn ℝ Set.univ φ → ∀ (w d pL pH lam : ℝ), 0 ≤ lam → lam ≤ 1 → lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) ≤ φ (w - (lam * pH + (1 - lam) * pL) * d)

def E06_41_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ), C.Pool G lR lP v → ∀ (s₀ : C.State) (b₀ : W.Being), b₀ ∈ G → C.welfare lR s₀ b₀ < v → C.Superior lP lR

def E06_41 : Prop :=
  E06_41_c1 ∧ E06_41_c2 ∧ E06_41_c3 ∧ E06_41_c4 ∧ E06_41_c5

theorem E06_41_holds : E06_41 := by
  unfold E06_41
  exact ⟨(by unfold E06_41_c1; exact @Lex.Insurance.mandate_superior), (by unfold E06_41_c2; exact @Lex.Contract.Pool.of_rated), (by unfold E06_41_c3; exact @Lex.Insurance.testPricing_not_justified), (by unfold E06_41_c4; exact @Lex.Insurance.hirshleifer), (by unfold E06_41_c5; exact @Lex.Contract.Pool.superior)⟩

def E06_42_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lC : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - π b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lC s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * π b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lC s b) → ∀ (b₀ : W.Being), b₀ ∈ G → q < π b₀ → lC ∈ C.feasible → C.Superior lC lT ∧ ¬C.Justified lT

def E06_42_c2 : Prop :=
  ∀ (φ : ℝ → ℝ), ConcaveOn ℝ Set.univ φ → ∀ (w d pL pH lam : ℝ), 0 ≤ lam → lam ≤ 1 → lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) ≤ φ (w - (lam * pH + (1 - lam) * pL) * d)

def E06_42_c3 : Prop :=
  ∀ (φ : ℝ → ℝ), StrictConcaveOn ℝ Set.univ φ → ∀ (w d pL pH lam : ℝ), 0 < lam → lam < 1 → pL ≠ pH → d ≠ 0 → lam * φ (w - pH * d) + (1 - lam) * φ (w - pL * d) < φ (w - (lam * pH + (1 - lam) * pL) * d)

def E06_42_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lN : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - π b) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lN s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * π b) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lN s b) → ∀ (b₀ : W.Being), b₀ ∈ G → q < π b₀ → C.Superior lN lT

def E06_42 : Prop :=
  E06_42_c1 ∧ E06_42_c2 ∧ E06_42_c3 ∧ E06_42_c4

theorem E06_42_holds : E06_42 := by
  unfold E06_42
  exact ⟨(by unfold E06_42_c1; exact @Lex.Insurance.testPricing_not_justified), (by unfold E06_42_c2; exact @Lex.Insurance.hirshleifer), (by unfold E06_42_c3; exact @Lex.Insurance.hirshleifer_strict), (by unfold E06_42_c4; exact @Lex.Insurance.noDutyToTest_superior)⟩

def E06_43_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lU lR : C.Law) (v : W.Being → ℝ), C.Fair G lU lR v → ∀ (b₀ : W.Being), b₀ ∈ G → ∀ (s₀ : C.State), C.welfare lU s₀ b₀ < v b₀ → lR ∈ C.feasible → C.Superior lR lU ∧ ¬C.Justified lU

def E06_43_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (α : Type) (_inst : Nonempty C.State) (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α) (ρ : α → ℝ), (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) → (∀ (s : C.State), ∀ b ∈ G, C.welfare lB s b = a - q) → LE.le (α := ℝ) (∑ b ∈ G, C.chance b * q) (∑ b ∈ G, C.chance b * ρ (τ b)) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lB s b) → ∀ (b₀ : W.Being), b₀ ∈ G → q < ρ (τ b₀) → lB ∈ C.feasible → C.Superior lB lT ∧ ¬C.Justified lT

def E06_43_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ)
    (ρ : Lex.Kind → ℝ),
    (∀ (s : C.State), ∀ b ∈ G, C.welfare lT s b = a - ρ (W.kind b)) →
      (∀ (s : C.State), ∀ b ∈ G, C.welfare lB s b = a - q) →
        ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b) →
          (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b = C.welfare lB s b) →
            ∀ b₀ ∈ G, q < ρ (W.kind b₀) → lB ∈ C.feasible → C.Superior lB lT ∧ ¬C.Justified lT

def E06_43 : Prop :=
  E06_43_c1 ∧ E06_43_c2 ∧ E06_43_c3

theorem E06_43_holds : E06_43 := by
  unfold E06_43
  exact ⟨(by unfold E06_43_c1; exact @Lex.Insurance.rated_beats_unravelled), (by unfold E06_43_c2; exact @Lex.Insurance.traitRating_not_justified), (by unfold E06_43_c3; exact @Lex.Insurance.kindRating_not_justified)⟩

def E06_44_c1 : Prop :=
  ∀ (θ Rh Rs k : ℝ), θ < 1 → k < Lex.Finance.kStar θ Rh Rs → 0 < Lex.Finance.riskGain θ Rh Rs k

def E06_44_c2 : Prop :=
  ∀ (θ Rh Rs k : ℝ), θ * Rh < Rs → Lex.Finance.riskGain θ Rh Rs k - Lex.Finance.putValue θ k < 0

def E06_44_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ), C.Cut D lN lF t → ∀ (b₀ : W.Being), b₀ ∈ D → ∀ (s₀ : C.State), C.welfare lN s₀ b₀ < t b₀ → C.Superior lF lN

def E06_44_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (owner : W.Being) (safe risky : C.Action) (θ Rh Rs k μ : ℝ), Lex.Finance.Incentive C l s owner safe risky θ Rh Rs k μ → W.actor owner → C.selfish s owner → θ < 1 → k < Lex.Finance.kStar θ Rh Rs → C.act l s owner ≠ safe

def E06_44_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (owner : W.Being) (safe risky : C.Action) (θ Rh Rs k μ : ℝ), Lex.Finance.Incentive C l s owner safe risky θ Rh Rs k μ → W.actor owner → C.selfish s owner → ¬C.bad s owner → θ < 1 → Lex.Finance.kStar θ Rh Rs < k → C.act l s owner ≠ risky

def E06_44 : Prop :=
  E06_44_c1 ∧ E06_44_c2 ∧ E06_44_c3 ∧ E06_44_c4 ∧ E06_44_c5

theorem E06_44_holds : E06_44 := by
  unfold E06_44
  exact ⟨(by unfold E06_44_c1; exact @Lex.Insurance.flatLevy_hazard), (by unfold E06_44_c2; exact @Lex.Insurance.ratedLevy_deters), (by unfold E06_44_c3; exact @Lex.Insurance.fund_superior), (by unfold E06_44_c4; exact @Lex.Insurance.insurer_gambles), (by unfold E06_44_c5; exact @Lex.Insurance.insurer_capital_deters)⟩

def E06_45_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G0 : Finset W.Being) (l l' : C.Law) (δ m : ℝ), 0 < δ → l' ∈ C.feasible → C.Regressive l l' m → (∀ (s : C.State), ∀ b ∉ G0, C.welfare l s b ≤ C.welfare l' s b) → ∀ (g : ℕ → W.Being), Function.Injective g → (∀ (n : ℕ), g n ∉ G0) → (∀ (n : ℕ), W.gen (g n) ≤ n + 1) → (∀ (n : ℕ), δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) → ¬C.Justified l

def E06_45_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G0 : Finset W.Being) (l l' : C.Law) (δ : ℝ), 0 < δ → (∀ (s : C.State), ∀ b ∉ G0, C.welfare l s b ≤ C.welfare l' s b) → ∀ (g : ℕ → W.Being), Function.Injective g → (∀ (n : ℕ), g n ∉ G0) → (∀ (n : ℕ), W.gen (g n) ≤ n + 1) → (∀ (n : ℕ), δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) → ¬C.Superior l l'

def E06_45_c3 : Prop :=
  ∀ (C : ℕ → ℝ) (G r : ℝ), (∀ (t : ℕ), C (t + 1) = G * C t) → ∀ (t : ℕ), 0 < C t → ((1 + r) * C t < C (t + 1) ↔ 1 + r < G)

def E06_45_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G0 : Finset W.Being) (l l' : C.Law) (δ : ℝ), 0 < δ → (∀ (s : C.State), ∀ b ∉ G0, C.welfare l s b ≤ C.welfare l' s b) → ∀ (g : ℕ → W.Being), Function.Injective g → (∀ (n : ℕ), g n ∉ G0) → (∀ (n : ℕ), W.gen (g n) ≤ n + 1) → (∀ (n : ℕ), δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) → ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain l l' T < 0

def E06_45 : Prop :=
  E06_45_c1 ∧ E06_45_c2 ∧ E06_45_c3 ∧ E06_45_c4

theorem E06_45_holds : E06_45 := by
  unfold E06_45
  exact ⟨(by unfold E06_45_c1; exact @Lex.SocialInsurance.payg_not_justified), (by unfold E06_45_c2; exact @Lex.SocialInsurance.payg_not_superior), (by unfold E06_45_c3; exact @Lex.SocialInsurance.aaron_iff), (by unfold E06_45_c4; exact @Lex.Contract.netGain_eventually_neg)⟩

def E06_46_c1 : Prop :=
  ∀ (g κ : ℝ), g ≤ Max.max g (-κ)

def E06_46_c2 : Prop :=
  ∀ (g κ : ℝ), g < -κ → g < Max.max g (-κ)

def E06_46_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty),
    ¬C.free l b x →
      lift l b x ∈ C.feasible →
        (∀ (s : C.State), compt s b) →
          (∀ (s : C.State) (c : W.Being), c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) →
            ¬C.ExAnteFreedomStrict compt lift l

def E06_46 : Prop :=
  E06_46_c1 ∧ E06_46_c2 ∧ E06_46_c3

theorem E06_46_holds : E06_46 := by
  unfold E06_46
  exact ⟨(by unfold E06_46_c1; exact @Lex.SocialInsurance.optOut_ge_mandate), (by unfold E06_46_c2; exact @Lex.SocialInsurance.optOut_gt_mandate), (by unfold E06_46_c3; exact @Lex.Contract.selfMandate_breaks_rule)⟩

def E06_47_c1 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (H A : ℝ) (x : X),
    Lex.Minimizes (fun y => c y + π y * (H + A)) x ↔ Lex.Torts.EfficientCare c π (H + A) x

def E06_47_c2 : Prop :=
  ∀ (X : Type) (c : X → ℝ) (P : ℝ) (x : X), Lex.Minimizes (fun y => c y + P) x ↔ Lex.Minimizes c x

def E06_47 : Prop :=
  E06_47_c1 ∧ E06_47_c2

theorem E06_47_holds : E06_47 := by
  unfold E06_47
  exact ⟨(by unfold E06_47_c1; exact @Lex.SocialInsurance.rated_noFault_efficient), (by unfold E06_47_c2; exact @Lex.Torts.flat_premium_iff)⟩

def E06_48_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lX lG : C.Law) (x0 a t lam M : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → lG ∈ C.feasible → C.Surplus G k0 lX (x0 + Lex.SocialInsurance.techSurplus a (a - t)) → C.Surplus G k0 lG (x0 + Lex.SocialInsurance.techSurplus a a) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lG s b) → (∀ (s : C.State), C.lossOf G lX lG s ≤ M) → Max.max (lam - 1) 0 * M < Lex.SocialInsurance.techSurplus a a - Lex.SocialInsurance.techSurplus a (a - t) → ¬C.Justified lX

def E06_48_c2 : Prop :=
  ∀ (F : ℝ → ℝ) (p t mt mo d : ℝ), p ≠ 0 → t ≠ 0 → (∀ (m : ℝ), F m - (1 + t) * p * m ≤ F mt - (1 + t) * p * mt) → HasDerivAt F d mt → (∀ (m : ℝ), m ≠ mo → F m - p * m < F mo - p * mo) → F mt - p * mt < F mo - p * mo

def E06_48_c3 : Prop :=
  ∀ (g gR γ β τ : ℝ), 0 < β → 0 < g → τ ≠ 0 → gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) < 0 ∧ g * (γ * τ / β) - g * (γ * τ / β + τ ^ 2 / (2 * β)) < 0

def E06_48_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lam L : ℝ), C.CostlyTransfers G lam → 0 ≤ lam → ∀ (f : ℝ → ℝ) (x xo q₀ : ℝ) (l l' : C.Law), l' ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) → (∀ (s : C.State), C.total G l s - (f x - q₀ * x) = C.total G l' s - (f xo - q₀ * xo)) → (∀ (s : C.State), C.lossOf G l l' s ≤ L) → Lex.Migrate.AxiomsW.CoverW lam L (f xo - q₀ * xo - (f x - q₀ * x)) → ¬C.Justified l

def E06_48 : Prop :=
  E06_48_c1 ∧ E06_48_c2 ∧ E06_48_c3 ∧ E06_48_c4

theorem E06_48_holds : E06_48 := by
  unfold E06_48
  exact ⟨(by unfold E06_48_c1; exact @Lex.Migrate.SocialInsuranceW.useTax_not_justified_W), (by unfold E06_48_c2; exact @Lex.TaxBases.input_tax_loss), (by unfold E06_48_c3; exact @Lex.TaxBases.grt_long_run), (by unfold E06_48_c4; exact @Lex.Migrate.MarketFailuresW.not_justified_of_wedge_W)⟩

def E06_49_c1 : Prop :=
  ∀ (m c : ℝ), 0 ≤ c → ∀ (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ), (∀ q ∈ Lex.SocialInsurance.cashSet m c, U q ≤ U qC) → ∀ (q : ℝ × ℝ), q ∈ Lex.SocialInsurance.kindSet m c → U q ≤ U qC

def E06_49_c2 : Prop :=
  ∀ (m c : ℝ) (U : ℝ × ℝ → ℝ) (qC : ℝ × ℝ), (∀ q ∈ Lex.SocialInsurance.cashSet m c, q ≠ qC → U q < U qC) → 0 ≤ c → qC.1 < c → ∀ (q : ℝ × ℝ), q ∈ Lex.SocialInsurance.kindSet m c → U q < U qC

def E06_49_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lS s b = C.welfare lC s b) → v < c → 0 ≤ c → ∀ (b₀ : W.Being), b₀ ∈ N → ∀ (s₀ : C.State), lC ∈ C.feasible → ¬C.Justified lS

def E06_49_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c m : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lS s b = C.welfare lC s b) → c ≤ v → 0 ≤ c → (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b ≤ m) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → m ≤ C.welfare lS s b) → C.Regressive lC lS m

def E06_49_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lS : C.Law) (m : ℝ), C.Regressive lC lS m → (∃ s b, C.welfare lC s b < C.welfare lS s b) → (C.Superior lS lC ↔ ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lC lS T ≤ 0) ∧ ¬C.Superior lC lS

def E06_49 : Prop :=
  E06_49_c1 ∧ E06_49_c2 ∧ E06_49_c3 ∧ E06_49_c4 ∧ E06_49_c5

theorem E06_49_holds : E06_49 := by
  unfold E06_49
  exact ⟨(by unfold E06_49_c1; exact @Lex.SocialInsurance.cash_ge_kind), (by unfold E06_49_c2; exact @Lex.SocialInsurance.kind_lt_cash), (by unfold E06_49_c3; exact @Lex.SocialInsurance.screen_not_justified), (by unfold E06_49_c4; exact @Lex.SocialInsurance.screen_regressive), (by unfold E06_49_c5; exact @Lex.Contract.screen_verdict)⟩

def E06_50_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lU lT : C.Law) (v c : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lT s b = C.welfare lU s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lT s b = C.welfare lU s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lT s b = C.welfare lU s b) → v < c → 0 ≤ c → ∀ (b₀ : W.Being), b₀ ∈ N → ∀ (s₀ : C.State), lU ∈ C.feasible → ¬C.Justified lT

def E06_50_c2 : Prop :=
  ∀ (X w q p : ℝ), 0 < q → 0 < w → w ≤ q → p ≤ w - q → ¬(Lex.BasicIncome.autoC X w q).Justified p

def E06_50_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (N R : Finset W.Being) (lC lS : C.Law) (v c : ℝ), (∀ (s : C.State), ∀ b ∈ N, C.welfare lS s b = C.welfare lC s b + (v - c)) → (∀ (s : C.State), ∀ b ∈ R, b ∉ N → C.welfare lS s b = C.welfare lC s b - c) → (∀ (s : C.State), ∀ b ∉ N, b ∉ R → C.welfare lS s b = C.welfare lC s b) → v < c → 0 ≤ c → ∀ (b₀ : W.Being), b₀ ∈ N → ∀ (s₀ : C.State), lC ∈ C.feasible → ¬C.Justified lS

def E06_50_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lC lS : C.Law) (m : ℝ), C.Regressive lC lS m → (∃ s b, C.welfare lC s b < C.welfare lS s b) → (C.Superior lS lC ↔ ∀ᶠ (T : ℕ) in Filter.atTop, C.netGain lC lS T ≤ 0) ∧ ¬C.Superior lC lS

def E06_50 : Prop :=
  E06_50_c1 ∧ E06_50_c2 ∧ E06_50_c3 ∧ E06_50_c4

theorem E06_50_holds : E06_50 := by
  unfold E06_50
  exact ⟨(by unfold E06_50_c1; exact @Lex.BasicIncome.workTest_not_justified), (by unfold E06_50_c2; exact @Lex.BasicIncome.induced_work_not_justified), (by unfold E06_50_c3; exact @Lex.SocialInsurance.screen_not_justified), (by unfold E06_50_c4; exact @Lex.Contract.screen_verdict)⟩

def E06_52_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lF lW : C.Law) (a b c p Ls Ld : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lF ∈ C.feasible → C.Surplus G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2) → C.Surplus G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2) → (∀ (s : C.State), ∀ x ∉ G, C.welfare lW s x ≤ C.welfare lF s x) → (∀ (s : C.State), C.lossOf G lW lF s ≤ M) → (lam - 1) * M < (p - a) * Ls - (b + c) * Ls ^ 2 / 2 - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2) → ¬C.Justified lW

def E06_52_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lM lW : C.Law) (a b p Lm LM : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lW ∈ C.feasible → C.Surplus G k0 lM ((p - a) * LM - b * LM ^ 2 / 2) → C.Surplus G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2) → (∀ (s : C.State), ∀ x ∉ G, C.welfare lM s x ≤ C.welfare lW s x) → (∀ (s : C.State), C.lossOf G lM lW s ≤ M) → (lam - 1) * M < (p - a) * Lm - b * Lm ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2) → ¬C.Justified lM

def E06_52_c3 : Prop :=
  ∀ (a b c p Ls Ld m : ℝ), 0 < b → 0 < c → p - c * Ls = a + b * Ls → a + b * Ls < m → p - c * Ld = m → Ld < Ls ∧ (p - a) * Ld - (b + c) * Ld ^ 2 / 2 < (p - a) * Ls - (b + c) * Ls ^ 2 / 2

def E06_52_c4 : Prop :=
  ∀ (a b p m Lm LM : ℝ), 0 < b → m ≤ p → a + p ≤ 2 * m → b * Lm = m - a → 2 * b * LM = p - a → LM ≤ Lm ∧ a + b * LM ≤ m ∧ (p - a) * LM - b * LM ^ 2 / 2 ≤ (p - a) * Lm - b * Lm ^ 2 / 2 ∧ (a + p < 2 * m → (p - a) * LM - b * LM ^ 2 / 2 < (p - a) * Lm - b * Lm ^ 2 / 2)

def E06_52_c5 : Prop :=
  Lex.Employment.Models.cN.Surplus Finset.univ (fun x => 0) Lex.Employment.Models.LM.minWage 4 ∧ Lex.Employment.Models.cN.Surplus Finset.univ (fun x => 0) Lex.Employment.Models.LM.free 5 ∧ Lex.Employment.Models.cN.Justified Lex.Employment.Models.LM.minWage ∧ Lex.Employment.Models.cN.Justified Lex.Employment.Models.LM.free ∧ Lex.BadMinority Lex.Employment.Models.cN

def E06_52 : Prop :=
  E06_52_c1 ∧ E06_52_c2 ∧ E06_52_c3 ∧ E06_52_c4 ∧ E06_52_c5

theorem E06_52_holds : E06_52 := by
  unfold E06_52
  exact ⟨(by unfold E06_52_c1; exact @Lex.Migrate.EmploymentW.minimumWage_not_justified_reach), (by unfold E06_52_c2; exact @Lex.Migrate.EmploymentW.monopsony_not_justified_reach), (by unfold E06_52_c3; exact @Lex.Employment.competitive_minimum_wage), (by unfold E06_52_c4; exact @Lex.Employment.minimum_wage_surplus), (by unfold E06_52_c5; exact @Lex.Employment.Models.cN_results)⟩

def E06_53_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) (_inst : Nonempty C.State) (lU lB : C.Law) (a c p LU Lstar : ℝ), C.CostlyTransfers G lam → 1 ≤ lam → lB ∈ C.feasible → C.Surplus G k0 lU ((p - a) * LU - c * LU ^ 2 / 2) → C.Surplus G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2) → (∀ (s : C.State), ∀ x ∉ G, C.welfare lU s x ≤ C.welfare lB s x) → (∀ (s : C.State), C.lossOf G lU lB s ≤ M) → (lam - 1) * M < (p - a) * Lstar - c * Lstar ^ 2 / 2 - ((p - a) * LU - c * LU ^ 2 / 2) → ¬C.Justified lU

def E06_53_c2 : Prop :=
  ∀ (a c p LU Lstar : ℝ), 0 < c → a < p → 2 * c * LU = p - a → c * Lstar = p - a → (∀ (L : ℝ), (p - c * L - a) * L ≤ (p - c * LU - a) * LU) ∧ (∀ (L : ℝ), (p - a) * L - c * L ^ 2 / 2 ≤ (p - a) * Lstar - c * Lstar ^ 2 / 2) ∧ LU < Lstar ∧ (p - a) * Lstar - c * Lstar ^ 2 / 2 - ((p - a) * LU - c * LU ^ 2 / 2) = c * LU ^ 2 / 2 ∧ c * LU ^ 2 / 2 = (p - a) ^ 2 / (8 * c) ∧ 0 < (p - a) ^ 2 / (8 * c)

def E06_53_c3 : Prop :=
  ∀ (a b p w Lw : ℝ), 0 < b → w ≤ p → a + p ≤ 2 * w → b * Lw = w - a → ∀ (L : ℝ), 0 ≤ L → (p - Max.max (a + b * L) w) * L ≤ (p - Max.max (a + b * Lw) w) * Lw

def E06_53_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lM lF : C.Law) (u : W.Being), lF ∈ C.feasible → (∀ (s : C.State) (b : W.Being), C.welfare lM s b ≤ C.welfare lF s b) → (∃ s, C.welfare lM s u < C.welfare lF s u) → ¬C.Justified lM

def E06_53_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (lam M : ℝ) [Nonempty C.State]
    (lB lU : C.Law) (a b p Lw LM : ℝ),
    C.CostlyTransfers G lam →
      1 ≤ lam →
        lU ∈ C.feasible →
          C.Surplus G k0 lB ((p - a) * LM - b * LM ^ 2 / 2) →
            C.Surplus G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2) →
              (∀ (s : C.State), ∀ x ∉ G, C.welfare lB s x ≤ C.welfare lU s x) →
                (∀ (s : C.State), C.lossOf G lB lU s ≤ M) →
                  (lam - 1) * M < (p - a) * Lw - b * Lw ^ 2 / 2 - ((p - a) * LM - b * LM ^ 2 / 2) → ¬C.Justified lB

def E06_53 : Prop :=
  E06_53_c1 ∧ E06_53_c2 ∧ E06_53_c3 ∧ E06_53_c4 ∧ E06_53_c5

theorem E06_53_holds : E06_53 := by
  unfold E06_53
  exact ⟨(by unfold E06_53_c1; exact @Lex.Migrate.EmploymentW.cartel_not_justified_reach), (by unfold E06_53_c2; exact @Lex.Employment.union_cartel), (by unfold E06_53_c3; exact @Lex.Employment.union_bilateral), (by unfold E06_53_c4; exact @Lex.Employment.membership_not_justified), (by unfold E06_53_c5; exact @Lex.Migrate.EmploymentW.unionBan_not_justified_reach)⟩

def E06_54_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (e u : W.Being) (lB lM : C.Law), e ≠ u → C.chance e = C.chance u → (∀ (s : C.State), C.welfare lB s u ≤ C.welfare lM s e ∧ C.welfare lB s u ≤ C.welfare lM s u) → (∀ (s : C.State), C.welfare lB s e + C.welfare lB s u ≤ C.welfare lM s e + C.welfare lM s u) → (∀ (s : C.State) (b : W.Being), b ≠ e → b ≠ u → C.welfare lB s b ≤ C.welfare lM s b) → (∃ s, C.welfare lB s e + C.welfare lB s u < C.welfare lM s e + C.welfare lM s u) → lM ∈ C.feasible → C.Superior lM lB ∧ ¬C.Justified lB

def E06_54_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lU lM : C.Law) (t : ℝ), (∀ (s : C.State) (b : W.Being), t ≤ C.welfare lM s b) → (∃ s b, C.welfare lU s b < t) → ¬C.Superior lU lM

def E06_54_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (lS lA : C.Law) (emp off : C.State → W.Being), C.PairShift lS lA emp off → lA ∈ C.feasible → C.Superior lA lS ∧ ¬C.Justified lS

def E06_54 : Prop :=
  E06_54_c1 ∧ E06_54_c2 ∧ E06_54_c3

theorem E06_54_holds : E06_54 := by
  unfold E06_54
  exact ⟨(by unfold E06_54_c1; exact @Lex.Employment.strikeBan_not_justified), (by unfold E06_54_c2; exact @Lex.Employment.unlimitedStrike_not_superior), (by unfold E06_54_c3; exact @Lex.Policing.policeStrike_not_justified)⟩

def E06_55_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (_inst : Nonempty C.State) (G : Finset W.Being) (lK lG : C.Law), C.TU G → lG ∈ C.feasible → (∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lG s b) → ∀ (base : C.State → ℝ) (σ θ lam : ℝ), 0 < σ → lam < 1 → (1 - lam) * σ / 2 < θ → (∀ (s : C.State), C.total G lK s = base s + Lex.Administration.hsv σ θ σ) → (∀ (s : C.State), C.total G lG s = base s + Lex.Administration.hsv σ θ (lam * σ)) → ¬C.Justified lK

def E06_55_c2 : Prop :=
  ∀ (σ θ lam : ℝ), 0 < σ → lam < 1 → (Lex.Administration.hsv σ θ σ < Lex.Administration.hsv σ θ (lam * σ) ↔ (1 - lam) * σ / 2 < θ)

def E06_55_c3 : Prop :=
  ∀ (σ θ lam : ℝ), Lex.Administration.hsv σ θ (lam * σ) - Lex.Administration.hsv σ θ σ = (1 - lam) * σ * (θ - (1 - lam) * σ / 2)

def E06_55_c4 : Prop :=
  ∀ (σ θ : ℝ), 0 < θ → σ - θ < σ

def E06_55_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (K : Type) (inst : DecidableEq K) (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law) (s : C.State) (κ : ℝ), (∀ (c : K), C.ctrlPower ctrl H l s Lex.Domain.force c ≤ κ) → ∀ h ∈ H, C.power l s Lex.Domain.force h ≤ κ

def E06_55_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) [Nonempty C.State] (G : Finset W.Being) (lK lG : C.Law),
    C.BoundedTransfers G →
      lG ∈ C.feasible →
        (∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lG s b) →
          ∀ (base : C.State → ℝ) (σ θ lam : ℝ),
            0 < σ →
              lam < 1 →
                (1 - lam) * σ / 2 < θ →
                  (∀ (s : C.State), C.total G lK s = base s + Lex.Administration.hsv σ θ σ) →
                    (∀ (s : C.State), C.total G lG s = base s + Lex.Administration.hsv σ θ (lam * σ)) →
                      ¬C.Justified lK

def E06_55 : Prop :=
  E06_55_c1 ∧ E06_55_c2 ∧ E06_55_c3 ∧ E06_55_c4 ∧ E06_55_c5 ∧ E06_55_c6

theorem E06_55_holds : E06_55 := by
  unfold E06_55
  exact ⟨(by unfold E06_55_c1; exact @Lex.Administration.contracting_out_not_justified), (by unfold E06_55_c2; exact @Lex.Administration.public_better_iff), (by unfold E06_55_c3; exact @Lex.Administration.hsv_gap), (by unfold E06_55_c4; exact @Lex.Administration.contractor_overcuts), (by unfold E06_55_c5; exact @Lex.Policing.fleet_capped), (by unfold E06_55_c6; exact @Lex.DisclosureBoundedTransfers.contracting_out_not_justified_bounded)⟩

def E06_56_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs : ℝ) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (base : W.Being → ℝ) (u : ℝ → ℝ) (c₁ c₂ m kG kK : ℝ) (μ : C.State → ℝ) (lu lG lK : C.Law), Lex.Finance.BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK → Lex.Finance.BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK → W.actor banker → θ < 1 → kG < Lex.Finance.kStar θ Rh Rs → Lex.Finance.kStar θ Rh Rs < kK → m < Rs → (∃ s, C.selfish s banker ∧ ¬C.bad s banker) → G.Nonempty → lK ∈ C.feasible → ¬C.Justified lG

def E06_56_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs : ℝ) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (base : W.Being → ℝ) (u : ℝ → ℝ) (c₁ c₂ m kG kK : ℝ) (μ : C.State → ℝ) (lu lG lK : C.Law), Lex.Finance.BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK → Lex.Finance.BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK → W.actor banker → θ < 1 → kG < Lex.Finance.kStar θ Rh Rs → Lex.Finance.kStar θ Rh Rs < kK → m < Rs → (∃ s, C.selfish s banker ∧ ¬C.bad s banker) → G.Nonempty → C.ParetoBetter lK lG

def E06_56_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs : ℝ) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (base : W.Being → ℝ) (u : ℝ → ℝ) (c₁ c₂ m kG kK : ℝ) (μ : C.State → ℝ) (lu lG lK : C.Law), Lex.Finance.BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK → Lex.Finance.BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK → W.actor banker → θ ≤ 1 → kK ≤ 1 → m ≤ Rs → (∀ (s : C.State), C.selfish s banker → Lex.Finance.riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < Lex.Finance.riskGain θ Rh Rs 1 + μ s) → StrictMono u → 1 < c₁ → c₁ ≤ c₂ → (∃ s, run s) → G.Nonempty → C.ParetoBetter lK lu

def E06_56_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs : ℝ) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (base : W.Being → ℝ) (u : ℝ → ℝ) (c₁ c₂ m kG kK : ℝ) (μ : C.State → ℝ) (lu lG lK : C.Law), Lex.Finance.BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK → Lex.Finance.BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK → W.actor banker → θ < 1 → kG < Lex.Finance.kStar θ Rh Rs → Lex.Finance.kStar θ Rh Rs < kK → kK ≤ 1 → m < Rs → (∀ (s : C.State), C.selfish s banker → Lex.Finance.riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < Lex.Finance.riskGain θ Rh Rs 1 + μ s) → (∃ s, C.selfish s banker ∧ ¬C.bad s banker) → StrictMono u → 1 < c₁ → c₁ ≤ c₂ → (∃ s, run s) → G.Nonempty → lK ∈ C.feasible → C.Superior lK lu ∧ C.Superior lK lG ∧ ¬C.Justified lu ∧ ¬C.Justified lG

def E06_56_c5 : Prop :=
  ∀ (θ Rh Rs k : ℝ), Lex.Finance.riskGain θ Rh Rs k = Lex.Finance.putValue θ k - (Rs - θ * Rh)

def E06_56_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs k μ : ℝ), Lex.Finance.Incentive C l s banker safe risky θ Rh Rs k μ → W.actor banker → C.selfish s banker → θ < 1 → k < Lex.Finance.kStar θ Rh Rs → C.act l s banker ≠ safe

def E06_56_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs k μ : ℝ), Lex.Finance.Incentive C l s banker safe risky θ Rh Rs k μ → W.actor banker → C.selfish s banker → ¬C.bad s banker → θ < 1 → Lex.Finance.kStar θ Rh Rs < k → C.act l s banker ≠ risky

def E06_56_c8 : Prop :=
  ∀ (θ Rh Rs k μ : ℝ), θ < 1 → (Lex.Finance.riskGain θ Rh Rs k + μ < 0 ↔ Lex.Finance.kStar θ Rh Rs + μ / (1 - θ) < k)

def E06_56_c9 : Prop :=
  ∀ (θ Rh Rs k μ : ℝ), θ ≤ 1 → k ≤ 1 → Rs - θ * Rh < μ → 0 < Lex.Finance.riskGain θ Rh Rs k + μ

def E06_56_c10 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ) (c₁ c₂ : ℝ), W.actor b → C.selfish s b → Lex.Finance.GuaranteedChoice C l s b w v u c₁ c₂ → StrictMono u → c₁ < c₂ → C.act l s b ≠ w

def E06_56_c11 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (u : ℝ → ℝ) (c₁ c₂ : ℝ) (run : C.State → Prop) (lu lg : C.Law), Lex.Finance.RunRisk C G imp run lu lg u c₁ c₂ → StrictMono u → 1 < c₁ → c₁ ≤ c₂ → (∃ s, run s) → G.Nonempty → lg ∈ C.feasible → ¬C.Justified lu

def E06_56_c12 : Prop :=
  (Lex.Finance.Models.bankC {Lex.Finance.Models.BLaw.uninsured, Lex.Finance.Models.BLaw.guarantee, Lex.Finance.Models.BLaw.capital}).Justified Lex.Finance.Models.BLaw.capital ∧ ¬(Lex.Finance.Models.bankC {Lex.Finance.Models.BLaw.uninsured, Lex.Finance.Models.BLaw.guarantee, Lex.Finance.Models.BLaw.capital}).Justified Lex.Finance.Models.BLaw.uninsured ∧ ¬(Lex.Finance.Models.bankC {Lex.Finance.Models.BLaw.uninsured, Lex.Finance.Models.BLaw.guarantee, Lex.Finance.Models.BLaw.capital}).Justified Lex.Finance.Models.BLaw.guarantee

def E06_56 : Prop :=
  E06_56_c1 ∧ E06_56_c2 ∧ E06_56_c3 ∧ E06_56_c4 ∧ E06_56_c5 ∧ E06_56_c6 ∧ E06_56_c7 ∧ E06_56_c8 ∧ E06_56_c9 ∧ E06_56_c10 ∧ E06_56_c11 ∧ E06_56_c12

theorem E06_56_holds : E06_56 := by
  unfold E06_56
  exact ⟨(by unfold E06_56_c1; exact @Lex.Finance.guarantee_alone_not_justified), (by unfold E06_56_c2; exact @Lex.Finance.capital_paretoBetter), (by unfold E06_56_c3; exact @Lex.Finance.package_paretoBetter), (by unfold E06_56_c4; exact @Lex.Finance.package), (by unfold E06_56_c5; exact @Lex.Finance.riskGain_eq), (by unfold E06_56_c6; exact @Lex.Finance.hazard), (by unfold E06_56_c7; exact @Lex.Finance.capital_deters), (by unfold E06_56_c8; exact @Lex.Finance.bad_deterred_iff), (by unfold E06_56_c9; exact @Lex.Finance.looter_undeterred), (by unfold E06_56_c10; exact @Lex.Finance.selfish_waits_guaranteed), (by unfold E06_56_c11; exact @Lex.Finance.RunRisk.uninsured_not_justified), (by unfold E06_56_c12; exact @Lex.Finance.Models.bk_package)⟩

open scoped Classical in

def E06_57_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lC : C.Law) (fail : C.State → Prop)
    (g Rs L t : ℝ),
    Lex.Finance.Systemic C G lB lC fail g Rs L t →
      C.mass * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L ≤ C.mass * t → C.Prefers lC lB

open scoped Classical in

def E06_57_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lC : C.Law) (fail : C.State → Prop)
    (g Rs L t : ℝ),
    Lex.Finance.Systemic C G lB lC fail g Rs L t →
      C.mass * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < C.mass * t → G.Nonempty → C.Superior lC lB

open scoped Classical in

def E06_57_c3 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lB lC : C.Law) (fail : C.State → Prop)
    (g Rs L t : ℝ),
    Lex.Finance.Systemic C G lB lC fail g Rs L t →
      C.mass * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < C.mass * t →
        G.Nonempty →
          C.LessConcentrated Lex.Domain.economic lC lB →
            lC ∈ C.feasible →
              (∃ l' ∈ C.feasible, C.LessConcentrated Lex.Domain.economic l' lB ∧ C.Superior l' lB) ∧ ¬C.Justified lB

def E06_57_c4 : Prop :=
  ∀ (θ Rh Rs d k : ℝ), θ ≤ 1 → d ≤ 1 - k → Lex.Finance.riskGainResolvable θ Rh Rs d ≤ Lex.Finance.riskGain θ Rh Rs k

def E06_57_c5 : Prop :=
  ∀ (β H x : ℝ), 0 < x → 0 < H → (β * x < H * x ^ 2 ↔ β / H < x)

def E06_57_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (auth : W.Being) (rescue resolve : C.Action) (cR cF : ℝ), Lex.Finance.Resolution C l s auth rescue resolve cR cF → W.actor auth → C.selfish s auth → cR < cF → C.act l s auth ≠ resolve

def E06_57_c7 : Prop :=
  ∀ (θ Rh Rs d : ℝ), θ < 1 → (Lex.Finance.riskGainResolvable θ Rh Rs d < 0 ↔ d < 1 - Lex.Finance.kStar θ Rh Rs)

def E06_57_c8 : Prop :=
  ∀ (γ p Δ H : ℝ), 0 < p → 0 < H → ∀ (x : ℝ), γ * x - p * (Δ * x + H * x ^ 2) = γ * Lex.Finance.capStar γ p Δ H - p * (Δ * Lex.Finance.capStar γ p Δ H + H * Lex.Finance.capStar γ p Δ H ^ 2) - p * H * (x - Lex.Finance.capStar γ p Δ H) ^ 2

def E06_57 : Prop :=
  E06_57_c1 ∧ E06_57_c2 ∧ E06_57_c3 ∧ E06_57_c4 ∧ E06_57_c5 ∧ E06_57_c6 ∧ E06_57_c7 ∧ E06_57_c8

theorem E06_57_holds : E06_57 := by
  unfold E06_57
  exact ⟨(by unfold E06_57_c1; exact @Lex.Finance.Systemic.prefers), (by unfold E06_57_c2; exact @Lex.Finance.Systemic.superior), (by unfold E06_57_c3; exact @Lex.Finance.Systemic.too_concentrated), (by unfold E06_57_c4; exact @Lex.Finance.tbtf_captures), (by unfold E06_57_c5; exact @Lex.Finance.rescue_iff), (by unfold E06_57_c6; exact @Lex.Finance.rescued_regardless), (by unfold E06_57_c7; exact @Lex.Finance.resolvable_deterred_iff), (by unfold E06_57_c8; exact @Lex.Finance.capStar_best)⟩

def E06_58_c1 : Prop :=
  ∀ (b π πe : ℝ), Lex.Finance.bgLoss b b πe ≤ Lex.Finance.bgLoss b π πe

def E06_58_c2 : Prop :=
  ∀ (b π : ℝ), (∀ (π' : ℝ), Lex.Finance.bgLoss b π π ≤ Lex.Finance.bgLoss b π' π) → π = b

def E06_58_c3 : Prop :=
  ∀ (b : ℝ), b ≠ 0 → Lex.Finance.bgLoss b 0 0 < Lex.Finance.bgLoss b b b

def E06_58_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lD lI : C.Law) (base : W.Being → ℝ) (b : ℝ), Lex.Finance.Monetary C G lD lI base b → b ≠ 0 → G.Nonempty → ∀ (s₀ : C.State), C.ParetoBetter lI lD

def E06_58_c5 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lD lI : C.Law) (base : W.Being → ℝ) (b : ℝ), Lex.Finance.Monetary C G lD lI base b → b ≠ 0 → G.Nonempty → ∀ (s₀ : C.State), C.Superior lI lD

def E06_58_c6 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (b : ℝ) (l : C.Law) (s : C.State) (auth : W.Being) (stable inflate : C.Action) (πe : ℝ), C.payoffIf l s auth inflate - C.payoffIf l s auth stable = Lex.Finance.bgLoss b 0 πe - Lex.Finance.bgLoss b b πe → b ≠ 0 → W.actor auth → C.selfish s auth → C.act l s auth ≠ stable

def E06_58_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (auth : W.Being) (mandate : C.Action), W.actor auth → C.selfish s auth → (∀ (a : C.Action), a ≠ mandate → C.payoffIf l s auth a < C.payoffIf l s auth mandate) → C.act l s auth = mandate

def E06_58 : Prop :=
  E06_58_c1 ∧ E06_58_c2 ∧ E06_58_c3 ∧ E06_58_c4 ∧ E06_58_c5 ∧ E06_58_c6 ∧ E06_58_c7

theorem E06_58_holds : E06_58 := by
  unfold E06_58
  exact ⟨(by unfold E06_58_c1; exact @Lex.Finance.discretion_best), (by unfold E06_58_c2; exact @Lex.Finance.discretion_equilibrium), (by unfold E06_58_c3; exact @Lex.Finance.commitment_better), (by unfold E06_58_c4; exact @Lex.Finance.Monetary.paretoBetter), (by unfold E06_58_c5; exact @Lex.Finance.Monetary.superior), (by unfold E06_58_c6; exact @Lex.Finance.discretion_inflates), (by unfold E06_58_c7; exact @Lex.Finance.follows_mandate)⟩

def E06_59_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop) (lu lg : C.Law) (u : ℝ → ℝ) (c₁ c₂ : ℝ), Lex.Finance.RunRisk C G imp run lu lg u c₁ c₂ → StrictMono u → 1 < c₁ → c₁ ≤ c₂ → (∃ s, run s) → G.Nonempty → lg ∈ C.feasible → ¬C.Justified lu

def E06_59_c2 : Prop :=
  ∀ (I : Lex.Securities.Issuer), 1 < I.N → 0 < I.lam → I.lam * I.N < I.N - 1 → I.RunEq

def E06_59_c3 : Prop :=
  ∀ (I J : Lex.Securities.Issuer), I.N = J.N → I.lam = J.lam → I.R = J.R → (I.RunEq ↔ J.RunEq)

def E06_59_c4 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p k : ℝ), C.Choice l s b a a' p k → W.actor b → C.selfish s b → 0 < k → C.act l s b ≠ a'

def E06_59_c5 : Prop :=
  Lex.Securities.Issuer.RunEq { kind := Lex.Securities.IssuerKind.stablecoin, N := 10, lam := 4 / 5, R := 3 / 2 } ∧
    Lex.Securities.Issuer.RunEq { kind := Lex.Securities.IssuerKind.bank, N := 10, lam := 4 / 5, R := 3 / 2 }

def E06_59 : Prop :=
  E06_59_c1 ∧ E06_59_c2 ∧ E06_59_c3 ∧ E06_59_c4 ∧ E06_59_c5

theorem E06_59_holds : E06_59 := by
  unfold E06_59
  exact ⟨(by unfold E06_59_c1; exact @Lex.Securities.formRule_not_justified), (by unfold E06_59_c2; exact @Lex.Securities.run_of_illiquid), (by unfold E06_59_c3; exact @Lex.Securities.runEq_kind_blind), (by unfold E06_59_c4; exact @Lex.Securities.selfish_relabels), (by unfold E06_59_c5; exact @Lex.Securities.Models.stablecoin_runs)⟩

def E06_60_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lT lS : C.Law) (v : C.State → ι → ℝ), (C.Alloc G lT I base v fun x x_1 => False) → (C.Alloc G lS I base v fun s i => 0 < v s i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lS s b) → C.CostlyTransfers G lam → 0 ≤ lam → lS ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lT lS s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated False (v s i))) → (∃ s, (lam - 1) * C.lossOf G lT lS s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated False (v s i))) → ¬C.Justified lT

def E06_60_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (j : C.Level) (t : C.Task) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬C.able j t

def E06_60_c3 : Prop :=
  ∀ (V aH aF : ℝ), 0 < V → ((∃ σ, aF ≤ σ * V ∧ aH ≤ (1 - σ) * V) ↔ aH + aF ≤ V)

def E06_60_c4 : Prop :=
  ∀ (π σ V aF : ℝ), aF ≤ σ * V → aF ≤ (1 - π) * (σ * V) + π * (σ * V)

def E06_60_c5 : Prop :=
  ∀ (π aF x : ℝ), 0 < π → x < aF → (1 - π) * aF + π * x < aF

def E06_60 : Prop :=
  E06_60_c1 ∧ E06_60_c2 ∧ E06_60_c3 ∧ E06_60_c4 ∧ E06_60_c5

theorem E06_60_holds : E06_60 := by
  unfold E06_60
  exact ⟨(by unfold E06_60_c1; exact @Lex.Migrate.SecuritiesW.single_procedure_not_justified_W), (by unfold E06_60_c2; exact @Lex.Securities.national_not_able), (by unfold E06_60_c3; exact @Lex.Securities.share_exists_iff), (by unfold E06_60_c4; exact @Lex.Securities.cooperate_enforced), (by unfold E06_60_c5; exact @Lex.Securities.ringfence_under_G)⟩

def E06_61_c1 : Prop :=
  ∀ (θ Rh Rs k : ℝ), θ < 1 → (0 < Lex.Finance.riskGain θ Rh Rs k ↔ k < Lex.Finance.kStar θ Rh Rs)

def E06_61_c2 : Prop :=
  ∀ (θ Rh Rs k : ℝ), θ < 1 → (Lex.Finance.riskGain θ Rh Rs k ≤ 0 ↔ Lex.Finance.kStar θ Rh Rs ≤ k)

def E06_61_c3 : Prop :=
  ∀ (θ Rh Rs k μ : ℝ), θ < 1 → (Lex.Finance.riskGain θ Rh Rs k + μ < 0 ↔ Lex.Finance.kStar θ Rh Rs + μ / (1 - θ) < k)

def E06_61 : Prop :=
  E06_61_c1 ∧ E06_61_c2 ∧ E06_61_c3

theorem E06_61_holds : E06_61 := by
  unfold E06_61
  exact ⟨(by unfold E06_61_c1; exact @Lex.SecuritiesII.insured_plan_risk_iff), (by unfold E06_61_c2; exact @Lex.SecuritiesII.funded_plan_deters), (by unfold E06_61_c3; exact @Lex.Finance.bad_deterred_iff)⟩

def E06_62_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lM lD : C.Law) (v : C.State → ι → ℝ) (A : Finset ι), (C.Alloc G lM I base v fun s i => i ∈ A ∧ 0 < v s i) → (C.Alloc G lD I base v fun s i => 0 < v s i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) → C.CostlyTransfers G lam → 0 ≤ lam → lD ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lM lD s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (i ∈ A ∧ 0 < v s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lM lD s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (i ∈ A ∧ 0 < v s i) (v s i))) → ¬C.Justified lM

def E06_62_c2 : Prop :=
  ∀ (ι : Type) (I A : Finset ι) (v : ι → ℝ), LE.le (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (i ∈ A ∧ 0 < v i) (v i)) (∑ i ∈ I, Lex.Contract.gated (0 < v i) (v i))

def E06_62_c3 : Prop :=
  ((Lex.Insolvency.Models.mkT Lex.Securities.Models.baseA).Alloc Finset.univ (Bool.false, 0) Finset.univ
      (fun x => 30) Lex.Securities.Models.vA fun s x => s = 1) ∧
    ((Lex.Insolvency.Models.mkT Lex.Securities.Models.baseA).Alloc Finset.univ (Bool.true, 0) Finset.univ
        (fun x => 30) Lex.Securities.Models.vA fun s i => 0 < Lex.Securities.Models.vA s i) ∧
      (Lex.Insolvency.Models.mkT Lex.Securities.Models.baseA).Transfers Finset.univ ∧
        ¬(Lex.Insolvency.Models.mkT Lex.Securities.Models.baseA).Justified (Bool.false, 0) ∧
          Lex.BadMinority (Lex.Insolvency.Models.mkT Lex.Securities.Models.baseA)

def E06_62 : Prop :=
  E06_62_c1 ∧ E06_62_c2 ∧ E06_62_c3

theorem E06_62_holds : E06_62 := by
  unfold E06_62
  exact ⟨(by unfold E06_62_c1; exact @Lex.Migrate.SecuritiesW.merit_not_justified_W), (by unfold E06_62_c2; exact @Lex.Securities.merit_le_disclosure), (by unfold E06_62_c3; exact @Lex.Securities.Models.alloc_consistent)⟩

def E06_63_c1 : Prop :=
  ∀ (c x : ℝ), 0 < c → Lex.Securities.GSEq (fun x => 0) c x → x = 0

def E06_63_c2 : Prop :=
  ∀ (g : ℝ → ℝ) (c : ℝ), 0 < c → (∀ (x : ℝ), 0 < x → g x = 0) → c < g 0 → ¬∃ x, Lex.Securities.GSEq g c x

def E06_63_c3 : Prop :=
  ∀ (g : ℝ → ℝ) (c : ℝ), ContinuousOn g (Set.Icc 0 1) → c < g 0 → g 1 < c → ∃ x ∈ Set.Ioo 0 1, g x = c ∧ Lex.Securities.GSEq g c x

def E06_63_c4 : Prop :=
  ∀ (g : ℝ → ℝ) (c x : ℝ), 0 < c → Lex.Securities.GSEq g c x → 0 < x → 0 < g x

def E06_63_c5 : Prop :=
  Lex.Securities.Models.cIT0.Regressive Bool.false Bool.true 5 ∧ ∑ b : Lex.Finance.Models.world.Being, Lex.Securities.Models.cIT0.chance b * (Lex.Securities.Models.cIT0.welfare Bool.false 0 b - Lex.Securities.Models.cIT0.welfare Bool.true 0 b) = 1 ∧ Lex.Securities.Models.cIT0.Justified Bool.false ∧ Lex.Securities.Models.cIT0.Justified Bool.true ∧ Lex.BadMinority Lex.Securities.Models.cIT0

def E06_63_c6 : Prop :=
  ∀ (vL vH μ : ℝ), μ * (vH - Lex.Securities.gmAsk vL vH μ) = (1 - μ) * (Lex.Securities.gmAsk vL vH μ - (vL + vH) / 2)

def E06_63_c7 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ), C.RegressiveTransfer G lA lB m → lB ∈ C.feasible → ¬C.Justified lA

def E06_63_c8 : Prop :=
  Lex.Securities.Models.cIT.RegressiveTransfer Finset.univ Bool.false Bool.true 5 ∧ ¬Lex.Securities.Models.cIT.Justified Bool.false ∧ Lex.Securities.Models.cIT.Justified Bool.true ∧ Lex.BadMinority Lex.Securities.Models.cIT

def E06_63 : Prop :=
  E06_63_c1 ∧ E06_63_c2 ∧ E06_63_c3 ∧ E06_63_c4 ∧ E06_63_c5 ∧ E06_63_c6 ∧ E06_63_c7 ∧ E06_63_c8

theorem E06_63_holds : E06_63 := by
  unfold E06_63
  exact ⟨(by unfold E06_63_c1; exact @Lex.Securities.parity_no_research), (by unfold E06_63_c2; exact @Lex.Securities.gs_paradox), (by unfold E06_63_c3; exact @Lex.Securities.gs_interior), (by unfold E06_63_c4; exact @Lex.Securities.research_rewarded), (by unfold E06_63_c5; exact @Lex.Securities.Models.insider_split), (by unfold E06_63_c6; exact @Lex.Securities.gm_zero_sum), (by unfold E06_63_c7; exact @Lex.Contract.RegressiveTransfer.not_justified), (by unfold E06_63_c8; exact @Lex.Securities.Models.insider_consistent)⟩

def E06_64_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lE lX : C.Law) (deal : C.State → ι → Lex.Securities.Deal), (C.Alloc G lE I base (fun s i => (deal s i).gain) fun s i => Lex.Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) → (C.Alloc G lX I base (fun s i => (deal s i).gain) fun s i => Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lE s b ≤ C.welfare lX s b) → C.CostlyTransfers G lam → 0 ≤ lam → lX ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lE lX s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)) → (∃ s, (lam - 1) * C.lossOf G lE lX s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)) → ¬C.Justified lE

def E06_64_c2 : Prop :=
  Lex.Securities.EffGo 10 2 10 3 ∧ Lex.Securities.FXGo (1 / 2) 10 2 10 3 ∧ ¬Lex.Securities.EORGo (1 / 2) 10 2 10 3

def E06_64_c3 : Prop :=
  ∀ (α vI bI vB bB : ℝ), 0 < α → α ≤ 1 → 0 ≤ bI → Lex.Securities.EORGo α vI bI vB bB → Lex.Securities.EffGo vI bI vB bB

def E06_64_c4 : Prop :=
  ∀ (α vI bI vB bB : ℝ), 0 < α → α ≤ 1 → 0 ≤ bI → 0 ≤ bB → Lex.Securities.EORGo α vI bI vB bB → Lex.Securities.FXGo α vI bI vB bB

def E06_64_c5 : Prop :=
  ∀ (α vI bI vB bB : ℝ), α ≤ 1 → (Lex.Securities.FXGo α vI bI vB bB ↔ Lex.Securities.MRGo α vI bI vB bB ∧ Lex.Securities.EffGo vI bI vB bB)

def E06_64_c6 : Prop :=
  ∀ (vI vB : ℝ), vI ≤ Max.max vB vI

def E06_64 : Prop :=
  E06_64_c1 ∧ E06_64_c2 ∧ E06_64_c3 ∧ E06_64_c4 ∧ E06_64_c5 ∧ E06_64_c6

theorem E06_64_holds : E06_64 := by
  unfold E06_64
  exact ⟨(by unfold E06_64_c1; exact @Lex.Migrate.SecuritiesW.eor_not_justified_W), (by unfold E06_64_c2; exact @Lex.Securities.eor_blocks_efficient), (by unfold E06_64_c3; exact @Lex.Securities.eor_efficient), (by unfold E06_64_c4; exact @Lex.Securities.eor_fx), (by unfold E06_64_c5; exact @Lex.Securities.fx_iff), (by unfold E06_64_c6; exact @Lex.Securities.fx_minority)⟩

def E06_65_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lM lX : C.Law) (deal : C.State → ι → Lex.Securities.Deal), (C.Alloc G lM I base (fun s i => (deal s i).gain) fun s i => Lex.Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) → (C.Alloc G lX I base (fun s i => (deal s i).gain) fun s i => Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lX s b) → C.CostlyTransfers G lam → 0 ≤ lam → lX ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lM lX s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)) → (∃ s, (lam - 1) * C.lossOf G lM lX s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) (∑ i ∈ I, Lex.Contract.gated (Lex.Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain)) → ¬C.Justified lM

def E06_65_c2 : Prop :=
  Lex.Securities.MRGo (1 / 2) 10 0 8 (3 / 2) ∧ ¬Lex.Securities.EffGo 10 0 8 (3 / 2)

def E06_65_c3 : Prop :=
  ∀ (vI vB : ℝ), vB < vI → vB - vI < 0

def E06_65_c4 : Prop :=
  ∀ (α vI bI vB bB : ℝ), α ≤ 1 → (Lex.Securities.FXGo α vI bI vB bB ↔ Lex.Securities.MRGo α vI bI vB bB ∧ Lex.Securities.EffGo vI bI vB bB)

def E06_65_c5 : Prop :=
  ∀ (α vI bI vB bB : ℝ), α ≤ 1 → Lex.Securities.FXGo α vI bI vB bB → Lex.Securities.EffGo vI bI vB bB

def E06_65 : Prop :=
  E06_65_c1 ∧ E06_65_c2 ∧ E06_65_c3 ∧ E06_65_c4 ∧ E06_65_c5

theorem E06_65_holds : E06_65 := by
  unfold E06_65
  exact ⟨(by unfold E06_65_c1; exact @Lex.Migrate.SecuritiesW.mr_not_justified_W), (by unfold E06_65_c2; exact @Lex.Securities.mr_inefficient), (by unfold E06_65_c3; exact @Lex.Securities.mr_minority_loss), (by unfold E06_65_c4; exact @Lex.Securities.fx_iff), (by unfold E06_65_c5; exact @Lex.Securities.fx_efficient)⟩

def E06_66_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lD lN : C.Law) (v : C.State → ι → ℝ) (allow : C.State → ι → Prop), (C.Alloc G lD I base v fun s i => allow s i ∧ 0 < v s i) → (C.Alloc G lN I base v fun s i => 0 < v s i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lN s b) → C.CostlyTransfers G lam → 0 ≤ lam → lN ∈ C.feasible → (∀ (s : C.State), (lam - 1) * C.lossOf G lD lN s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (allow s i ∧ 0 < v s i) (v s i))) → (∃ s, (lam - 1) * C.lossOf G lD lN s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (0 < v s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (allow s i ∧ 0 < v s i) (v s i))) → ¬C.Justified lD

def E06_66_c2 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ), C.Choice l s b a a' p g → W.actor b → C.selfish s b → 0 < g → C.act l s b ≠ a'

def E06_66_c3 : Prop :=
  ∀ (g q f D : ℝ),
    0 < D →
      ((∀ (d : ℝ), 0 ≤ d → d ≤ D → Lex.Corporations.divert g q f d ≤ Lex.Corporations.divert g q f 0) ↔
        g ≤ q * (1 + f))

def E06_66 : Prop :=
  E06_66_c1 ∧ E06_66_c2 ∧ E06_66_c3

theorem E06_66_holds : E06_66 := by
  unfold E06_66
  exact ⟨(by unfold E06_66_c1; exact @Lex.Migrate.SecuritiesW.defence_not_justified_W), (by unfold E06_66_c2; exact @Lex.Securities.selfish_defends), (by unfold E06_66_c3; exact @Lex.Corporations.divert_deterred_iff)⟩

def E06_67_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (lam : ℝ) (lX lE : C.Law) (L : C.State → ℝ), C.Burns G lX lE L → C.CostlyTransfers G lam → 0 ≤ lam → lE ∈ C.feasible → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G lX lE s ≤ L s) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G lX lE s < L s) → ¬C.Justified lX

def E06_67_c2 : Prop :=
  ∀ (ι : Type) (S : Finset ι) (h b : ι → ℝ) (D L : ℝ), ∑ i ∈ S, h i = 1 → ∑ i ∈ S, b i = 1 → ∑ i ∈ S, Lex.SecuritiesII.classNet h b D L i = -L

def E06_67_c3 : Prop :=
  ∀ (ι : Type) (h b : ι → ℝ) (D L : ℝ) (i : ι), b i = h i → 0 < h i → 0 < L → Lex.SecuritiesII.classNet h b D L i < 0

def E06_67_c4 : Prop :=
  ∀ (g q α : ℝ), 0 < q → 0 < g → 0 < α → α < 1 → g / q < g / (q * α)

def E06_67_c5 : Prop :=
  ∀ (g q α D : ℝ), 0 < q → 0 < α → (g ≤ q * (α * D) ↔ g / (q * α) ≤ D)

def E06_67_c6 : Prop :=
  ∀ (g q F : ℝ), 0 < q → (g ≤ q * F ↔ g / q ≤ F)

def E06_67 : Prop :=
  E06_67_c1 ∧ E06_67_c2 ∧ E06_67_c3 ∧ E06_67_c4 ∧ E06_67_c5 ∧ E06_67_c6

theorem E06_67_holds : E06_67 := by
  unfold E06_67
  exact ⟨(by unfold E06_67_c1; exact @Lex.Migrate.SecuritiesIIW.circular_not_justified_W), (by unfold E06_67_c2; exact @Lex.SecuritiesII.classNet_sum), (by unfold E06_67_c3; exact @Lex.SecuritiesII.classNet_diversified_neg), (by unfold E06_67_c4; exact @Lex.SecuritiesII.issuer_damages_gt), (by unfold E06_67_c5; exact @Lex.SecuritiesII.issuer_deters_iff), (by unfold E06_67_c6; exact @Lex.SecuritiesII.individual_deters_iff)⟩

def E06_68_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lP lT : C.Law) (v : C.State → ι → ℝ) (Rich Able : ι → Prop), (C.Alloc G lP I base v fun x i => Rich i) → (C.Alloc G lT I base v fun x i => Able i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lT s b) → C.CostlyTransfers G lam → 0 ≤ lam → lT ∈ C.feasible → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G lP lT s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Able i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (Rich i) (v s i))) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G lP lT s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Able i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (Rich i) (v s i))) → ¬C.Justified lP

def E06_68_c2 : Prop :=
  ((Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP).Alloc Finset.univ (Bool.false, 0) Finset.univ (fun x => 30) Lex.SecuritiesII.Models.vP fun x x_1 => True) ∧ ((Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP).Alloc Finset.univ (Bool.true, 0) Finset.univ (fun x => 30) Lex.SecuritiesII.Models.vP fun x x_1 => False) ∧ ¬(Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP)

def E06_68 : Prop :=
  E06_68_c1 ∧ E06_68_c2

theorem E06_68_holds : E06_68 := by
  unfold E06_68
  exact ⟨(by unfold E06_68_c1; exact @Lex.Migrate.SecuritiesIIW.proxy_not_justified_W), (by unfold E06_68_c2; exact @Lex.SecuritiesII.Models.proxy_consistent)⟩

def E06_69_c1 : Prop :=
  ∀ (a b s t : ℝ), 0 < b → 0 < t → b * s ^ 2 = a → t ≠ s → Lex.SecuritiesII.tenureError a b s < Lex.SecuritiesII.tenureError a b t

def E06_69_c2 : Prop :=
  ∀ (a b s t : ℝ), 0 ≤ b → 0 < t → b * s ^ 2 = a → Lex.SecuritiesII.tenureError a b s ≤ Lex.SecuritiesII.tenureError a b t

def E06_69_c3 : Prop :=
  ∀ (a b s t : ℝ), 0 < t → b * s ^ 2 = a → Lex.SecuritiesII.tenureError a b t - Lex.SecuritiesII.tenureError a b s = b * (t - s) ^ 2 / t

def E06_69 : Prop :=
  E06_69_c1 ∧ E06_69_c2 ∧ E06_69_c3

theorem E06_69_holds : E06_69 := by
  unfold E06_69
  exact ⟨(by unfold E06_69_c1; exact @Lex.SecuritiesII.rotation_strict), (by unfold E06_69_c2; exact @Lex.SecuritiesII.rotation_optimal), (by unfold E06_69_c3; exact @Lex.SecuritiesII.rotation_gap)⟩

def E06_70_c1 : Prop :=
  ∀ (W : Lex.World) (C : Lex.Contract W) (G : Finset W.Being) (ι : Type) (I : Finset ι) (base : C.State → ℝ) (lam : ℝ) (lK lI : C.Law) (v : C.State → ι → ℝ) (Made Missed : C.State → ι → Prop), (C.Alloc G lK I base v fun s i => Made s i) → (C.Alloc G lI I base v fun s i => Made s i ∧ Missed s i) → (∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lI s b) → C.CostlyTransfers G lam → 0 ≤ lam → lI ∈ C.feasible → (∀ (s : C.State), Max.max (lam - 1) 0 * C.lossOf G lK lI s ≤ HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Made s i ∧ Missed s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (Made s i) (v s i))) → (∃ s, Max.max (lam - 1) 0 * C.lossOf G lK lI s < HSub.hSub (α := ℝ) (∑ i ∈ I, Lex.Contract.gated (Made s i ∧ Missed s i) (v s i)) (∑ i ∈ I, Lex.Contract.gated (Made s i) (v s i))) → ¬C.Justified lK

def E06_70_c2 : Prop :=
  ∀ (p e : ℝ), Lex.SecuritiesII.slip p 1 e = p

def E06_70_c3 : Prop :=
  ∀ (p e ρ ρ' : ℝ), 0 ≤ p → e ≤ 1 → ρ ≤ ρ' → Lex.SecuritiesII.slip p ρ e ≤ Lex.SecuritiesII.slip p ρ' e

def E06_70_c4 : Prop :=
  ((Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP).Alloc Finset.univ (Bool.true, 0) Finset.univ (fun x => 30) Lex.SecuritiesII.Models.vP fun x x_1 => True ∧ False) ∧ ¬(Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP).Justified (Bool.false, 0) ∧ Lex.BadMinority (Lex.Insolvency.Models.mkT Lex.SecuritiesII.Models.baseP)

def E06_70 : Prop :=
  E06_70_c1 ∧ E06_70_c2 ∧ E06_70_c3 ∧ E06_70_c4

theorem E06_70_holds : E06_70 := by
  unfold E06_70
  exact ⟨(by unfold E06_70_c1; exact @Lex.Migrate.SecuritiesIIW.captured_audit_not_justified_W), (by unfold E06_70_c2; exact @Lex.SecuritiesII.slip_captured), (by unfold E06_70_c3; exact @Lex.SecuritiesII.slip_common_mono), (by unfold E06_70_c4; exact @Lex.SecuritiesII.Models.audit_consistent)⟩

end Lex.Clauses.Qual.Annex
